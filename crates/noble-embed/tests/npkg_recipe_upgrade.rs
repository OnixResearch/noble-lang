#![forbid(unsafe_code)]
//! Integration tests for `noble-embed` fail-closed `.npkg` Proof-Carrying Derivation
//! upgrade compatibility & hot-swap gates (`evaluate_npkg_upgrade_compatibility` and
//! `require_hotswap_compatible_npkg_upgrade`).

use noble_embed::npkg::{
    evaluate_npkg_upgrade_compatibility, require_hotswap_compatible_npkg_upgrade,
    verify_npkg_bytes_nostd, NpkgCoreAuth, NpkgCoreIsaProfile, NpkgRecipeProvenanceV1,
    NpkgSliceRecipeEntry, NpkgUpgradeDecision, E_NPKG_RECIPE_DIGEST_MISMATCH,
    E_NPKG_RECIPE_MISSING_FIELD, E_NPKG_RECIPE_SLICE_MISMATCH,
    E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
};
use noble_verify_core::npkg_core::{
    NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN,
    NPKG_FLAG_FAT_MULTI_ISA, NPKG_FLAG_HAS_EXEC_TEXT, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE,
    NPKG_MAGIC_V2, NPKG_PAGE_SIZE, NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION_V2,
};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_core::recipe::{
    alpha_rename_nssa_ident, compute_alpha_canonical_ssa_blake3, NobleRecipeV1,
    NobleRecipeV1Params, RecipeTransformKind,
};

fn h_bytes(label: &[u8]) -> [u8; 32] {
    *blake3::hash(label).as_bytes()
}

fn h_hex(label: &[u8]) -> String {
    blake3::hash(label).to_hex().to_string()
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

fn assemble_fat_npkg_v2(
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    metadata: &[u8],
    x86_slice: &[u8],
    arm_slice: &[u8],
) -> Vec<u8> {
    let nfat = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, x86_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, arm_slice),
    ]);
    let mut exec_text = vec![0u8; 4096 + 8];
    exec_text[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xc3]);
    exec_text[4096..4104].copy_from_slice(&[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]);

    let mut symtab = Vec::with_capacity(NPKG_SYMTAB_ENTRY_SIZE * 2);
    symtab.extend_from_slice(&make_symtab_entry("noble_mix", 0, 4, 8, "x86_64-baseline"));
    symtab.extend_from_slice(&make_symtab_entry("noble_mix", 4096, 8, 8, "aarch64-neon"));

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

    let total_len = out.len() as u64;
    let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | NPKG_FLAG_FAT_MULTI_ISA;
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

fn build_provenanced_fat_npkg(
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    canonical_ssa_blake3: &str,
    toolchain_blake3: &str,
    x86_slice: &[u8],
    arm_slice: &[u8],
) -> (Vec<u8>, NpkgRecipeProvenanceV1) {
    let contract_hex = encode_hex(&contract_id);
    let abi_hex = encode_hex(&abi_id);
    let nfat = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, x86_slice),
        (NpkgCoreIsaProfile::Aarch64Neon, arm_slice),
    ]);

    let x86_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: canonical_ssa_blake3.to_string(),
        parent_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        parent_contract_id: contract_hex.clone(),
        parent_abi_id: abi_hex.clone(),
        pinned_toolchain_blake3: toolchain_blake3.to_string(),
        transform: RecipeTransformKind::LowerX86Regalloc,
        rule_hashes: vec![h_hex(b"rule-shift-by-one-compact")],
        params_canonical_json: r#"{"kernel":"x86_64_cap_attenuate"}"#.to_string(),
        expected_output_blake3: blake3::hash(x86_slice).to_hex().to_string(),
        expected_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        expected_contract_id: contract_hex.clone(),
        expected_abi_id: abi_hex.clone(),
    })
    .expect("x86 slice recipe");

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
    .expect("arm slice recipe");

    let pkg_recipe = NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: canonical_ssa_blake3.to_string(),
        parent_canonical_ssa_blake3: canonical_ssa_blake3.to_string(),
        parent_contract_id: contract_hex.clone(),
        parent_abi_id: abi_hex.clone(),
        pinned_toolchain_blake3: toolchain_blake3.to_string(),
        transform: RecipeTransformKind::PackFatNpkgV2,
        rule_hashes: vec![h_hex(b"rule-shift-by-one-compact")],
        params_canonical_json: r#"{"symbol":"noble_mix"}"#.to_string(),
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
    .expect("x86 slice entry");
    let s_arm = NpkgSliceRecipeEntry::new(
        "aarch64-neon",
        blake3::hash(arm_slice).to_hex().to_string(),
        arm_slice.len() as u64,
        arm_recipe,
    )
    .expect("arm slice entry");

    let prov = NpkgRecipeProvenanceV1::build(pkg_recipe, vec![s_x86, s_arm]).expect("build prov");
    let meta = format!(
        "{{\"schema\":\"npkg-fat-metadata/v1\",\"recipe_provenance\":{}}}",
        prov.to_canonical_json()
    );
    let npkg = assemble_fat_npkg_v2(
        spec_id,
        contract_id,
        abi_id,
        meta.as_bytes(),
        x86_slice,
        arm_slice,
    );
    (npkg, prov)
}

#[test]
fn alpha_renamed_identical_npkg_admits_reuse_cached_no_reprove() {
    let spec_id = h_bytes(b"upgrade-test/spec/v1");
    let contract_id = h_bytes(b"upgrade-test/contract/v1");
    let contract_hex = encode_hex(&contract_id);
    let abi_id = h_bytes(b"upgrade-test/abi/v1");
    let tc = h_hex(b"upgrade-test/toolchain/lean4.35.0");

    let src_v1 = "fn mix(%a: u64, %b: u64) -> u64 {\n  %tmp = i64.add %a, %b\n  ret %tmp\n}\n";
    let src_alpha = alpha_rename_nssa_ident(src_v1, "%tmp", "%sum").expect("alpha-rename");
    assert_ne!(src_v1.as_bytes(), src_alpha.as_bytes());

    let canon_v1 = compute_alpha_canonical_ssa_blake3(src_v1);
    let canon_alpha = compute_alpha_canonical_ssa_blake3(&src_alpha);
    assert_eq!(canon_v1, canon_alpha);

    let x86_slice = b"\x7fELF-NOBLE-X86-v1-baseline";
    let arm_slice = b"\x7fELF-NOBLE-A64-v1-neon";
    let (old_npkg, old_prov) =
        build_provenanced_fat_npkg(spec_id, contract_id, abi_id, &canon_v1, &tc, x86_slice, arm_slice);
    let (new_npkg, new_prov) = build_provenanced_fat_npkg(
        spec_id,
        contract_id,
        abi_id,
        &canon_alpha,
        &tc,
        x86_slice,
        arm_slice,
    );
    assert_eq!(old_npkg, new_npkg);

    let report = require_hotswap_compatible_npkg_upgrade(&old_npkg, &new_npkg, &contract_hex)
        .expect("alpha-identical upgrade must be hot-swap admitted");
    assert_eq!(report.old_provenance_blake3, old_prov.provenance_blake3);
    assert_eq!(report.new_provenance_blake3, new_prov.provenance_blake3);
    assert!(!report.diff.callers_affected);
    assert_eq!(
        report.decision,
        NpkgUpgradeDecision::ReuseCachedNoReprove {
            canonical_ssa_blake3: canon_v1,
        }
    );
}

#[test]
fn same_contract_changed_impl_slice_admits_hotswap_while_abi_change_requires_target_reverify() {
    let spec_id = h_bytes(b"upgrade-test/spec/v1");
    let contract_id = h_bytes(b"upgrade-test/contract/v1");
    let contract_hex = encode_hex(&contract_id);
    let abi_v1 = h_bytes(b"upgrade-test/abi/v1");
    let abi_v2 = h_bytes(b"upgrade-test/abi/v2-avx512-calling-conv");
    let tc = h_hex(b"upgrade-test/toolchain/lean4.35.0");

    let ssa_v1 = h_hex(b"upgrade-test/ssa/v1");
    let ssa_opt = h_hex(b"upgrade-test/ssa/v1-optimized");

    let (old_npkg, _) = build_provenanced_fat_npkg(
        spec_id,
        contract_id,
        abi_v1,
        &ssa_v1,
        &tc,
        b"\x7fELF-NOBLE-X86-orig-bytes-1234",
        b"\x7fELF-NOBLE-A64-orig-bytes",
    );

    // 1. Same contract_id + same abi_id + optimized implementation slice -> HotSwapCallersUnaffected
    let (opt_npkg, _) = build_provenanced_fat_npkg(
        spec_id,
        contract_id,
        abi_v1,
        &ssa_opt,
        &tc,
        b"\x7fELF-NOBLE-X86-fast-opt",
        b"\x7fELF-NOBLE-A64-orig-bytes",
    );
    let hotswap_report = require_hotswap_compatible_npkg_upgrade(&old_npkg, &opt_npkg, &contract_hex)
        .expect("contract+ABI-preserving slice optimization must admit hot-swap");
    assert!(!hotswap_report.diff.callers_affected);
    assert_eq!(
        hotswap_report.decision,
        NpkgUpgradeDecision::HotSwapCallersUnaffected {
            contract_id: contract_hex.clone(),
            abi_id: encode_hex(&abi_v1),
        }
    );

    // 2. Same contract_id + changed abi_id -> ReverifyTargetAbiOnly (evaluated ok, but rejected
    //    before mmap(PROT_EXEC) by strict `require_hotswap_compatible_npkg_upgrade`!).
    let (new_abi_npkg, _) = build_provenanced_fat_npkg(
        spec_id,
        contract_id,
        abi_v2,
        &ssa_v1,
        &tc,
        b"\x7fELF-NOBLE-X86-new-abi",
        b"\x7fELF-NOBLE-A64-orig-bytes",
    );
    let eval_report = evaluate_npkg_upgrade_compatibility(&old_npkg, &new_abi_npkg, &contract_hex)
        .expect("contract-preserving ABI change reports ReverifyTargetAbiOnly");
    assert_eq!(
        eval_report.decision,
        NpkgUpgradeDecision::ReverifyTargetAbiOnly {
            contract_id: contract_hex.clone(),
            old_abi_id: encode_hex(&abi_v1),
            new_abi_id: encode_hex(&abi_v2),
        }
    );
    let strict_err =
        require_hotswap_compatible_npkg_upgrade(&old_npkg, &new_abi_npkg, &contract_hex)
            .expect_err("ABI change must fail closed before mmap(PROT_EXEC)");
    assert_eq!(strict_err.code, E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE);
}

#[test]
fn changed_contract_id_fails_closed_before_hotswap() {
    let spec_id = h_bytes(b"upgrade-test/spec/v1");
    let contract_v1 = h_bytes(b"upgrade-test/contract/v1");
    let contract_v2 = h_bytes(b"upgrade-test/contract/v2-breaking");
    let abi_id = h_bytes(b"upgrade-test/abi/v1");
    let tc = h_hex(b"upgrade-test/toolchain/lean4.35.0");

    let (old_npkg, _) = build_provenanced_fat_npkg(
        spec_id,
        contract_v1,
        abi_id,
        &h_hex(b"ssa-v1"),
        &tc,
        b"\x7fELF-NOBLE-X86-v1",
        b"\x7fELF-NOBLE-A64-v1",
    );
    let (new_npkg, _) = build_provenanced_fat_npkg(
        spec_id,
        contract_v2,
        abi_id,
        &h_hex(b"ssa-v2"),
        &tc,
        b"\x7fELF-NOBLE-X86-v2",
        b"\x7fELF-NOBLE-A64-v2",
    );

    let err = require_hotswap_compatible_npkg_upgrade(&old_npkg, &new_npkg, &encode_hex(&contract_v1))
        .expect_err("changed contract_id must fail closed");
    assert_eq!(err.code, E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE);
}

#[test]
fn one_bit_tamper_in_slice_or_metadata_provenance_fails_closed() {
    let spec_id = h_bytes(b"upgrade-test/spec/tamper");
    let contract_id = h_bytes(b"upgrade-test/contract/tamper");
    let contract_hex = encode_hex(&contract_id);
    let abi_id = h_bytes(b"upgrade-test/abi/tamper");
    let tc = h_hex(b"upgrade-test/toolchain/tamper");
    let ssa = h_hex(b"upgrade-test/ssa/tamper");

    let x86_slice = b"\x7fELF-NOBLE-X86-clean-slice";
    let arm_slice = b"\x7fELF-NOBLE-A64-clean-slice";
    let (old_npkg, prov) =
        build_provenanced_fat_npkg(spec_id, contract_id, abi_id, &ssa, &tc, x86_slice, arm_slice);

    // 1. Raw 1-bit flip inside new_npkg payload -> E_NPKG_RECIPE_SLICE_MISMATCH
    let mut raw_flipped = old_npkg.clone();
    let last_idx = raw_flipped.len() - 1;
    raw_flipped[last_idx] ^= 0x01;
    let err_raw = evaluate_npkg_upgrade_compatibility(&old_npkg, &raw_flipped, &contract_hex)
        .expect_err("raw 1-bit slice flip must fail closed");
    assert_eq!(err_raw.code, E_NPKG_RECIPE_SLICE_MISMATCH);

    // 2. Re-sealed container with 1-bit substituted x86 slice but original provenance -> E_NPKG_RECIPE_SLICE_MISMATCH
    let mut subst_x86 = x86_slice.to_vec();
    let subst_last = subst_x86.len() - 1;
    subst_x86[subst_last] ^= 0x01;
    let orig_meta = format!(
        "{{\"schema\":\"npkg-fat-metadata/v1\",\"recipe_provenance\":{}}}",
        prov.to_canonical_json()
    );
    let resealed_slice_tamper = assemble_fat_npkg_v2(
        spec_id,
        contract_id,
        abi_id,
        orig_meta.as_bytes(),
        &subst_x86,
        arm_slice,
    );
    let err_subst =
        evaluate_npkg_upgrade_compatibility(&old_npkg, &resealed_slice_tamper, &contract_hex)
            .expect_err("re-sealed slice substitution must fail closed");
    assert_eq!(err_subst.code, E_NPKG_RECIPE_SLICE_MISMATCH);

    // 3. Re-sealed container with 1-char tampered provenance_blake3 in metadata -> E_NPKG_RECIPE_DIGEST_MISMATCH
    let mut bad_chars: Vec<char> = prov.provenance_blake3.chars().collect();
    bad_chars[0] = if bad_chars[0] == '0' { '1' } else { '0' };
    let bad_prov_hex: String = bad_chars.into_iter().collect();
    let tampered_meta = orig_meta.replace(&prov.provenance_blake3, &bad_prov_hex);
    let resealed_meta_tamper = assemble_fat_npkg_v2(
        spec_id,
        contract_id,
        abi_id,
        tampered_meta.as_bytes(),
        x86_slice,
        arm_slice,
    );
    let err_meta =
        evaluate_npkg_upgrade_compatibility(&old_npkg, &resealed_meta_tamper, &contract_hex)
            .expect_err("tampered provenance_blake3 in metadata must fail closed");
    assert_eq!(err_meta.code, E_NPKG_RECIPE_DIGEST_MISMATCH);
}

#[test]
fn legacy_npkg_without_provenance_fails_upgrade_gate_while_legacy_loader_remains_unaffected() {
    let spec_id = h_bytes(b"upgrade-test/spec/legacy");
    let contract_id = h_bytes(b"upgrade-test/contract/legacy");
    let contract_hex = encode_hex(&contract_id);
    let abi_id = h_bytes(b"upgrade-test/abi/legacy");
    let tc = h_hex(b"upgrade-test/toolchain/legacy");
    let ssa = h_hex(b"upgrade-test/ssa/legacy");

    let x86_slice = b"\x7fELF-NOBLE-X86-legacy";
    let arm_slice = b"\x7fELF-NOBLE-A64-legacy";
    let legacy_meta = br#"{"schema":"npkg-fat-metadata/v1","symbol":"noble_mix"}"#;
    let legacy_npkg =
        assemble_fat_npkg_v2(spec_id, contract_id, abi_id, legacy_meta, x86_slice, arm_slice);
    let (provenanced_npkg, _) =
        build_provenanced_fat_npkg(spec_id, contract_id, abi_id, &ssa, &tc, x86_slice, arm_slice);

    // 1. Legacy loader path (`verify_npkg_bytes_nostd`) continues to verify legacy containers cleanly!
    let mut exec_text = vec![0u8; 4096 + 8];
    exec_text[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xc3]);
    exec_text[4096..4104].copy_from_slice(&[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]);
    let legacy_view = verify_npkg_bytes_nostd(
        &legacy_npkg,
        &NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: spec_id,
            expected_exec_text_blake3: *blake3::hash(&exec_text).as_bytes(),
            expected_artifact_blake3: None,
        },
    )
    .expect("legacy npkg without provenance must still pass legacy loader path");
    assert_eq!(legacy_view.fat_slices().len(), 2);

    // 2. Upgrade gate MUST reject legacy `.npkg` lacking embedded `recipe_provenance` fail-closed.
    let err_new_legacy =
        evaluate_npkg_upgrade_compatibility(&provenanced_npkg, &legacy_npkg, &contract_hex)
            .expect_err("legacy new_npkg without provenance must fail upgrade gate");
    assert_eq!(err_new_legacy.code, E_NPKG_RECIPE_MISSING_FIELD);

    let err_old_legacy =
        evaluate_npkg_upgrade_compatibility(&legacy_npkg, &provenanced_npkg, &contract_hex)
            .expect_err("legacy old_npkg without provenance must fail upgrade gate");
    assert_eq!(err_old_legacy.code, E_NPKG_RECIPE_MISSING_FIELD);
}
