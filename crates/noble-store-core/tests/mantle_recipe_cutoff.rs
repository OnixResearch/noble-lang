#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_store_core::core::Blake3Hex32;
use noble_store_core::mantle_adapter::{MantleFsStore, MantleStoreConfig};
use noble_store_core::mantle_compat::{
    parse_mantle_castore_root_name, MantleStoreBackend, DEFAULT_CASTORE_CHUNK_BYTES,
    MANTLE_TRUST_FILE_NAME,
};
use noble_store_core::storage_port::StoreError;
use noble_verify_core::recipe::{
    alpha_rename_nssa_ident, compute_alpha_canonical_ssa_blake3, evaluate_semantic_early_cutoff,
    verify_caller_import_compatibility, verify_rewrite_trace_rule_hashes, NobleRecipeV1,
    NobleRecipeV1Params, RecipeLayerIdentity, RecipeTransformKind, SemanticCutoffDecision,
    E_RECIPE_DIGEST_MISMATCH, E_RECIPE_DUPLICATE_KEY, E_RECIPE_IDENT_COLLISION,
    E_RECIPE_INVALID_DIGEST, E_RECIPE_OUTPUT_MISMATCH, E_RECIPE_PARAMS_TOO_LARGE,
    E_RECIPE_RESERVED_KEYWORD, E_RECIPE_STALE_CALLER_CONTRACT, E_RECIPE_TOOLCHAIN_MISMATCH,
    E_RECIPE_TOO_MANY_RULES, E_RECIPE_UNKNOWN_FIELD, E_RECIPE_UNPROVED_RULE,
    MAX_RECIPE_PARAMS_JSON_BYTES, MAX_RECIPE_RULE_HASHES,
};

static RECIPE_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

const TRUSTED_ED25519_KEY_B64: &str = "ERERERERERERERERERERERERERERERERERERERERERE=";

fn h(label: &[u8]) -> String {
    blake3::hash(label).to_hex().to_string()
}

fn fresh_temp_dir(label: &str) -> PathBuf {
    let seq = RECIPE_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-mantle-recipe-cutoff-{label}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn provision_casita_trust_file(state_dir: &Path) {
    fs::create_dir_all(state_dir).expect("create state dir");
    let content = format!(
        "# Trusted Mantle Casita transport/custody keys\n\
         noble-recipe-cache-1:{TRUSTED_ED25519_KEY_B64}\n"
    );
    fs::write(state_dir.join(MANTLE_TRUST_FILE_NAME), content).expect("write trust policy");
}

fn open_store(label: &str, backend: MantleStoreBackend) -> (PathBuf, MantleFsStore) {
    let dir = fresh_temp_dir(label);
    if backend == MantleStoreBackend::Casita {
        provision_casita_trust_file(&dir);
    }
    let store = MantleFsStore::open(MantleStoreConfig {
        state_dir: dir.clone(),
        backend,
        logical_prefix: "/nix/store".to_string(),
        trust_policy_id: "mantle-recipe-cutoff-trust-v1".to_string(),
        owner_scope: "noble-recipe-cutoff-test".to_string(),
    })
    .expect("open MantleFsStore");
    (dir, store)
}

fn build_recipe_for_output(
    transform: RecipeTransformKind,
    rule_hashes: Vec<String>,
    params_json: &str,
    output_bytes: &[u8],
    parent_id: &RecipeLayerIdentity,
    expected_id: &RecipeLayerIdentity,
    toolchain_hex: &str,
) -> NobleRecipeV1 {
    NobleRecipeV1::build(NobleRecipeV1Params {
        parent_blake3: h(b"parent-source-bytes"),
        parent_canonical_ssa_blake3: parent_id.canonical_ssa_blake3.clone(),
        parent_contract_id: parent_id.contract_id.clone(),
        parent_abi_id: parent_id.abi_id.clone(),
        pinned_toolchain_blake3: toolchain_hex.to_string(),
        transform,
        rule_hashes,
        params_canonical_json: params_json.to_string(),
        expected_output_blake3: blake3::hash(output_bytes).to_hex().to_string(),
        expected_canonical_ssa_blake3: expected_id.canonical_ssa_blake3.clone(),
        expected_contract_id: expected_id.contract_id.clone(),
        expected_abi_id: expected_id.abi_id.clone(),
    })
    .expect("build NobleRecipeV1")
}

fn flip_first_bit_on_disk(path: &Path) {
    let mut bytes = fs::read(path).expect("read file to flip bit");
    assert!(!bytes.is_empty(), "cannot flip bit in empty file");
    bytes[0] ^= 0x01;
    fs::write(path, &bytes).expect("write bit-flipped file");
}

#[test]
fn semantic_early_cutoff_all_four_branches_and_stale_caller_fail_closed() {
    let orig_src = "\
fn fetch_item(%handle: u64, %idx: u64) -> u64 {
  %offset = i64.mul %idx, 8
  %val = i64.add %handle, %offset
  ret %val
}
";
    let renamed_src =
        alpha_rename_nssa_ident(orig_src, "%offset", "%byte_off").expect("alpha-rename");
    assert_ne!(orig_src, renamed_src);
    assert_ne!(
        blake3::hash(orig_src.as_bytes()),
        blake3::hash(renamed_src.as_bytes())
    );

    let orig_canon = compute_alpha_canonical_ssa_blake3(orig_src);
    let renamed_canon = compute_alpha_canonical_ssa_blake3(&renamed_src);
    assert_eq!(orig_canon, renamed_canon);

    let contract_v1 = h(b"fetch-contract-v1");
    let contract_v2 = h(b"fetch-contract-v2-timeout-param");
    let abi_x86 = h(b"abi-x86_64-sysv");
    let abi_arm64 = h(b"abi-aarch64-aapcs");

    let old_id = RecipeLayerIdentity::new(&orig_canon, &contract_v1, &abi_x86).expect("old id");

    // 1. AstAlphaIdenticalSkipAll (raw bytes changed by alpha-rename, canonical SSA/contract/abi identical)
    let alpha_id =
        RecipeLayerIdentity::new(&renamed_canon, &contract_v1, &abi_x86).expect("alpha id");
    assert_eq!(
        evaluate_semantic_early_cutoff(&old_id, &alpha_id).expect("alpha cutoff"),
        SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
            canonical_ssa_blake3: orig_canon.clone(),
        }
    );

    // 2. ContractPreservedReuseCallers (body optimized -> new canonical SSA, contract & ABI preserved)
    let opt_src = "\
fn fetch_item(%handle: u64, %idx: u64) -> u64 {
  %byte_off = i64.shl %idx, 3
  %val = i64.add %handle, %byte_off
  ret %val
}
";
    let opt_canon = compute_alpha_canonical_ssa_blake3(opt_src);
    assert_ne!(orig_canon, opt_canon);
    let opt_id = RecipeLayerIdentity::new(&opt_canon, &contract_v1, &abi_x86).expect("opt id");
    assert_eq!(
        evaluate_semantic_early_cutoff(&old_id, &opt_id).expect("opt cutoff"),
        SemanticCutoffDecision::ContractPreservedReuseCallers {
            contract_id: contract_v1.clone(),
            abi_id: abi_x86.clone(),
        }
    );
    verify_caller_import_compatibility(&contract_v1, &opt_id)
        .expect("caller targeting contract_v1 stays valid");

    // 3. ContractPreservedNewAbi (same portable contract_id lowered to AArch64 ABI)
    let arm_id = RecipeLayerIdentity::new(&opt_canon, &contract_v1, &abi_arm64).expect("arm id");
    assert_eq!(
        evaluate_semantic_early_cutoff(&opt_id, &arm_id).expect("new abi cutoff"),
        SemanticCutoffDecision::ContractPreservedNewAbi {
            contract_id: contract_v1.clone(),
            old_abi_id: abi_x86,
            new_abi_id: abi_arm64.clone(),
        }
    );

    // 4. FullReverifyRequired (signature/contract changed: e.g. adding timeout param)
    let v2_id = RecipeLayerIdentity::new(h(b"fetch-v2-ssa"), &contract_v2, &abi_arm64)
        .expect("v2 contract id");
    match evaluate_semantic_early_cutoff(&arm_id, &v2_id).expect("contract change cutoff") {
        SemanticCutoffDecision::FullReverifyRequired { reason } => {
            assert!(reason.contains("contract_id changed"));
        }
        other => panic!("expected FullReverifyRequired, got {other:?}"),
    }

    // Concurrent caller still holding stale `contract_v1` MUST fail closed!
    let stale_err = verify_caller_import_compatibility(&contract_v1, &v2_id).unwrap_err();
    assert_eq!(stale_err.code, E_RECIPE_STALE_CALLER_CONTRACT);
}

#[test]
fn alpha_rename_and_recipe_parser_fail_closed_controls() {
    let src = "\
fn mix(%a: u64, %b: u64) -> u64 {
  %acc = i64.xor %a, %b
  ret %acc
}
";
    // Collision with existing `%b` fails closed.
    let coll = alpha_rename_nssa_ident(src, "%acc", "%b").unwrap_err();
    assert_eq!(coll.code, E_RECIPE_IDENT_COLLISION);

    // Reserved keyword fails closed.
    let kw = alpha_rename_nssa_ident(src, "%acc", "%while").unwrap_err();
    assert_eq!(kw.code, E_RECIPE_RESERVED_KEYWORD);
    let kw_fn = alpha_rename_nssa_ident(src, "mix", "fn").unwrap_err();
    assert_eq!(kw_fn.code, E_RECIPE_RESERVED_KEYWORD);

    // Strict recipe JSON parser rejects duplicate keys, unknown fields, tampered digest, bad hex, bounds.
    let id = RecipeLayerIdentity::new(h(b"ssa"), h(b"ctr"), h(b"abi")).expect("id");
    let rule = h(b"proved-peephole-rule-1");
    let tc = h(b"toolchain-pin");
    let out = b"deterministic-rewritten-nssa";
    let recipe = build_recipe_for_output(
        RecipeTransformKind::PeepholeRewriteTrace,
        vec![rule.clone()],
        "{\"pass\":\"peephole\"}",
        out,
        &id,
        &id,
        &tc,
    );
    verify_rewrite_trace_rule_hashes(&recipe, &[rule.as_str()]).expect("proved rule passes");
    let unproved = verify_rewrite_trace_rule_hashes(&recipe, &[h(b"other").as_str()]).unwrap_err();
    assert_eq!(unproved.code, E_RECIPE_UNPROVED_RULE);

    recipe
        .verify_replayed_output(out, &tc)
        .expect("replay output matches");
    assert_eq!(
        recipe.verify_replayed_output(b"wrong", &tc).unwrap_err().code,
        E_RECIPE_OUTPUT_MISMATCH
    );
    assert_eq!(
        recipe
            .verify_replayed_output(out, &h(b"other-tc"))
            .unwrap_err()
            .code,
        E_RECIPE_TOOLCHAIN_MISMATCH
    );

    let json = recipe.to_canonical_json();
    let dup = json.replacen(
        "\"transform\":\"peephole_rewrite_trace\"",
        "\"transform\":\"peephole_rewrite_trace\",\"transform\":\"peephole_rewrite_trace\"",
        1,
    );
    assert_eq!(
        NobleRecipeV1::from_json_bytes(dup.as_bytes())
            .unwrap_err()
            .code,
        E_RECIPE_DUPLICATE_KEY
    );

    let unk = json.replacen(
        "\"transform\":\"peephole_rewrite_trace\"",
        "\"transform\":\"peephole_rewrite_trace\",\"extra\":1",
        1,
    );
    assert_eq!(
        NobleRecipeV1::from_json_bytes(unk.as_bytes())
            .unwrap_err()
            .code,
        E_RECIPE_UNKNOWN_FIELD
    );

    let bad_digest = json.replace(&recipe.recipe_blake3, &h(b"forged"));
    assert_eq!(
        NobleRecipeV1::from_json_bytes(bad_digest.as_bytes())
            .unwrap_err()
            .code,
        E_RECIPE_DIGEST_MISMATCH
    );

    let bad_hex = json.replace(&recipe.expected_abi_id, "zzzz");
    assert_eq!(
        NobleRecipeV1::from_json_bytes(bad_hex.as_bytes())
            .unwrap_err()
            .code,
        E_RECIPE_INVALID_DIGEST
    );

    let mut over_rules = Vec::with_capacity(MAX_RECIPE_RULE_HASHES + 1);
    for i in 0..=MAX_RECIPE_RULE_HASHES {
        over_rules.push(h(format!("r-{i}").as_bytes()));
    }
    assert_eq!(
        NobleRecipeV1::build(NobleRecipeV1Params {
            parent_blake3: h(b"p"),
            parent_canonical_ssa_blake3: id.canonical_ssa_blake3.clone(),
            parent_contract_id: id.contract_id.clone(),
            parent_abi_id: id.abi_id.clone(),
            pinned_toolchain_blake3: tc.clone(),
            transform: RecipeTransformKind::PeepholeRewriteTrace,
            rule_hashes: over_rules,
            params_canonical_json: "{}".to_string(),
            expected_output_blake3: h(out),
            expected_canonical_ssa_blake3: id.canonical_ssa_blake3.clone(),
            expected_contract_id: id.contract_id.clone(),
            expected_abi_id: id.abi_id.clone(),
        })
        .unwrap_err()
        .code,
        E_RECIPE_TOO_MANY_RULES
    );

    let huge_params = format!("{{\"p\":\"{}\"}}", "x".repeat(MAX_RECIPE_PARAMS_JSON_BYTES));
    assert_eq!(
        NobleRecipeV1::build(NobleRecipeV1Params {
            parent_blake3: h(b"p"),
            parent_canonical_ssa_blake3: id.canonical_ssa_blake3.clone(),
            parent_contract_id: id.contract_id.clone(),
            parent_abi_id: id.abi_id.clone(),
            pinned_toolchain_blake3: tc,
            transform: RecipeTransformKind::LowerX86Regalloc,
            rule_hashes: Vec::new(),
            params_canonical_json: huge_params,
            expected_output_blake3: h(out),
            expected_canonical_ssa_blake3: id.canonical_ssa_blake3,
            expected_contract_id: id.contract_id,
            expected_abi_id: id.abi_id,
        })
        .unwrap_err()
        .code,
        E_RECIPE_PARAMS_TOO_LARGE
    );
}

fn run_mantle_recipe_cache_roundtrip_and_tamper(backend: MantleStoreBackend) {
    let (dir, mut store) = open_store(backend.as_str(), backend);
    let tc = h(b"noble-toolchain-v4.35.0");
    let parent_id = RecipeLayerIdentity::new(h(b"p-ssa"), h(b"ctr"), h(b"abi-x86")).expect("pid");
    let child_id = RecipeLayerIdentity::new(h(b"c-ssa"), h(b"ctr"), h(b"abi-x86")).expect("cid");

    // A. Small realization (<= 64 KiB single castore envelope)
    let small_out = b"\x55\x48\x89\xe5\x48\x01\xf7\x48\x89\xf8\x5d\xc3".to_vec();
    let small_recipe = build_recipe_for_output(
        RecipeTransformKind::LowerX86Regalloc,
        vec![h(b"rule-regalloc-v1")],
        "{\"isa\":\"x86_64\"}",
        &small_out,
        &parent_id,
        &child_id,
        &tc,
    );
    let small_key = Blake3Hex32::parse_hex(&small_recipe.recipe_blake3).expect("recipe key");

    // Miss before put.
    assert_eq!(
        store
            .get_recipe_realization(&small_key)
            .expect("cache miss"),
        None
    );

    // Mismatched output bytes rejected fail-closed on put!
    let bad_put = store
        .put_recipe_realization(&small_recipe, b"wrong-bytes")
        .unwrap_err();
    assert!(matches!(bad_put, StoreError::BlobDigestMismatch { .. }));

    // Tampered recipe_blake3 rejected fail-closed on put!
    let mut forged_recipe = small_recipe.clone();
    forged_recipe.recipe_blake3 = h(b"forged-recipe-key");
    let forged_err = store
        .put_recipe_realization(&forged_recipe, &small_out)
        .unwrap_err();
    assert!(
        forged_err.to_string().contains("casita-envelope-invalid:"),
        "expected casita-envelope-invalid, got {forged_err}"
    );

    // Valid put + idempotent second put + verified get!
    let rep1 = store
        .put_recipe_realization(&small_recipe, &small_out)
        .expect("put small recipe");
    assert!(!rep1.output_is_chunked);
    assert!(!rep1.recipe_reused);
    assert!(!rep1.output_reused);
    assert_eq!(rep1.output_byte_len, small_out.len() as u64);
    assert!(store
        .recipes_dir()
        .join(format!("{}.json", small_key.to_hex()))
        .is_file());

    let rep2 = store
        .put_recipe_realization(&small_recipe, &small_out)
        .expect("idempotent put small recipe");
    assert!(rep2.recipe_reused);
    assert!(rep2.output_reused);

    let (got_recipe, got_out) = store
        .get_recipe_realization(&small_key)
        .expect("get small recipe")
        .expect("present");
    assert_eq!(got_recipe, small_recipe);
    assert_eq!(got_out, small_out);

    // B. Large realization (> 64 KiB automatically chunked in castore)
    let mut large_out = Vec::with_capacity(DEFAULT_CASTORE_CHUNK_BYTES + 8192);
    for idx in 0..2400u32 {
        large_out.extend_from_slice(
            format!("word_entry_{idx:04}:0123456789abcdef0123456789abcdef\n").as_bytes(),
        );
    }
    assert!(large_out.len() > DEFAULT_CASTORE_CHUNK_BYTES);
    let large_recipe = build_recipe_for_output(
        RecipeTransformKind::GenerateWordTable,
        Vec::new(),
        "{\"table\":\"word-v1\"}",
        &large_out,
        &parent_id,
        &child_id,
        &tc,
    );
    let large_key = Blake3Hex32::parse_hex(&large_recipe.recipe_blake3).expect("large key");
    let large_rep = store
        .put_recipe_realization(&large_recipe, &large_out)
        .expect("put large chunked recipe");
    assert!(large_rep.output_is_chunked);

    let (got_large_recipe, got_large_out) = store
        .get_recipe_realization(&large_key)
        .expect("get large chunked recipe")
        .expect("large present");
    assert_eq!(got_large_recipe, large_recipe);
    assert_eq!(got_large_out, large_out);

    // C. 1-bit on-disk tamper on small output castore envelope MUST fail closed with `casita-envelope-invalid:`!
    let small_out_digest = parse_mantle_castore_root_name(&rep1.output_castore_root)
        .expect("parse small output root");
    let small_out_content_path = store
        .castore_dir()
        .join(small_out_digest.to_hex())
        .join("content");
    let saved_small_content = fs::read(&small_out_content_path).expect("backup small content");
    flip_first_bit_on_disk(&small_out_content_path);
    let tamper_out_err = store.get_recipe_realization(&small_key).unwrap_err();
    assert!(
        tamper_out_err
            .to_string()
            .contains("casita-envelope-invalid:"),
        "1-bit output tamper must fail with casita-envelope-invalid, got: {tamper_out_err}"
    );
    fs::write(&small_out_content_path, saved_small_content).expect("restore small content");

    // D. 1-bit on-disk tamper on recipe JSON castore envelope MUST fail closed with `casita-envelope-invalid:`!
    let small_recipe_digest = parse_mantle_castore_root_name(&rep1.recipe_castore_root)
        .expect("parse small recipe root");
    let small_recipe_content_path = store
        .castore_dir()
        .join(small_recipe_digest.to_hex())
        .join("content");
    let saved_recipe_content = fs::read(&small_recipe_content_path).expect("backup recipe content");
    flip_first_bit_on_disk(&small_recipe_content_path);
    let tamper_recipe_err = store.get_recipe_realization(&small_key).unwrap_err();
    assert!(
        tamper_recipe_err
            .to_string()
            .contains("casita-envelope-invalid:"),
        "1-bit recipe tamper must fail with casita-envelope-invalid, got: {tamper_recipe_err}"
    );
    fs::write(&small_recipe_content_path, saved_recipe_content).expect("restore recipe content");

    // E. 1-bit on-disk tamper on chunked large output manifest envelope MUST fail closed with `casita-envelope-invalid:`!
    let large_manifest_digest = parse_mantle_castore_root_name(&large_rep.output_castore_root)
        .expect("parse large manifest root");
    let large_manifest_content_path = store
        .castore_dir()
        .join(large_manifest_digest.to_hex())
        .join("content");
    flip_first_bit_on_disk(&large_manifest_content_path);
    let tamper_large_err = store.get_recipe_realization(&large_key).unwrap_err();
    assert!(
        tamper_large_err
            .to_string()
            .contains("casita-envelope-invalid:"),
        "1-bit chunked manifest tamper must fail with casita-envelope-invalid, got: {tamper_large_err}"
    );

    // F. Under Casita, removing `casita-trusted-public-keys` MUST immediately fail closed on read & write!
    if backend == MantleStoreBackend::Casita {
        fs::remove_file(dir.join(MANTLE_TRUST_FILE_NAME)).expect("remove trust policy");
        let read_err = store.get_recipe_realization(&small_key).unwrap_err();
        assert!(
            read_err
                .to_string()
                .contains("casita-trust-policy-missing:"),
            "expected casita-trust-policy-missing on read, got: {read_err}"
        );
        let write_err = store
            .put_recipe_realization(&small_recipe, &small_out)
            .unwrap_err();
        assert!(
            write_err
                .to_string()
                .contains("casita-trust-policy-missing:"),
            "expected casita-trust-policy-missing on write, got: {write_err}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn mantle_recipe_cache_roundtrip_and_tamper_snix() {
    run_mantle_recipe_cache_roundtrip_and_tamper(MantleStoreBackend::Snix);
}

#[test]
fn mantle_recipe_cache_roundtrip_and_tamper_casita() {
    run_mantle_recipe_cache_roundtrip_and_tamper(MantleStoreBackend::Casita);
}
