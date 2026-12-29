#![cfg(feature = "std")]
#![forbid(unsafe_code)]
//! End-to-end tests for `#![no_std]` + `alloc` `NPC1` content-addressed proof, silicon-fuzz,
//! and pure-test receipt cache (`noble_store_core::ucm_proof_cache`).

use std::collections::BTreeSet;

use noble_store_core::core::Blake3Hex32;
use noble_store_core::merkle_world::{encode_nmd1_node, hamt_insert, WorldNodeKind};
use noble_store_core::storage_port::{InMemorySlotStorage, SlotStoragePort, StoreError};
use noble_store_core::ucm_proof_cache::{
    cache_hamt_key, collect_proof_cache_gc_roots, collect_proof_cache_stats,
    get_proof_cache_entry, hamt_nibble_at, put_proof_cache_entry, validate_hamt_leaf_path_prefix,
    ProofCacheEntry, ProofCacheKey, ProofCacheKind, ProofCachePayload, E_NPC1_BLOB_MISSING,
    E_NPC1_EXECUTION_ADMITTED_FORBIDDEN, E_NPC1_FUZZ_FAILED, E_NPC1_INCOMPLETE_KERNEL_CHECK,
    E_NPC1_INVALID_KEY, E_NPC1_INVALID_NANODA_STACK, E_NPC1_INVALID_NLD1, E_NPC1_INVALID_NPKG,
    E_NPC1_INVALID_PROOF_METRICS, E_NPC1_INVALID_TEST_METRICS, E_NPC1_KEY_MISMATCH,
    E_NPC1_WIRE_INVALID, E_NPC1_WIRE_MAGIC, E_NPC1_WIRE_TRAILING_BYTES, E_NPC1_WIRE_TRUNCATED,
    MIN_SILICON_FUZZ_CALLS, NANODA_STRICT_STACK_BYTES, NPC1_MAGIC,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{
    NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode, NFAT_PAYLOAD_HEADER_SIZE,
    NFAT_PAYLOAD_MAGIC, NFAT_SLICE_RECORD_SIZE,
};
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_ext::npkg_v3_builder::{
    build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

fn digest_of(tag: &str) -> Blake3Hex32 {
    Blake3Hex32::of_bytes(tag.as_bytes())
}

fn build_minimal_nld1_delta(root_name: &str) -> Vec<u8> {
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
    let mut full = String::from(base_ndjson);
    let mut prev_id: u32 = 0;
    for (step, seg) in root_name.split('.').enumerate() {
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
    encode_delta_from_text_export(&full, &base_decl_names, checkpoint.closure_blake3())
        .expect("encode NLD1 delta")
}

fn build_valid_structural_npkg_v3(tag: &str) -> (Vec<u8>, Vec<u8>) {
    let code = [0x90u8, 0x90u8, 0x90u8, 0xc3u8];
    let text_off = 4096usize;
    let mut elf = vec![0u8; text_off + code.len()];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&62u16.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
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
    let p1 = p0 + 56;
    let clen = code.len() as u64;
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    elf[text_off..text_off + code.len()].copy_from_slice(&code);

    let spec = *digest_of(&format!("spec:{tag}")).as_bytes();
    let contract = *digest_of(&format!("contract:{tag}")).as_bytes();
    let abi = *digest_of(&format!("abi:{tag}")).as_bytes();
    let target_root = format!("Noble.Cache.{tag}");
    let nld1 = build_minimal_nld1_delta(&target_root);
    let sym = NpkgV3BuildSymbol {
        name: "noble_cache_fn",
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: spec,
        target_root: &target_root,
        nld1_bytes: &nld1,
    };
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: spec,
        contract_id: contract,
        abi_id: abi,
        metadata_bytes: tag.as_bytes(),
        exec_text_bytes: &code,
        payload_bytes: &elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build structural .npkg v3");
    (npkg, nld1)
}

fn make_key(tag: &str, kind: ProofCacheKind) -> ProofCacheKey {
    ProofCacheKey {
        dag_root: digest_of(&format!("dag:{tag}")),
        spec_id: digest_of(&format!("spec:{tag}")),
        abi_id: digest_of(&format!("abi:{tag}")),
        checker_id: "noble-pcc/lean4.35-nanoda-conron".to_string(),
        isa_tag: "x86_64-baseline".to_string(),
        kind,
    }
}

fn assert_err_code(err: StoreError, expected_code: &str) {
    match err {
        StoreError::Storage(msg) => assert!(
            msg.starts_with(expected_code),
            "expected error code `{expected_code}`, got `{msg}`"
        ),
        other => panic!("expected StoreError::Storage({expected_code}), got {other:?}"),
    }
}

#[test]
fn npc1_roundtrip_hamt_put_get_and_stats_all_three_kinds() {
    let mut storage = InMemorySlotStorage::new();
    let (npkg_bytes, nld1_bytes) = build_valid_structural_npkg_v3("blake3");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    let nld1_digest = Blake3Hex32::of_bytes(&nld1_bytes);
    storage
        .put_blob_verified(&npkg_digest, &npkg_bytes)
        .expect("store npkg");
    storage
        .put_blob_verified(&nld1_digest, &nld1_bytes)
        .expect("store nld1");

    // 1. OptionBProof entry
    let proof_key = make_key("blake3", ProofCacheKind::OptionBProof);
    let proof_entry = ProofCacheEntry::new(
        proof_key.clone(),
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: npkg_digest.clone(),
            proof_nld1_blob: nld1_digest.clone(),
            semantics_blake3: digest_of("sem:x86_64_store_world"),
            nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
            con_ron_verified: true,
            leanchecker_verified: true,
            proven_step_bound: 370,
            proven_stack_bytes: 256,
        },
    )
    .expect("construct OptionBProof");
    assert!(!proof_entry.execution_admitted());
    let encoded_proof = proof_entry.encode_npc1().expect("encode OptionBProof");
    assert!(encoded_proof.starts_with(&NPC1_MAGIC));
    assert_eq!(
        ProofCacheEntry::decode_npc1(&encoded_proof).expect("decode OptionBProof"),
        proof_entry
    );

    let r1 = put_proof_cache_entry(&mut storage, None, &proof_entry).expect("put proof");
    assert!(!r1.execution_admitted());
    let root1 = r1.new_cache_root().clone();

    // 2. SiliconFuzz entry
    let fuzz_key = make_key("blake3", ProofCacheKind::SiliconFuzz);
    let fuzz_entry = ProofCacheEntry::new(
        fuzz_key.clone(),
        ProofCachePayload::SiliconFuzz {
            calls_executed: 10_000,
            guard_page_prot_none: true,
            stack_poison_pattern: 0xDEAD_BEEF_CAFE_BABEu64,
            mismatches: 0,
        },
    )
    .expect("construct SiliconFuzz");
    let r2 = put_proof_cache_entry(&mut storage, Some(&root1), &fuzz_entry).expect("put fuzz");
    let root2 = r2.new_cache_root().clone();

    // 3. PureTest entries (passing AND failing recorded distinctly)
    let pass_key = make_key("blake3_pass", ProofCacheKind::PureTest);
    let pass_entry = ProofCacheEntry::new(
        pass_key.clone(),
        ProofCachePayload::PureTest {
            input_digest: digest_of("in:pass"),
            output_digest: digest_of("out:pass"),
            passed: true,
            step_count: 42,
        },
    )
    .expect("construct passing PureTest");
    let r3 = put_proof_cache_entry(&mut storage, Some(&root2), &pass_entry).expect("put pass");
    let root3 = r3.new_cache_root().clone();

    let fail_key = make_key("blake3_fail", ProofCacheKind::PureTest);
    let fail_entry = ProofCacheEntry::new(
        fail_key.clone(),
        ProofCachePayload::PureTest {
            input_digest: digest_of("in:fail"),
            output_digest: digest_of("out:fail"),
            passed: false,
            step_count: 17,
        },
    )
    .expect("construct failing PureTest");
    let r4 = put_proof_cache_entry(&mut storage, Some(&root3), &fail_entry).expect("put fail");
    let root4 = r4.new_cache_root().clone();

    // O(1) HAMT lookups return exact entries (and never conflate failing test with passing)
    assert_eq!(
        get_proof_cache_entry(&storage, Some(&root4), &proof_key).expect("get proof"),
        Some(proof_entry)
    );
    assert_eq!(
        get_proof_cache_entry(&storage, Some(&root4), &fuzz_key).expect("get fuzz"),
        Some(fuzz_entry)
    );
    assert_eq!(
        get_proof_cache_entry(&storage, Some(&root4), &pass_key).expect("get pass"),
        Some(pass_entry)
    );
    let got_fail = get_proof_cache_entry(&storage, Some(&root4), &fail_key)
        .expect("get fail")
        .expect("fail entry present");
    assert_eq!(got_fail, fail_entry);
    assert!(matches!(
        got_fail.payload(),
        ProofCachePayload::PureTest { passed: false, .. }
    ));

    // Cache miss returns Ok(None)
    let miss_key = make_key("absent", ProofCacheKind::PureTest);
    assert_eq!(
        get_proof_cache_entry(&storage, Some(&root4), &miss_key).expect("get miss"),
        None
    );

    // Aggregate stats
    let stats = collect_proof_cache_stats(&storage, Some(&root4)).expect("stats");
    assert_eq!(stats.total_entries, 4);
    assert_eq!(stats.option_b_proofs, 1);
    assert_eq!(stats.silicon_fuzz, 1);
    assert_eq!(stats.pure_tests, 2);
    assert!(stats.hamt_blobs >= 5);
    assert!(!stats.execution_admitted);

    // Empty cache stats
    let empty_stats = collect_proof_cache_stats(&storage, None).expect("empty stats");
    assert_eq!(empty_stats.total_entries, 0);
    assert!(!empty_stats.execution_admitted);
}

#[test]
fn npc1_rejects_wire_corruption_and_invariant_violations_fail_closed() {
    let base_entry = ProofCacheEntry::new(
        make_key("neg", ProofCacheKind::PureTest),
        ProofCachePayload::PureTest {
            input_digest: digest_of("in"),
            output_digest: digest_of("out"),
            passed: true,
            step_count: 10,
        },
    )
    .expect("valid base entry");
    let valid_wire = base_entry.encode_npc1().expect("encode");

    // Bad magic
    let mut bad_magic = valid_wire.clone();
    bad_magic[0] = b'X';
    assert_err_code(
        ProofCacheEntry::decode_npc1(&bad_magic).unwrap_err(),
        E_NPC1_WIRE_MAGIC,
    );

    // Truncated
    assert_err_code(
        ProofCacheEntry::decode_npc1(&valid_wire[..valid_wire.len() - 1]).unwrap_err(),
        E_NPC1_WIRE_TRUNCATED,
    );

    // Trailing bytes
    let mut trailing = valid_wire.clone();
    trailing.push(0xAA);
    assert_err_code(
        ProofCacheEntry::decode_npc1(&trailing).unwrap_err(),
        E_NPC1_WIRE_TRAILING_BYTES,
    );

    // Forged execution_admitted byte (0x01)
    let mut forged_admitted = valid_wire.clone();
    forged_admitted[8] = 0x01;
    assert_err_code(
        ProofCacheEntry::decode_npc1(&forged_admitted).unwrap_err(),
        E_NPC1_EXECUTION_ADMITTED_FORBIDDEN,
    );

    // OptionBProof: nanoda_stack_bytes != 8_388_608 (Never-Regress #6)
    let proof_key = make_key("stack", ProofCacheKind::OptionBProof);
    assert_err_code(
        ProofCacheEntry::new(
            proof_key.clone(),
            ProofCachePayload::OptionBProof {
                npkg_v3_blob: digest_of("npkg"),
                proof_nld1_blob: digest_of("nld1"),
                semantics_blake3: digest_of("sem"),
                nanoda_stack_bytes: 256 * 1024 * 1024,
                con_ron_verified: true,
                leanchecker_verified: true,
                proven_step_bound: 100,
                proven_stack_bytes: 64,
            },
        )
        .unwrap_err(),
        E_NPC1_INVALID_NANODA_STACK,
    );

    // OptionBProof: con_ron_verified == false
    assert_err_code(
        ProofCacheEntry::new(
            proof_key.clone(),
            ProofCachePayload::OptionBProof {
                npkg_v3_blob: digest_of("npkg"),
                proof_nld1_blob: digest_of("nld1"),
                semantics_blake3: digest_of("sem"),
                nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
                con_ron_verified: false,
                leanchecker_verified: true,
                proven_step_bound: 100,
                proven_stack_bytes: 64,
            },
        )
        .unwrap_err(),
        E_NPC1_INCOMPLETE_KERNEL_CHECK,
    );

    // OptionBProof: leanchecker_verified == false
    assert_err_code(
        ProofCacheEntry::new(
            proof_key.clone(),
            ProofCachePayload::OptionBProof {
                npkg_v3_blob: digest_of("npkg"),
                proof_nld1_blob: digest_of("nld1"),
                semantics_blake3: digest_of("sem"),
                nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
                con_ron_verified: true,
                leanchecker_verified: false,
                proven_step_bound: 100,
                proven_stack_bytes: 64,
            },
        )
        .unwrap_err(),
        E_NPC1_INCOMPLETE_KERNEL_CHECK,
    );

    // OptionBProof: proven_step_bound == 0
    assert_err_code(
        ProofCacheEntry::new(
            proof_key.clone(),
            ProofCachePayload::OptionBProof {
                npkg_v3_blob: digest_of("npkg"),
                proof_nld1_blob: digest_of("nld1"),
                semantics_blake3: digest_of("sem"),
                nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
                con_ron_verified: true,
                leanchecker_verified: true,
                proven_step_bound: 0,
                proven_stack_bytes: 64,
            },
        )
        .unwrap_err(),
        E_NPC1_INVALID_PROOF_METRICS,
    );

    // SiliconFuzz: calls_executed < 5_000
    let fuzz_key = make_key("fuzz", ProofCacheKind::SiliconFuzz);
    assert_err_code(
        ProofCacheEntry::new(
            fuzz_key.clone(),
            ProofCachePayload::SiliconFuzz {
                calls_executed: MIN_SILICON_FUZZ_CALLS - 1,
                guard_page_prot_none: true,
                stack_poison_pattern: 0xAA55,
                mismatches: 0,
            },
        )
        .unwrap_err(),
        E_NPC1_FUZZ_FAILED,
    );

    // SiliconFuzz: mismatches > 0
    assert_err_code(
        ProofCacheEntry::new(
            fuzz_key.clone(),
            ProofCachePayload::SiliconFuzz {
                calls_executed: MIN_SILICON_FUZZ_CALLS,
                guard_page_prot_none: true,
                stack_poison_pattern: 0xAA55,
                mismatches: 1,
            },
        )
        .unwrap_err(),
        E_NPC1_FUZZ_FAILED,
    );

    // SiliconFuzz: guard_page_prot_none == false
    assert_err_code(
        ProofCacheEntry::new(
            fuzz_key.clone(),
            ProofCachePayload::SiliconFuzz {
                calls_executed: MIN_SILICON_FUZZ_CALLS,
                guard_page_prot_none: false,
                stack_poison_pattern: 0xAA55,
                mismatches: 0,
            },
        )
        .unwrap_err(),
        E_NPC1_FUZZ_FAILED,
    );

    // SiliconFuzz: stack_poison_pattern == 0
    assert_err_code(
        ProofCacheEntry::new(
            fuzz_key,
            ProofCachePayload::SiliconFuzz {
                calls_executed: MIN_SILICON_FUZZ_CALLS,
                guard_page_prot_none: true,
                stack_poison_pattern: 0,
                mismatches: 0,
            },
        )
        .unwrap_err(),
        E_NPC1_FUZZ_FAILED,
    );

    // PureTest: step_count == 0
    assert_err_code(
        ProofCacheEntry::new(
            make_key("zero_step", ProofCacheKind::PureTest),
            ProofCachePayload::PureTest {
                input_digest: digest_of("in"),
                output_digest: digest_of("out"),
                passed: true,
                step_count: 0,
            },
        )
        .unwrap_err(),
        E_NPC1_INVALID_TEST_METRICS,
    );

    // Invalid key checker_id & isa_tag
    let mut bad_checker = make_key("bad", ProofCacheKind::PureTest);
    bad_checker.checker_id = "bad checker with space".to_string();
    assert_err_code(cache_hamt_key(&bad_checker).unwrap_err(), E_NPC1_INVALID_KEY);

    let mut bad_isa = make_key("bad", ProofCacheKind::PureTest);
    bad_isa.isa_tag = "../escape".to_string();
    assert_err_code(cache_hamt_key(&bad_isa).unwrap_err(), E_NPC1_INVALID_KEY);

    // P2-1: Non-canonical underscore ISA aliases must be rejected in core validate_cache_isa_tag
    let mut alias_isa = make_key("bad", ProofCacheKind::PureTest);
    alias_isa.isa_tag = "x86_64_baseline".to_string();
    assert_err_code(cache_hamt_key(&alias_isa).unwrap_err(), E_NPC1_INVALID_KEY);
    alias_isa.isa_tag = "x86_64_avx512".to_string();
    assert_err_code(cache_hamt_key(&alias_isa).unwrap_err(), E_NPC1_INVALID_KEY);
}

#[test]
fn npc1_rejects_missing_or_invalid_cas_blobs_and_key_tampering() {
    let mut storage = InMemorySlotStorage::new();
    let (npkg_bytes, nld1_bytes) = build_valid_structural_npkg_v3("cas_check");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    let nld1_digest = Blake3Hex32::of_bytes(&nld1_bytes);

    let proof_entry = ProofCacheEntry::new(
        make_key("cas_check", ProofCacheKind::OptionBProof),
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: npkg_digest.clone(),
            proof_nld1_blob: nld1_digest.clone(),
            semantics_blake3: digest_of("sem"),
            nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
            con_ron_verified: true,
            leanchecker_verified: true,
            proven_step_bound: 512,
            proven_stack_bytes: 128,
        },
    )
    .expect("construct entry");

    // Missing npkg_v3_blob in CAS -> fail closed
    assert_err_code(
        put_proof_cache_entry(&mut storage, None, &proof_entry).unwrap_err(),
        E_NPC1_BLOB_MISSING,
    );

    // Fake non-.npkg blob under npkg_v3_blob -> fail closed with E_NPC1_INVALID_NPKG
    let junk = b"not-an-npkg-v3-container".to_vec();
    let junk_digest = Blake3Hex32::of_bytes(&junk);
    storage
        .put_blob_verified(&junk_digest, &junk)
        .expect("store junk");
    storage
        .put_blob_verified(&nld1_digest, &nld1_bytes)
        .expect("store nld1");
    let junk_entry = ProofCacheEntry::new(
        make_key("junk_npkg", ProofCacheKind::OptionBProof),
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: junk_digest,
            proof_nld1_blob: nld1_digest.clone(),
            semantics_blake3: digest_of("sem"),
            nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
            con_ron_verified: true,
            leanchecker_verified: true,
            proven_step_bound: 512,
            proven_stack_bytes: 128,
        },
    )
    .expect("construct junk entry");
    assert_err_code(
        put_proof_cache_entry(&mut storage, None, &junk_entry).unwrap_err(),
        E_NPC1_INVALID_NPKG,
    );

    // Key tampering: store entry_a under key_b's HAMT key -> get_proof_cache_entry fails closed
    let key_a = make_key("alpha", ProofCacheKind::PureTest);
    let key_b = make_key("beta", ProofCacheKind::PureTest);
    let entry_a = ProofCacheEntry::new(
        key_a,
        ProofCachePayload::PureTest {
            input_digest: digest_of("in_a"),
            output_digest: digest_of("out_a"),
            passed: true,
            step_count: 5,
        },
    )
    .expect("entry_a");
    let wire_a = entry_a.encode_npc1().expect("encode entry_a");
    let blob_a = Blake3Hex32::of_bytes(&wire_a);
    storage
        .put_blob_verified(&blob_a, &wire_a)
        .expect("put blob_a");
    let hamt_key_b = cache_hamt_key(&key_b).expect("hamt_key_b");
    let tampered_root =
        hamt_insert(&mut storage, None, &hamt_key_b, &blob_a).expect("insert mismatched key");
    assert_err_code(
        get_proof_cache_entry(&storage, Some(&tampered_root), &key_b).unwrap_err(),
        E_NPC1_KEY_MISMATCH,
    );
}

#[test]
fn npc1_enforces_npkg_key_binding_nld1_wire_stats_walk_and_get_blob_check() {
    let mut storage = InMemorySlotStorage::new();
    let (npkg_bytes, nld1_bytes) = build_valid_structural_npkg_v3("bind_ok");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg_bytes);
    let nld1_digest = Blake3Hex32::of_bytes(&nld1_bytes);
    storage
        .put_blob_verified(&npkg_digest, &npkg_bytes)
        .expect("store npkg");
    storage
        .put_blob_verified(&nld1_digest, &nld1_bytes)
        .expect("store nld1");

    let valid_payload = ProofCachePayload::OptionBProof {
        npkg_v3_blob: npkg_digest.clone(),
        proof_nld1_blob: nld1_digest.clone(),
        semantics_blake3: digest_of("sem:bind"),
        nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
        con_ron_verified: true,
        leanchecker_verified: true,
        proven_step_bound: 256,
        proven_stack_bytes: 64,
    };

    // P1-1: mismatched spec_id -> E_NPC1_INVALID_NPKG
    let mut bad_spec_key = make_key("bind_ok", ProofCacheKind::OptionBProof);
    bad_spec_key.spec_id = digest_of("spec:wrong");
    let bad_spec_entry =
        ProofCacheEntry::new(bad_spec_key, valid_payload.clone()).expect("construct bad_spec");
    assert_err_code(
        put_proof_cache_entry(&mut storage, None, &bad_spec_entry).unwrap_err(),
        E_NPC1_INVALID_NPKG,
    );

    // P1-1: mismatched abi_id -> E_NPC1_INVALID_NPKG
    let mut bad_abi_key = make_key("bind_ok", ProofCacheKind::OptionBProof);
    bad_abi_key.abi_id = digest_of("abi:wrong");
    let bad_abi_entry =
        ProofCacheEntry::new(bad_abi_key, valid_payload.clone()).expect("construct bad_abi");
    assert_err_code(
        put_proof_cache_entry(&mut storage, None, &bad_abi_entry).unwrap_err(),
        E_NPC1_INVALID_NPKG,
    );

    // P1-1: mismatched isa_tag -> E_NPC1_INVALID_NPKG
    let mut bad_isa_key = make_key("bind_ok", ProofCacheKind::OptionBProof);
    bad_isa_key.isa_tag = "x86_64-avx512vl".to_string();
    let bad_isa_entry =
        ProofCacheEntry::new(bad_isa_key, valid_payload.clone()).expect("construct bad_isa");
    assert_err_code(
        put_proof_cache_entry(&mut storage, None, &bad_isa_entry).unwrap_err(),
        E_NPC1_INVALID_NPKG,
    );

    // P1-2: 1-byte garbage proof_nld1_blob -> E_NPC1_INVALID_NLD1
    let garbage_proof = vec![0xFFu8];
    let garbage_digest = Blake3Hex32::of_bytes(&garbage_proof);
    storage
        .put_blob_verified(&garbage_digest, &garbage_proof)
        .expect("store garbage proof");
    let garbage_entry = ProofCacheEntry::new(
        make_key("bind_ok", ProofCacheKind::OptionBProof),
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: npkg_digest.clone(),
            proof_nld1_blob: garbage_digest,
            semantics_blake3: digest_of("sem:bind"),
            nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
            con_ron_verified: true,
            leanchecker_verified: true,
            proven_step_bound: 256,
            proven_stack_bytes: 64,
        },
    )
    .expect("construct garbage proof entry");
    assert_err_code(
        put_proof_cache_entry(&mut storage, None, &garbage_entry).unwrap_err(),
        E_NPC1_INVALID_NLD1,
    );

    // P1-2: valid NLD1 blob that is NOT bound by .npkg proof_entries -> E_NPC1_INVALID_NPKG
    let other_nld1 = build_minimal_nld1_delta("Noble.Cache.OtherUnbound");
    let other_nld1_digest = Blake3Hex32::of_bytes(&other_nld1);
    storage
        .put_blob_verified(&other_nld1_digest, &other_nld1)
        .expect("store other nld1");
    let unbound_nld1_entry = ProofCacheEntry::new(
        make_key("bind_ok", ProofCacheKind::OptionBProof),
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: npkg_digest.clone(),
            proof_nld1_blob: other_nld1_digest,
            semantics_blake3: digest_of("sem:bind"),
            nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
            con_ron_verified: true,
            leanchecker_verified: true,
            proven_step_bound: 256,
            proven_stack_bytes: 64,
        },
    )
    .expect("construct unbound nld1 entry");
    assert_err_code(
        put_proof_cache_entry(&mut storage, None, &unbound_nld1_entry).unwrap_err(),
        E_NPC1_INVALID_NPKG,
    );

    // P3-3: get_proof_cache_entry fails closed when referenced OptionBProof blob is absent
    let ok_key = make_key("bind_ok", ProofCacheKind::OptionBProof);
    let ok_entry = ProofCacheEntry::new(ok_key.clone(), valid_payload).expect("ok_entry");
    let put_rcpt = put_proof_cache_entry(&mut storage, None, &ok_entry).expect("put ok_entry");
    let mut partial_storage = InMemorySlotStorage::new();
    let entry_wire = ok_entry.encode_npc1().expect("encode ok_entry");
    let entry_digest = Blake3Hex32::of_bytes(&entry_wire);
    partial_storage
        .put_blob_verified(&entry_digest, &entry_wire)
        .expect("put entry blob only");
    let root_bytes = storage
        .get_blob(put_rcpt.new_cache_root())
        .expect("get root")
        .expect("root present");
    partial_storage
        .put_blob_verified(put_rcpt.new_cache_root(), &root_bytes)
        .expect("put root blob only");
    assert_err_code(
        get_proof_cache_entry(&partial_storage, Some(put_rcpt.new_cache_root()), &ok_key)
            .unwrap_err(),
        E_NPC1_BLOB_MISSING,
    );

    // P2-2: collect_proof_cache_stats rejects NMD1 blob in a leaf value (E_NPC1_WIRE_MAGIC)
    let mut nmd1_leaf_storage = InMemorySlotStorage::new();
    let mut fake_spec_payload = Vec::with_capacity(96);
    fake_spec_payload.extend_from_slice(digest_of("r1").as_bytes());
    fake_spec_payload.extend_from_slice(digest_of("r2").as_bytes());
    fake_spec_payload.extend_from_slice(digest_of("r3").as_bytes());
    let nmd1_val_wire =
        encode_nmd1_node(WorldNodeKind::SpecNfd1, &fake_spec_payload).expect("encode SpecNfd1");
    let nmd1_val_digest = Blake3Hex32::of_bytes(&nmd1_val_wire);
    nmd1_leaf_storage
        .put_blob_verified(&nmd1_val_digest, &nmd1_val_wire)
        .expect("put nmd1 leaf val");
    let bad_nmd1_root = hamt_insert(
        &mut nmd1_leaf_storage,
        None,
        &digest_of("fake_key"),
        &nmd1_val_digest,
    )
    .expect("insert nmd1 val");
    assert_err_code(
        collect_proof_cache_stats(&nmd1_leaf_storage, Some(&bad_nmd1_root)).unwrap_err(),
        E_NPC1_WIRE_MAGIC,
    );

    // P2-2: collect_proof_cache_stats rejects leaf_key != cache_hamt_key(entry.key())
    let mut key_mismatch_storage = InMemorySlotStorage::new();
    let pure_entry = ProofCacheEntry::new(
        make_key("stats_mismatch", ProofCacheKind::PureTest),
        ProofCachePayload::PureTest {
            input_digest: digest_of("in_m"),
            output_digest: digest_of("out_m"),
            passed: true,
            step_count: 3,
        },
    )
    .expect("pure_entry");
    let pure_wire = pure_entry.encode_npc1().expect("encode");
    let pure_digest = Blake3Hex32::of_bytes(&pure_wire);
    key_mismatch_storage
        .put_blob_verified(&pure_digest, &pure_wire)
        .expect("put pure");
    let wrong_key = cache_hamt_key(&make_key("stats_other", ProofCacheKind::PureTest))
        .expect("wrong_key");
    let bad_key_root = hamt_insert(&mut key_mismatch_storage, None, &wrong_key, &pure_digest)
        .expect("insert wrong key");
    assert_err_code(
        collect_proof_cache_stats(&key_mismatch_storage, Some(&bad_key_root)).unwrap_err(),
        E_NPC1_KEY_MISMATCH,
    );
}

fn mock_elf64_for_machine(e_machine: u16, code: &[u8]) -> Vec<u8> {
    let text_off = 4096usize;
    let mut elf = vec![0u8; text_off + code.len()];
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 2;
    elf[5] = 1;
    elf[6] = 1;
    elf[16..18].copy_from_slice(&3u16.to_le_bytes());
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes());
    elf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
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
    let p1 = p0 + 56;
    let clen = code.len() as u64;
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    elf[p1 + 32..p1 + 40].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 40..p1 + 48].copy_from_slice(&clen.to_le_bytes());
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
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

#[test]
fn round2_p1_1_joint_proof_entry_rejects_cross_isa_swap_and_symbol_spec_mismatch() {
    let mut storage = InMemorySlotStorage::new();

    // 1. Cross-ISA proof substitution in a FatMultiIsa .npkg v3 MUST fail with E_NPC1_INVALID_NPKG.
    let x86_code = [0x90u8, 0x90, 0x90, 0xc3];
    let a64_code = [0x1fu8, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6];
    let a64_offset = 16usize;
    let mut exec_text = vec![0u8; a64_offset + a64_code.len()];
    exec_text[..x86_code.len()].copy_from_slice(&x86_code);
    exec_text[a64_offset..].copy_from_slice(&a64_code);

    let x86_elf = mock_elf64_for_machine(62, &x86_code);
    let a64_elf = mock_elf64_for_machine(183, &a64_code);
    let fat_payload = build_nfat_payload(&[
        (NpkgCoreIsaProfile::X86_64Baseline, &x86_elf),
        (NpkgCoreIsaProfile::Aarch64Neon, &a64_elf),
    ]);

    let fat_spec = digest_of("spec:fat_joint");
    let fat_contract = digest_of("contract:fat_joint");
    let fat_abi = digest_of("abi:fat_joint");
    let x86_nld1 = build_minimal_nld1_delta("Noble.Fat.X86");
    let a64_nld1 = build_minimal_nld1_delta("Noble.Fat.A64");
    let x86_nld1_digest = Blake3Hex32::of_bytes(&x86_nld1);
    let a64_nld1_digest = Blake3Hex32::of_bytes(&a64_nld1);
    assert_ne!(x86_nld1_digest, a64_nld1_digest);

    let fat_syms = [
        NpkgV3BuildSymbol {
            name: "noble_fat_fn",
            exec_offset: 0,
            size_bytes: x86_code.len() as u32,
            stack_bound_bytes: 64,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *fat_spec.as_bytes(),
            target_root: "Noble.Fat.X86",
            nld1_bytes: &x86_nld1,
        },
        NpkgV3BuildSymbol {
            name: "noble_fat_fn",
            exec_offset: a64_offset as u32,
            size_bytes: a64_code.len() as u32,
            stack_bound_bytes: 64,
            isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
            spec_id: *fat_spec.as_bytes(),
            target_root: "Noble.Fat.A64",
            nld1_bytes: &a64_nld1,
        },
    ];
    let fat_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::FatMultiIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *fat_spec.as_bytes(),
        contract_id: *fat_contract.as_bytes(),
        abi_id: *fat_abi.as_bytes(),
        metadata_bytes: b"fat-joint",
        exec_text_bytes: &exec_text,
        payload_bytes: &fat_payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &fat_syms,
    })
    .expect("build FatMultiIsa .npkg v3");
    let fat_npkg_digest = Blake3Hex32::of_bytes(&fat_npkg);

    storage
        .put_blob_verified(&fat_npkg_digest, &fat_npkg)
        .expect("put fat npkg");
    storage
        .put_blob_verified(&x86_nld1_digest, &x86_nld1)
        .expect("put x86 nld1");
    storage
        .put_blob_verified(&a64_nld1_digest, &a64_nld1)
        .expect("put a64 nld1");

    // Matching ISA + matching NLD1 succeeds.
    let x86_key = ProofCacheKey {
        dag_root: digest_of("dag:fat_joint"),
        spec_id: fat_spec.clone(),
        abi_id: fat_abi.clone(),
        checker_id: "noble-pcc/lean4.35-nanoda-conron".to_string(),
        isa_tag: "x86_64-baseline".to_string(),
        kind: ProofCacheKind::OptionBProof,
    };
    let ok_x86 = ProofCacheEntry::new(
        x86_key.clone(),
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: fat_npkg_digest.clone(),
            proof_nld1_blob: x86_nld1_digest.clone(),
            semantics_blake3: digest_of("sem:x86"),
            nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
            con_ron_verified: true,
            leanchecker_verified: true,
            proven_step_bound: 100,
            proven_stack_bytes: 64,
        },
    )
    .expect("ok x86 entry");
    let rcpt = put_proof_cache_entry(&mut storage, None, &ok_x86).expect("put ok x86");

    // Cross-ISA substitution: key isa_tag == x86_64-baseline, but proof_nld1_blob == a64_nld1!
    let swapped = ProofCacheEntry::new(
        x86_key,
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: fat_npkg_digest.clone(),
            proof_nld1_blob: a64_nld1_digest,
            semantics_blake3: digest_of("sem:x86"),
            nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
            con_ron_verified: true,
            leanchecker_verified: true,
            proven_step_bound: 100,
            proven_stack_bytes: 64,
        },
    )
    .expect("construct cross-ISA entry");
    assert_err_code(
        put_proof_cache_entry(&mut storage, Some(rcpt.new_cache_root()), &swapped).unwrap_err(),
        E_NPC1_INVALID_NPKG,
    );

    // 2. Per-symbol pe.spec_id != header.spec_id MUST fail with E_NPC1_INVALID_NPKG!
    let sym_wrong_spec = digest_of("spec:per_symbol_mismatch");
    let mis_nld1 = build_minimal_nld1_delta("Noble.SymSpec.Mismatch");
    let mis_nld1_digest = Blake3Hex32::of_bytes(&mis_nld1);
    let mis_sym = NpkgV3BuildSymbol {
        name: "noble_cache_fn",
        exec_offset: 0,
        size_bytes: x86_code.len() as u32,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: *sym_wrong_spec.as_bytes(),
        target_root: "Noble.SymSpec.Mismatch",
        nld1_bytes: &mis_nld1,
    };
    let mis_npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *fat_spec.as_bytes(),
        contract_id: *fat_contract.as_bytes(),
        abi_id: *fat_abi.as_bytes(),
        metadata_bytes: b"sym-spec-mismatch",
        exec_text_bytes: &x86_code,
        payload_bytes: &x86_elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[mis_sym],
    })
    .expect("build symbol-spec-mismatch .npkg v3");
    let mis_npkg_digest = Blake3Hex32::of_bytes(&mis_npkg);
    storage
        .put_blob_verified(&mis_npkg_digest, &mis_npkg)
        .expect("put mis npkg");
    storage
        .put_blob_verified(&mis_nld1_digest, &mis_nld1)
        .expect("put mis nld1");

    let mis_entry = ProofCacheEntry::new(
        ProofCacheKey {
            dag_root: digest_of("dag:mis_spec"),
            spec_id: fat_spec,
            abi_id: fat_abi,
            checker_id: "noble-pcc/lean4.35-nanoda-conron".to_string(),
            isa_tag: "x86_64-baseline".to_string(),
            kind: ProofCacheKind::OptionBProof,
        },
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: mis_npkg_digest,
            proof_nld1_blob: mis_nld1_digest,
            semantics_blake3: digest_of("sem:x86"),
            nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
            con_ron_verified: true,
            leanchecker_verified: true,
            proven_step_bound: 100,
            proven_stack_bytes: 0,
        },
    )
    .expect("construct sym spec mismatch entry");
    assert_err_code(
        put_proof_cache_entry(&mut storage, None, &mis_entry).unwrap_err(),
        E_NPC1_INVALID_NPKG,
    );

    // 3. collect_proof_cache_gc_roots pins HAMT root + NPC1 leaf + npkg_v3_blob + proof_nld1_blob!
    let mut gc_roots: BTreeSet<Blake3Hex32> = BTreeSet::new();
    collect_proof_cache_gc_roots(&storage, rcpt.new_cache_root(), &mut gc_roots)
        .expect("collect proof cache gc roots");
    assert!(gc_roots.contains(rcpt.new_cache_root()));
    assert!(gc_roots.contains(rcpt.entry_blob_blake3()));
    assert!(gc_roots.contains(&fat_npkg_digest));
    assert!(gc_roots.contains(&x86_nld1_digest));
}

#[test]
fn round2_p3_1_hamt_nibble_and_leaf_path_prefix_are_panic_free_on_overlong_paths() {
    let key = digest_of("hamt:overlong_path");
    assert!(hamt_nibble_at(&key, 0).is_some());
    assert!(hamt_nibble_at(&key, 63).is_some());
    assert_eq!(hamt_nibble_at(&key, 64), None);
    assert_eq!(hamt_nibble_at(&key, 100), None);

    let overlong = vec![0u8; 65];
    assert_err_code(
        validate_hamt_leaf_path_prefix(&key, &overlong).unwrap_err(),
        E_NPC1_WIRE_INVALID,
    );
}

#[test]
fn p3_1_option_b_rejects_underreported_proven_stack_bytes() {
    let mut storage = InMemorySlotStorage::new();
    let code = [0x90u8, 0x90, 0x90, 0xc3];
    let elf = mock_elf64_for_machine(62, &code);
    let spec = digest_of("spec:p3_1_stack");
    let contract = digest_of("contract:p3_1_stack");
    let abi = digest_of("abi:p3_1_stack");
    let target_root = "Noble.Cache.P3StackBound";
    let nld1 = build_minimal_nld1_delta(target_root);
    let sym = NpkgV3BuildSymbol {
        name: "noble_stack_fn",
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: 64,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: *spec.as_bytes(),
        target_root,
        nld1_bytes: &nld1,
    };
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *spec.as_bytes(),
        contract_id: *contract.as_bytes(),
        abi_id: *abi.as_bytes(),
        metadata_bytes: b"p3-1-stack",
        exec_text_bytes: &code,
        payload_bytes: &elf,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[sym],
    })
    .expect("build .npkg v3 with stack_bound_bytes=64");
    let npkg_digest = Blake3Hex32::of_bytes(&npkg);
    let nld1_digest = Blake3Hex32::of_bytes(&nld1);
    storage
        .put_blob_verified(&npkg_digest, &npkg)
        .expect("put npkg");
    storage
        .put_blob_verified(&nld1_digest, &nld1)
        .expect("put nld1");

    let key = ProofCacheKey {
        dag_root: digest_of("dag:p3_1_stack"),
        spec_id: spec,
        abi_id: abi,
        checker_id: "noble-pcc/lean4.35-nanoda-conron".to_string(),
        isa_tag: "x86_64-baseline".to_string(),
        kind: ProofCacheKind::OptionBProof,
    };

    for underreported in [0u64, 32, 63] {
        let bad = ProofCacheEntry::new(
            key.clone(),
            ProofCachePayload::OptionBProof {
                npkg_v3_blob: npkg_digest.clone(),
                proof_nld1_blob: nld1_digest.clone(),
                semantics_blake3: digest_of("sem:x86"),
                nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
                con_ron_verified: true,
                leanchecker_verified: true,
                proven_step_bound: 100,
                proven_stack_bytes: underreported,
            },
        )
        .expect("construct entry");
        assert_err_code(
            put_proof_cache_entry(&mut storage, None, &bad).unwrap_err(),
            E_NPC1_INVALID_NPKG,
        );
    }

    for valid_bound in [64u64, 96] {
        let ok = ProofCacheEntry::new(
            key.clone(),
            ProofCachePayload::OptionBProof {
                npkg_v3_blob: npkg_digest.clone(),
                proof_nld1_blob: nld1_digest.clone(),
                semantics_blake3: digest_of("sem:x86"),
                nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
                con_ron_verified: true,
                leanchecker_verified: true,
                proven_step_bound: 100,
                proven_stack_bytes: valid_bound,
            },
        )
        .expect("construct valid entry");
        let rcpt = put_proof_cache_entry(&mut storage, None, &ok)
            .expect("proven_stack_bytes >= pe.stack_bound_bytes() must succeed");
        assert_eq!(
            get_proof_cache_entry(&storage, Some(rcpt.new_cache_root()), &key).expect("get ok"),
            Some(ok)
        );
    }
}
