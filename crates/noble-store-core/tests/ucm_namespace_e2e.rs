#![cfg(feature = "std")]
#![forbid(unsafe_code)]
//! End-to-end tests for `#![no_std]` + `alloc` Unison-grade store-first UCM namespace core
//! (`noble_store_core::ucm_namespace`).

use std::collections::BTreeSet;

use noble_store_core::core::Blake3Hex32;
use noble_store_core::merkle_world::NPKG_V3_MAGIC;
use noble_store_core::storage_port::{InMemorySlotStorage, SlotStoragePort, StoreError};
use noble_store_core::ucm_namespace::{
    add_term, alias_term, build_remote_closure_plan, diff_snapshots, find_terms, get_snapshot,
    merge_snapshots, move_term, preview_update_frontier, put_snapshot, update_term,
    verify_remote_closure_blobs, MergeOutcome, NamespaceSnapshot, PatchEntry, RemoteClosurePlan,
    TermBinding, TermQuery, UcmPath, E_UCM_CLOSURE_BLOB_MISSING, E_UCM_CLOSURE_INVALID,
    E_UCM_GENERATION_REGRESSION, E_UCM_INVALID_NPKG_V3, E_UCM_INVALID_PATH, E_UCM_INVALID_QUERY,
    E_UCM_TERM_ALREADY_EXISTS, E_UCM_TERM_NOT_FOUND, E_UCM_WIRE_MAGIC, E_UCM_WIRE_NON_CANONICAL,
    E_UCM_WIRE_TOO_LARGE, E_UCM_WIRE_TRAILING_BYTES, E_UCM_WIRE_TRUNCATED, MAX_UCM_SNAPSHOT_BYTES,
    NUCM_MAGIC,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_ext::npkg_v3_builder::{
    build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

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

fn build_valid_structural_npkg_v3(tag: &str) -> Vec<u8> {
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
    let target_root = format!("Noble.Test.{tag}");
    let nld1 = build_minimal_nld1_delta(&target_root);
    let sym = NpkgV3BuildSymbol {
        name: "noble_test_fn",
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: spec,
        target_root: &target_root,
        nld1_bytes: &nld1,
    };
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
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
    .expect("build structural .npkg v3")
}

fn digest_of(tag: &str) -> Blake3Hex32 {
    Blake3Hex32::of_bytes(tag.as_bytes())
}

fn make_binding(
    tag: &str,
    sig_tag: &str,
    spec_tag: Option<&str>,
    callee_roots: Vec<Blake3Hex32>,
) -> TermBinding {
    TermBinding {
        dag_blob: digest_of(&format!("blob:{tag}")),
        dag_root: digest_of(&format!("root:{tag}")),
        signature_digest: digest_of(&format!("sig:{sig_tag}")),
        spec_id: spec_tag.map(|s| digest_of(&format!("spec:{s}"))),
        npkg_v3_blob: None,
        callee_roots,
        doc_summary: format!("summary for {tag}"),
    }
}

fn assert_storage_err_code(err: StoreError, expected_code: &str) {
    match err {
        StoreError::Storage(msg) => assert!(
            msg.starts_with(expected_code),
            "expected error code `{expected_code}`, got `{msg}`"
        ),
        other => panic!("expected StoreError::Storage({expected_code}), got {other:?}"),
    }
}

#[test]
fn ucm_path_validation_accepts_canonical_and_rejects_malformed() {
    let ok = UcmPath::parse("crypto.blake3.hash_v1").expect("valid dotted path");
    assert_eq!(ok.as_str(), "crypto.blake3.hash_v1");
    assert_eq!(ok.leaf_name(), "hash_v1");
    assert_eq!(ok.segments().count(), 3);

    let sixteen = (0..16).map(|i| format!("s{i}")).collect::<Vec<_>>().join(".");
    assert!(UcmPath::parse(&sixteen).is_ok());

    let seventeen = (0..17).map(|i| format!("s{i}")).collect::<Vec<_>>().join(".");
    let too_long = "a".repeat(129);
    let bad_paths = [
        "",
        ".leading",
        "trailing.",
        "double..dot",
        "a/b",
        "../escape",
        "Upper.Case",
        "hyphen-bad",
        "space bad",
        seventeen.as_str(),
        too_long.as_str(),
    ];
    for raw in bad_paths {
        let err = UcmPath::parse(raw).expect_err(&format!("must reject `{raw}`"));
        assert_storage_err_code(err, E_UCM_INVALID_PATH);
    }
}

#[test]
fn snapshot_wire_roundtrip_and_fail_closed_negative_controls() {
    let mut storage = InMemorySlotStorage::new();
    let s0 = NamespaceSnapshot::empty();
    let d0 = put_snapshot(&mut storage, &s0).expect("put empty snapshot");
    assert_eq!(get_snapshot(&storage, &d0).expect("get empty"), s0);

    let p_a = UcmPath::parse("math.add").expect("path");
    let p_b = UcmPath::parse("math.mul").expect("path");
    let b_a = make_binding("add_v1", "u64_u64_to_u64", Some("spec_add"), Vec::new());
    let b_b = make_binding(
        "mul_v1",
        "u64_u64_to_u64",
        Some("spec_mul"),
        vec![b_a.dag_root.clone()],
    );

    let s1 = add_term(&s0, &p_a, b_a).expect("add a");
    let s2 = add_term(&s1, &p_b, b_b).expect("add b");
    let d2 = put_snapshot(&mut storage, &s2).expect("put s2");
    let loaded = get_snapshot(&storage, &d2).expect("get s2");
    assert_eq!(loaded, s2);
    assert_eq!(loaded.generation, 2);

    let wire = s2.encode_wire().expect("encode wire");
    assert_eq!(&wire[..8], &NUCM_MAGIC);

    // Negative control 1: bad magic
    let mut bad_magic = wire.clone();
    bad_magic[0] = b'X';
    assert_storage_err_code(
        NamespaceSnapshot::decode_wire(&bad_magic).expect_err("bad magic"),
        E_UCM_WIRE_MAGIC,
    );

    // Negative control 2: truncated payload
    let truncated = &wire[..wire.len() - 3];
    assert_storage_err_code(
        NamespaceSnapshot::decode_wire(truncated).expect_err("truncated"),
        E_UCM_WIRE_TRUNCATED,
    );

    // Negative control 3: trailing bytes
    let mut trailing = wire.clone();
    trailing.push(0x00);
    assert_storage_err_code(
        NamespaceSnapshot::decode_wire(&trailing).expect_err("trailing"),
        E_UCM_WIRE_TRAILING_BYTES,
    );

    // Negative control 4: duplicate / unsorted keys in wire stream
    let mut dup_key_wire = wire.clone();
    let needle = b"math.mul";
    let pos = dup_key_wire
        .windows(needle.len())
        .position(|w| w == needle)
        .expect("find math.mul in wire");
    dup_key_wire[pos..pos + needle.len()].copy_from_slice(b"math.add");
    assert_storage_err_code(
        NamespaceSnapshot::decode_wire(&dup_key_wire).expect_err("duplicate key"),
        E_UCM_WIRE_NON_CANONICAL,
    );

    // Negative control 5: oversized blob > 256 KiB
    let oversized = vec![0u8; MAX_UCM_SNAPSHOT_BYTES + 1];
    assert_storage_err_code(
        NamespaceSnapshot::decode_wire(&oversized).expect_err("oversized"),
        E_UCM_WIRE_TOO_LARGE,
    );

    // Negative control 6: non-monotonic generation regression relative to stored parent
    let mut regressed = s2.clone();
    regressed.parent_snapshot = Some(d2);
    regressed.generation = 2;
    assert_storage_err_code(
        put_snapshot(&mut storage, &regressed).expect_err("generation regression"),
        E_UCM_GENERATION_REGRESSION,
    );
}

#[test]
fn update_term_computes_cycle_safe_reverse_dep_frontier_and_alpha_cutoff() {
    let s0 = NamespaceSnapshot::empty();
    let p_leaf = UcmPath::parse("core.leaf").expect("path");
    let p_mid = UcmPath::parse("core.mid").expect("path");
    let p_top = UcmPath::parse("app.top").expect("path");
    let p_unrelated = UcmPath::parse("other.solo").expect("path");

    let b_leaf = make_binding("leaf_v1", "s1", None, Vec::new());
    let b_mid = make_binding("mid_v1", "s1", None, vec![b_leaf.dag_root.clone()]);
    let b_top = make_binding("top_v1", "s1", None, vec![b_mid.dag_root.clone()]);
    let b_solo = make_binding("solo_v1", "s2", None, Vec::new());

    let s1 = add_term(&s0, &p_leaf, b_leaf.clone()).expect("add leaf");
    // add_term rejects overwrite
    assert_storage_err_code(
        add_term(&s1, &p_leaf, b_leaf.clone()).expect_err("duplicate add"),
        E_UCM_TERM_ALREADY_EXISTS,
    );

    let s2 = add_term(&s1, &p_mid, b_mid.clone()).expect("add mid");
    let s3 = add_term(&s2, &p_top, b_top).expect("add top");
    let s4 = add_term(&s3, &p_unrelated, b_solo).expect("add solo");

    // Alpha-equivalent update (same dag_root) -> early cutoff, 0 affected dependents!
    let mut b_leaf_alpha = b_leaf.clone();
    b_leaf_alpha.doc_summary = "alpha-renamed docs".to_string();
    let (s5, alpha_patch) = update_term(&s4, &p_leaf, b_leaf_alpha).expect("alpha update");
    assert!(alpha_patch.alpha_equivalent);
    assert!(alpha_patch.affected_dependents.is_empty());
    assert_eq!(s5.generation, s4.generation + 1);
    assert_eq!(s5.patches.len(), 1);

    // Semantic update (new dag_root) -> exact transitive reverse-dep frontier [app.top, core.mid]
    let b_leaf_v2 = make_binding("leaf_v2", "s1", None, Vec::new());
    let (s6, sem_patch) = update_term(&s5, &p_leaf, b_leaf_v2).expect("semantic update");
    assert!(!sem_patch.alpha_equivalent);
    assert_eq!(
        sem_patch.affected_dependents,
        vec!["app.top".to_string(), "core.mid".to_string()]
    );
    assert_eq!(s6.generation, s5.generation + 1);
    assert_eq!(s6.patches.len(), 2);

    // Cycle safety: create cyclic callee_roots between cyc.a and cyc.b, then update cyc.a
    let p_ca = UcmPath::parse("cyc.a").expect("path");
    let p_cb = UcmPath::parse("cyc.b").expect("path");
    let root_a = digest_of("root:cyc_a");
    let root_b = digest_of("root:cyc_b");
    let bind_a = TermBinding {
        dag_blob: digest_of("blob:cyc_a"),
        dag_root: root_a.clone(),
        signature_digest: digest_of("sig:cyc"),
        spec_id: None,
        npkg_v3_blob: None,
        callee_roots: vec![root_b.clone()],
        doc_summary: "cyc a".to_string(),
    };
    let bind_b = TermBinding {
        dag_blob: digest_of("blob:cyc_b"),
        dag_root: root_b,
        signature_digest: digest_of("sig:cyc"),
        spec_id: None,
        npkg_v3_blob: None,
        callee_roots: vec![root_a],
        doc_summary: "cyc b".to_string(),
    };
    let sc1 = add_term(&s0, &p_ca, bind_a).expect("add ca");
    let sc2 = add_term(&sc1, &p_cb, bind_b).expect("add cb");
    let (_sc3, cyc_patch) =
        update_term(&sc2, &p_ca, make_binding("cyc_a_v2", "cyc", None, Vec::new()))
            .expect("cycle-safe update");
    assert_eq!(cyc_patch.affected_dependents, vec!["cyc.b".to_string()]);

    // Negative control: update unknown term fails closed
    let missing = UcmPath::parse("does.not.exist").expect("path");
    assert_storage_err_code(
        update_term(&s6, &missing, make_binding("x", "s", None, Vec::new())).expect_err("missing"),
        E_UCM_TERM_NOT_FOUND,
    );
}

#[test]
fn zero_cost_move_alias_find_and_diff_detect_same_hash_renames() {
    let s0 = NamespaceSnapshot::empty();
    let p1 = UcmPath::parse("crypto.hash_old").expect("path");
    let p2 = UcmPath::parse("crypto.hash_new").expect("path");
    let p_alias = UcmPath::parse("compat.hash").expect("path");
    let b1 = make_binding("blake3_impl", "bytes_to_digest", Some("spec_b3"), Vec::new());

    let s1 = add_term(&s0, &p1, b1.clone()).expect("add");
    let s2 = move_term(&s1, &p1, &p2).expect("move");
    assert!(!s2.terms.contains_key(p1.as_str()));
    assert_eq!(s2.terms.get(p2.as_str()).expect("moved").dag_root, b1.dag_root);
    assert_eq!(s2.terms.get(p2.as_str()).expect("moved").dag_blob, b1.dag_blob);

    let diff = diff_snapshots(&s1, &s2).expect("diff");
    assert!(diff.added.is_empty());
    assert!(diff.removed.is_empty());
    assert!(diff.changed.is_empty());
    assert_eq!(diff.renamed_same_hash.len(), 1);
    assert_eq!(diff.renamed_same_hash[0].old_path, "crypto.hash_old");
    assert_eq!(diff.renamed_same_hash[0].new_path, "crypto.hash_new");
    assert_eq!(diff.renamed_same_hash[0].dag_root, b1.dag_root);

    let s3 = alias_term(&s2, &p2, &p_alias).expect("alias");
    assert_eq!(s3.terms.get(p2.as_str()), s3.terms.get(p_alias.as_str()));

    let by_sig = find_terms(
        &s3,
        &TermQuery {
            prefix: None,
            hash_prefix: None,
            signature_digest: Some(b1.signature_digest.clone()),
            spec_id: None,
        },
    )
    .expect("find by sig");
    assert_eq!(by_sig.len(), 2);
    assert_eq!(by_sig[0].path, "compat.hash");
    assert_eq!(by_sig[1].path, "crypto.hash_new");

    let by_prefix_and_hash = find_terms(
        &s3,
        &TermQuery {
            prefix: Some("crypto.".to_string()),
            hash_prefix: Some(b1.dag_root.to_hex()[..10].to_string()),
            signature_digest: None,
            spec_id: b1.spec_id.clone(),
        },
    )
    .expect("find combined");
    assert_eq!(by_prefix_and_hash.len(), 1);
    assert_eq!(by_prefix_and_hash[0].path, "crypto.hash_new");

    // Negative control: invalid query hash prefix
    assert_storage_err_code(
        find_terms(
            &s3,
            &TermQuery {
                prefix: None,
                hash_prefix: Some("ZZZZ".to_string()),
                signature_digest: None,
                spec_id: None,
            },
        )
        .expect_err("bad hex query"),
        E_UCM_INVALID_QUERY,
    );
}

#[test]
fn three_way_merge_auto_resolves_identical_hashes_and_rejects_divergent_conflicts() {
    let base0 = NamespaceSnapshot::empty();
    let p_shared = UcmPath::parse("net.codec").expect("path");
    let p_ours = UcmPath::parse("net.ours_only").expect("path");
    let p_theirs = UcmPath::parse("net.theirs_only").expect("path");
    let p_same = UcmPath::parse("net.converged").expect("path");

    let base = add_term(&base0, &p_shared, make_binding("codec_v1", "s", None, Vec::new()))
        .expect("base add");

    let ours_1 = add_term(&base, &p_ours, make_binding("ours_v1", "s", None, Vec::new()))
        .expect("ours add");
    let ours = add_term(&ours_1, &p_same, make_binding("same_impl", "s", None, Vec::new()))
        .expect("ours same");

    let theirs_1 = add_term(
        &base,
        &p_theirs,
        make_binding("theirs_v1", "s", None, Vec::new()),
    )
    .expect("theirs add");
    let theirs = add_term(
        &theirs_1,
        &p_same,
        make_binding("same_impl", "s", Some("spec_extra"), Vec::new()),
    )
    .expect("theirs same");

    let merged = match merge_snapshots(&base, &ours, &theirs).expect("clean merge") {
        MergeOutcome::Clean(snap) => snap,
        MergeOutcome::Conflicts(c) => panic!("expected clean merge, got conflicts: {c:?}"),
    };
    assert_eq!(merged.terms.len(), 4);
    assert!(merged.terms.contains_key("net.codec"));
    assert!(merged.terms.contains_key("net.ours_only"));
    assert!(merged.terms.contains_key("net.theirs_only"));
    assert!(merged.terms.contains_key("net.converged"));
    assert_eq!(
        merged.terms.get("net.converged").expect("converged").spec_id,
        Some(digest_of("spec:spec_extra"))
    );

    // Divergent updates on same path must return MergeOutcome::Conflicts
    let (ours_div, _) = update_term(
        &base,
        &p_shared,
        make_binding("codec_ours_v2", "s", None, Vec::new()),
    )
    .expect("ours div");
    let (theirs_div, _) = update_term(
        &base,
        &p_shared,
        make_binding("codec_theirs_v2", "s", None, Vec::new()),
    )
    .expect("theirs div");

    match merge_snapshots(&base, &ours_div, &theirs_div).expect("conflict merge") {
        MergeOutcome::Clean(_) => panic!("divergent hashes must not merge cleanly"),
        MergeOutcome::Conflicts(conflicts) => {
            assert_eq!(conflicts.len(), 1);
            assert_eq!(conflicts[0].path, "net.codec");
        }
    }
}

#[test]
fn remote_closure_plan_verifies_blake3_and_enforces_npkg_v3_only() {
    let mut storage = InMemorySlotStorage::new();

    let callee_bytes = b"NFD1\x01\x00\x00\x00callee-dag-payload";
    let caller_bytes = b"NFD1\x01\x00\x00\x00caller-dag-payload";
    let npkg_v3_bytes = build_valid_structural_npkg_v3("caller_v3");
    let callee_npkg_bytes = build_valid_structural_npkg_v3("callee_v3");

    let callee_blob = Blake3Hex32::of_bytes(callee_bytes);
    let caller_blob = Blake3Hex32::of_bytes(caller_bytes);
    let npkg_blob = Blake3Hex32::of_bytes(&npkg_v3_bytes);
    let callee_npkg_blob = Blake3Hex32::of_bytes(&callee_npkg_bytes);

    storage
        .put_blob_verified(&callee_blob, callee_bytes)
        .expect("put callee");
    storage
        .put_blob_verified(&caller_blob, caller_bytes)
        .expect("put caller");
    storage
        .put_blob_verified(&npkg_blob, &npkg_v3_bytes)
        .expect("put npkg v3");
    storage
        .put_blob_verified(&callee_npkg_blob, &callee_npkg_bytes)
        .expect("put callee npkg v3");

    let p_callee = UcmPath::parse("lib.callee").expect("path");
    let p_caller = UcmPath::parse("lib.caller").expect("path");

    let callee_root = digest_of("root:callee");
    let caller_root = digest_of("root:caller");

    let s0 = NamespaceSnapshot::empty();
    let s1 = add_term(
        &s0,
        &p_callee,
        TermBinding {
            dag_blob: callee_blob.clone(),
            dag_root: callee_root.clone(),
            signature_digest: digest_of("sig:1"),
            spec_id: None,
            npkg_v3_blob: Some(callee_npkg_blob.clone()),
            callee_roots: Vec::new(),
            doc_summary: "callee".to_string(),
        },
    )
    .expect("add callee");
    let s2 = add_term(
        &s1,
        &p_caller,
        TermBinding {
            dag_blob: caller_blob.clone(),
            dag_root: caller_root.clone(),
            signature_digest: digest_of("sig:2"),
            spec_id: None,
            npkg_v3_blob: Some(npkg_blob.clone()),
            callee_roots: vec![callee_root.clone()],
            doc_summary: "caller".to_string(),
        },
    )
    .expect("add caller");

    let plan = build_remote_closure_plan(&storage, &s2, &p_caller, npkg_blob.clone())
        .expect("build remote closure");
    assert!(!plan.execution_admitted());
    assert_eq!(plan.term_path(), "lib.caller");
    assert_eq!(plan.dag_blob(), &caller_blob);
    assert_eq!(plan.dag_root(), &caller_root);
    assert_eq!(plan.npkg_v3_blob(), &npkg_blob);
    assert_eq!(plan.closure_blobs().len(), 4);
    assert!(plan.closure_blobs().contains(&callee_blob));
    assert!(plan.closure_blobs().contains(&callee_npkg_blob));
    assert!(plan.closure_blobs().contains(&caller_blob));
    assert!(plan.closure_blobs().contains(&npkg_blob));
    assert_eq!(verify_remote_closure_blobs(&storage, &plan).expect("verify"), 4);

    // Negative control 1 (P1-3): magic-only fake NPKG v3 rejected fail-closed by Verus structural check
    let mut fake_npkg = NPKG_V3_MAGIC.to_vec();
    fake_npkg.extend_from_slice(b"magic-only-not-structural-v3");
    let fake_digest = Blake3Hex32::of_bytes(&fake_npkg);
    storage
        .put_blob_verified(&fake_digest, &fake_npkg)
        .expect("store fake npkg");
    assert_storage_err_code(
        build_remote_closure_plan(&storage, &s2, &p_caller, fake_digest.clone())
            .expect_err("must reject magic-only fake .npkg v3"),
        E_UCM_INVALID_NPKG_V3,
    );

    // Negative control 1b (P1-3): transitive callee with bad .npkg v3 rejected fail-closed
    let s1_bad_dep = add_term(
        &s0,
        &p_callee,
        TermBinding {
            dag_blob: callee_blob.clone(),
            dag_root: callee_root.clone(),
            signature_digest: digest_of("sig:1"),
            spec_id: None,
            npkg_v3_blob: Some(fake_digest),
            callee_roots: Vec::new(),
            doc_summary: "callee".to_string(),
        },
    )
    .expect("add bad callee");
    let s2_bad_dep = add_term(
        &s1_bad_dep,
        &p_caller,
        TermBinding {
            dag_blob: caller_blob.clone(),
            dag_root: caller_root.clone(),
            signature_digest: digest_of("sig:2"),
            spec_id: None,
            npkg_v3_blob: Some(npkg_blob.clone()),
            callee_roots: vec![callee_root],
            doc_summary: "caller".to_string(),
        },
    )
    .expect("add caller");
    assert_storage_err_code(
        build_remote_closure_plan(&storage, &s2_bad_dep, &p_caller, npkg_blob.clone())
            .expect_err("must reject bad transitive callee .npkg v3"),
        E_UCM_INVALID_NPKG_V3,
    );

    // Negative control 2 (P1-3): unresolved callee_root fails closed with E_UCM_CLOSURE_BLOB_MISSING
    let s_dangling = add_term(
        &s0,
        &p_caller,
        TermBinding {
            dag_blob: caller_blob.clone(),
            dag_root: caller_root.clone(),
            signature_digest: digest_of("sig:2"),
            spec_id: None,
            npkg_v3_blob: Some(npkg_blob.clone()),
            callee_roots: vec![digest_of("root:missing_callee")],
            doc_summary: "dangling".to_string(),
        },
    )
    .expect("add dangling");
    assert_storage_err_code(
        build_remote_closure_plan(&storage, &s_dangling, &p_caller, npkg_blob.clone())
            .expect_err("must reject unresolved callee_root"),
        E_UCM_CLOSURE_BLOB_MISSING,
    );

    // Negative control 3 (P1-2): duplicate digests in RemoteClosurePlan::new rejected fail-closed
    assert_storage_err_code(
        RemoteClosurePlan::new(
            &p_caller,
            caller_blob.clone(),
            caller_root.clone(),
            npkg_blob.clone(),
            vec![caller_blob.clone(), npkg_blob.clone(), caller_blob.clone()],
        )
        .expect_err("must reject duplicate closure digests"),
        E_UCM_CLOSURE_INVALID,
    );

    // Negative control 4: missing closure blob in target store rejected fail-closed
    let empty_target = InMemorySlotStorage::new();
    let bad_plan = RemoteClosurePlan::new(
        &p_caller,
        caller_blob,
        caller_root,
        npkg_blob,
        plan.closure_blobs().to_vec(),
    )
    .expect("construct plan");
    assert!(!bad_plan.execution_admitted());
    assert_storage_err_code(
        verify_remote_closure_blobs(&empty_target, &bad_plan).expect_err("missing blob"),
        E_UCM_CLOSURE_BLOB_MISSING,
    );
}

#[test]
fn audit_p1_1_p2_1_p2_2_p2_4_p3_3_namespace_hardening_controls() {
    // P1-1: single-side metadata update on same dag_root takes the changed side cleanly
    let base0 = NamespaceSnapshot::empty();
    let p_item = UcmPath::parse("pkg.item").expect("path");
    let mut b_base = make_binding("item_v1", "s1", None, Vec::new());
    b_base.doc_summary = "original doc".to_string();
    let base = add_term(&base0, &p_item, b_base.clone()).expect("base");

    let mut b_theirs = b_base.clone();
    b_theirs.doc_summary = "updated on theirs".to_string();
    let (theirs_meta, _) = update_term(&base, &p_item, b_theirs.clone()).expect("theirs");
    match merge_snapshots(&base, &base, &theirs_meta).expect("merge o==b") {
        MergeOutcome::Clean(snap) => {
            assert_eq!(
                snap.terms.get("pkg.item").expect("item").doc_summary,
                "updated on theirs"
            );
        }
        MergeOutcome::Conflicts(c) => panic!("expected clean take-theirs, got {c:?}"),
    }

    // P1-1: both sides modify same dag_root with conflicting spec_id/doc_summary -> Conflicts
    let mut b_ours_conflict = b_base.clone();
    b_ours_conflict.spec_id = Some(digest_of("spec:a"));
    b_ours_conflict.doc_summary = "ours doc".to_string();
    let (ours_c, _) = update_term(&base, &p_item, b_ours_conflict).expect("ours c");

    let mut b_theirs_conflict = b_base.clone();
    b_theirs_conflict.spec_id = Some(digest_of("spec:b"));
    b_theirs_conflict.doc_summary = "theirs doc".to_string();
    let (theirs_c, _) = update_term(&base, &p_item, b_theirs_conflict).expect("theirs c");

    match merge_snapshots(&base, &ours_c, &theirs_c).expect("merge conflict") {
        MergeOutcome::Clean(_) => panic!("conflicting spec_id on same root must conflict"),
        MergeOutcome::Conflicts(c) => assert_eq!(c.len(), 1),
    }

    // P1-1: both sides add different callee_roots on same dag_root -> union-dedup-sorted
    let r1 = digest_of("callee:1");
    let r2 = digest_of("callee:2");
    let mut b_o_cal = b_base.clone();
    b_o_cal.callee_roots = vec![r1.clone()];
    let (ours_cal, _) = update_term(&base, &p_item, b_o_cal).expect("ours cal");
    let mut b_t_cal = b_base.clone();
    b_t_cal.callee_roots = vec![r2.clone()];
    let (theirs_cal, _) = update_term(&base, &p_item, b_t_cal).expect("theirs cal");
    let mut expected_callees = vec![r1, r2];
    expected_callees.sort();
    match merge_snapshots(&base, &ours_cal, &theirs_cal).expect("union callees") {
        MergeOutcome::Clean(snap) => {
            assert_eq!(
                snap.terms.get("pkg.item").expect("item").callee_roots,
                expected_callees
            );
        }
        MergeOutcome::Conflicts(c) => panic!("expected callee union, got {c:?}"),
    }

    // P2-1: wire pre-alloc DoS (huge term_count / patch_count on tiny buffer) -> E_UCM_WIRE_TRUNCATED
    let mut dos_buf = Vec::new();
    dos_buf.extend_from_slice(&NUCM_MAGIC);
    dos_buf.extend_from_slice(&0u64.to_le_bytes());
    dos_buf.push(0x00); // parent = None
    dos_buf.extend_from_slice(&4000u32.to_le_bytes()); // term_count = 4000, 0 bytes remaining
    assert_storage_err_code(
        NamespaceSnapshot::decode_wire(&dos_buf).expect_err("wire pre-alloc DoS"),
        E_UCM_WIRE_TRUNCATED,
    );

    // P2-2: unsorted callee_roots, bad PatchEntry alpha_equivalent, gen>0 with None parent
    let mut unsorted = vec![digest_of("z"), digest_of("a")];
    unsorted.sort();
    unsorted.reverse();
    let bad_binding = make_binding("unsorted", "s", None, unsorted);
    assert_storage_err_code(
        bad_binding.validate().expect_err("unsorted callees"),
        E_UCM_WIRE_NON_CANONICAL,
    );

    let bad_gen_snap = NamespaceSnapshot {
        generation: 1,
        parent_snapshot: None,
        terms: std::collections::BTreeMap::new(),
        patches: Vec::new(),
    };
    assert_storage_err_code(
        bad_gen_snap.validate().expect_err("gen=1 with None parent"),
        E_UCM_WIRE_NON_CANONICAL,
    );

    let bad_patch_snap = NamespaceSnapshot {
        generation: 0,
        parent_snapshot: None,
        terms: std::collections::BTreeMap::new(),
        patches: vec![PatchEntry {
            old_root: digest_of("same"),
            new_root: digest_of("same"),
            alpha_equivalent: true,
            affected_dependents: vec!["pkg.dep".to_string()],
        }],
    };
    assert_storage_err_code(
        bad_patch_snap
            .validate()
            .expect_err("alpha_eq patch with non-empty dependents"),
        E_UCM_WIRE_NON_CANONICAL,
    );

    // P2-4: pure preview_update_frontier without mutating snapshot
    let preview = preview_update_frontier(&base, &p_item, &digest_of("root:new_impl"))
        .expect("preview")
        .expect("present");
    assert!(!preview.alpha_equivalent);
    assert_eq!(preview.old_root, b_base.dag_root);

    // P3-3: move_term checks source missing BEFORE destination existing
    let missing_src = UcmPath::parse("pkg.missing").expect("path");
    assert_storage_err_code(
        move_term(&base, &missing_src, &p_item).expect_err("source missing first"),
        E_UCM_TERM_NOT_FOUND,
    );
}
