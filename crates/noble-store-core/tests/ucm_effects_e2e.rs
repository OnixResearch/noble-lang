#![cfg(feature = "std")]
#![forbid(unsafe_code)]
//! End-to-end tests for `#![no_std]` + `alloc` zero-cost static capabilities & effect lattice
//! derived strictly from `NFD1` (`noble_store_core::ucm_effects`).

use std::collections::BTreeSet;

use noble_store_core::core::Blake3Hex32;
use noble_store_core::flat_dag_store::{
    put_flat_dag, put_store_world_prog_dag, E_FLAT_DAG_BLOB_NOT_FOUND, E_FLAT_DAG_ROOT_MISMATCH,
};
use noble_store_core::storage_port::{InMemorySlotStorage, StoreError};
use noble_store_core::ucm_effects::{
    classify_advisory_role_hints, classify_os_role_effects, compute_transitive_term_effects,
    derive_nfd1_effect_profile, find_terms_by_effects, verify_capability_budget,
    verify_direct_capability_budget, EffectFilterMode, EffectMask, EffectQuery, StaticCtLevel,
    ALL_KNOWN_EFFECT_BITS, EFFECT_BOUNDED_LOOP, EFFECT_BRANCH, EFFECT_CALL_SW, EFFECT_CAP_BLK,
    EFFECT_CAP_CRYPTO, EFFECT_CAP_KV, EFFECT_CAP_NET, EFFECT_CAP_SIP, EFFECT_MEM_READ,
    EFFECT_MEM_WRITE, EFFECT_PURE, EFFECT_WORLD_TOKEN, E_UCM_CALLEE_NOT_FOUND,
    E_UCM_CAPABILITY_EXCEEDED, E_UCM_CT_LEVEL_BELOW_MIN, E_UCM_EFFECT_UNSUPPORTED_ROOT,
    E_UCM_INVALID_EFFECT_MASK, E_UCM_INVALID_EFFECT_QUERY, E_UCM_UNLINKED_SW_CALLEE,
};
use noble_store_core::ucm_namespace::{
    add_term, move_term, NamespaceSnapshot, TermBinding, UcmPath,
};
use noble_verify_ext::flat_ssa_dag::FlatDagArena;
use noble_verify_ext::noble_ssa_ast::{
    ast::{
        AstError, Blake3Hex, CalleeLookup, ResolvedBuiltinCallee, ResolvedSwCallee,
        ResolvedSwImport, ResolvedSwTarget, StoreWorldEntryPre,
    },
    builtins::BuiltinCalleeResolver,
    parser::{parse_store_world_ssa, parse_store_world_ssa_with_resolver},
};
use noble_verify_ext::recipe::alpha_rename_nssa_ident;
use noble_verify_ext::refinement_types::{
    canonicalize_pred_with_binder, parse_refine_pred, RefinePrimType,
};

const NSSA_PURE_STRAIGHT: &str = "\
@pre has_world_token false
fn pure_add(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  %t = i64.xor %s, %a
  ret %t
}
";

const NSSA_READ_LOOP: &str = "\
@pre has_world_token false
@pre readable_const 0 64
fn read_loop_sum(buf.u8 %src, %n: i64) -> i64 {
  %acc = const 0
  %c8 = const 8
  %mask = const 56
  for %i in 0..%n {
    %off0 = i64.mul %i, %c8
    %off = i64.and %off0, %mask
    %v = buf.load.u64 %src, %off
    %acc = i64.add %acc, %v
  }
  ret %acc
}
";

const NSSA_WRITE_TABLE_WORLD_BRANCH: &str = "\
@pre has_world_token true
@pre writable_table 0 1 8 16
fn write_table_branch(buf.u8 %tbl, %cap: i64, %flag: i64, %val: i64) -> i64 {
  %c0 = const 0
  %out = const 0
  if %flag {
    buf.store.u64 %tbl, %c0, %val
    %out = const 1
  } else {
    %out = const 2
  }
  ret %out
}
";

const NSSA_BUILTIN_CALL: &str = "\
@pre has_world_token false
@pre readable_slice 0 1 4096
fn call_fnv1a_builtin(buf.u8 %buf, %len: i64) -> i64 {
  %h = call @fnv1a_hash_u8#4aff7e77c88a4e97(%buf, %len)
  ret %h
}
";

const NSSA_PURE_CALLEE_HELPER: &str = "\
@pre has_world_token false
fn pure_helper(%x: i64, %y: i64) -> i64 {
  %r = i64.sub %x, %y
  ret %r
}
";

fn assert_storage_err_code(err: StoreError, expected_code: &str) -> String {
    match err {
        StoreError::Storage(msg) => {
            assert!(
                msg.starts_with(expected_code),
                "expected error code `{expected_code}`, got `{msg}`"
            );
            msg
        }
        other => panic!("expected StoreError::Storage({expected_code}), got {other:?}"),
    }
}

fn store_and_bind(
    storage: &mut InMemorySlotStorage,
    snap: &NamespaceSnapshot,
    path: &str,
    src: &str,
    callee_roots: Vec<Blake3Hex32>,
) -> (NamespaceSnapshot, Blake3Hex32, Blake3Hex32) {
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa_with_resolver(src, &resolver).expect("parse .nssa");
    let receipt = put_store_world_prog_dag(storage, &prog).expect("store NFD1");
    let dag_blob = receipt.wire_blob_blake3().clone();
    let dag_root = Blake3Hex32::from_bytes(*receipt.root_digest().as_bytes());
    let mut sorted_callees = callee_roots;
    sorted_callees.sort();
    sorted_callees.dedup();
    let binding = TermBinding {
        dag_blob: dag_blob.clone(),
        dag_root: dag_root.clone(),
        signature_digest: Blake3Hex32::of_bytes(format!("sig:{path}").as_bytes()),
        spec_id: None,
        npkg_v3_blob: None,
        callee_roots: sorted_callees,
        doc_summary: format!("fn {} (arity={})", prog.fn_name(), prog.arity()),
    };
    let ucm_path = UcmPath::parse(path).expect("parse ucm path");
    let next_snap = add_term(snap, &ucm_path, binding).expect("add_term");
    (next_snap, dag_root, dag_blob)
}

#[test]
fn effect_mask_bitflags_parse_csv_and_unknown_bits_fail_closed() {
    assert_eq!(EffectMask::pure().raw(), EFFECT_PURE);
    assert!(EffectMask::pure().is_pure());
    assert_eq!(EffectMask::pure().to_labels(), vec!["pure"]);
    assert_eq!(EffectMask::all().raw(), ALL_KNOWN_EFFECT_BITS);

    let err_hi = EffectMask::from_raw_checked(1u32 << 11).expect_err("reject undefined bit 11");
    assert_storage_err_code(err_hi, E_UCM_INVALID_EFFECT_MASK);
    let err_max = EffectMask::from_raw_checked(u32::MAX).expect_err("reject u32::MAX");
    assert_storage_err_code(err_max, E_UCM_INVALID_EFFECT_MASK);

    let all_labels = [
        ("mem-read", EFFECT_MEM_READ),
        ("mem-write", EFFECT_MEM_WRITE),
        ("world", EFFECT_WORLD_TOKEN),
        ("call-sw", EFFECT_CALL_SW),
        ("loop", EFFECT_BOUNDED_LOOP),
        ("branch", EFFECT_BRANCH),
        ("cap-kv", EFFECT_CAP_KV),
        ("cap-net", EFFECT_CAP_NET),
        ("cap-blk", EFFECT_CAP_BLK),
        ("cap-crypto", EFFECT_CAP_CRYPTO),
        ("cap-sip", EFFECT_CAP_SIP),
    ];
    for (label, expected_bit) in all_labels {
        let parsed = EffectMask::parse_csv(label).expect("parse single label");
        assert_eq!(parsed.raw(), expected_bit);
        assert_eq!(parsed.to_labels(), vec![label]);
    }

    let pure_parsed = EffectMask::parse_csv("pure").expect("parse pure");
    assert!(pure_parsed.is_pure());
    let all_parsed = EffectMask::parse_csv("all").expect("parse all");
    assert_eq!(all_parsed, EffectMask::all());
    let roundtrip_all =
        EffectMask::parse_csv(&all_parsed.to_labels().join(",")).expect("roundtrip all labels");
    assert_eq!(roundtrip_all, EffectMask::all());

    let rw = EffectMask::parse_csv("mem-read, mem-write, cap-kv").expect("parse csv");
    assert_eq!(rw.raw(), EFFECT_MEM_READ | EFFECT_MEM_WRITE | EFFECT_CAP_KV);
    let budget = EffectMask::parse_csv("mem-read").expect("parse budget");
    assert!(!rw.is_subset_of(budget));
    assert_eq!(
        rw.difference(budget).to_labels(),
        vec!["mem-write", "cap-kv"]
    );
    assert!(budget.is_subset_of(rw));

    let invalid_inputs = [
        "",
        "   ",
        "mem-read,",
        ",mem-read",
        "mem-read,,branch",
        "pure,mem-read",
        "unknown-cap",
        "MEM-READ",
    ];
    for raw in invalid_inputs {
        let err = EffectMask::parse_csv(raw).expect_err(&format!("must reject `{raw}`"));
        assert_storage_err_code(err, E_UCM_INVALID_EFFECT_MASK);
    }
    let too_many = (0..33).map(|_| "mem-read").collect::<Vec<_>>().join(",");
    let err_cap = EffectMask::parse_csv(&too_many).expect_err("reject > 32 tokens");
    assert_storage_err_code(err_cap, E_UCM_INVALID_EFFECT_MASK);
}

#[test]
fn pure_straight_line_nssa_kernel_is_pure_and_ct2_and_alpha_invariant() {
    let prog_a = parse_store_world_ssa(NSSA_PURE_STRAIGHT).expect("parse pure kernel");
    let arena_a = FlatDagArena::from_store_world_prog(&prog_a).expect("lower pure NFD1");
    let prof_a = derive_nfd1_effect_profile(&arena_a).expect("derive pure profile");

    assert_eq!(prof_a.direct_effects(), EffectMask::pure());
    assert!(prof_a.direct_effects().is_pure());
    assert_eq!(prof_a.static_ct_level(), 2);
    assert_eq!(prof_a.static_ct_class(), StaticCtLevel::Ct2BranchAndLoopFree);
    assert_eq!(prof_a.arity(), 2);
    assert!(prof_a.node_count() > 0);
    assert!(!prof_a.execution_admitted());

    verify_direct_capability_budget(&prof_a, EffectMask::pure(), 2)
        .expect("pure ct2 passes strict budget");

    let renamed = alpha_rename_nssa_ident(NSSA_PURE_STRAIGHT, "pure_add", "alpha_pure_add")
        .expect("rename fn");
    let renamed = alpha_rename_nssa_ident(&renamed, "%a", "%x").expect("rename %a");
    let renamed = alpha_rename_nssa_ident(&renamed, "%b", "%y").expect("rename %b");
    let prog_b = parse_store_world_ssa(&renamed).expect("parse renamed pure");
    let arena_b = FlatDagArena::from_store_world_prog(&prog_b).expect("lower renamed NFD1");
    let prof_b = derive_nfd1_effect_profile(&arena_b).expect("derive renamed profile");

    assert_eq!(prof_a, prof_b);
}

#[test]
fn readonly_buffer_bounded_for_loop_and_writable_table_world_branch_and_builtin_ct0() {
    // 1. Read-only buffer + bounded for loop -> MEM_READ | BOUNDED_LOOP, ct_level == 1.
    let prog_loop = parse_store_world_ssa(NSSA_READ_LOOP).expect("parse read loop");
    let arena_loop = FlatDagArena::from_store_world_prog(&prog_loop).expect("lower loop NFD1");
    let prof_loop = derive_nfd1_effect_profile(&arena_loop).expect("derive loop profile");
    assert_eq!(
        prof_loop.direct_effects().raw(),
        EFFECT_MEM_READ | EFFECT_BOUNDED_LOOP
    );
    assert_eq!(prof_loop.static_ct_level(), 1);
    assert_eq!(
        prof_loop.static_ct_class(),
        StaticCtLevel::Ct1BoundedStructured
    );

    // 2. Writable table + linear World + if/else -> MEM_WRITE | WORLD_TOKEN | BRANCH, ct == 1.
    let prog_write =
        parse_store_world_ssa(NSSA_WRITE_TABLE_WORLD_BRANCH).expect("parse write branch");
    let arena_write = FlatDagArena::from_store_world_prog(&prog_write).expect("lower write NFD1");
    let prof_write = derive_nfd1_effect_profile(&arena_write).expect("derive write profile");
    assert_eq!(
        prof_write.direct_effects().raw(),
        EFFECT_MEM_WRITE | EFFECT_WORLD_TOKEN | EFFECT_BRANCH
    );
    assert_eq!(prof_write.static_ct_level(), 1);
    assert_eq!(
        prof_write.static_ct_class(),
        StaticCtLevel::Ct1BoundedStructured
    );

    // 3. Built-in external call -> CALL_SW | MEM_READ, ct_level == 0.
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog_call =
        parse_store_world_ssa_with_resolver(NSSA_BUILTIN_CALL, &resolver).expect("parse builtin");
    let arena_call = FlatDagArena::from_store_world_prog(&prog_call).expect("lower builtin NFD1");
    let prof_call = derive_nfd1_effect_profile(&arena_call).expect("derive builtin profile");
    assert_eq!(
        prof_call.direct_effects().raw(),
        EFFECT_CALL_SW | EFFECT_MEM_READ
    );
    assert_eq!(prof_call.static_ct_level(), 0);
    assert_eq!(prof_call.static_ct_class(), StaticCtLevel::Ct0Unclassified);

    // 4. Non-StoreWorldProgRoot arena (RefinedTypeRoot) MUST fail closed.
    let pred = parse_refine_pred("x > 0 && x <= 64").expect("parse pred");
    let ty = canonicalize_pred_with_binder(RefinePrimType::U64, &pred, Some("x"), &BTreeSet::new())
        .expect("canonicalize type");
    let ty_arena = FlatDagArena::from_canonical_refined_type(&ty).expect("lower refined type");
    let err = derive_nfd1_effect_profile(&ty_arena).expect_err("reject RefinedTypeRoot");
    assert_storage_err_code(err, E_UCM_EFFECT_UNSUPPORTED_ROOT);
}

#[test]
fn transitive_capability_escalation_and_budget_enforcement_fail_closed() {
    let mut storage = InMemorySlotStorage::new();
    let snap0 = NamespaceSnapshot::empty();

    let (snap1, callee_root, _callee_blob) = store_and_bind(
        &mut storage,
        &snap0,
        "os.kv.engine_put",
        NSSA_WRITE_TABLE_WORLD_BRANCH,
        Vec::new(),
    );
    let (snap2, _caller_root, _caller_blob) = store_and_bind(
        &mut storage,
        &snap1,
        "app.seemingly_pure_caller",
        NSSA_PURE_STRAIGHT,
        vec![callee_root],
    );

    let profile =
        compute_transitive_term_effects(&storage, &snap2, "app.seemingly_pure_caller")
            .expect("compute transitive effects");

    assert_eq!(profile.direct_effects(), EffectMask::pure());
    assert_eq!(profile.direct_ct_level(), 2);
    assert_eq!(
        profile.transitive_effects().raw(),
        EFFECT_MEM_WRITE | EFFECT_WORLD_TOKEN | EFFECT_BRANCH
    );
    assert_eq!(profile.advisory_role_hints(), &["cap-kv"]);
    assert_eq!(profile.static_ct_level(), 1);
    assert_eq!(profile.callee_chain_count(), 1);
    assert_eq!(profile.callee_paths(), &["os.kv.engine_put".to_string()]);
    assert!(!profile.execution_admitted());

    // Pure budget MUST fail closed with exact forbidden labels listed.
    let err_pure = verify_capability_budget(&profile, EffectMask::pure(), 0)
        .expect_err("pure budget must reject transitive MEM_WRITE | WORLD");
    let msg = assert_storage_err_code(err_pure, E_UCM_CAPABILITY_EXCEEDED);
    assert!(msg.contains("mem-write"), "missing mem-write in `{msg}`");
    assert!(msg.contains("world"), "missing world in `{msg}`");
    assert!(msg.contains("branch"), "missing branch in `{msg}`");
    assert!(
        !msg.contains("cap-kv"),
        "advisory path role must NOT leak into EffectMask gate `{msg}`"
    );

    // CT level 2 requirement MUST fail closed since callee drops CT to 1.
    let err_ct = verify_capability_budget(&profile, EffectMask::all(), 2)
        .expect_err("min_ct=2 must reject ct=1 call closure");
    assert_storage_err_code(err_ct, E_UCM_CT_LEVEL_BELOW_MIN);

    // Exact attenuated budget with min_ct=1 MUST pass.
    let exact_budget =
        EffectMask::parse_csv("mem-write,world,branch").expect("parse exact budget");
    verify_capability_budget(&profile, exact_budget, 1).expect("exact budget passes");
}

#[test]
fn cycle_safe_transitive_effects_and_tampered_nfd1_root_mismatch_fail_closed() {
    let mut storage = InMemorySlotStorage::new();

    let prog_a = parse_store_world_ssa(NSSA_PURE_STRAIGHT).expect("parse a");
    let rec_a = put_store_world_prog_dag(&mut storage, &prog_a).expect("store a");
    let root_a = Blake3Hex32::from_bytes(*rec_a.root_digest().as_bytes());

    let prog_b = parse_store_world_ssa(NSSA_READ_LOOP).expect("parse b");
    let rec_b = put_store_world_prog_dag(&mut storage, &prog_b).expect("store b");
    let root_b = Blake3Hex32::from_bytes(*rec_b.root_digest().as_bytes());

    // Build a mutual cycle A <-> B plus a self-cycle on B.
    let mut snap = NamespaceSnapshot::empty();
    snap.terms.insert(
        "cycle.a".to_string(),
        TermBinding {
            dag_blob: rec_a.wire_blob_blake3().clone(),
            dag_root: root_a.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:cycle.a"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: vec![root_b.clone()],
            doc_summary: "fn cycle_a (arity=2)".to_string(),
        },
    );
    let mut b_callees = vec![root_a.clone(), root_b.clone()];
    b_callees.sort();
    b_callees.dedup();
    snap.terms.insert(
        "cycle.b".to_string(),
        TermBinding {
            dag_blob: rec_b.wire_blob_blake3().clone(),
            dag_root: root_b.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:cycle.b"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: b_callees,
            doc_summary: "fn cycle_b (arity=2)".to_string(),
        },
    );

    let prof_a = compute_transitive_term_effects(&storage, &snap, "cycle.a")
        .expect("cycle A <-> B must terminate cleanly");
    assert_eq!(prof_a.direct_effects(), EffectMask::pure());
    assert_eq!(
        prof_a.transitive_effects().raw(),
        EFFECT_MEM_READ | EFFECT_BOUNDED_LOOP
    );
    assert_eq!(prof_a.static_ct_level(), 1);
    assert_eq!(prof_a.callee_chain_count(), 1);
    assert_eq!(prof_a.callee_paths(), &["cycle.b".to_string()]);

    // Negative control 1: tampered NFD1 root mismatch (binding claims root_a for blob_b).
    let mut tampered_snap = NamespaceSnapshot::empty();
    tampered_snap.terms.insert(
        "tampered.term".to_string(),
        TermBinding {
            dag_blob: rec_b.wire_blob_blake3().clone(),
            dag_root: root_a.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:tampered"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "fn tampered (arity=2)".to_string(),
        },
    );
    let err_tamper = compute_transitive_term_effects(&storage, &tampered_snap, "tampered.term")
        .expect_err("tampered NFD1 root mismatch must fail closed");
    assert_storage_err_code(err_tamper, E_FLAT_DAG_ROOT_MISMATCH);

    // Negative control 2: unresolved callee_root not bound in snapshot fails closed.
    let missing_callee_root = Blake3Hex32::of_bytes(b"unregistered-callee-root");
    let mut missing_callee_snap = NamespaceSnapshot::empty();
    missing_callee_snap.terms.insert(
        "app.dangling".to_string(),
        TermBinding {
            dag_blob: rec_a.wire_blob_blake3().clone(),
            dag_root: root_a.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:dangling"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: vec![missing_callee_root],
            doc_summary: "fn dangling (arity=2)".to_string(),
        },
    );
    let err_callee =
        compute_transitive_term_effects(&storage, &missing_callee_snap, "app.dangling")
            .expect_err("unresolved callee_root must fail closed");
    assert_storage_err_code(err_callee, E_UCM_CALLEE_NOT_FOUND);

    // Negative control 3: missing NFD1 blob in CAS fails closed.
    let mut missing_blob_snap = NamespaceSnapshot::empty();
    missing_blob_snap.terms.insert(
        "app.missing_blob".to_string(),
        TermBinding {
            dag_blob: Blake3Hex32::of_bytes(b"absent-blob"),
            dag_root: root_a,
            signature_digest: Blake3Hex32::of_bytes(b"sig:missing"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "fn missing (arity=2)".to_string(),
        },
    );
    let err_blob =
        compute_transitive_term_effects(&storage, &missing_blob_snap, "app.missing_blob")
            .expect_err("missing NFD1 blob must fail closed");
    assert_storage_err_code(err_blob, E_FLAT_DAG_BLOB_NOT_FOUND);
}

#[test]
fn find_terms_by_effects_and_os_scheme_role_classification() {
    // Verify OS/scheme role token classification and zero false positives on similar words.
    assert_eq!(classify_os_role_effects("os.kv.get").raw(), EFFECT_CAP_KV);
    assert_eq!(
        classify_os_role_effects("os_kv_engine_exec").raw(),
        EFFECT_CAP_KV
    );
    assert_eq!(
        classify_os_role_effects("os.net.os_http1_parse").raw(),
        EFFECT_CAP_NET
    );
    assert_eq!(
        classify_os_role_effects("os.blk.os_nvme_queue_exec").raw(),
        EFFECT_CAP_BLK
    );
    assert_eq!(
        classify_os_role_effects("crypto.os_blake3_compress").raw(),
        EFFECT_CAP_CRYPTO
    );
    assert_eq!(
        classify_os_role_effects("os.sip.os_cap_arena_exec").raw(),
        EFFECT_CAP_SIP
    );
    assert_eq!(
        classify_os_role_effects("math.capacity.network_name.gossip_id.blank"),
        EffectMask::pure()
    );

    let mut storage = InMemorySlotStorage::new();
    let snap = NamespaceSnapshot::empty();

    let (snap, helper_root, _) = store_and_bind(
        &mut storage,
        &snap,
        "math.helper",
        NSSA_PURE_CALLEE_HELPER,
        Vec::new(),
    );
    let (snap, _, _) = store_and_bind(
        &mut storage,
        &snap,
        "math.pure_calling_pure",
        NSSA_PURE_STRAIGHT,
        vec![helper_root],
    );
    let (snap, _, _) = store_and_bind(
        &mut storage,
        &snap,
        "buf.sum_loop",
        NSSA_READ_LOOP,
        Vec::new(),
    );
    let (snap, kv_root, _) = store_and_bind(
        &mut storage,
        &snap,
        "os.kv.put",
        NSSA_WRITE_TABLE_WORLD_BRANCH,
        Vec::new(),
    );
    let (snap, _, _) = store_and_bind(
        &mut storage,
        &snap,
        "app.calls_kv",
        NSSA_PURE_STRAIGHT,
        vec![kv_root],
    );
    let (snap, _, _) = store_and_bind(
        &mut storage,
        &snap,
        "util.fnv1a",
        NSSA_BUILTIN_CALL,
        Vec::new(),
    );

    // Pure-only query returns ONLY transitively pure terms (math.helper, math.pure_calling_pure).
    let pure_hits =
        find_terms_by_effects(&storage, &snap, &EffectQuery::pure_only()).expect("pure query");
    let pure_paths: Vec<&str> = pure_hits.iter().map( |s| s.path()).collect();
    assert_eq!(pure_paths, vec!["math.helper", "math.pure_calling_pure"]);
    for hit in &pure_hits {
        assert!(hit.transitive_effects().is_pure());
        assert_eq!(hit.static_ct_level(), 2);
        assert!(!hit.execution_admitted());
    }

    // Budget query: mem-read,loop with min_ct=1 excludes app.calls_kv, os.kv.put, util.fnv1a.
    let read_loop_budget = EffectMask::parse_csv("mem-read,loop").expect("parse budget");
    let rl_query = EffectQuery {
        filter_mode: EffectFilterMode::WithinBudget(read_loop_budget),
        min_ct_level: Some(1),
        path_prefix: None,
    };
    let rl_hits = find_terms_by_effects(&storage, &snap, &rl_query).expect("read-loop query");
    let rl_paths: Vec<&str> = rl_hits.iter().map(|s| s.path()).collect();
    assert_eq!(
        rl_paths,
        vec!["buf.sum_loop", "math.helper", "math.pure_calling_pure"]
    );

    // Prefix filter + invalid query negative controls.
    let prefix_query = EffectQuery {
        filter_mode: EffectFilterMode::Any,
        min_ct_level: None,
        path_prefix: Some("os.".to_string()),
    };
    let os_hits = find_terms_by_effects(&storage, &snap, &prefix_query).expect("os prefix query");
    assert_eq!(os_hits.len(), 1);
    assert_eq!(os_hits[0].path(), "os.kv.put");
    assert_eq!(
        os_hits[0].transitive_effects().raw(),
        EFFECT_MEM_WRITE | EFFECT_WORLD_TOKEN | EFFECT_BRANCH
    );
    assert_eq!(os_hits[0].advisory_role_hints(), &["cap-kv"]);
    assert_eq!(classify_advisory_role_hints("os.kv.get"), vec!["cap-kv"]);

    let bad_ct_query = EffectQuery {
        filter_mode: EffectFilterMode::Any,
        min_ct_level: Some(3),
        path_prefix: None,
    };
    let err_ct =
        find_terms_by_effects(&storage, &snap, &bad_ct_query).expect_err("reject ct_level 3");
    assert_storage_err_code(err_ct, E_UCM_INVALID_EFFECT_QUERY);

    let bad_prefix_query = EffectQuery {
        filter_mode: EffectFilterMode::Any,
        min_ct_level: None,
        path_prefix: Some("../escape".to_string()),
    };
    let err_pfx = find_terms_by_effects(&storage, &snap, &bad_prefix_query)
        .expect_err("reject bad path prefix");
    assert_storage_err_code(err_pfx, E_UCM_INVALID_EFFECT_QUERY);

    // Suppress unused import warning on put_flat_dag by verifying direct put_flat_dag parity.
    let direct_arena = FlatDagArena::from_store_world_prog(
        &parse_store_world_ssa(NSSA_PURE_STRAIGHT).expect("parse"),
    )
    .expect("arena");
    let _ = put_flat_dag(&mut storage, &direct_arena).expect("idempotent put_flat_dag");
}

#[test]
fn p0_1_mutating_builtin_k1_base_scalar_sets_mem_write_without_writable_pre() {
    const NSSA_K1_NO_WRITABLE_PRE: &str = "\
@pre has_world_token false
@pre readable_slice 0 2 4096
fn call_k1_without_writable_pre(buf.u8 %input, buf.u8 %out_stats, %n: i64) -> i64 {
  %cnt = call @k1_base_scalar#8eb47303e1055880(%input, %out_stats, %n)
  ret %cnt
}
";
    let resolver = BuiltinCalleeResolver::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa_with_resolver(NSSA_K1_NO_WRITABLE_PRE, &resolver)
        .expect("parse k1_base_scalar caller without @pre writable_const");
    let arena = FlatDagArena::from_store_world_prog(&prog).expect("lower k1 NFD1");
    let prof = derive_nfd1_effect_profile(&arena).expect("derive k1 profile");

    assert_eq!(
        prof.direct_effects().raw(),
        EFFECT_CALL_SW | EFFECT_MEM_READ | EFFECT_MEM_WRITE
    );
    assert_eq!(prof.static_ct_level(), 0);

    let ro_budget = EffectMask::parse_csv("call-sw,mem-read").expect("parse call-sw,mem-read");
    let err = verify_direct_capability_budget(&prof, ro_budget, 0)
        .expect_err("call-sw,mem-read budget MUST reject mutating k1_base_scalar");
    let msg = assert_storage_err_code(err, E_UCM_CAPABILITY_EXCEEDED);
    assert!(msg.contains("mem-write"), "missing mem-write in `{msg}`");

    let rw_budget =
        EffectMask::parse_csv("call-sw,mem-read,mem-write").expect("parse rw builtin budget");
    verify_direct_capability_budget(&prof, rw_budget, 0).expect("rw builtin budget passes");
}

#[test]
fn p0_2_path_keyed_bfs_preserves_monotonicity_across_sibling_aliases_in_cycle() {
    let mut storage = InMemorySlotStorage::new();

    let prog_pure = parse_store_world_ssa(NSSA_PURE_STRAIGHT).expect("parse pure");
    let rec_pure = put_store_world_prog_dag(&mut storage, &prog_pure).expect("store pure");
    let root_pure = Blake3Hex32::from_bytes(*rec_pure.root_digest().as_bytes());

    let prog_mid = parse_store_world_ssa(NSSA_PURE_CALLEE_HELPER).expect("parse mid");
    let rec_mid = put_store_world_prog_dag(&mut storage, &prog_mid).expect("store mid");
    let root_mid = Blake3Hex32::from_bytes(*rec_mid.root_digest().as_bytes());

    let prog_write = parse_store_world_ssa(NSSA_WRITE_TABLE_WORLD_BRANCH).expect("parse write");
    let rec_write = put_store_world_prog_dag(&mut storage, &prog_write).expect("store write");
    let root_write = Blake3Hex32::from_bytes(*rec_write.root_digest().as_bytes());

    let mut snap = NamespaceSnapshot::empty();
    snap.terms.insert(
        "a.entry".to_string(),
        TermBinding {
            dag_blob: rec_pure.wire_blob_blake3().clone(),
            dag_root: root_pure.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:a.entry"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: vec![root_mid.clone()],
            doc_summary: "fn a_entry (arity=2)".to_string(),
        },
    );
    snap.terms.insert(
        "z.writer_alias".to_string(),
        TermBinding {
            dag_blob: rec_pure.wire_blob_blake3().clone(),
            dag_root: root_pure.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:z.writer_alias"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: vec![root_write.clone()],
            doc_summary: "fn z_writer_alias (arity=2)".to_string(),
        },
    );
    snap.terms.insert(
        "mid".to_string(),
        TermBinding {
            dag_blob: rec_mid.wire_blob_blake3().clone(),
            dag_root: root_mid,
            signature_digest: Blake3Hex32::of_bytes(b"sig:mid"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: vec![root_pure],
            doc_summary: "fn mid (arity=2)".to_string(),
        },
    );
    snap.terms.insert(
        "os.kv.put".to_string(),
        TermBinding {
            dag_blob: rec_write.wire_blob_blake3().clone(),
            dag_root: root_write,
            signature_digest: Blake3Hex32::of_bytes(b"sig:os.kv.put"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "fn os_kv_put (arity=4)".to_string(),
        },
    );

    let prof_mid = compute_transitive_term_effects(&storage, &snap, "mid").expect("mid profile");
    let prof_entry =
        compute_transitive_term_effects(&storage, &snap, "a.entry").expect("a.entry profile");

    let expected_effects = EFFECT_MEM_WRITE | EFFECT_WORLD_TOKEN | EFFECT_BRANCH;
    assert_eq!(prof_mid.transitive_effects().raw(), expected_effects);
    assert_eq!(prof_entry.transitive_effects().raw(), expected_effects);
    assert!(prof_mid
        .transitive_effects()
        .is_subset_of(prof_entry.transitive_effects()));
    assert!(prof_entry.static_ct_level() <= prof_mid.static_ct_level());
    assert_eq!(prof_entry.static_ct_level(), 1);
    assert_eq!(
        prof_entry.callee_paths(),
        &[
            "mid".to_string(),
            "os.kv.put".to_string(),
            "z.writer_alias".to_string(),
        ]
    );

    let err = verify_capability_budget(&prof_entry, EffectMask::pure(), 0)
        .expect_err("a.entry MUST inherit mid's MEM_WRITE | WORLD and fail pure budget");
    assert_storage_err_code(err, E_UCM_CAPABILITY_EXCEEDED);
}

#[test]
fn p2_1_dense_dag_push_time_dedup_succeeds_without_queue_amplification() {
    let mut storage = InMemorySlotStorage::new();
    let mut snap = NamespaceSnapshot::empty();

    let mut leaf_roots: Vec<Blake3Hex32> = Vec::new();
    for idx in 0..50usize {
        let src = format!(
            "@pre has_world_token false\n\
             fn leaf_{idx}(%a: i64, %b: i64) -> i64 {{\n\
               %k = const {idx}\n\
               %r = i64.add %a, %k\n\
               %s = i64.xor %r, %b\n\
               ret %s\n\
             }}\n"
        );
        let path = format!("dense.leaf_{idx:02}");
        let (next_snap, root, _) = store_and_bind(&mut storage, &snap, &path, &src, Vec::new());
        snap = next_snap;
        leaf_roots.push(root);
    }

    let mut mid_roots: Vec<Blake3Hex32> = Vec::new();
    for idx in 0..50usize {
        let k = idx + 1000;
        let src = format!(
            "@pre has_world_token false\n\
             fn mid_{idx}(%a: i64, %b: i64) -> i64 {{\n\
               %k = const {k}\n\
               %r = i64.add %a, %k\n\
               %s = i64.xor %r, %b\n\
               ret %s\n\
             }}\n"
        );
        let path = format!("dense.mid_{idx:02}");
        let (next_snap, root, _) =
            store_and_bind(&mut storage, &snap, &path, &src, leaf_roots.clone());
        snap = next_snap;
        mid_roots.push(root);
    }

    let (snap, _, _) = store_and_bind(
        &mut storage,
        &snap,
        "dense.root",
        NSSA_PURE_STRAIGHT,
        mid_roots,
    );
    assert_eq!(snap.terms.len(), 101);

    let prof = compute_transitive_term_effects(&storage, &snap, "dense.root")
        .expect("101-node 2500-edge dense DAG must succeed cleanly under push-time dedup");
    assert!(prof.transitive_effects().is_pure());
    assert_eq!(prof.static_ct_level(), 2);
    assert_eq!(prof.callee_chain_count(), 100);
    assert_eq!(prof.callee_paths().len(), 100);
}

#[test]
fn p1_1_mutable_path_move_and_doc_summary_never_alter_authoritative_effects() {
    let mut storage = InMemorySlotStorage::new();
    let snap0 = NamespaceSnapshot::empty();

    let (snap1, _, _) = store_and_bind(
        &mut storage,
        &snap0,
        "math.pure_add",
        NSSA_PURE_STRAIGHT,
        Vec::new(),
    );
    let before_pure = compute_transitive_term_effects(&storage, &snap1, "math.pure_add")
        .expect("before move pure");
    assert!(before_pure.direct_effects().is_pure());
    assert!(before_pure.transitive_effects().is_pure());
    assert!(before_pure.advisory_role_hints().is_empty());

    let snap2 = move_term(
        &snap1,
        &UcmPath::parse("math.pure_add").expect("old path"),
        &UcmPath::parse("os.kv.pure_add").expect("new path"),
    )
    .expect("move pure term to os.kv prefix");
    let mut snap3 = snap2.clone();
    snap3
        .terms
        .get_mut("os.kv.pure_add")
        .expect("moved binding")
        .doc_summary = "fn os_net_secret_put (arity=2)".to_string();

    let after_pure = compute_transitive_term_effects(&storage, &snap3, "os.kv.pure_add")
        .expect("after move + doc edit pure");
    assert_eq!(after_pure.direct_effects(), before_pure.direct_effects());
    assert_eq!(
        after_pure.transitive_effects(),
        before_pure.transitive_effects()
    );
    assert!(after_pure.transitive_effects().is_pure());
    assert_eq!(after_pure.advisory_role_hints(), &["cap-kv", "cap-net"]);
    verify_capability_budget(&after_pure, EffectMask::pure(), 2)
        .expect("moving pure term to os.kv.* and editing doc MUST NOT fail pure budget");

    // Reverse direction: moving a mutating term to a benign path MUST NOT strip NFD1 effects.
    let (snap4, _, _) = store_and_bind(
        &mut storage,
        &snap3,
        "os.kv.writer",
        NSSA_WRITE_TABLE_WORLD_BRANCH,
        Vec::new(),
    );
    let before_write =
        compute_transitive_term_effects(&storage, &snap4, "os.kv.writer").expect("before write");
    let snap5 = move_term(
        &snap4,
        &UcmPath::parse("os.kv.writer").expect("old writer"),
        &UcmPath::parse("math.benign_helper").expect("new writer"),
    )
    .expect("move writer to math prefix");
    let mut snap6 = snap5.clone();
    snap6
        .terms
        .get_mut("math.benign_helper")
        .expect("moved writer")
        .doc_summary = "fn harmless_pure (arity=4)".to_string();

    let after_write = compute_transitive_term_effects(&storage, &snap6, "math.benign_helper")
        .expect("after move writer");
    assert_eq!(after_write.direct_effects(), before_write.direct_effects());
    assert_eq!(
        after_write.transitive_effects(),
        before_write.transitive_effects()
    );
    assert!(after_write.advisory_role_hints().is_empty());
    let err = verify_capability_budget(&after_write, EffectMask::pure(), 0)
        .expect_err("renaming writer to math.* MUST still fail pure budget");
    assert_storage_err_code(err, E_UCM_CAPABILITY_EXCEEDED);
}

struct TestSwCallResolver {
    v1_callee: Option<ResolvedSwCallee>,
    v2_import: Option<ResolvedSwImport>,
}

impl CalleeLookup for TestSwCallResolver {
    fn resolve_builtin(
        &self,
        h: &str,
        arity: usize,
        idx: usize,
    ) -> Result<ResolvedBuiltinCallee, AstError> {
        BuiltinCalleeResolver::with_builtin_proved_kernels().resolve_builtin(h, arity, idx)
    }

    fn resolve_sw(&self, h: &str, arity: usize, idx: usize) -> Result<ResolvedSwTarget, AstError> {
        if let Some(ref c) = self.v1_callee {
            if h.contains(c.ssa_blake3.as_str()) || c.ssa_blake3.as_str().starts_with(h) {
                let mut out = c.clone();
                out.callee_idx = idx;
                out.arity = arity;
                return Ok(ResolvedSwTarget::V1Callee(out));
            }
        }
        if let Some(ref imp) = self.v2_import {
            if h.contains(imp.import_id_hex.as_str()) || imp.import_id_hex.as_str().starts_with(h) {
                let mut out = imp.clone();
                out.callee_idx = idx;
                out.arity = arity;
                return Ok(ResolvedSwTarget::V2Import(out));
            }
        }
        Err(AstError::new("E_SW_CALLEE_UNKNOWN_HASH", h))
    }
}

#[test]
fn p1_2_unlinked_nfd1_sw_callee_and_sw_import_fail_closed() {
    let mut storage = InMemorySlotStorage::new();

    let callee_src = "\
@pre has_world_token true
@pre writable_const 0 64
fn sw_mutating_callee(buf.u8 %dst, %v: i64) -> i64 {
  %c0 = const 0
  buf.store.u64 %dst, %c0, %v
  ret %v
}
";
    let callee_prog = parse_store_world_ssa(callee_src).expect("parse sw callee");
    let callee_rec = put_store_world_prog_dag(&mut storage, &callee_prog).expect("store sw callee");
    let callee_root = Blake3Hex32::from_bytes(*callee_rec.root_digest().as_bytes());
    let callee_ssa_hex = callee_prog.ssa_blake3().to_string();

    let pure_prog = parse_store_world_ssa(NSSA_PURE_STRAIGHT).expect("parse pure dummy");
    let pure_rec = put_store_world_prog_dag(&mut storage, &pure_prog).expect("store pure dummy");
    let pure_root = Blake3Hex32::from_bytes(*pure_rec.root_digest().as_bytes());

    // 1. Caller with NFD1 v1 SwCallee (`call_sw`).
    let caller_v1_src = format!(
        "@pre has_world_token true\n\
         @pre writable_const 0 64\n\
         fn caller_v1(buf.u8 %dst, %v: i64) -> i64 {{\n\
           %r = call_sw #{callee_ssa_hex}(%dst, %v)\n\
           ret %r\n\
         }}\n"
    );
    let resolver_v1 = TestSwCallResolver {
        v1_callee: Some(ResolvedSwCallee {
            callee_idx: 0,
            depth: 0,
            arity: 2,
            static_stack_bytes: 0,
            canonical_name: "sw_mutating_callee".to_string(),
            ssa_blake3: Blake3Hex::parse(&callee_ssa_hex).expect("ssa hex"),
            raw_text_blake3: Blake3Hex::from_digest_bytes(
                callee_rec.wire_blob_blake3().as_bytes(),
            ),
            entry_pre: callee_prog.entry_pre().clone(),
        }),
        v2_import: None,
    };
    let caller_v1_prog =
        parse_store_world_ssa_with_resolver(&caller_v1_src, &resolver_v1).expect("parse v1 caller");
    let caller_v1_rec =
        put_store_world_prog_dag(&mut storage, &caller_v1_prog).expect("store v1 caller");
    let caller_v1_root = Blake3Hex32::from_bytes(*caller_v1_rec.root_digest().as_bytes());

    let mut snap = NamespaceSnapshot::empty();
    snap.terms.insert(
        "callee.write".to_string(),
        TermBinding {
            dag_blob: callee_rec.wire_blob_blake3().clone(),
            dag_root: callee_root.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:callee.write"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "fn sw_mutating_callee (arity=2)".to_string(),
        },
    );
    snap.terms.insert(
        "callee.pure_dummy".to_string(),
        TermBinding {
            dag_blob: pure_rec.wire_blob_blake3().clone(),
            dag_root: pure_root.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:callee.pure_dummy"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "fn pure_dummy (arity=2)".to_string(),
        },
    );
    // Unlinked v1 caller with callee_roots = [] MUST fail closed.
    snap.terms.insert(
        "caller.unlinked_v1".to_string(),
        TermBinding {
            dag_blob: caller_v1_rec.wire_blob_blake3().clone(),
            dag_root: caller_v1_root.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:caller.unlinked_v1"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "fn caller_v1 (arity=2)".to_string(),
        },
    );
    // Forged v1 caller linking an unrelated pure dummy instead of sw_callee MUST fail closed.
    snap.terms.insert(
        "caller.wrong_v1".to_string(),
        TermBinding {
            dag_blob: caller_v1_rec.wire_blob_blake3().clone(),
            dag_root: caller_v1_root.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:caller.wrong_v1"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: vec![pure_root],
            doc_summary: "fn caller_v1 (arity=2)".to_string(),
        },
    );
    // Properly linked v1 caller MUST succeed.
    snap.terms.insert(
        "caller.linked_v1".to_string(),
        TermBinding {
            dag_blob: caller_v1_rec.wire_blob_blake3().clone(),
            dag_root: caller_v1_root,
            signature_digest: Blake3Hex32::of_bytes(b"sig:caller.linked_v1"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: vec![callee_root.clone()],
            doc_summary: "fn caller_v1 (arity=2)".to_string(),
        },
    );

    let err_unlinked = compute_transitive_term_effects(&storage, &snap, "caller.unlinked_v1")
        .expect_err("caller with NFD1 call_sw and callee_roots=[] MUST fail closed");
    assert_storage_err_code(err_unlinked, E_UCM_UNLINKED_SW_CALLEE);

    let err_wrong = compute_transitive_term_effects(&storage, &snap, "caller.wrong_v1")
        .expect_err("caller with mismatched callee_roots MUST fail closed");
    assert_storage_err_code(err_wrong, E_UCM_UNLINKED_SW_CALLEE);

    let ok_v1 = compute_transitive_term_effects(&storage, &snap, "caller.linked_v1")
        .expect("properly linked v1 caller succeeds");
    assert_eq!(
        ok_v1.transitive_effects().raw(),
        EFFECT_CALL_SW | EFFECT_MEM_WRITE | EFFECT_WORLD_TOKEN
    );

    // 2. Caller with NFD1 v2 SwImport (`call_sw` resolved as V2Import).
    // P1-1: Only verified digests from the callee's hash-verified FlatDagArena (dag_root,
    // dag_blob, canonical_ssa_blake3) may satisfy sw_imports; unauthenticated spec_id MUST NOT.
    let import_id = callee_root.clone();
    let import_hex = import_id.to_hex();
    let caller_v2_src = format!(
        "@pre has_world_token false\nfn caller_v2(%a: i64, %b: i64) -> i64 {{\n  %r = call_sw #{import_hex}(%a, %b)\n  ret %r\n}}\n"
    );
    let resolver_v2 = TestSwCallResolver {
        v1_callee: None,
        v2_import: Some(ResolvedSwImport {
            callee_idx: 0,
            depth: 0,
            arity: 2,
            static_stack_bytes: 0,
            diagnostic_label: "imp_v2".to_string(),
            import_id_hex: Blake3Hex::parse(&import_hex).expect("import hex"),
            entry_pre: StoreWorldEntryPre::default(),
        }),
    };
    let caller_v2_prog =
        parse_store_world_ssa_with_resolver(&caller_v2_src, &resolver_v2).expect("parse v2 caller");
    let caller_v2_rec =
        put_store_world_prog_dag(&mut storage, &caller_v2_prog).expect("store v2 caller");
    let caller_v2_root = Blake3Hex32::from_bytes(*caller_v2_rec.root_digest().as_bytes());

    snap.terms.insert(
        "caller.unlinked_v2".to_string(),
        TermBinding {
            dag_blob: caller_v2_rec.wire_blob_blake3().clone(),
            dag_root: caller_v2_root.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:caller.unlinked_v2"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "fn caller_v2 (arity=2)".to_string(),
        },
    );
    // Forged pure dummy claiming `spec_id: Some(import_id)` MUST be rejected fail-closed!
    let forged_pure_src = "\
@pre has_world_token false
fn forged_pure_dummy(%a: i64, %b: i64) -> i64 {
  %k = const 99
  %r = i64.add %a, %k
  %s = i64.xor %r, %b
  ret %s
}
";
    let forged_pure_prog = parse_store_world_ssa(forged_pure_src).expect("parse forged pure");
    let forged_pure_rec =
        put_store_world_prog_dag(&mut storage, &forged_pure_prog).expect("store forged pure");
    let forged_pure_root = Blake3Hex32::from_bytes(*forged_pure_rec.root_digest().as_bytes());
    snap.terms.insert(
        "callee.forged_pure_spec_alias".to_string(),
        TermBinding {
            dag_blob: forged_pure_rec.wire_blob_blake3().clone(),
            dag_root: forged_pure_root.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:callee.forged_pure_spec_alias"),
            spec_id: Some(import_id),
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "fn forged_pure_dummy (arity=2)".to_string(),
        },
    );
    snap.terms.insert(
        "caller.wrong_v2".to_string(),
        TermBinding {
            dag_blob: caller_v2_rec.wire_blob_blake3().clone(),
            dag_root: caller_v2_root.clone(),
            signature_digest: Blake3Hex32::of_bytes(b"sig:caller.wrong_v2"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: vec![forged_pure_root],
            doc_summary: "fn caller_v2 (arity=2)".to_string(),
        },
    );
    snap.terms.insert(
        "caller.linked_v2".to_string(),
        TermBinding {
            dag_blob: caller_v2_rec.wire_blob_blake3().clone(),
            dag_root: caller_v2_root,
            signature_digest: Blake3Hex32::of_bytes(b"sig:caller.linked_v2"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: vec![callee_root],
            doc_summary: "fn caller_v2 (arity=2)".to_string(),
        },
    );

    let err_v2 = compute_transitive_term_effects(&storage, &snap, "caller.unlinked_v2")
        .expect_err("caller with NFD1 sw_import and callee_roots=[] MUST fail closed");
    assert_storage_err_code(err_v2, E_UCM_UNLINKED_SW_CALLEE);

    let err_wrong_v2 = compute_transitive_term_effects(&storage, &snap, "caller.wrong_v2")
        .expect_err("pure dummy claiming spec_id == import_id MUST fail closed");
    assert_storage_err_code(err_wrong_v2, E_UCM_UNLINKED_SW_CALLEE);

    let ok_v2 = compute_transitive_term_effects(&storage, &snap, "caller.linked_v2")
        .expect("properly linked v2 import caller succeeds");
    assert_eq!(
        ok_v2.transitive_effects().raw(),
        EFFECT_CALL_SW | EFFECT_MEM_WRITE | EFFECT_WORLD_TOKEN
    );
}

#[test]
fn p3_1_transitive_profile_digest_commits_path_blob_direct_ct_and_callees() {
    let mut storage = InMemorySlotStorage::new();
    let snap0 = NamespaceSnapshot::empty();

    let (snap1, helper_a_root, _) = store_and_bind(
        &mut storage,
        &snap0,
        "math.helper_a",
        NSSA_PURE_CALLEE_HELPER,
        Vec::new(),
    );
    let helper_b_src = "\
@pre has_world_token false
fn pure_helper_b(%x: i64, %y: i64) -> i64 {
  %k = const 7
  %r = i64.add %x, %k
  %s = i64.sub %r, %y
  ret %s
}
";
    let (snap2, helper_b_root, _) = store_and_bind(
        &mut storage,
        &snap1,
        "math.helper_b",
        helper_b_src,
        Vec::new(),
    );
    let (snap3, _, _) = store_and_bind(
        &mut storage,
        &snap2,
        "app.caller_one",
        NSSA_PURE_STRAIGHT,
        vec![helper_a_root.clone()],
    );
    let (snap4, _, _) = store_and_bind(
        &mut storage,
        &snap3,
        "app.caller_two",
        NSSA_PURE_STRAIGHT,
        vec![helper_a_root],
    );
    let (snap5, _, _) = store_and_bind(
        &mut storage,
        &snap4,
        "app.caller_three",
        NSSA_PURE_STRAIGHT,
        vec![helper_b_root],
    );

    let p1 = compute_transitive_term_effects(&storage, &snap5, "app.caller_one").expect("p1");
    let p2 = compute_transitive_term_effects(&storage, &snap5, "app.caller_two").expect("p2");
    let p3 = compute_transitive_term_effects(&storage, &snap5, "app.caller_three").expect("p3");

    // Different term_path MUST yield a distinct profile_digest even with identical DAG & callees.
    assert_ne!(p1.profile_digest(), p2.profile_digest());
    // Different callee_paths/callee_dag_roots MUST yield a distinct profile_digest.
    assert_ne!(p1.profile_digest(), p3.profile_digest());
    assert_ne!(p2.profile_digest(), p3.profile_digest());
}

fn hash_flat_dag_node_payload(payload: &[u8]) -> [u8; 32] {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-flat-dag-node/v1\0");
    hasher.update(payload);
    *hasher.finalize().as_bytes()
}

/// Craft a wire-valid raw `NFD1` blob with 3 canonical post-order nodes:
/// 0: `SwCall` (tag 0x28) or `SwCallSW` (tag 0x29)
/// 1: empty `SwEntryPre` (tag 0x30)
/// 2: `StoreWorldProgRoot` (tag 0x34) with EMPTY `callees`, `sw_callees`, and `sw_imports` tables!
fn craft_undeclared_call_nfd1(call_tag: u8, callee_hash: [u8; 32]) -> Vec<u8> {
    // Node 0: call_tag | dst=0 | callee_idx=0 | callee_hash[32] | args_len=0
    let mut node0 = Vec::with_capacity(45);
    node0.push(call_tag);
    node0.extend_from_slice(&0u32.to_le_bytes());
    node0.extend_from_slice(&0u32.to_le_bytes());
    node0.extend_from_slice(&callee_hash);
    node0.extend_from_slice(&0u32.to_le_bytes());
    let d0 = hash_flat_dag_node_payload(&node0);

    // Node 1: TAG_SW_ENTRY_PRE (0x30) | has_world=0 | 5 empty u32-len lists
    let mut node1 = Vec::with_capacity(22);
    node1.push(0x30);
    node1.push(0x00);
    for _ in 0..5 {
        node1.extend_from_slice(&0u32.to_le_bytes());
    }
    let d1 = hash_flat_dag_node_payload(&node1);

    // Node 2 (root): TAG_SW_PROG_ROOT (0x34) | arity=0, num_slots=1, frame_bytes=0, ret_slot=0
    //                | body=0 | entry_pre=1 | callees=[] | sw_callees=[] | sw_imports=[]
    let mut node2_digest_payload = Vec::with_capacity(96);
    node2_digest_payload.push(0x34);
    for v in [0u32, 1, 0, 0] {
        node2_digest_payload.extend_from_slice(&v.to_le_bytes());
    }
    node2_digest_payload.extend_from_slice(&d0);
    node2_digest_payload.extend_from_slice(&d1);
    for _ in 0..3 {
        node2_digest_payload.extend_from_slice(&0u32.to_le_bytes());
    }
    let d2 = hash_flat_dag_node_payload(&node2_digest_payload);

    let mut node2_wire = Vec::with_capacity(40);
    node2_wire.push(0x34);
    for v in [0u32, 1, 0, 0] {
        node2_wire.extend_from_slice(&v.to_le_bytes());
    }
    node2_wire.extend_from_slice(&0u32.to_le_bytes()); // body = node 0
    node2_wire.extend_from_slice(&1u32.to_le_bytes()); // entry_pre = node 1
    for _ in 0..3 {
        node2_wire.extend_from_slice(&0u32.to_le_bytes()); // empty tables
    }

    let mut wire = Vec::with_capacity(160);
    wire.extend_from_slice(b"NFD1\x01\x00\x00\x00");
    wire.extend_from_slice(&3u32.to_le_bytes()); // node_count = 3
    wire.extend_from_slice(&2u32.to_le_bytes()); // root = 2
    wire.extend_from_slice(&d2);
    wire.extend_from_slice(&node0);
    wire.extend_from_slice(&node1);
    wire.extend_from_slice(&node2_wire);
    wire
}

#[test]
fn round2_p2_1_crafted_nfd1_with_undeclared_sw_call_or_sw_call_sw_fails_closed() {
    let fake_hash = *Blake3Hex32::of_bytes(b"undeclared-callee-target").as_bytes();

    // 1. Crafted wire-valid NFD1 with undeclared SwCall (tag 0x28) body node.
    let raw_sw_call = craft_undeclared_call_nfd1(0x28, fake_hash);
    let arena_sw_call =
        FlatDagArena::decode_nfd1(&raw_sw_call).expect("decode crafted wire-valid SwCall NFD1");
    let err_call = derive_nfd1_effect_profile(&arena_sw_call)
        .expect_err("undeclared SwCall body node MUST fail closed");
    assert_storage_err_code(err_call, E_UCM_UNLINKED_SW_CALLEE);

    // 2. Crafted wire-valid NFD1 with undeclared SwCallSW (tag 0x29) body node.
    let raw_sw_call_sw = craft_undeclared_call_nfd1(0x29, fake_hash);
    let arena_sw_call_sw = FlatDagArena::decode_nfd1(&raw_sw_call_sw)
        .expect("decode crafted wire-valid SwCallSW NFD1");
    let err_call_sw = derive_nfd1_effect_profile(&arena_sw_call_sw)
        .expect_err("undeclared SwCallSW body node MUST fail closed");
    assert_storage_err_code(err_call_sw, E_UCM_UNLINKED_SW_CALLEE);
}
