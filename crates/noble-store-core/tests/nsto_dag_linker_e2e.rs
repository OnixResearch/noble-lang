#![forbid(unsafe_code)]
//! End-to-end tests for multi-module Store-Native `.npkg` v3 CAS DAG linking (`r[NLINK-DAG-01]`),
//! refinement subtyping certificate edges (`r[NLINK-SUBTYPE-01]`), and fail-closed
//! cycle / missing-dep / resource-overflow / self-eviction / retired-`.nsto` controls (`r[NLINK-SAFETY-01]`).

use std::collections::BTreeSet;
use std::sync::OnceLock;

use noble_store_core::nsto_dag_linker::{
    link_nsto_dag, NstoDagLinkErrorKind, NstoDagLinkPolicy, NstoModuleUnit, NstoResourceBudget,
    CALLER_ADMITTED_UNDER_TIGHTER_CALLEE, E_NSTO_ABI_ID_MISMATCH, E_NSTO_CYCLE_DETECTED,
    E_NSTO_HOTSWAP_DEP_EVICTED, E_NSTO_HOTSWAP_INSN_WIDENED, E_NSTO_INSN_BOUND_OVERFLOW,
    E_NSTO_MISSING_DEPENDENCY, E_NSTO_RESOURCE_LIMIT_EXCEEDED,
};
use noble_store_core::nsto_subtype_edges::{
    parse_canonical_refined_type, NstoSubtypeEdgeCatalog, VerifiedNstoSubtypeEdge,
    VerifiedNstoUpgradeCert,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::store_linked::{
    compute_store_cas_code_blake3, decode_ndep_table, encode_ndep_table, StoreCasNode,
    StoreDagErrorKind, StoreDepRecord, E_SECONDARY_CONTAINER_FORBIDDEN,
};
use noble_verify_ext::vcgen_refine_pipeline::refinements::{
    RefinePrimType, RefinementCalleeContract, E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
};
use noble_verify_ext::{
    build_npkg_v3_bytes, encode_delta_from_text_export, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

fn tag_id(label: &str) -> [u8; 32] {
    *blake3::hash(label.as_bytes()).as_bytes()
}

fn minimal_nld1_bytes() -> &'static [u8] {
    static NLD1: OnceLock<Vec<u8>> = OnceLock::new();
    NLD1.get_or_init(|| {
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
        .expect("checkpoint");
        let base_decls: BTreeSet<String> = ["NobleBaseId".to_string()].into_iter().collect();
        let full = format!(
            "{base_ndjson}{{\"in\":10,\"str\":{{\"pre\":0,\"str\":\"DagNodeThm\"}}}}\n\
             {{\"ie\":7,\"const\":{{\"name\":1,\"us\":[]}}}}\n\
             {{\"thm\":{{\"levelParams\":[],\"name\":10,\"type\":4,\"value\":7}}}}\n"
        );
        encode_delta_from_text_export(&full, &base_decls, checkpoint.closure_blake3())
            .expect("encode minimal NLD1")
    })
}

fn build_unit(
    name: &str,
    spec_id: [u8; 32],
    contract_id: [u8; 32],
    abi_id: [u8; 32],
    deps: &[([u8; 32], [u8; 32])],
    body: Vec<u8>,
    stack_bound_bytes: u32,
    cap_mask: u64,
    local_insn_bound: u64,
    callee_contract: Option<RefinementCalleeContract>,
) -> NstoModuleUnit {
    let dep_recs: Vec<StoreDepRecord> = deps
        .iter()
        .map(|&(dep_artifact_blake3, dep_abi_id)| StoreDepRecord {
            dep_artifact_blake3,
            dep_abi_id,
        })
        .collect();
    // Roundtrip `NDEP\x01\x00\x00\x00` wire table through Verus `parse_npkg_v3_dep_table_header`.
    let ndep_wire = encode_ndep_table(&dep_recs).expect("encode NDEP");
    let decoded_deps = decode_ndep_table(&ndep_wire).expect("decode NDEP");
    assert_eq!(decoded_deps, dep_recs);

    let sym_len = u32::try_from(body.len()).expect("body fits u32");
    let syms = [NpkgV3BuildSymbol {
        name,
        exec_offset: 0,
        size_bytes: sym_len,
        stack_bound_bytes,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id,
        target_root: "DagNodeThm",
        nld1_bytes: minimal_nld1_bytes(),
    }];
    let meta = format!("{{\"module\":\"{name}\",\"deps\":{}}}", dep_recs.len());
    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id,
        contract_id,
        abi_id,
        metadata_bytes: meta.as_bytes(),
        exec_text_bytes: &body,
        payload_bytes: &body,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build canonical .npkg v3");
    let cas_node =
        StoreCasNode::from_npkg_v3_structural_unadmitted(&npkg_bytes, dep_recs, &[cap_mask])
            .expect("parse Store-Native .npkg v3 CAS node");
    NstoModuleUnit {
        module_name: name.to_string(),
        spec_id,
        contract_id,
        abi_id,
        local_insn_bound,
        cas_node,
        callee_contract,
    }
}

/// Verifies the slot base address, trampoline resolution, and zero-repack `code_blake3` digest.
fn verify_cas_slot_binding(
    dag: &noble_store_core::nsto_dag_linker::LinkedNstoDag,
    dep_slot_index: usize,
    entry_slot_index: u32,
    expected_body: &[u8],
) {
    let slot = dag.base_table().slot(dep_slot_index).expect("slot exists");
    let tramp_addr = dag
        .resolve_trampoline_addr(dep_slot_index, entry_slot_index)
        .expect("resolve trampoline addr");
    assert_eq!(
        tramp_addr,
        slot.base_addr() + u64::from(entry_slot_index) * 8,
        "resolved slot address must match base_addr + slot * 8"
    );
    assert_eq!(
        slot.node().code_blake3(),
        compute_store_cas_code_blake3(expected_body),
        "Store-Native CAS node must preserve exact zero-repack code bytes digest"
    );
}

#[test]
fn nlink_case_01_four_module_diamond_dag_links_resolves_and_hotswaps_tighter_callee() {
    // 4-module diamond DAG: top -> {left, right} -> leaf
    let leaf_body = vec![0x48, 0x8D, 0x47, 0x03, 0xC3]; // lea rax, [rdi + 3]; ret
    let left_body = vec![0x48, 0x8D, 0x47, 0x0A, 0xC3]; // lea rax, [rdi + 10]; ret
    let right_body = vec![0x48, 0x8D, 0x04, 0x3F, 0xC3]; // lea rax, [rdi + rdi]; ret
    let top_body = vec![0x48, 0x8D, 0x04, 0x37, 0xC3]; // lea rax, [rdi + rsi]; ret

    let leaf_spec = tag_id("spec:diamond:leaf");
    let leaf_cid = tag_id("contract:diamond:leaf");
    let leaf_abi = tag_id("abi:diamond:leaf");
    let leaf = build_unit(
        "leaf",
        leaf_spec,
        leaf_cid,
        leaf_abi,
        &[],
        leaf_body.clone(),
        64,
        0x03,
        12,
        None,
    );
    let leaf_b3 = leaf.cas_node.artifact_blake3();

    let left_spec = tag_id("spec:diamond:left");
    let left_cid = tag_id("contract:diamond:left");
    let left_abi = tag_id("abi:diamond:left");
    let left = build_unit(
        "left",
        left_spec,
        left_cid,
        left_abi,
        &[(leaf_b3, leaf_abi)],
        left_body.clone(),
        128,
        0x03,
        25,
        None,
    );
    let left_b3 = left.cas_node.artifact_blake3();

    let right_spec = tag_id("spec:diamond:right");
    let right_cid = tag_id("contract:diamond:right");
    let right_abi = tag_id("abi:diamond:right");
    let right = build_unit(
        "right",
        right_spec,
        right_cid,
        right_abi,
        &[(leaf_b3, leaf_abi)],
        right_body.clone(),
        96,
        0x03,
        30,
        None,
    );
    let right_b3 = right.cas_node.artifact_blake3();

    let top_spec = tag_id("spec:diamond:top");
    let top_cid = tag_id("contract:diamond:top");
    let top_abi = tag_id("abi:diamond:top");
    let top = build_unit(
        "top",
        top_spec,
        top_cid,
        top_abi,
        &[(left_b3, left_abi), (right_b3, right_abi)],
        top_body.clone(),
        48,
        0x03,
        40,
        None,
    );

    // Submit in scrambled order (top first, leaf last) to prove Verus topological sort!
    let policy = NstoDagLinkPolicy {
        expected_isa: Some(NpkgCoreIsaProfile::X86_64Baseline),
        base_addr_start: 0x2000_0000,
        budget: NstoResourceBudget {
            max_inclusive_stack_bytes: 1024,
            max_inclusive_insn_bound: 1000,
        },
    };
    let mut dag = link_nsto_dag(&[top, right, left, leaf], &policy)
        .expect("4-module diamond DAG must link cleanly");

    assert_eq!(dag.slots().len(), 4);
    let s_leaf = dag.slot_by_name("leaf").expect("leaf slot");
    let s_left = dag.slot_by_name("left").expect("left slot");
    let s_right = dag.slot_by_name("right").expect("right slot");
    let s_top = dag.slot_by_name("top").expect("top slot");

    assert!(s_leaf.topological_order_index() < s_left.topological_order_index());
    assert!(s_leaf.topological_order_index() < s_right.topological_order_index());
    assert!(s_left.topological_order_index() < s_top.topological_order_index());
    assert!(s_right.topological_order_index() < s_top.topological_order_index());

    assert_eq!(s_leaf.inclusive_stack_bytes(), 64);
    assert_eq!(s_leaf.inclusive_insn_bound(), 12);
    assert_eq!(s_left.inclusive_stack_bytes(), 192);
    assert_eq!(s_left.inclusive_insn_bound(), 37);
    assert_eq!(s_right.inclusive_stack_bytes(), 160);
    assert_eq!(s_right.inclusive_insn_bound(), 42);
    assert_eq!(s_top.inclusive_stack_bytes(), 240);
    assert_eq!(s_top.inclusive_insn_bound(), 119);

    verify_cas_slot_binding(&dag, s_leaf.dep_slot_index(), 0, &leaf_body);
    verify_cas_slot_binding(&dag, s_left.dep_slot_index(), 0, &left_body);
    verify_cas_slot_binding(&dag, s_right.dep_slot_index(), 0, &right_body);
    verify_cas_slot_binding(&dag, s_top.dep_slot_index(), 0, &top_body);

    let leaf_slot_idx = s_leaf.dep_slot_index();
    let left_slot_idx = s_left.dep_slot_index();
    let right_slot_idx = s_right.dep_slot_index();
    let leaf_v2_body = vec![0x48, 0x83, 0xC7, 0x03, 0x48, 0x89, 0xF8, 0xC3];
    let leaf_v2 = build_unit(
        "leaf",
        leaf_spec,
        leaf_cid,
        leaf_abi,
        &[],
        leaf_v2_body.clone(),
        32,
        0x01,
        8,
        None,
    );
    let receipt = dag
        .hot_swap_tighter_callee(leaf_slot_idx, &leaf_v2)
        .expect("tighter leaf hot-swap must succeed zero-reproof");
    assert_eq!(receipt.new_generation(), 2);
    assert_eq!(receipt.early_cutoff(), CALLER_ADMITTED_UNDER_TIGHTER_CALLEE);
    assert!(receipt.preserved_caller_slots().contains(&left_slot_idx));
    assert!(receipt.preserved_caller_slots().contains(&right_slot_idx));
    assert_ne!(receipt.old_base_addr(), receipt.new_base_addr());

    assert_eq!(dag.slot_by_name("leaf").expect("leaf").inclusive_stack_bytes(), 32);
    assert_eq!(dag.slot_by_name("left").expect("left").inclusive_stack_bytes(), 160);
    assert_eq!(dag.slot_by_name("right").expect("right").inclusive_stack_bytes(), 128);
    assert_eq!(dag.slot_by_name("top").expect("top").inclusive_stack_bytes(), 208);
    assert_eq!(dag.slot_by_name("top").expect("top").inclusive_insn_bound(), 111);
    verify_cas_slot_binding(&dag, leaf_slot_idx, 0, &leaf_v2_body);
}

#[test]
fn nlink_case_02b_diamond_zero_reproof_refinement_subtyping_hotswap_and_weakened_denial() {
    let in_c = parse_canonical_refined_type(RefinePrimType::U64, "self <= 1024").expect("in_c");
    let out_c = parse_canonical_refined_type(RefinePrimType::U64, "self <= 4096").expect("out_c");
    let contract_c = RefinementCalleeContract {
        param_types: vec![in_c.clone()],
        return_type: out_c.clone(),
        max_stack_bytes: 128,
        max_insn_bound: 50,
    };
    let cid_c = contract_c.canonical_contract_id().expect("cid_c");
    let spec_c = tag_id("spec:subtype:callee");
    let abi_c = tag_id("abi:subtype:callee:v1");

    let callee_v1 = build_unit(
        "callee",
        spec_c,
        cid_c,
        abi_c,
        &[],
        vec![0x48, 0x89, 0xF8, 0xC3],
        128,
        0x03,
        50,
        Some(contract_c.clone()),
    );
    let callee_v1_b3 = callee_v1.cas_node.artifact_blake3();

    let caller = build_unit(
        "caller",
        tag_id("spec:subtype:caller"),
        tag_id("contract:subtype:caller"),
        tag_id("abi:subtype:caller"),
        &[(callee_v1_b3, abi_c)],
        vec![0x48, 0x8D, 0x47, 0x01, 0xC3],
        64,
        0x03,
        20,
        None,
    );

    let policy = NstoDagLinkPolicy {
        expected_isa: Some(NpkgCoreIsaProfile::X86_64Baseline),
        base_addr_start: 0x3000_0000,
        budget: NstoResourceBudget {
            max_inclusive_stack_bytes: 512,
            max_inclusive_insn_bound: 500,
        },
    };
    let mut dag = link_nsto_dag(&[caller, callee_v1], &policy).expect("link caller -> callee");
    let callee_slot = dag.slot_by_name("callee").expect("callee").dep_slot_index();

    let in_c_prime =
        parse_canonical_refined_type(RefinePrimType::U64, "self <= 4096").expect("in_c'");
    let out_c_prime =
        parse_canonical_refined_type(RefinePrimType::U64, "self <= 1024").expect("out_c'");
    let contract_c_prime = RefinementCalleeContract {
        param_types: vec![in_c_prime.clone()],
        return_type: out_c_prime.clone(),
        max_stack_bytes: 64,
        max_insn_bound: 30,
    };
    let cid_c_prime = contract_c_prime.canonical_contract_id().expect("cid_c'");
    let abi_c_prime = tag_id("abi:subtype:callee:v2");

    let mut catalog = NstoSubtypeEdgeCatalog::new();
    let in_edge = catalog
        .prove_and_insert_edge(&in_c, &in_c_prime)
        .expect("in_C <: in_C'");
    let out_edge = catalog
        .prove_and_insert_edge(&out_c_prime, &out_c)
        .expect("out_C' <: out_C");
    assert_eq!(in_edge.sub_type_id(), in_c.refine_type_id());
    assert_eq!(out_edge.sup_type_id(), out_c.refine_type_id());

    let edge_wire = in_edge.encode_wire_json().expect("encode edge");
    let edge_reverified =
        VerifiedNstoSubtypeEdge::decode_and_verify_json(&edge_wire).expect("decode edge");
    assert_eq!(edge_reverified.edge_digest_blake3(), in_edge.edge_digest_blake3());

    let callee_v2 = build_unit(
        "callee",
        spec_c,
        cid_c_prime,
        abi_c_prime,
        &[],
        vec![0x48, 0x89, 0xF8, 0x90, 0xC3],
        64,
        0x01,
        30,
        Some(contract_c_prime.clone()),
    );

    let swap_receipt = dag
        .hot_swap_with_refinement_subtyping(callee_slot, &callee_v2, &catalog)
        .expect("zero-reproof refinement-subtyping hot-swap C -> C' must succeed");
    assert_eq!(swap_receipt.new_generation(), 2);
    assert_eq!(
        swap_receipt.early_cutoff(),
        CALLER_ADMITTED_UNDER_TIGHTER_CALLEE
    );
    assert!(swap_receipt.upgrade_cert_blake3().is_some());
    assert_eq!(dag.slot_by_name("caller").expect("caller").inclusive_stack_bytes(), 128);
    assert_eq!(dag.slot_by_name("caller").expect("caller").inclusive_insn_bound(), 50);

    let digest_before = *dag.dag_digest_blake3();
    let out_weak =
        parse_canonical_refined_type(RefinePrimType::U64, "self <= 8192").expect("out_weak");
    let contract_weak = RefinementCalleeContract {
        param_types: vec![in_c_prime],
        return_type: out_weak,
        max_stack_bytes: 64,
        max_insn_bound: 30,
    };
    let cid_weak = contract_weak.canonical_contract_id().expect("cid_weak");
    let callee_weak = build_unit(
        "callee",
        spec_c,
        cid_weak,
        tag_id("abi:subtype:callee:v3-weak"),
        &[],
        vec![0x48, 0x31, 0xC0, 0xC3],
        64,
        0x01,
        30,
        Some(contract_weak.clone()),
    );

    let err = dag
        .hot_swap_with_refinement_subtyping(callee_slot, &callee_weak, &catalog)
        .expect_err("weakened output refinement C'' MUST fail closed");
    assert_eq!(err.code, E_NSTO_SUBTYPE_VARIANCE_VIOLATION);
    assert_eq!(*dag.dag_digest_blake3(), digest_before);
    assert_eq!(dag.slot(callee_slot).expect("callee").generation(), 2);

    let err_cert = VerifiedNstoUpgradeCert::prove(&contract_c_prime, &contract_weak)
        .expect_err("direct cert prove must reject weakened output");
    assert_eq!(err_cert.code, E_NSTO_SUBTYPE_VARIANCE_VIOLATION);
}

#[test]
fn nlink_case_03_fail_closed_cycles_missing_dep_overflow_self_eviction_and_loosened_bounds() {
    let policy = NstoDagLinkPolicy {
        expected_isa: Some(NpkgCoreIsaProfile::X86_64Baseline),
        base_addr_start: 0x4000_0000,
        budget: NstoResourceBudget {
            max_inclusive_stack_bytes: 512,
            max_inclusive_insn_bound: 500,
        },
    };

    // 0. Retired secondary `.nsto` / `.unpkg` / legacy `.npkg` v2 containers MUST fail closed!
    for bad_magic in [
        b"NSTO\x01\x00\x00\x00".as_slice(),
        b"UNPK\x01\x00\x00\x00".as_slice(),
        b"NPKG\x02\x00\x00\x00".as_slice(),
    ] {
        let mut buf = bad_magic.to_vec();
        buf.resize(64, 0u8);
        let err = StoreCasNode::from_npkg_v3_structural_unadmitted(&buf, Vec::new(), &[])
            .expect_err("secondary container format MUST fail closed");
        assert_eq!(err.kind, StoreDagErrorKind::SecondaryContainerForbidden);
        assert_eq!(err.code, E_SECONDARY_CONTAINER_FORBIDDEN);
    }

    // 1. Missing dependency fails closed with E_NSTO_MISSING_DEPENDENCY.
    let missing = build_unit(
        "orphan",
        tag_id("spec:orphan"),
        tag_id("cid:orphan"),
        tag_id("abi:orphan"),
        &[(tag_id("nonexistent-dep"), tag_id("abi:nonexistent"))],
        vec![0xC3],
        32,
        0x01,
        10,
        None,
    );
    let err_missing = link_nsto_dag(&[missing], &policy).expect_err("missing dep must fail");
    assert_eq!(err_missing.code, E_NSTO_MISSING_DEPENDENCY);

    // 2. ABI mismatch between caller dep_abi_id and target module abi_id fails closed.
    let dep_ok = build_unit(
        "dep_ok",
        tag_id("spec:dep_ok"),
        tag_id("cid:dep_ok"),
        tag_id("abi:dep_ok:real"),
        &[],
        vec![0xC3],
        32,
        0x01,
        10,
        None,
    );
    let dep_ok_b3 = dep_ok.cas_node.artifact_blake3();
    let caller_bad_abi = build_unit(
        "caller_bad_abi",
        tag_id("spec:caller_bad_abi"),
        tag_id("cid:caller_bad_abi"),
        tag_id("abi:caller_bad_abi"),
        &[(dep_ok_b3, tag_id("abi:dep_ok:WRONG"))],
        vec![0xC3],
        32,
        0x01,
        10,
        None,
    );
    let err_abi =
        link_nsto_dag(&[dep_ok.clone(), caller_bad_abi], &policy).expect_err("abi mismatch fails");
    assert_eq!(err_abi.code, E_NSTO_ABI_ID_MISMATCH);

    // 3. Inclusive instruction overflow (`u64::MAX` + 10) fails closed with E_NSTO_INSN_BOUND_OVERFLOW.
    let caller_overflow = build_unit(
        "caller_overflow",
        tag_id("spec:overflow"),
        tag_id("cid:overflow"),
        tag_id("abi:overflow"),
        &[(dep_ok_b3, tag_id("abi:dep_ok:real"))],
        vec![0xC3],
        32,
        0x01,
        u64::MAX,
        None,
    );
    let err_ovf =
        link_nsto_dag(&[dep_ok.clone(), caller_overflow], &policy).expect_err("overflow fails");
    assert_eq!(err_ovf.code, E_NSTO_INSN_BOUND_OVERFLOW);

    // 4. Resource budget exceeded fails closed with E_NSTO_RESOURCE_LIMIT_EXCEEDED.
    let caller_over_budget = build_unit(
        "caller_over_budget",
        tag_id("spec:over"),
        tag_id("cid:over"),
        tag_id("abi:over"),
        &[(dep_ok_b3, tag_id("abi:dep_ok:real"))],
        vec![0xC3],
        500,
        0x01,
        10,
        None,
    );
    let err_budget = link_nsto_dag(&[dep_ok.clone(), caller_over_budget], &policy)
        .expect_err("over budget fails");
    assert_eq!(err_budget.code, E_NSTO_RESOURCE_LIMIT_EXCEEDED);

    // 5. Link valid 2-module DAG (`caller -> dep_ok`) and test cyclic hot-swap, self-eviction,
    //    loosened stack, and loosened insn!
    let caller_ok = build_unit(
        "caller_ok",
        tag_id("spec:caller_ok"),
        tag_id("cid:caller_ok"),
        tag_id("abi:caller_ok"),
        &[(dep_ok_b3, tag_id("abi:dep_ok:real"))],
        vec![0x90, 0xC3],
        64,
        0x01,
        20,
        None,
    );
    let caller_ok_b3 = caller_ok.cas_node.artifact_blake3();
    let mut dag = link_nsto_dag(&[dep_ok, caller_ok], &policy).expect("valid 2-node DAG");
    let dep_slot = dag.slot_by_name("dep_ok").expect("dep_ok").dep_slot_index();
    let digest_before = *dag.dag_digest_blake3();

    let dep_cyclic = build_unit(
        "dep_ok",
        tag_id("spec:dep_ok"),
        tag_id("cid:dep_ok"),
        tag_id("abi:dep_ok:real"),
        &[(caller_ok_b3, tag_id("abi:caller_ok"))],
        vec![0x90, 0x90, 0xC3],
        32,
        0x01,
        10,
        None,
    );
    let err_cycle = dag
        .hot_swap_tighter_callee(dep_slot, &dep_cyclic)
        .expect_err("mutual cycle hot-swap MUST fail closed");
    assert_eq!(err_cycle.code, E_NSTO_CYCLE_DETECTED);
    assert_eq!(*dag.dag_digest_blake3(), digest_before);

    let dep_self_evict = build_unit(
        "dep_ok",
        tag_id("spec:dep_ok"),
        tag_id("cid:dep_ok"),
        tag_id("abi:dep_ok:real"),
        &[(dep_ok_b3, tag_id("abi:dep_ok:real"))],
        vec![0x90, 0x90, 0x90, 0xC3],
        32,
        0x01,
        10,
        None,
    );
    let err_evict = dag
        .hot_swap_tighter_callee(dep_slot, &dep_self_evict)
        .expect_err("self-eviction hot-swap MUST fail closed");
    assert_eq!(err_evict.code, E_NSTO_HOTSWAP_DEP_EVICTED);
    assert_eq!(*dag.dag_digest_blake3(), digest_before);

    let dep_looser_stack = build_unit(
        "dep_ok",
        tag_id("spec:dep_ok"),
        tag_id("cid:dep_ok"),
        tag_id("abi:dep_ok:real"),
        &[],
        vec![0x90, 0xC3],
        64,
        0x01,
        10,
        None,
    );
    let err_stack = dag
        .hot_swap_tighter_callee(dep_slot, &dep_looser_stack)
        .expect_err("loosened stack bound MUST fail closed");
    assert_eq!(
        err_stack.kind,
        NstoDagLinkErrorKind::StoreCore(StoreDagErrorKind::HotswapStackWidened)
    );
    assert_eq!(*dag.dag_digest_blake3(), digest_before);

    let dep_looser_insn = build_unit(
        "dep_ok",
        tag_id("spec:dep_ok"),
        tag_id("cid:dep_ok"),
        tag_id("abi:dep_ok:real"),
        &[],
        vec![0x90, 0xC3],
        32,
        0x01,
        15,
        None,
    );
    let err_insn = dag
        .hot_swap_tighter_callee(dep_slot, &dep_looser_insn)
        .expect_err("loosened insn bound MUST fail closed");
    assert_eq!(err_insn.code, E_NSTO_HOTSWAP_INSN_WIDENED);
    assert_eq!(*dag.dag_digest_blake3(), digest_before);
}

#[test]
fn nlink_case_03b_static_cyclic_nsto_graphs_rejected_fail_closed() {
    let policy = NstoDagLinkPolicy {
        expected_isa: Some(NpkgCoreIsaProfile::X86_64Baseline),
        base_addr_start: 0x5000_0000,
        budget: NstoResourceBudget {
            max_inclusive_stack_bytes: 1024,
            max_inclusive_insn_bound: 1000,
        },
    };
    let zero = [0u8; 32];

    let abi_a = tag_id("abi:static-cycle:A");
    let abi_b = tag_id("abi:static-cycle:B");
    let mod_a = build_unit(
        "A",
        tag_id("spec:cycle:A"),
        tag_id("cid:cycle:A"),
        abi_a,
        &[(zero, abi_b)],
        vec![0x90, 0xC3],
        32,
        0x01,
        10,
        None,
    );
    let mod_b = build_unit(
        "B",
        tag_id("spec:cycle:B"),
        tag_id("cid:cycle:B"),
        abi_b,
        &[(zero, abi_a)],
        vec![0x90, 0x90, 0xC3],
        32,
        0x01,
        10,
        None,
    );
    let err_2cycle = link_nsto_dag(&[mod_a, mod_b], &policy)
        .expect_err("static 2-node cycle A -> B -> A MUST fail closed");
    assert_eq!(err_2cycle.code, E_NSTO_CYCLE_DETECTED);

    let abi_self = tag_id("abi:static-cycle:self");
    let mod_self = build_unit(
        "self_loop",
        tag_id("spec:cycle:self"),
        tag_id("cid:cycle:self"),
        abi_self,
        &[(zero, abi_self)],
        vec![0xC3],
        32,
        0x01,
        10,
        None,
    );
    let err_self =
        link_nsto_dag(&[mod_self], &policy).expect_err("self-loop A -> A MUST fail closed");
    assert_eq!(err_self.code, E_NSTO_CYCLE_DETECTED);

    let abi_x = tag_id("abi:static-cycle:X");
    let abi_y = tag_id("abi:static-cycle:Y");
    let abi_z = tag_id("abi:static-cycle:Z");
    let mod_x = build_unit(
        "X",
        tag_id("spec:cycle:X"),
        tag_id("cid:cycle:X"),
        abi_x,
        &[(zero, abi_y)],
        vec![0x90, 0xC3],
        32,
        0x01,
        10,
        None,
    );
    let mod_y = build_unit(
        "Y",
        tag_id("spec:cycle:Y"),
        tag_id("cid:cycle:Y"),
        abi_y,
        &[(zero, abi_z)],
        vec![0x90, 0x90, 0xC3],
        32,
        0x01,
        10,
        None,
    );
    let mod_z = build_unit(
        "Z",
        tag_id("spec:cycle:Z"),
        tag_id("cid:cycle:Z"),
        abi_z,
        &[(zero, abi_x)],
        vec![0x90, 0x90, 0x90, 0xC3],
        32,
        0x01,
        10,
        None,
    );
    let err_3cycle = link_nsto_dag(&[mod_x, mod_y, mod_z], &policy)
        .expect_err("3-node cycle X -> Y -> Z -> X MUST fail closed");
    assert_eq!(err_3cycle.code, E_NSTO_CYCLE_DETECTED);
}
