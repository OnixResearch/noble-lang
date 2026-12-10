#![forbid(unsafe_code)]
//! NSSA-2B Pillar 4 / Exit Gate G4 regression suite:
//!
//! 1. Explicit modeled x86-64 machine instruction / abstract step units (never OoO CPU cycles)
//!    and concrete `LinkedCallee.peakStackFn` (zero `∃ peakFn` existentials).
//! 2. `StoreWorld` inclusive resource bounds (`CalleeResourceSound`,
//!    `validateStoreWorldLinked_inclusive_sound`, `sw_inclusive_resource_sound`,
//!    `store_world_to_callee_resource_sound`).
//! 3. Depth-2/3 inclusive resource composition (`depth2_mid` -> `depth3_top`) through
//!    `pcc_linked` with zero dropped resource flags, plus fail-closed rejection when
//!    `lean_resource_theorem` is stripped.
//! 4. Constructive non-vacuity witnesses (`EntryPreSat` / `SWEntryPreSat`) and fail-closed
//!    rejection of unsatisfiable preconditions (`lo > hi` / oversized extents).

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use noble_pcc_legacy::pcc_linked::{
    all_callees_support_inclusive_resource_sound, compute_linked_module_name,
    render_consumer_linked_pcc_lean, render_linked_pcc_lean_and_canonical_stmt,
    CanonicalCalleeIdentifiers,
};
use noble_pcc_legacy::pcc_store_world::{
    render_store_world_pcc_lean_module, render_store_world_ssa_pcc_lean_and_canonical_stmt,
    CanonicalStoreWorldCalleeIds, CodeBodySubrange, StoreWorldProgram,
    VerifiedStoreWorldCalleeInfo,
};
use noble_pcc_legacy::release::custody::RELEASE_TRUST_MODEL;
use noble_ssa::nssa_call_ir::{
    parse_nssa_call_fn, Blake3Hex, BuiltinCalleeKind, CalleeMemoryEffect, CalleeOrigin,
    CalleeRecord, CalleeRegistry, IsaRequirement,
};
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;
use noble_ssa::pcc_ssa::{bytes_to_hex, hash_pcc_text_bytes};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("workspace root")
        .to_path_buf()
}

#[test]
fn g4_part1_explicit_modeled_step_units_and_concrete_peak_stack_fn() {
    let proofs_dir = repo_root().join("verification/gpu-lower/proofs");
    let call_link_src = fs::read_to_string(proofs_dir.join("X86_64CallLinkSem.lean"))
        .expect("read X86_64CallLinkSem.lean");
    let sw_src = fs::read_to_string(proofs_dir.join("X86_64StoreWorldSem.lean"))
        .expect("read X86_64StoreWorldSem.lean");

    // Concrete `peakStackFn` on `LinkedCallee` and `CalleeResourceSound` (zero vacuous existentials).
    assert!(call_link_src.contains("def CalleeResourceSound"));
    assert!(call_link_src.contains("peakStackFn : List UInt8 → List MemRange → Nat → MemAbiInitState → Option Nat"));
    assert!(call_link_src.contains("structure LinkedCallee where"));
    assert!(call_link_src.contains("caller_to_callee_inclusive_contract"));
    assert!(call_link_src.contains("caller_to_callee_inclusive_resource_sound"));
    assert!(call_link_src.contains("theorem layer3_depth3_inclusive_certified"));
    assert!(call_link_src.contains("unit: modeled x86_64 instructions"));

    // StoreWorld inclusive resource bounds explicitly in modeled x86_64 instructions / abstract steps.
    assert!(sw_src.contains("def swInclusiveStepBound"));
    assert!(sw_src.contains("theorem validateStoreWorldLinked_inclusive_sound"));
    assert!(sw_src.contains("theorem store_world_to_callee_resource_sound"));
    assert!(sw_src.contains("theorem checkSWEntryPreSat_sound_full"));
    assert!(sw_src.contains("Unit: modeled x86_64 machine instructions / abstract steps (NOT OoO CPU cycles)"));
    assert!(sw_src.contains("theorem kvWireTx_inclusive_certified"));
    assert!(sw_src.contains("theorem outerChainStore_inclusive_pcc_sound"));
}

#[test]
fn g4_part2_store_world_inclusive_resource_bounds_and_lifted_callee_emission() {
    let dummy_caller = vec![0x90u8; 64];
    let dummy_linked = vec![0x90u8; 160];
    let fnv_raw = blake3::hash(b"fnv1a-fixture").to_hex().to_string();
    let eq_raw = blake3::hash(b"bytes-eq-fixture").to_hex().to_string();
    let callees = vec![
        VerifiedStoreWorldCalleeInfo {
            callee_idx: 0,
            name: "fnv1a_hash_u8".to_string(),
            builtin_kind: Some(BuiltinCalleeKind::Fnv1aHashU8),
            ssa_blake3: "4aff7e77c88a4e97".to_string(),
            raw_text_blake3: fnv_raw.clone(),
            text_blake3: fnv_raw,
            target_offset: 64,
            byte_len: 47,
            arity: 2,
            static_stack_bytes: 0,
            isa_required: vec!["x86_64".to_string()],
            body_subranges: vec![CodeBodySubrange { start_offset: 0, end_offset: 47 }],
        },
        VerifiedStoreWorldCalleeInfo {
            callee_idx: 1,
            name: "bytes_eq_avx512".to_string(),
            builtin_kind: Some(BuiltinCalleeKind::BytesEqAvx512),
            ssa_blake3: "deadbeef00000001".to_string(),
            raw_text_blake3: eq_raw.clone(),
            text_blake3: eq_raw,
            target_offset: 112,
            byte_len: 48,
            arity: 3,
            static_stack_bytes: 0,
            isa_required: vec!["x86_64".to_string(), "avx512f".to_string()],
            body_subranges: vec![CodeBodySubrange { start_offset: 0, end_offset: 48 }],
        },
    ];

    // Built-in StoreWorld program emits `sw_inclusive_resource_sound` + `sw_entry_pre_nonvacuous`.
    let builtin_lean = render_store_world_pcc_lean_module(
        StoreWorldProgram::KvWireTx,
        &dummy_caller,
        &dummy_linked,
        &callees,
    )
    .expect("render builtin StoreWorld Lean");
    assert!(builtin_lean.contains("theorem sw_callees_resource_sound"));
    assert!(builtin_lean.contains("CalleeResourceSound lc.execFn lc.peakStackFn lc.calleeBytes lc.contract"));
    assert!(builtin_lean.contains("theorem sw_inclusive_resource_sound"));
    assert!(builtin_lean.contains("ExecStoreWorldLinkedWithRes"));
    assert!(builtin_lean.contains("totalSteps ≤ swInclusiveStepBound"));
    assert!(builtin_lean.contains("validateStoreWorldLinked_inclusive_sound"));
    assert!(builtin_lean.contains("theorem sw_entry_pre_nonvacuous"));
    assert!(builtin_lean.contains("checkSWEntryPreSat_sound_full"));
    assert!(builtin_lean.contains("#print axioms sw_inclusive_resource_sound"));
    assert!(builtin_lean.contains("#print axioms sw_entry_pre_nonvacuous"));

    // Consumer-parsed `--ssa` StoreWorld program with and without lifted callee export.
    let sw_ssa_src = "\
@pre writable_const 0 16
@pre arg_bound 1 0 100
fn g4_sw_counter(buf.u8 %out, %x: i64) -> i64 {
  %v = i64.add %x, %x
  buf.store.u64 %out, 0, %v
  ret %v
}
";
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed_sw = parse_store_world_ssa(sw_ssa_src, &reg).expect("parse StoreWorld SSA");
    let empty_bindings = BTreeMap::new();
    let (base_lean, base_stmt_b3, _) = render_store_world_ssa_pcc_lean_and_canonical_stmt(
        &parsed_sw,
        &dummy_caller,
        &dummy_caller,
        &[],
        &empty_bindings,
        None,
        None,
    )
    .expect("render base StoreWorld SSA Lean");
    let linked_text_b3 = hash_pcc_text_bytes(&dummy_caller);
    let canon_ids = CanonicalStoreWorldCalleeIds::from_identity_hashes(
        &"11".repeat(32),
        &linked_text_b3,
        &"22".repeat(32),
    )
    .expect("canonical sw ids");
    let raw_hash = Blake3Hex::parse(&blake3::hash(&dummy_caller).to_hex())
        .expect("valid blake3 hex");
    let (lifted_lean, lifted_stmt_b3, _) = render_store_world_ssa_pcc_lean_and_canonical_stmt(
        &parsed_sw,
        &dummy_caller,
        &dummy_caller,
        &[],
        &empty_bindings,
        None,
        Some((&canon_ids, &raw_hash)),
    )
    .expect("render lifted StoreWorld SSA Lean");

    assert_eq!(base_stmt_b3, lifted_stmt_b3, "canonical stmt_blake3 must be invariant under lifted export");
    assert!(base_lean.contains("theorem sw_inclusive_resource_sound"));
    assert!(base_lean.contains("theorem sw_entry_pre_nonvacuous"));
    assert!(lifted_lean.contains("store_world_to_callee_contract"));
    assert!(lifted_lean.contains("store_world_to_callee_resource_sound"));
    assert!(lifted_lean.contains(canon_ids.lean_resource_theorem()));
    assert!(lifted_lean.contains(&format!(
        "#print axioms {}.sw_inclusive_resource_sound",
        canon_ids.lean_module()
    )));
}

#[test]
fn g4_part3_depth2_to_depth3_inclusive_resource_composition_and_dropped_flag_rejection() {
    let kernels_dir = repo_root().join("kernels/nssa1");
    let depth2_src = fs::read_to_string(kernels_dir.join("depth2_mid.nssa"))
        .expect("read kernels/nssa1/depth2_mid.nssa");
    let depth3_template = fs::read_to_string(kernels_dir.join("depth3_top.nssa"))
        .expect("read kernels/nssa1/depth3_top.nssa");

    // 1. Parse depth-2 callee (`depth2_mid -> fnv1a_hash_u8`) against built-in proved kernels.
    let mut reg = CalleeRegistry::with_builtin_proved_kernels();
    let depth2_parsed = parse_nssa_call_fn(&depth2_src, &reg).expect("parse depth2_mid");
    assert_eq!(depth2_parsed.depth, 2);
    assert!(
        all_callees_support_inclusive_resource_sound(&depth2_parsed),
        "depth2_mid must support inclusive resource soundness"
    );

    let depth2_caller_bytes = vec![0x90u8; 64];
    let depth2_linked_bytes = vec![0x90u8; 128];
    let depth2_raw_b3 = blake3::hash(&depth2_linked_bytes).to_hex().to_string();
    let depth2_text_b3 = hash_pcc_text_bytes(&depth2_linked_bytes);
    let sem_hash = "33".repeat(32);
    let depth2_static_stack = 8 + depth2_parsed.prog.frame_bytes + 8;
    let depth2_mod = compute_linked_module_name(
        &depth2_parsed,
        depth2_parsed.params.len(),
        depth2_static_stack,
        CalleeMemoryEffect::ReadOnly,
        IsaRequirement::BaselineX86_64,
        &depth2_text_b3,
        &sem_hash,
    )
    .expect("compute depth2_mid module name");

    // Render depth-2 lifted module (`--register-store` path) and verify inclusive resource export.
    let (depth2_lifted_lean, depth2_stmt_b3, _) = render_linked_pcc_lean_and_canonical_stmt(
        &depth2_mod,
        &depth2_parsed,
        &[64],
        &depth2_caller_bytes,
        &depth2_linked_bytes,
        &depth2_raw_b3,
        true,
    )
    .expect("render depth2_mid lifted Lean");
    let (_, depth2_base_stmt_b3, _) = render_linked_pcc_lean_and_canonical_stmt(
        &depth2_mod,
        &depth2_parsed,
        &[64],
        &depth2_caller_bytes,
        &depth2_linked_bytes,
        &depth2_raw_b3,
        false,
    )
    .expect("render depth2_mid base Lean");
    assert_eq!(depth2_stmt_b3, depth2_base_stmt_b3);
    assert!(depth2_lifted_lean.contains(&format!("theorem {depth2_mod}_inclusive_resource_sound")));
    assert!(depth2_lifted_lean.contains("caller_to_callee_inclusive_contract"));
    assert!(depth2_lifted_lean.contains(&format!("theorem {depth2_mod}_lifted_resource_sound")));
    assert!(depth2_lifted_lean.contains(&format!("theorem {depth2_mod}_entry_pre_nonvacuous")));
    assert!(depth2_lifted_lean.contains(&format!("#print axioms {depth2_mod}_lifted_resource_sound")));

    // 2. Register depth2_mid into CalleeRegistry preserving `lean_resource_theorem: Some(...)`.
    let depth2_record = CalleeRecord {
        origin: CalleeOrigin::CertifiedCaller {
            depth: depth2_parsed.depth,
            lean_module: depth2_mod.clone(),
            lean_linked_callee_fn: format!("{depth2_mod}_as_linked_callee"),
            lean_frame_theorem: format!("{depth2_mod}_lifted_frame_preserving"),
            lean_resource_theorem: Some(format!("{depth2_mod}_lifted_resource_sound")),
            olean_dir: None,
            olean_blake3: None,
            parsed_fn: Box::new(depth2_parsed.clone()),
        },
        canonical_name: depth2_parsed.fn_name.clone(),
        depth: depth2_parsed.depth,
        ssa_blake3: depth2_parsed.canonical_ssa_blake3.clone(),
        stmt_blake3: depth2_stmt_b3,
        semantics_blake3: sem_hash,
        raw_text_blake3: depth2_raw_b3,
        lean_contract_ident: format!("{depth2_mod}.{depth2_mod}_as_linked_callee"),
        lean_theorem: format!("{depth2_mod}.{depth2_mod}_linked_binary_sound"),
        canonical_ssa_source: depth2_src,
        body_subranges: vec![CodeBodySubrange { start_offset: 0, end_offset: 128 }],
        text_hex: bytes_to_hex(&depth2_linked_bytes),
        text_bytes: depth2_linked_bytes,
        text_blake3: depth2_text_b3,
        arity: depth2_parsed.params.len(),
        static_stack_bytes: depth2_static_stack,
        memory_effect: CalleeMemoryEffect::ReadOnly,
        precond_summary: "EntryExtentPre(depth=2)".to_string(),
        isa_required: IsaRequirement::BaselineX86_64,
        independent_kernel_verified: true,
        trust_model: RELEASE_TRUST_MODEL.to_string(),
        export_blake3: Some(blake3::hash(b"depth2-exp").to_hex().to_string()),
    };
    let short_hash = &depth2_record.ssa_blake3[..16];
    reg.register_record(depth2_record.clone())
        .expect("register depth2_mid certified callee");

    // 3. Parse depth3_top calling the registered depth2_mid callee and verify ZERO dropped resource flags!
    let depth3_src = depth3_template.replace("f9af14a2d1e87604", short_hash);
    let depth3_parsed = parse_nssa_call_fn(&depth3_src, &reg).expect("parse depth3_top");
    assert_eq!(depth3_parsed.depth, 3);
    assert!(
        all_callees_support_inclusive_resource_sound(&depth3_parsed),
        "depth3_top calling registered depth2_mid MUST preserve inclusive_resource_verified=true"
    );

    let depth3_caller_bytes = vec![0x90u8; 80];
    let depth3_linked_bytes = vec![0x90u8; 256];
    let depth3_raw_b3 = blake3::hash(&depth3_linked_bytes).to_hex().to_string();
    let (depth3_lean, _depth3_stmt_b3, depth3_stack) = render_linked_pcc_lean_and_canonical_stmt(
        "NoblePccLinked_depth3_top_g4",
        &depth3_parsed,
        &[80],
        &depth3_caller_bytes,
        &depth3_linked_bytes,
        &depth3_raw_b3,
        false,
    )
    .expect("render depth3_top Lean");

    assert!(depth3_stack > depth2_static_stack);
    assert!(depth3_lean.contains(&format!("import {depth2_mod}")));
    assert!(depth3_lean.contains(&format!("{depth2_mod}_lifted_resource_sound 80 ymmInit zmmHiInit kInit")));
    assert!(depth3_lean.contains("theorem NoblePccLinked_depth3_top_g4_callees_resource_sound"));
    assert!(depth3_lean.contains("theorem NoblePccLinked_depth3_top_g4_inclusive_resource_sound"));
    assert!(depth3_lean.contains("ExecLinkedBinaryResource"));
    assert!(depth3_lean.contains("totalSteps ≤ inclusiveStepBound"));
    assert!(depth3_lean.contains("validateLinkedBinary_inclusive_sound"));
    assert!(depth3_lean.contains("theorem NoblePccLinked_depth3_top_g4_entry_pre_nonvacuous"));
    assert!(depth3_lean.contains("#print axioms NoblePccLinked_depth3_top_g4_inclusive_resource_sound"));

    // 4. Negative control: stripping `lean_resource_theorem` to `None` MUST fail closed!
    let err_missing_res = CanonicalCalleeIdentifiers::derive_and_validate(
        &depth2_mod,
        &format!("{depth2_mod}_as_linked_callee"),
        &format!("{depth2_mod}_lifted_frame_preserving"),
        None,
    )
    .expect_err("missing lean_resource_theorem must fail closed");
    assert_eq!(err_missing_res.code, "E_PCC_CALLEE_BINDING_MISMATCH");

    let mut dropped_parsed = depth3_parsed;
    for callee in &mut dropped_parsed.callees {
        if let CalleeOrigin::CertifiedCaller {
            ref mut lean_resource_theorem,
            ..
        } = callee.origin
        {
            *lean_resource_theorem = None;
        }
    }
    assert!(
        !all_callees_support_inclusive_resource_sound(&dropped_parsed),
        "stripped lean_resource_theorem must flip all_callees_support_inclusive_resource_sound to false"
    );
    let err_export = render_consumer_linked_pcc_lean(
        "NoblePccLinked_depth3_dropped",
        &dropped_parsed,
        &[80],
        &depth3_caller_bytes,
        &depth3_linked_bytes,
        &depth3_raw_b3,
        true,
    )
    .expect_err("exporting lifted callee with stripped resource theorem must fail closed");
    assert_eq!(err_export.code, "E_PCC_CALLEE_BINDING_MISMATCH");
}

#[test]
fn g4_part4_constructive_nonvacuity_and_unsatisfiable_precond_fail_closed() {
    // 1. Linked caller with contradictory `arg_bound 1 10 5` (`lo = 10 > hi = 5`, unsatisfiable!).
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let unsat_linked_src = "\
@pre readable_const 0 16
@pre arg_bound 1 10 5
fn unsat_linked_caller(buf.u8 %buf, %n: i64) -> i64 {
  %b0 = buf.load.u8 %buf, 0
  %y = i64.add %b0, %n
  ret %y
}
";
    let parsed_unsat = parse_nssa_call_fn(unsat_linked_src, &reg).expect("parse unsat linked caller");
    let dummy_bytes = vec![0x90u8; 32];
    let raw_b3 = blake3::hash(&dummy_bytes).to_hex().to_string();
    let (unsat_linked_lean, _, _) = render_linked_pcc_lean_and_canonical_stmt(
        "NoblePccLinked_unsat_g4",
        &parsed_unsat,
        &[],
        &dummy_bytes,
        &dummy_bytes,
        &raw_b3,
        false,
    )
    .expect("render unsat linked Lean");
    // Consumer-owned statement unconditionally binds `checkEntryExtentPreSat_sound_full ... rfl`
    // over the exact contradictory `(1, 10, 5)` bound, so Lean MUST reject the proof!
    assert!(unsat_linked_lean.contains("argBounds := [(1, 10, 5)]"));
    assert!(unsat_linked_lean.contains("theorem NoblePccLinked_unsat_g4_entry_pre_nonvacuous :"));
    assert!(unsat_linked_lean.contains("EntryPreSat NoblePccLinked_unsat_g4EntryPre init writable"));
    assert!(unsat_linked_lean.contains("checkEntryExtentPreSat_sound_full NoblePccLinked_unsat_g4EntryPre"));
    assert!(unsat_linked_lean.contains("#print axioms NoblePccLinked_unsat_g4_entry_pre_nonvacuous"));

    // 2. StoreWorld SSA program with contradictory `arg_bound 1 10 5` is rejected fail-closed at parse time!
    let unsat_sw_bounds_src = "\
@pre writable_const 0 16
@pre arg_bound 1 10 5
fn unsat_sw_bounds(buf.u8 %out, %x: i64) -> i64 {
  buf.store.u64 %out, 0, %x
  ret %x
}
";
    let sw_bounds_err = parse_store_world_ssa(unsat_sw_bounds_src, &reg)
        .expect_err("contradictory StoreWorld arg_bound (10 > 5) must fail closed");
    assert_eq!(sw_bounds_err.code, "E_SW_PARSE");

    // 3. StoreWorld SSA program with oversized `writable_const` (`2^62`) is ALSO rejected fail-closed!
    let unsat_sw_extent_src = "\
@pre writable_const 0 4611686018427387904
fn unsat_sw_extent(buf.u8 %out, %x: i64) -> i64 {
  buf.store.u64 %out, 0, %x
  ret %x
}
";
    let sw_extent_err = parse_store_world_ssa(unsat_sw_extent_src, &reg)
        .expect_err("oversized StoreWorld writable_const (>= 2^62) must fail closed");
    assert_eq!(sw_extent_err.code, "E_SW_PARSE");

    // 4. Satisfiable StoreWorld SSA program emits `sw_entry_pre_nonvacuous` (`checkSWEntryPreSat_sound_full`).
    let sat_sw_src = "\
@pre writable_const 0 16
@pre arg_bound 1 0 100
fn sat_sw_caller(buf.u8 %out, %x: i64) -> i64 {
  buf.store.u64 %out, 0, %x
  ret %x
}
";
    let parsed_sat_sw = parse_store_world_ssa(sat_sw_src, &reg).expect("parse sat StoreWorld SSA");
    let empty_bindings = BTreeMap::new();
    let (sat_sw_lean, _, _) = render_store_world_ssa_pcc_lean_and_canonical_stmt(
        &parsed_sat_sw,
        &dummy_bytes,
        &dummy_bytes,
        &[],
        &empty_bindings,
        None,
        None,
    )
    .expect("render sat StoreWorld Lean");
    assert!(sat_sw_lean.contains("theorem sw_entry_pre_nonvacuous :"));
    assert!(sat_sw_lean.contains("SWEntryPreSat swParsedEntryPre init writable"));
    assert!(sat_sw_lean.contains("checkSWEntryPreSat_sound_full swParsedEntryPre"));
    assert!(sat_sw_lean.contains("#print axioms sw_entry_pre_nonvacuous"));

    // 3. Verify Lean 4.35 proofs explicitly include the fail-closed negative control refuting `(0, 10, 5)`.
    let call_link_src = fs::read_to_string(
        repo_root().join("verification/gpu-lower/proofs/X86_64CallLinkSem.lean"),
    )
    .expect("read X86_64CallLinkSem.lean");
    assert!(call_link_src.contains("theorem neg_unsat_entryExtentPre_bounds_rejected"));
    assert!(call_link_src.contains("checkEntryExtentPreSat { argBounds := [(0, 10, 5)] } = false := rfl"));
}
