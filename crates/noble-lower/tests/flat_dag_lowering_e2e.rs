#![forbid(unsafe_code)]
//! End-to-end tests proving direct store-native `NFD1` lowering in `noble-lower::flat_dag_bridge`
//! and `noble-lower::multi_target_npkg` compiles real OS kernels directly from hash-consed binary
//! DAGs into 100% bit-identical x86-64 (canonical AND regalloc), AArch64 (`ARMv8-A`), RISC-V 64
//! (`RV64IM`), WebAssembly 1.0 (`wasm32`), and clocked Verilog (`rtl`) slices without ever
//! re-parsing `.nssa` source text.

use std::path::PathBuf;

use noble_lower::aarch64_lower::lower_nssa_to_aarch64;
use noble_lower::flat_dag_bridge::{
    compile_aarch64_from_nfd1, compile_riscv64_from_nfd1, compile_riscv64_from_nfd1_with_policy,
    compile_wasm32_from_nfd1, compile_wasm32_from_nfd1_with_export,
    compile_x86_canonical_from_nfd1, compile_x86_regalloc_from_nfd1, decode_and_lift_nfd1_program,
    E_FLAT_DAG_INVALID_EXPORT_NAME, TARGET_ARCH_AARCH64, TARGET_ARCH_RISCV64, TARGET_ARCH_WASM32,
    TARGET_ARCH_X86_64_CANONICAL, TARGET_ARCH_X86_64_REGALLOC,
};
use noble_lower::multi_target_npkg::{
    assemble_nfat_v3_slices, compute_store_world_spec_id, lower_nfd1_to_multi_target_npkg_v3,
    lower_nfd1_to_multi_target_npkg_v3_with_export, lower_nssa_to_multi_target_npkg_v3,
    verify_multi_target_bundle, MultiTargetSliceKind, MULTI_TARGET_SPEC_SEM_ID,
};
use noble_lower::shared_ra::kits::riscv64::compile_store_world_ssa_to_riscv64;
use noble_lower::shared_ra::regalloc::RegAllocPolicy;
use noble_lower::store_world_emit::compile_store_world_ssa_to_linked_elf;
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_lower::wasm_emit::{
    lower_store_world_source_to_wasm, validate_wasm_module_bytes, WasmEmitOptions, WasmImportPolicy,
};
use noble_ssa::identity::{canonical_blake3_domain, DOMAIN_SPEC};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa as parse_noble_ssa_store_world, StoreWorldStmt as NobleStoreWorldStmt,
};
use noble_verify_ext::flat_ssa_dag::{
    FlatDagArena, E_FLAT_DAG_DIGEST_MISMATCH, E_FLAT_DAG_MAGIC, E_FLAT_DAG_ROOT_TYPE_MISMATCH,
    E_FLAT_DAG_TRAILING_BYTES, FLAT_DAG_NODE_DOMAIN, FLAT_DAG_WIRE_MAGIC,
};
use noble_verify_ext::noble_ssa_ast::{
    parse_store_world_ssa, parse_store_world_ssa_with_resolver, BuiltinCalleeResolver,
    StoreWorldStmt,
};
use noble_verify_ext::refinement_types::{CanonicalRefinedType, RefinePrimType};
use serde::Serialize;

const REAL_OS_KERNELS: [&str; 5] = [
    "os_nvme_boot_init.nssa",
    "os_linear_ring.nssa",
    "os_cap_arena.nssa",
    "os_nvme_queue.nssa",
    "os_kv_engine.nssa",
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates dir")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn read_os_kernel(filename: &str) -> String {
    let path = repo_root().join("kernels").join("os").join(filename);
    std::fs::read_to_string(&path)
        .unwrap_or_else(|e| panic!("failed to read OS kernel {}: {e}", path.display()))
}

fn encode_nssa_to_nfd1(src: &str) -> (FlatDagArena, Vec<u8>) {
    let ast_prog = parse_store_world_ssa(src).expect("parse .nssa with noble_ssa_ast");
    let arena = FlatDagArena::from_store_world_prog(&ast_prog).expect("lower to FlatDagArena");
    let wire = arena.encode_nfd1().expect("encode NFD1");
    (arena, wire)
}

#[test]
fn real_os_kernels_nfd1_bit_identical_x86_canonical_regalloc_and_wasm32() {
    let wasm_opts = WasmEmitOptions::defined_memory(1, Some(16)).expect("wasm opts");

    for kernel_file in REAL_OS_KERNELS {
        let src = read_os_kernel(kernel_file);
        let (arena, nfd1_wire) = encode_nssa_to_nfd1(&src);

        // 1. Canonical stack-slot x86-64: NFD1 vs direct .nssa text compilation
        let from_text_canon = compile_store_world_ssa_to_linked_elf(&src, None)
            .unwrap_or_else(|e| panic!("{kernel_file}: text canonical compile failed: {e}"));
        let from_nfd1_canon = compile_x86_canonical_from_nfd1(&nfd1_wire)
            .unwrap_or_else(|e| panic!("{kernel_file}: NFD1 canonical compile failed: {e}"));

        assert_eq!(from_nfd1_canon.root_digest, arena.root_digest());
        assert_eq!(from_nfd1_canon.target_arch, TARGET_ARCH_X86_64_CANONICAL);
        assert_eq!(
            Some(from_nfd1_canon.canonical_ssa_blake3.as_str()),
            from_text_canon.ssa_blake3.as_deref(),
            "{kernel_file}: canonical_ssa_blake3 mismatch"
        );
        assert_eq!(
            from_nfd1_canon.machine_code, from_text_canon.linked_text_bytes,
            "{kernel_file}: canonical x86-64 machine code must be 100% bit-identical"
        );
        assert_eq!(
            from_nfd1_canon.code_blake3, from_text_canon.raw_linked_text_blake3,
            "{kernel_file}: canonical code_blake3 mismatch"
        );
        assert_eq!(from_nfd1_canon.frame_bytes, from_text_canon.frame_bytes);
        assert_eq!(
            from_nfd1_canon.max_stack_bytes,
            from_text_canon.static_stack_bound_bytes
        );

        // 2. Register-allocated leaf x86-64: NFD1 vs direct .nssa text compilation
        let from_text_ra = compile_store_world_ssa_regalloc(&src, None)
            .unwrap_or_else(|e| panic!("{kernel_file}: text regalloc compile failed: {e}"));
        let from_nfd1_ra = compile_x86_regalloc_from_nfd1(&nfd1_wire)
            .unwrap_or_else(|e| panic!("{kernel_file}: NFD1 regalloc compile failed: {e}"));

        assert_eq!(from_nfd1_ra.root_digest, arena.root_digest());
        assert_eq!(from_nfd1_ra.target_arch, TARGET_ARCH_X86_64_REGALLOC);
        assert_eq!(
            from_nfd1_ra.canonical_ssa_blake3, from_text_ra.ssa_blake3,
            "{kernel_file}: regalloc canonical_ssa_blake3 mismatch"
        );
        assert_eq!(
            from_nfd1_ra.machine_code, from_text_ra.text_bytes,
            "{kernel_file}: regalloc x86-64 machine code must be 100% bit-identical"
        );
        assert_eq!(
            from_nfd1_ra.code_blake3, from_text_ra.raw_text_blake3,
            "{kernel_file}: regalloc code_blake3 mismatch"
        );
        assert_eq!(from_nfd1_ra.frame_bytes, from_text_ra.frame_bytes);
        assert_eq!(
            from_nfd1_ra.max_stack_bytes,
            from_text_ra.static_stack_bound_bytes
        );

        // 3. WebAssembly 1.0 (wasm32): NFD1 vs direct .nssa text compilation
        let from_text_wasm = lower_store_world_source_to_wasm(&src, &wasm_opts)
            .unwrap_or_else(|e| panic!("{kernel_file}: text wasm32 compile failed: {e}"));
        let from_nfd1_wasm_named =
            compile_wasm32_from_nfd1_with_export(&nfd1_wire, &from_text_wasm.metadata.fn_name)
                .unwrap_or_else(|e| panic!("{kernel_file}: NFD1 named wasm32 compile failed: {e}"));
        let from_nfd1_wasm_default = compile_wasm32_from_nfd1(&nfd1_wire)
            .unwrap_or_else(|e| panic!("{kernel_file}: NFD1 default wasm32 compile failed: {e}"));

        assert_eq!(from_nfd1_wasm_named.root_digest, arena.root_digest());
        assert_eq!(from_nfd1_wasm_named.target_arch, TARGET_ARCH_WASM32);
        assert_eq!(
            from_nfd1_wasm_named.machine_code, from_text_wasm.wasm_bytes,
            "{kernel_file}: wasm32 module bytes must be 100% bit-identical for matching export name"
        );
        assert_eq!(
            from_nfd1_wasm_named.code_blake3, from_text_wasm.metadata.wasm_raw_blake3,
            "{kernel_file}: wasm32 code_blake3 mismatch"
        );
        validate_wasm_module_bytes(
            &from_nfd1_wasm_default.machine_code,
            &WasmImportPolicy::deny_all(),
        )
        .unwrap_or_else(|e| panic!("{kernel_file}: default NFD1 wasm32 failed validation: {e}"));
    }
}

#[test]
fn real_os_kernels_nfd1_bit_identical_aarch64_and_riscv64() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();

    for kernel_file in REAL_OS_KERNELS {
        let src = read_os_kernel(kernel_file);
        let (arena, nfd1_wire) = encode_nssa_to_nfd1(&src);
        let parsed = parse_noble_ssa_store_world(&src, &reg)
            .unwrap_or_else(|e| panic!("{kernel_file}: parse_store_world_ssa failed: {e}"));

        // 1. AArch64 (`ARMv8-A` AAPCS64): NFD1 vs direct .nssa lowering
        let from_text_a64 = lower_nssa_to_aarch64(&parsed)
            .unwrap_or_else(|e| panic!("{kernel_file}: text aarch64 compile failed: {e}"));
        let from_nfd1_a64 = compile_aarch64_from_nfd1(&nfd1_wire)
            .unwrap_or_else(|e| panic!("{kernel_file}: NFD1 aarch64 compile failed: {e}"));

        assert_eq!(from_nfd1_a64.root_digest, arena.root_digest());
        assert_eq!(from_nfd1_a64.target_arch, TARGET_ARCH_AARCH64);
        assert_eq!(from_nfd1_a64.canonical_ssa_blake3, parsed.ssa_blake3());
        assert_eq!(
            from_nfd1_a64.machine_code, from_text_a64.bytes,
            "{kernel_file}: aarch64 machine code must be 100% bit-identical"
        );
        assert_eq!(
            from_nfd1_a64.code_blake3,
            from_text_a64.blake3_hex.as_str(),
            "{kernel_file}: aarch64 code_blake3 mismatch"
        );
        let expected_a64_stack =
            usize::try_from(from_text_a64.static_stack_bound_bytes).expect("a64 stack fits usize");
        assert_eq!(from_nfd1_a64.frame_bytes, expected_a64_stack);
        assert_eq!(from_nfd1_a64.max_stack_bytes, expected_a64_stack);

        // 2. RISC-V 64 (`RV64IM` LP64, CanonicalLinkedPcc & OptimizedLeaf): NFD1 vs .nssa
        for policy in [
            RegAllocPolicy::CanonicalLinkedPcc,
            RegAllocPolicy::OptimizedLeaf,
        ] {
            let from_text_rv64 = compile_store_world_ssa_to_riscv64(&src, policy)
                .unwrap_or_else(|e| panic!("{kernel_file}: text riscv64 ({policy:?}) failed: {e}"));
            let from_nfd1_rv64 = if matches!(policy, RegAllocPolicy::CanonicalLinkedPcc) {
                compile_riscv64_from_nfd1(&nfd1_wire)
            } else {
                compile_riscv64_from_nfd1_with_policy(&nfd1_wire, policy)
            }
            .unwrap_or_else(|e| panic!("{kernel_file}: NFD1 riscv64 ({policy:?}) failed: {e}"));

            let expected_rv64_b3 = blake3::hash(&from_text_rv64.lowered.text_bytes)
                .to_hex()
                .to_string();
            assert_eq!(from_nfd1_rv64.root_digest, arena.root_digest());
            assert_eq!(from_nfd1_rv64.target_arch, TARGET_ARCH_RISCV64);
            assert_eq!(from_nfd1_rv64.canonical_ssa_blake3, parsed.ssa_blake3());
            assert_eq!(
                from_nfd1_rv64.machine_code, from_text_rv64.lowered.text_bytes,
                "{kernel_file}: riscv64 ({policy:?}) machine code must be 100% bit-identical"
            );
            assert_eq!(
                from_nfd1_rv64.code_blake3, expected_rv64_b3,
                "{kernel_file}: riscv64 ({policy:?}) code_blake3 mismatch"
            );
            assert_eq!(
                from_nfd1_rv64.frame_bytes,
                from_text_rv64.lowered.frame_bytes
            );
            assert_eq!(
                from_nfd1_rv64.max_stack_bytes,
                from_text_rv64.lowered.peak_stack_bytes
            );
        }
    }
}

#[test]
fn real_os_kernels_nfd1_bit_identical_all_five_targets_multi_target_npkg_v3() {
    for kernel_file in REAL_OS_KERNELS {
        let src = read_os_kernel(kernel_file);
        let (_arena, nfd1_wire) = encode_nssa_to_nfd1(&src);

        let nssa_bundle = lower_nssa_to_multi_target_npkg_v3(&src)
            .unwrap_or_else(|e| panic!("{kernel_file}: .nssa multi-target lowering failed: {e}"));
        let nfd1_named_bundle =
            lower_nfd1_to_multi_target_npkg_v3_with_export(&nfd1_wire, &nssa_bundle.fn_name)
                .unwrap_or_else(|e| {
                    panic!("{kernel_file}: NFD1 named multi-target lowering failed: {e}")
                });
        let nfd1_default_bundle =
            lower_nfd1_to_multi_target_npkg_v3(&nfd1_wire).unwrap_or_else(|e| {
                panic!("{kernel_file}: NFD1 default multi-target lowering failed: {e}")
            });

        // Both NFD1 bundles must pass fail-closed verification and stamp honest untrusted metadata.
        for bundle in [&nfd1_named_bundle, &nfd1_default_bundle] {
            verify_multi_target_bundle(bundle).unwrap_or_else(|e| {
                panic!("{kernel_file}: verify_multi_target_bundle failed: {e}")
            });
            assert_eq!(bundle.compiler_trust_role, "untrusted_lowerer");
            assert!(!bundle.independent_kernel_verified);
            assert!(!bundle.execution_admitted);
            assert_eq!(bundle.slices.len(), MultiTargetSliceKind::ALL.len());
        }

        // With matching export name, spec_id, ALL 5 target slices, and assembled NFAT v3 bytes
        // are 100% bit-identical between .nssa and store-native NFD1!
        assert_eq!(nfd1_named_bundle.spec_id, nssa_bundle.spec_id);
        assert_eq!(nfd1_named_bundle.fn_name, nssa_bundle.fn_name);
        assert_eq!(nfd1_named_bundle.arity, nssa_bundle.arity);
        assert_eq!(nfd1_named_bundle.slices.len(), 5);
        for (nfd1_slice, nssa_slice) in nfd1_named_bundle
            .slices
            .iter()
            .zip(nssa_bundle.slices.iter())
        {
            assert_eq!(nfd1_slice.target, nssa_slice.target);
            assert_eq!(nfd1_slice.target_tag, nssa_slice.target_tag);
            assert_eq!(nfd1_slice.spec_id, nssa_slice.spec_id);
            assert_eq!(
                nfd1_slice.payload_bytes, nssa_slice.payload_bytes,
                "{kernel_file}: target `{}` slice payload bytes must be 100% bit-identical",
                nssa_slice.target_tag
            );
            assert_eq!(nfd1_slice.payload_blake3, nssa_slice.payload_blake3);
            assert_eq!(nfd1_slice.slice_blake3, nssa_slice.slice_blake3);
            assert_eq!(
                nfd1_slice.static_stack_bound_bytes,
                nssa_slice.static_stack_bound_bytes
            );
            assert_eq!(
                nfd1_slice.instruction_or_op_count,
                nssa_slice.instruction_or_op_count
            );
            assert_eq!(
                nfd1_slice.lap_roundtrip_verified,
                nssa_slice.lap_roundtrip_verified
            );
            assert_eq!(nfd1_slice.rtl_metadata, nssa_slice.rtl_metadata);
        }

        let nssa_nfat = assemble_nfat_v3_slices(&nssa_bundle).expect("assemble .nssa NFAT v3");
        let nfd1_nfat =
            assemble_nfat_v3_slices(&nfd1_named_bundle).expect("assemble NFD1 named NFAT v3");
        assert_eq!(
            nfd1_nfat, nssa_nfat,
            "{kernel_file}: assembled NFAT v3 bytes must be 100% bit-identical"
        );

        // Even with the default alpha-erased `nfd1_entry` export name, all 3 native ISA slices
        // (`x86_64`, `aarch64`, `riscv64`) are 100% bit-identical and NFAT v3 assembles cleanly.
        for (default_slice, nssa_slice) in nfd1_default_bundle
            .slices
            .iter()
            .zip(nssa_bundle.slices.iter())
        {
            if matches!(
                default_slice.target,
                MultiTargetSliceKind::X86_64
                    | MultiTargetSliceKind::Aarch64
                    | MultiTargetSliceKind::Riscv64
            ) {
                assert_eq!(
                    default_slice.payload_bytes, nssa_slice.payload_bytes,
                    "{kernel_file}: default NFD1 native slice `{}` must be 100% bit-identical",
                    nssa_slice.target_tag
                );
            }
        }
        let default_nfat =
            assemble_nfat_v3_slices(&nfd1_default_bundle).expect("assemble default NFD1 NFAT v3");
        assert_eq!(&default_nfat[..4], b"NFAT");
    }

    // When the .nssa function itself is named `nfd1_entry`, even default 1-arg
    // `lower_nfd1_to_multi_target_npkg_v3` matches all 5 slices & NFAT v3 bit-for-bit.
    let default_name_kernel = r#"
@pre writable_const 0 64
fn nfd1_entry(buf.u8 %dst, %a: i64, %b: i64, %c: i64) -> i64 {
  %zero = const 0
  %sum = i64.add %a, %b
  %mix = i64.xor %sum, %c
  buf.store.u64 %dst, %zero, %mix
  ret %mix
}
"#;
    let (_arena, wire) = encode_nssa_to_nfd1(default_name_kernel);
    let from_nssa = lower_nssa_to_multi_target_npkg_v3(default_name_kernel).expect(".nssa bundle");
    let from_nfd1 = lower_nfd1_to_multi_target_npkg_v3(&wire).expect("NFD1 default bundle");
    assert_eq!(from_nfd1.spec_id, from_nssa.spec_id);
    assert_eq!(from_nfd1.slices, from_nssa.slices);
    assert_eq!(
        assemble_nfat_v3_slices(&from_nfd1).expect("nfd1 NFAT"),
        assemble_nfat_v3_slices(&from_nssa).expect("nssa NFAT")
    );
}

#[test]
fn alpha_renamed_kernels_produce_bit_identical_machine_code_and_root_digest() {
    let kernel_a = r#"
// Version A with descriptive identifiers and comments
@pre writable_const 0 256
@pre readable_const 1 256
fn ring_checksum_alpha(buf.u8 %dst, buf.u8 %src, %count: i64, %seed: i64) -> i64 {
  %zero = const 0
  %one = const 1
  %three = const 3
  %limit = const 16
  %mask = const 0x78
  let mut %acc = copy %seed
  let mut %n = copy %count
  %too_big = i64.ult %limit, %n
  if %too_big {
    %n = copy %limit
  } else {
  }
  for %i in 0..%n {
    %sh = i64.shl %i, %three
    %off = i64.and %sh, %mask
    %word = buf.load_be.u64 %src, %off
    %acc = i64.xor %acc, %word
    buf.store_be.u64 %dst, %off, %acc
    %is_zero = i64.eq %word, %zero
    break_if %is_zero
  }
  %res = i64.add %acc, %one
  ret %res
}
"#;

    let kernel_b = r#"
@pre writable_const 0 256
@pre readable_const 1 256
fn totally_different_name_beta(buf.u8 %p0, buf.u8 %p1, %p2: i64, %p3: i64) -> i64 {
  %k0 = const 0
  %k1 = const 1
  %k3 = const 3
  %k16 = const 16
  %km = const 0x78
  let mut %v_acc = copy %p3
  let mut %v_cnt = copy %p2
  %v_gt = i64.ult %k16, %v_cnt
  if %v_gt {
    %v_cnt = copy %k16
  } else {
  }
  for %idx in 0..%v_cnt {
    %v_sh = i64.shl %idx, %k3
    %v_off = i64.and %v_sh, %km
    %v_w = buf.load_be.u64 %p1, %v_off
    %v_acc = i64.xor %v_acc, %v_w
    buf.store_be.u64 %p0, %v_off, %v_acc
    %v_stop = i64.eq %v_w, %k0
    break_if %v_stop
  }
  %v_out = i64.add %v_acc, %k1
  ret %v_out
}
"#;

    let (arena_a, wire_a) = encode_nssa_to_nfd1(kernel_a);
    let (arena_b, wire_b) = encode_nssa_to_nfd1(kernel_b);
    assert_eq!(arena_a.root_digest(), arena_b.root_digest());
    assert_eq!(wire_a, wire_b);

    let canon_a = compile_x86_canonical_from_nfd1(&wire_a).expect("canon A");
    let canon_b = compile_x86_canonical_from_nfd1(&wire_b).expect("canon B");
    assert_eq!(canon_a.root_digest, canon_b.root_digest);
    assert_eq!(canon_a.canonical_ssa_blake3, canon_b.canonical_ssa_blake3);
    assert_eq!(canon_a.machine_code, canon_b.machine_code);
    assert_eq!(canon_a.code_blake3, canon_b.code_blake3);

    let ra_a = compile_x86_regalloc_from_nfd1(&wire_a).expect("regalloc A");
    let ra_b = compile_x86_regalloc_from_nfd1(&wire_b).expect("regalloc B");
    assert_eq!(ra_a.root_digest, ra_b.root_digest);
    assert_eq!(ra_a.canonical_ssa_blake3, ra_b.canonical_ssa_blake3);
    assert_eq!(ra_a.machine_code, ra_b.machine_code);
    assert_eq!(ra_a.code_blake3, ra_b.code_blake3);

    let wasm_a = compile_wasm32_from_nfd1(&wire_a).expect("wasm A");
    let wasm_b = compile_wasm32_from_nfd1(&wire_b).expect("wasm B");
    assert_eq!(wasm_a.root_digest, wasm_b.root_digest);
    assert_eq!(wasm_a.canonical_ssa_blake3, wasm_b.canonical_ssa_blake3);
    assert_eq!(wasm_a.machine_code, wasm_b.machine_code);
    assert_eq!(wasm_a.code_blake3, wasm_b.code_blake3);

    let rv64_a = compile_riscv64_from_nfd1(&wire_a).expect("riscv64 A");
    let rv64_b = compile_riscv64_from_nfd1(&wire_b).expect("riscv64 B");
    assert_eq!(rv64_a, rv64_b);

    // Big-endian loads/stores are rejected fail-closed by the AArch64 leaf lowerer.
    let a64_err = compile_aarch64_from_nfd1(&wire_a)
        .expect_err("aarch64 leaf lowerer must reject big-endian load_be fail-closed");
    assert!(
        a64_err.contains("E_A64_LOWER_UNSUPPORTED_STMT"),
        "expected E_A64_LOWER_UNSUPPORTED_STMT, got: {a64_err}"
    );
}

#[test]
fn alpha_renamed_kernels_produce_identical_five_target_npkg_v3_bundles() {
    let kernel_a = r#"
// Alpha version A (little-endian RAM kernel supported by all 5 targets)
@pre writable_const 0 256
@pre readable_const 1 256
fn five_target_alpha_a(buf.u8 %dst, buf.u8 %src, %count: i64, %seed: i64) -> i64 {
  %zero = const 0
  %one = const 1
  %three = const 3
  %limit = const 16
  %mask = const 0x78
  let mut %acc = copy %seed
  let mut %n = copy %count
  %too_big = i64.ult %limit, %n
  if %too_big {
    %n = copy %limit
  } else {
  }
  for %i in 0..%n {
    %sh = i64.shl %i, %three
    %off = i64.and %sh, %mask
    %word = buf.load.u64 %src, %off
    %acc = i64.xor %acc, %word
    buf.store.u64 %dst, %off, %acc
    %is_zero = i64.eq %word, %zero
    break_if %is_zero
  }
  %res = i64.add %acc, %one
  ret %res
}
"#;

    let kernel_b = r#"
@pre writable_const 0 256
@pre readable_const 1 256
fn completely_renamed_beta_b(buf.u8 %out_buf, buf.u8 %in_buf, %iters: i64, %init: i64) -> i64 {
  %k0 = const 0
  %k1 = const 1
  %k3 = const 3
  %k16 = const 16
  %km = const 0x78
  let mut %state = copy %init
  let mut %cnt = copy %iters
  %over = i64.ult %k16, %cnt
  if %over {
    %cnt = copy %k16
  } else {
  }
  for %idx in 0..%cnt {
    %v_sh = i64.shl %idx, %k3
    %v_off = i64.and %v_sh, %km
    %v_w = buf.load.u64 %in_buf, %v_off
    %state = i64.xor %state, %v_w
    buf.store.u64 %out_buf, %v_off, %state
    %v_stop = i64.eq %v_w, %k0
    break_if %v_stop
  }
  %out = i64.add %state, %k1
  ret %out
}
"#;

    let (arena_a, wire_a) = encode_nssa_to_nfd1(kernel_a);
    let (arena_b, wire_b) = encode_nssa_to_nfd1(kernel_b);
    assert_eq!(arena_a.root_digest(), arena_b.root_digest());
    assert_eq!(wire_a, wire_b);

    let a64_a = compile_aarch64_from_nfd1(&wire_a).expect("aarch64 A");
    let a64_b = compile_aarch64_from_nfd1(&wire_b).expect("aarch64 B");
    assert_eq!(a64_a, a64_b);

    let rv64_a = compile_riscv64_from_nfd1(&wire_a).expect("riscv64 A");
    let rv64_b = compile_riscv64_from_nfd1(&wire_b).expect("riscv64 B");
    assert_eq!(rv64_a, rv64_b);

    let bundle_a = lower_nfd1_to_multi_target_npkg_v3(&wire_a).expect("5-target bundle A");
    let bundle_b = lower_nfd1_to_multi_target_npkg_v3(&wire_b).expect("5-target bundle B");
    assert_eq!(bundle_a, bundle_b);
    verify_multi_target_bundle(&bundle_a).expect("alpha bundle A verifies");
    assert_eq!(bundle_a.compiler_trust_role, "untrusted_lowerer");
    assert!(!bundle_a.independent_kernel_verified);
    assert!(!bundle_a.execution_admitted);
    assert_eq!(bundle_a.slices.len(), 5);
    assert_eq!(
        assemble_nfat_v3_slices(&bundle_a).expect("NFAT A"),
        assemble_nfat_v3_slices(&bundle_b).expect("NFAT B")
    );
}

#[test]
fn builtin_callee_kernel_compiles_bit_identically_from_nfd1() {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let fnv_rec = reg
        .find_by_name("fnv1a_hash_u8")
        .expect("fnv1a_hash_u8 builtin");
    let hash_prefix = &fnv_rec.raw_text_blake3[..16];

    let src = format!(
        "@pre readable_const 0 64\n\
         @pre writable_const 1 64\n\
         fn hash_and_store(buf.u8 %inp, buf.u8 %out, %len: i64, %unused: i64) -> i64 {{\n\
           %c0 = const 0\n\
           %c64 = const 64\n\
           let mut %eff = copy %len\n\
           %over = i64.ult %c64, %eff\n\
           if %over {{\n\
             %eff = copy %c64\n\
           }} else {{\n\
           }}\n\
           %h = call @fnv1a_hash_u8#{hash_prefix}(%inp, %eff)\n\
           buf.store.u64 %out, %c0, %h\n\
           ret %h\n\
         }}\n"
    );

    let resolver = BuiltinCalleeResolver;
    let ast_prog =
        parse_store_world_ssa_with_resolver(&src, &resolver).expect("parse builtin caller AST");
    let arena = FlatDagArena::from_store_world_prog(&ast_prog).expect("lower builtin caller DAG");
    let wire = arena.encode_nfd1().expect("encode builtin caller NFD1");

    let from_text =
        compile_store_world_ssa_to_linked_elf(&src, None).expect("compile text builtin caller");
    let from_nfd1 = compile_x86_canonical_from_nfd1(&wire).expect("compile NFD1 builtin caller");

    assert_eq!(from_nfd1.root_digest, arena.root_digest());
    assert_eq!(from_nfd1.machine_code, from_text.linked_text_bytes);
    assert_eq!(from_nfd1.code_blake3, from_text.raw_linked_text_blake3);
    assert_eq!(
        from_nfd1.max_stack_bytes,
        from_text.static_stack_bound_bytes
    );

    // Leaf-only backends and unified 5-target leaf bundler must reject non-leaf builtin calls fail-closed.
    let ra_err = compile_x86_regalloc_from_nfd1(&wire)
        .expect_err("leaf regalloc must reject builtin call sites");
    assert!(
        ra_err.contains("E_REGALLOC_NON_LEAF"),
        "expected E_REGALLOC_NON_LEAF, got: {ra_err}"
    );
    assert!(
        compile_aarch64_from_nfd1(&wire).is_err(),
        "leaf aarch64 must reject builtin call sites"
    );
    assert!(
        compile_riscv64_from_nfd1(&wire).is_err(),
        "leaf riscv64 must reject builtin call sites"
    );
    let mt_err = lower_nfd1_to_multi_target_npkg_v3(&wire)
        .expect_err("5-target leaf bundler must reject builtin call sites");
    assert_eq!(mt_err.code, "E_MULTI_TARGET_UNSUPPORTED_OP");
}

#[test]
fn fail_closed_negative_controls_reject_tampered_bad_magic_and_wrong_root_kind() {
    let src = read_os_kernel("os_nvme_boot_init.nssa");
    let (_arena, valid_wire) = encode_nssa_to_nfd1(&src);

    // 1. 1-bit tamper in declared root digest (header byte 20)
    let mut tamper_hdr = valid_wire.clone();
    tamper_hdr[20] ^= 0x01;
    for res in [
        compile_x86_canonical_from_nfd1(&tamper_hdr),
        compile_x86_regalloc_from_nfd1(&tamper_hdr),
        compile_aarch64_from_nfd1(&tamper_hdr),
        compile_riscv64_from_nfd1(&tamper_hdr),
        compile_wasm32_from_nfd1(&tamper_hdr),
    ] {
        let err = res.expect_err("1-bit header tamper must fail closed");
        assert!(
            err.contains(E_FLAT_DAG_DIGEST_MISMATCH),
            "expected {E_FLAT_DAG_DIGEST_MISMATCH}, got: {err}"
        );
    }
    let mt_hdr_err = lower_nfd1_to_multi_target_npkg_v3(&tamper_hdr)
        .expect_err("1-bit header tamper must fail closed in multi-target");
    assert_eq!(mt_hdr_err.code, "E_MULTI_TARGET_NFD1_DECODE_FAILED");
    assert!(
        mt_hdr_err.message.contains(E_FLAT_DAG_DIGEST_MISMATCH),
        "expected {E_FLAT_DAG_DIGEST_MISMATCH}, got: {}",
        mt_hdr_err.message
    );

    // 2. 1-bit tamper in node payload (last byte of wire)
    let mut tamper_body = valid_wire.clone();
    let last_idx = tamper_body.len() - 1;
    tamper_body[last_idx] ^= 0x01;
    for res in [
        compile_x86_canonical_from_nfd1(&tamper_body),
        compile_x86_regalloc_from_nfd1(&tamper_body),
        compile_aarch64_from_nfd1(&tamper_body),
        compile_riscv64_from_nfd1(&tamper_body),
        compile_wasm32_from_nfd1(&tamper_body),
    ] {
        let err = res.expect_err("1-bit body tamper must fail closed");
        assert!(!err.is_empty(), "body tamper must report fail-closed error");
    }
    let mt_body_err = lower_nfd1_to_multi_target_npkg_v3(&tamper_body)
        .expect_err("1-bit body tamper must fail closed in multi-target");
    assert_eq!(mt_body_err.code, "E_MULTI_TARGET_NFD1_DECODE_FAILED");

    // 3. Bad magic prefix
    let mut bad_magic = valid_wire.clone();
    bad_magic[0..4].copy_from_slice(b"NOPE");
    for res in [
        compile_x86_canonical_from_nfd1(&bad_magic),
        compile_x86_regalloc_from_nfd1(&bad_magic),
        compile_aarch64_from_nfd1(&bad_magic),
        compile_riscv64_from_nfd1(&bad_magic),
        compile_wasm32_from_nfd1(&bad_magic),
    ] {
        let err = res.expect_err("bad magic must fail closed");
        assert!(
            err.contains(E_FLAT_DAG_MAGIC),
            "expected {E_FLAT_DAG_MAGIC}, got: {err}"
        );
    }
    let mt_magic_err = lower_nfd1_to_multi_target_npkg_v3(&bad_magic)
        .expect_err("bad magic must fail closed in multi-target");
    assert_eq!(mt_magic_err.code, "E_MULTI_TARGET_NFD1_DECODE_FAILED");
    assert!(
        mt_magic_err.message.contains(E_FLAT_DAG_MAGIC),
        "expected {E_FLAT_DAG_MAGIC}, got: {}",
        mt_magic_err.message
    );

    // 4. Trailing garbage byte
    let mut trailing = valid_wire.clone();
    trailing.push(0x00);
    for res in [
        compile_x86_canonical_from_nfd1(&trailing),
        compile_x86_regalloc_from_nfd1(&trailing),
        compile_aarch64_from_nfd1(&trailing),
        compile_riscv64_from_nfd1(&trailing),
        compile_wasm32_from_nfd1(&trailing),
    ] {
        let err = res.expect_err("trailing byte must fail closed");
        assert!(
            err.contains(E_FLAT_DAG_TRAILING_BYTES),
            "expected {E_FLAT_DAG_TRAILING_BYTES}, got: {err}"
        );
    }
    let mt_trailing_err = lower_nfd1_to_multi_target_npkg_v3(&trailing)
        .expect_err("trailing byte must fail closed in multi-target");
    assert_eq!(mt_trailing_err.code, "E_MULTI_TARGET_NFD1_DECODE_FAILED");
    assert!(
        mt_trailing_err.message.contains(E_FLAT_DAG_TRAILING_BYTES),
        "expected {E_FLAT_DAG_TRAILING_BYTES}, got: {}",
        mt_trailing_err.message
    );

    // 5. Empty & truncated NFD1 buffers
    for bad_slice in [&[][..], &valid_wire[..16]] {
        assert!(compile_x86_canonical_from_nfd1(bad_slice).is_err());
        assert!(compile_x86_regalloc_from_nfd1(bad_slice).is_err());
        assert!(compile_aarch64_from_nfd1(bad_slice).is_err());
        assert!(compile_riscv64_from_nfd1(bad_slice).is_err());
        assert!(compile_wasm32_from_nfd1(bad_slice).is_err());
        let mt_trunc_err = lower_nfd1_to_multi_target_npkg_v3(bad_slice)
            .expect_err("truncated NFD1 must fail closed in multi-target");
        assert_eq!(mt_trunc_err.code, "E_MULTI_TARGET_NFD1_DECODE_FAILED");
    }

    // 6. Wrong root kind: RefinedTypeRoot instead of StoreWorldProgRoot
    let refined_ty =
        CanonicalRefinedType::unrefined(RefinePrimType::U64).expect("build CanonicalRefinedType");
    let refined_arena =
        FlatDagArena::from_canonical_refined_type(&refined_ty).expect("lower refined type");
    let refined_wire = refined_arena.encode_nfd1().expect("encode refined NFD1");
    for res in [
        compile_x86_canonical_from_nfd1(&refined_wire),
        compile_x86_regalloc_from_nfd1(&refined_wire),
        compile_aarch64_from_nfd1(&refined_wire),
        compile_riscv64_from_nfd1(&refined_wire),
        compile_wasm32_from_nfd1(&refined_wire),
    ] {
        let err = res.expect_err("RefinedTypeRoot must fail closed");
        assert!(
            err.contains(E_FLAT_DAG_ROOT_TYPE_MISMATCH),
            "expected {E_FLAT_DAG_ROOT_TYPE_MISMATCH}, got: {err}"
        );
    }
    let mt_refined_err = lower_nfd1_to_multi_target_npkg_v3(&refined_wire)
        .expect_err("RefinedTypeRoot must fail closed in multi-target");
    assert_eq!(mt_refined_err.code, "E_MULTI_TARGET_NFD1_DECODE_FAILED");
    assert!(
        mt_refined_err
            .message
            .contains(E_FLAT_DAG_ROOT_TYPE_MISMATCH),
        "expected {E_FLAT_DAG_ROOT_TYPE_MISMATCH}, got: {}",
        mt_refined_err.message
    );

    // 7. Wrong root kind: bare StoreWorldStmt (SwNop) instead of StoreWorldProgRoot
    let stmt_arena =
        FlatDagArena::from_store_world_stmt(&StoreWorldStmt::Nop).expect("lower bare stmt");
    let stmt_wire = stmt_arena.encode_nfd1().expect("encode bare stmt NFD1");
    for res in [
        compile_x86_canonical_from_nfd1(&stmt_wire),
        compile_x86_regalloc_from_nfd1(&stmt_wire),
        compile_aarch64_from_nfd1(&stmt_wire),
        compile_riscv64_from_nfd1(&stmt_wire),
        compile_wasm32_from_nfd1(&stmt_wire),
    ] {
        let err = res.expect_err("bare SwNop root must fail closed");
        assert!(
            err.contains(E_FLAT_DAG_ROOT_TYPE_MISMATCH),
            "expected {E_FLAT_DAG_ROOT_TYPE_MISMATCH}, got: {err}"
        );
    }
    let mt_stmt_err = lower_nfd1_to_multi_target_npkg_v3(&stmt_wire)
        .expect_err("bare SwNop root must fail closed in multi-target");
    assert_eq!(mt_stmt_err.code, "E_MULTI_TARGET_NFD1_DECODE_FAILED");
    assert!(
        mt_stmt_err.message.contains(E_FLAT_DAG_ROOT_TYPE_MISMATCH),
        "expected {E_FLAT_DAG_ROOT_TYPE_MISMATCH}, got: {}",
        mt_stmt_err.message
    );

    // 8. Whitespace-only export name rejected fail-closed in multi-target named entry point
    let empty_name_err = lower_nfd1_to_multi_target_npkg_v3_with_export(&valid_wire, "   ")
        .expect_err("whitespace export_name must fail closed");
    assert_eq!(empty_name_err.code, "E_MULTI_TARGET_NFD1_DECODE_FAILED");
    assert!(
        empty_name_err
            .message
            .contains(E_FLAT_DAG_INVALID_EXPORT_NAME),
        "expected {E_FLAT_DAG_INVALID_EXPORT_NAME}, got: {}",
        empty_name_err.message
    );
}

#[test]
fn invalid_export_names_fail_closed_without_trimming_across_all_nfd1_entrypoints() {
    let src = read_os_kernel("os_nvme_boot_init.nssa");
    let (_arena, valid_wire) = encode_nssa_to_nfd1(&src);

    let too_long = "a".repeat(129);
    let invalid_names = [
        "",
        "   ",
        "  foo  ",
        "bad\n\0name",
        "123abc",
        too_long.as_str(),
        "foo-bar",
        "foo\tbar",
        "café",
    ];

    for bad_name in invalid_names {
        let lift_err = decode_and_lift_nfd1_program(&valid_wire, bad_name)
            .expect_err("decode_and_lift_nfd1_program must reject invalid export_name");
        assert!(
            lift_err.contains(E_FLAT_DAG_INVALID_EXPORT_NAME),
            "decode_and_lift_nfd1_program({bad_name:?}): expected {E_FLAT_DAG_INVALID_EXPORT_NAME}, got: {lift_err}"
        );

        let wasm_err = compile_wasm32_from_nfd1_with_export(&valid_wire, bad_name)
            .expect_err("compile_wasm32_from_nfd1_with_export must reject invalid export_name");
        assert!(
            wasm_err.contains(E_FLAT_DAG_INVALID_EXPORT_NAME),
            "compile_wasm32_from_nfd1_with_export({bad_name:?}): expected {E_FLAT_DAG_INVALID_EXPORT_NAME}, got: {wasm_err}"
        );

        let mt_err = lower_nfd1_to_multi_target_npkg_v3_with_export(&valid_wire, bad_name)
            .expect_err(
                "lower_nfd1_to_multi_target_npkg_v3_with_export must reject invalid export_name",
            );
        assert_eq!(mt_err.code, "E_MULTI_TARGET_NFD1_DECODE_FAILED");
        assert!(
            mt_err.message.contains(E_FLAT_DAG_INVALID_EXPORT_NAME),
            "lower_nfd1_to_multi_target_npkg_v3_with_export({bad_name:?}): expected {E_FLAT_DAG_INVALID_EXPORT_NAME}, got: {}",
            mt_err.message
        );
    }

    // Boundary valid identifiers (exact 128-byte ASCII identifier & leading underscore) succeed.
    let max_valid = "a".repeat(128);
    for good_name in ["_a", "_Z0_9", max_valid.as_str()] {
        let decoded = decode_and_lift_nfd1_program(&valid_wire, good_name)
            .unwrap_or_else(|e| panic!("valid export_name `{good_name}` failed lift: {e}"));
        assert_eq!(decoded.program.fn_name(), good_name);
        let wasm = compile_wasm32_from_nfd1_with_export(&valid_wire, good_name)
            .unwrap_or_else(|e| panic!("valid export_name `{good_name}` failed wasm32: {e}"));
        validate_wasm_module_bytes(&wasm.machine_code, &WasmImportPolicy::deny_all())
            .unwrap_or_else(|e| panic!("valid export_name `{good_name}` invalid wasm32: {e}"));
    }
}

fn build_deep_left_skewed_sw_pair_nfd1(pair_depth: usize) -> Vec<u8> {
    const TAG_SW_NOP: u8 = 0x20;
    const TAG_SW_SET_CONST: u8 = 0x21;
    const TAG_SW_PAIR: u8 = 0x2D;
    const TAG_SW_ENTRY_PRE: u8 = 0x30;
    const TAG_SW_PROG_ROOT: u8 = 0x34;

    let hash_node = |payload: &[u8]| -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(FLAT_DAG_NODE_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(payload);
        *h.finalize().as_bytes()
    };

    let mut wire_nodes: Vec<Vec<u8>> = Vec::with_capacity(pair_depth + 4);
    let mut digests: Vec<[u8; 32]> = Vec::with_capacity(pair_depth + 4);

    // Node 0: SwSetConst { dst: 0, imm: 42 }
    let mut set_const = Vec::with_capacity(13);
    set_const.push(TAG_SW_SET_CONST);
    set_const.extend_from_slice(&0u32.to_le_bytes());
    set_const.extend_from_slice(&42u64.to_le_bytes());
    digests.push(hash_node(&set_const));
    wire_nodes.push(set_const);

    // Node 1: SwNop
    let nop = vec![TAG_SW_NOP];
    digests.push(hash_node(&nop));
    wire_nodes.push(nop);

    // Nodes 2..=(pair_depth + 1): left-skewed SwPair spine `Pair(prev, Nop)`
    let mut cur_left: u32 = 0;
    for _ in 0..pair_depth {
        let mut wire = Vec::with_capacity(9);
        wire.push(TAG_SW_PAIR);
        wire.extend_from_slice(&cur_left.to_le_bytes());
        wire.extend_from_slice(&1u32.to_le_bytes());

        let mut dig_body = Vec::with_capacity(65);
        dig_body.push(TAG_SW_PAIR);
        dig_body.extend_from_slice(&digests[cur_left as usize]);
        dig_body.extend_from_slice(&digests[1]);

        let next_idx = u32::try_from(wire_nodes.len()).expect("node count fits u32");
        digests.push(hash_node(&dig_body));
        wire_nodes.push(wire);
        cur_left = next_idx;
    }

    // Node (pair_depth + 2): empty SwEntryPre
    let mut entry_pre = Vec::with_capacity(22);
    entry_pre.push(TAG_SW_ENTRY_PRE);
    entry_pre.push(0u8); // has_world_token = false
    for _ in 0..5 {
        entry_pre.extend_from_slice(&0u32.to_le_bytes());
    }
    let entry_pre_idx = u32::try_from(wire_nodes.len()).expect("entry_pre idx fits u32");
    digests.push(hash_node(&entry_pre));
    wire_nodes.push(entry_pre);

    // Node (pair_depth + 3): StoreWorldProgRoot { arity: 1, num_slots: 4, frame_bytes: 32, ret_slot: 0 }
    let mut root_wire = Vec::with_capacity(37);
    let mut root_dig = Vec::with_capacity(93);
    root_wire.push(TAG_SW_PROG_ROOT);
    root_dig.push(TAG_SW_PROG_ROOT);
    for header_word in [1u32, 4u32, 32u32, 0u32] {
        root_wire.extend_from_slice(&header_word.to_le_bytes());
        root_dig.extend_from_slice(&header_word.to_le_bytes());
    }
    root_wire.extend_from_slice(&cur_left.to_le_bytes());
    root_dig.extend_from_slice(&digests[cur_left as usize]);
    root_wire.extend_from_slice(&entry_pre_idx.to_le_bytes());
    root_dig.extend_from_slice(&digests[entry_pre_idx as usize]);
    for _ in 0..3 {
        root_wire.extend_from_slice(&0u32.to_le_bytes());
        root_dig.extend_from_slice(&0u32.to_le_bytes());
    }
    let root_idx = u32::try_from(wire_nodes.len()).expect("root idx fits u32");
    let root_digest = hash_node(&root_dig);
    digests.push(root_digest);
    wire_nodes.push(root_wire);

    let node_count = u32::try_from(wire_nodes.len()).expect("total node_count fits u32");
    let mut out = Vec::with_capacity(48 + wire_nodes.len() * 12);
    out.extend_from_slice(FLAT_DAG_WIRE_MAGIC);
    out.extend_from_slice(&node_count.to_le_bytes());
    out.extend_from_slice(&root_idx.to_le_bytes());
    out.extend_from_slice(&root_digest);
    for node_bytes in &wire_nodes {
        out.extend_from_slice(node_bytes);
    }
    out
}

#[test]
fn deep_left_skewed_sw_pair_spine_lifts_without_stack_overflow_on_2mib_thread() {
    const PAIR_DEPTH: usize = 3_500;
    let nfd1_wire = build_deep_left_skewed_sw_pair_nfd1(PAIR_DEPTH);

    let handle = std::thread::Builder::new()
        .name("nfd1-deep-spine-2mib".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let decoded = decode_and_lift_nfd1_program(&nfd1_wire, "deep_spine_entry")
                .expect("deep left-skewed SwPair spine must lift cleanly without stack overflow");
            assert_eq!(decoded.program.fn_name(), "deep_spine_entry");
            assert_eq!(decoded.program.arity(), 1);
            assert_eq!(decoded.program.num_slots(), 4);
            assert_eq!(decoded.program.frame_bytes(), 32);
            assert_eq!(decoded.program.ret_slot(), 0);
            assert_eq!(decoded.program.ssa_blake3(), decoded.canonical_ssa_blake3);
            assert_eq!(decoded.program.body().stmt_count(), 1);
            assert_eq!(decoded.program.body().call_count(), 0);
        })
        .expect("spawn 2 MiB test thread");
    handle
        .join()
        .expect("2 MiB thread must complete without stack overflow or panic");
}

#[test]
fn verify_multi_target_bundle_rejects_residual_assumptions_lap_and_wasm_rtl_metadata_tamper() {
    let src = read_os_kernel("os_nvme_boot_init.nssa");
    let baseline = lower_nssa_to_multi_target_npkg_v3(&src).expect("lower baseline 5-target");
    verify_multi_target_bundle(&baseline).expect("baseline verifies");

    // 1. Tampering residual_assumptions without recomputing slice_blake3 fails digest check.
    let mut tampered_assump = baseline.clone();
    tampered_assump.slices[0]
        .residual_assumptions
        .push("InjectedExtraAssumption".to_string());
    let err = verify_multi_target_bundle(&tampered_assump)
        .expect_err("tampered residual_assumptions MUST fail slice digest check");
    assert_eq!(err.code, "E_MULTI_TARGET_SLICE_DIGEST_MISMATCH");

    // 2. Replacing required residual assumption fails tier honesty across ALL 5 targets.
    for idx in 0..baseline.slices.len() {
        let mut bad_tier = baseline.clone();
        bad_tier.slices[idx].residual_assumptions = vec!["NonCanonicalDisclosure".to_string()];
        let err = verify_multi_target_bundle(&bad_tier)
            .expect_err("missing required per-target residual assumption MUST fail closed");
        assert_eq!(
            err.code, "E_MULTI_TARGET_DISHONEST_TIER",
            "slice {} ({}) must reject missing required assumption",
            idx, bad_tier.slices[idx].target_tag
        );
    }

    // 3. Flipping lap_roundtrip_verified MUST fail slice digest check.
    let mut tampered_lap = baseline.clone();
    let a64_slice = tampered_lap
        .slices
        .iter_mut()
        .find(|s| s.target == MultiTargetSliceKind::Aarch64)
        .expect("aarch64 slice");
    a64_slice.lap_roundtrip_verified = !a64_slice.lap_roundtrip_verified;
    let err = verify_multi_target_bundle(&tampered_lap)
        .expect_err("tampered lap_roundtrip_verified MUST fail slice digest check");
    assert_eq!(err.code, "E_MULTI_TARGET_SLICE_DIGEST_MISMATCH");

    // 4. Attaching rtl_metadata to Wasm32 MUST fail closed as malformed.
    let mut wasm_with_rtl = baseline.clone();
    let rtl_meta = baseline
        .slices
        .iter()
        .find(|s| s.target == MultiTargetSliceKind::RtlVerilog)
        .and_then(|s| s.rtl_metadata.clone())
        .expect("rtl slice metadata");
    let wasm_slice = wasm_with_rtl
        .slices
        .iter_mut()
        .find(|s| s.target == MultiTargetSliceKind::Wasm32)
        .expect("wasm32 slice");
    wasm_slice.rtl_metadata = Some(rtl_meta);
    let err = verify_multi_target_bundle(&wasm_with_rtl)
        .expect_err("attaching rtl_metadata to Wasm32 MUST fail closed");
    assert_eq!(err.code, "E_MULTI_TARGET_SLICE_MALFORMED");
}

#[test]
fn compute_store_world_spec_id_iterative_matches_canonical_json_digest_bit_for_bit() {
    #[derive(Serialize)]
    struct ReferenceSpecPayload<'a> {
        fn_name: &'a str,
        arity: usize,
        num_slots: usize,
        ret_slot: usize,
        pure_spec_ast: &'a NobleStoreWorldStmt,
        spec_sem_id: &'a str,
    }

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let rich_kernel = r#"
@pre writable_const 0 128
@pre readable_const 1 128
fn spec_id_parity_all_ops(buf.u8 %dst, buf.u8 %src, %cnt: i64, %seed: i64) -> i64 {
  %zero = const 0
  %one = const 1
  %mask = const 0x38
  let mut %acc = copy %seed
  if %cnt {
    for %i in 0..%cnt {
      %off = i64.and %i, %mask
      %w_le = buf.load.u64 %src, %off
      %w_be = buf.load_be.u64 %src, %off
      %mix = i64.xor %w_le, %w_be
      %acc = i64.add %acc, %mix
      buf.store.u64 %dst, %off, %acc
      buf.store_be.u64 %dst, %off, %mix
      %stop = i64.eq %mix, %zero
      break_if %stop
    }
  } else {
    %acc = i64.add %acc, %one
  }
  ret %acc
}
"#;

    let mut sources: Vec<String> = REAL_OS_KERNELS.iter().map(|k| read_os_kernel(k)).collect();
    sources.push(rich_kernel.to_string());

    for src in &sources {
        let prog = parse_noble_ssa_store_world(src, &reg).expect("parse .nssa");
        let iterative = compute_store_world_spec_id(&prog).expect("iterative spec_id");
        let reference = canonical_blake3_domain(
            DOMAIN_SPEC,
            &ReferenceSpecPayload {
                fn_name: prog.fn_name(),
                arity: prog.arity(),
                num_slots: prog.num_slots(),
                ret_slot: prog.ret_slot(),
                pure_spec_ast: prog.body(),
                spec_sem_id: MULTI_TARGET_SPEC_SEM_ID,
            },
        )
        .expect("reference canonical spec_id");
        assert_eq!(
            iterative,
            reference,
            "iterative spec_id must match canonical_blake3_domain bit-for-bit for `{}`",
            prog.fn_name()
        );
    }
}

fn build_crafted_sw_nfd1(
    arity: u32,
    num_slots: u32,
    frame_bytes: u32,
    entry_pre_payload: Vec<u8>,
) -> Vec<u8> {
    const TAG_SW_SET_CONST: u8 = 0x21;
    const TAG_SW_PROG_ROOT: u8 = 0x34;

    let hash_node = |payload: &[u8]| -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(FLAT_DAG_NODE_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(payload);
        *h.finalize().as_bytes()
    };

    // Node 0: SwSetConst { dst: 0, imm: 7 }
    let mut set_const = Vec::with_capacity(13);
    set_const.push(TAG_SW_SET_CONST);
    set_const.extend_from_slice(&0u32.to_le_bytes());
    set_const.extend_from_slice(&7u64.to_le_bytes());
    let body_dig = hash_node(&set_const);

    // Node 1: SwEntryPre (custom payload starting with TAG_SW_ENTRY_PRE = 0x30)
    let entry_pre_dig = hash_node(&entry_pre_payload);

    // Node 2: StoreWorldProgRoot
    let mut root_wire = Vec::with_capacity(37);
    let mut root_dig = Vec::with_capacity(93);
    root_wire.push(TAG_SW_PROG_ROOT);
    root_dig.push(TAG_SW_PROG_ROOT);
    for word in [arity, num_slots, frame_bytes, 0u32] {
        root_wire.extend_from_slice(&word.to_le_bytes());
        root_dig.extend_from_slice(&word.to_le_bytes());
    }
    root_wire.extend_from_slice(&0u32.to_le_bytes()); // body = node 0
    root_dig.extend_from_slice(&body_dig);
    root_wire.extend_from_slice(&1u32.to_le_bytes()); // entry_pre = node 1
    root_dig.extend_from_slice(&entry_pre_dig);
    for _ in 0..3 {
        root_wire.extend_from_slice(&0u32.to_le_bytes());
        root_dig.extend_from_slice(&0u32.to_le_bytes());
    }
    let root_digest = hash_node(&root_dig);

    let mut out = Vec::new();
    out.extend_from_slice(FLAT_DAG_WIRE_MAGIC);
    out.extend_from_slice(&3u32.to_le_bytes()); // node_count
    out.extend_from_slice(&2u32.to_le_bytes()); // root_idx
    out.extend_from_slice(&root_digest);
    out.extend_from_slice(&set_const);
    out.extend_from_slice(&entry_pre_payload);
    out.extend_from_slice(&root_wire);
    out
}

fn encode_sw_entry_pre_node(
    readable_const: &[(u32, u64)],
    writable_const: &[(u32, u64)],
    readable_slices: &[(u32, u32, u64)],
    writable_tables: &[(u32, u32, u64, u64)],
    arg_bounds: &[(u32, u64, u64)],
) -> Vec<u8> {
    const TAG_SW_ENTRY_PRE: u8 = 0x30;
    let mut buf = Vec::new();
    buf.push(TAG_SW_ENTRY_PRE);
    buf.push(1u8); // has_world_token = true
    buf.extend_from_slice(
        &u32::try_from(readable_const.len())
            .expect("len")
            .to_le_bytes(),
    );
    for &(a, n) in readable_const {
        buf.extend_from_slice(&a.to_le_bytes());
        buf.extend_from_slice(&n.to_le_bytes());
    }
    buf.extend_from_slice(
        &u32::try_from(writable_const.len())
            .expect("len")
            .to_le_bytes(),
    );
    for &(a, n) in writable_const {
        buf.extend_from_slice(&a.to_le_bytes());
        buf.extend_from_slice(&n.to_le_bytes());
    }
    buf.extend_from_slice(
        &u32::try_from(readable_slices.len())
            .expect("len")
            .to_le_bytes(),
    );
    for &(p, l, m) in readable_slices {
        buf.extend_from_slice(&p.to_le_bytes());
        buf.extend_from_slice(&l.to_le_bytes());
        buf.extend_from_slice(&m.to_le_bytes());
    }
    buf.extend_from_slice(
        &u32::try_from(writable_tables.len())
            .expect("len")
            .to_le_bytes(),
    );
    for &(p, c, stride, cap) in writable_tables {
        buf.extend_from_slice(&p.to_le_bytes());
        buf.extend_from_slice(&c.to_le_bytes());
        buf.extend_from_slice(&stride.to_le_bytes());
        buf.extend_from_slice(&cap.to_le_bytes());
    }
    buf.extend_from_slice(&u32::try_from(arg_bounds.len()).expect("len").to_le_bytes());
    for &(a, lo, hi) in arg_bounds {
        buf.extend_from_slice(&a.to_le_bytes());
        buf.extend_from_slice(&lo.to_le_bytes());
        buf.extend_from_slice(&hi.to_le_bytes());
    }
    buf
}

#[test]
fn invalid_entry_pre_and_non_canonical_frame_bytes_via_nfd1_fail_closed() {
    let empty_pre = encode_sw_entry_pre_node(&[], &[], &[], &[], &[]);

    // Sanity: canonical frame_bytes=32 for num_slots=4 and valid entry_pre succeeds.
    let valid_wire = build_crafted_sw_nfd1(1, 4, 32, empty_pre.clone());
    decode_and_lift_nfd1_program(&valid_wire, "valid_entry").expect("canonical NFD1 lifts");

    let cases: Vec<(&str, Vec<u8>)> = vec![
        (
            "non-canonical frame_bytes=48 for num_slots=4",
            build_crafted_sw_nfd1(1, 4, 48, empty_pre),
        ),
        (
            "readable_const arg >= arity",
            build_crafted_sw_nfd1(
                1,
                4,
                32,
                encode_sw_entry_pre_node(&[(1, 64)], &[], &[], &[], &[]),
            ),
        ),
        (
            "writable_const len >= 2^62",
            build_crafted_sw_nfd1(
                1,
                4,
                32,
                encode_sw_entry_pre_node(&[], &[(0, 1u64 << 62)], &[], &[], &[]),
            ),
        ),
        (
            "readable_slices max_len >= 2^62",
            build_crafted_sw_nfd1(
                2,
                4,
                32,
                encode_sw_entry_pre_node(&[], &[], &[(0, 1, 1u64 << 62)], &[], &[]),
            ),
        ),
        (
            "writable_tables ptr_arg >= arity",
            build_crafted_sw_nfd1(
                1,
                4,
                32,
                encode_sw_entry_pre_node(&[], &[], &[], &[(1, 0, 8, 15)], &[]),
            ),
        ),
        (
            "writable_tables (max_cap + 1) >= 2^(62 - shift)",
            build_crafted_sw_nfd1(
                2,
                4,
                32,
                encode_sw_entry_pre_node(&[], &[], &[], &[(0, 1, 8, (1u64 << 59) - 1)], &[]),
            ),
        ),
        (
            "arg_bounds lo > hi",
            build_crafted_sw_nfd1(
                1,
                4,
                32,
                encode_sw_entry_pre_node(&[], &[], &[], &[], &[(0, 100, 50)]),
            ),
        ),
    ];

    for (label, wire) in cases {
        let lift_err = decode_and_lift_nfd1_program(&wire, "bad_entry").expect_err(&format!(
            "{label}: decode_and_lift_nfd1_program MUST fail closed"
        ));
        assert!(
            lift_err.contains("E_FLAT_DAG_PROGRAM_INVALID") && lift_err.contains("E_SW_PARSE"),
            "{label}: expected E_FLAT_DAG_PROGRAM_INVALID + E_SW_PARSE, got: {lift_err}"
        );
        let mt_err = lower_nfd1_to_multi_target_npkg_v3(&wire)
            .expect_err(&format!("{label}: multi-target lowering MUST fail closed"));
        assert_eq!(mt_err.code, "E_MULTI_TARGET_NFD1_DECODE_FAILED");
    }
}

#[test]
fn deep_left_skewed_sw_pair_spine_multi_target_no_stack_overflow_on_2mib_thread() {
    const PAIR_DEPTH: usize = 3_500;
    let deep_wire = build_deep_left_skewed_sw_pair_nfd1(PAIR_DEPTH);
    let shallow_wire = build_deep_left_skewed_sw_pair_nfd1(32);

    let handle = std::thread::Builder::new()
        .name("nfd1-deep-multi-target-2mib".to_string())
        .stack_size(2 * 1024 * 1024)
        .spawn(move || {
            let decoded = decode_and_lift_nfd1_program(&deep_wire, "deep_mt_entry")
                .expect("deep spine lifts without stack overflow");
            let spec_id = compute_store_world_spec_id(&decoded.program)
                .expect("iterative spec_id must succeed on depth=3500 spine");
            assert_eq!(spec_id.len(), 64);

            // Exceeds MAX_RTL_STMT_NODES (4096): must reject cleanly without stack overflow.
            let err = lower_nfd1_to_multi_target_npkg_v3(&deep_wire)
                .expect_err("depth=3500 spine exceeds MAX_RTL_STMT_NODES and must fail cleanly");
            assert_eq!(err.code, "E_MULTI_TARGET_UNSUPPORTED_OP");
            assert!(
                err.message.contains("4096"),
                "expected MAX_RTL_STMT_NODES budget error, got: {}",
                err.message
            );

            // Valid spine within MAX_RTL_STMT_NODES completes all 5 targets cleanly on 2 MiB stack.
            let bundle = lower_nfd1_to_multi_target_npkg_v3(&shallow_wire)
                .expect("depth=32 spine lowers across all 5 targets on 2 MiB stack");
            verify_multi_target_bundle(&bundle).expect("depth=32 bundle verifies");
            assert_eq!(bundle.slices.len(), 5);
        })
        .expect("spawn 2 MiB thread");
    handle
        .join()
        .expect("2 MiB thread must complete without stack overflow or panic");
}
