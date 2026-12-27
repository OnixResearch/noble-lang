#![forbid(unsafe_code)]
//! End-to-end tests proving direct store-native `NFD1` lowering in `noble-lower::flat_dag_bridge`
//! compiles real OS kernels directly from hash-consed binary DAGs into 100% bit-identical
//! x86-64 (canonical AND regalloc) and WebAssembly 1.0 (`wasm32`) machine code without ever
//! re-parsing `.nssa` source text.

use std::path::PathBuf;

use noble_lower::flat_dag_bridge::{
    compile_wasm32_from_nfd1, compile_wasm32_from_nfd1_with_export,
    compile_x86_canonical_from_nfd1, compile_x86_regalloc_from_nfd1, TARGET_ARCH_WASM32,
    TARGET_ARCH_X86_64_CANONICAL, TARGET_ARCH_X86_64_REGALLOC,
};
use noble_lower::store_world_emit::compile_store_world_ssa_to_linked_elf;
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_lower::wasm_emit::{
    lower_store_world_source_to_wasm, validate_wasm_module_bytes, WasmEmitOptions, WasmImportPolicy,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_verify_ext::flat_ssa_dag::{
    FlatDagArena, E_FLAT_DAG_DIGEST_MISMATCH, E_FLAT_DAG_MAGIC, E_FLAT_DAG_ROOT_TYPE_MISMATCH,
    E_FLAT_DAG_TRAILING_BYTES,
};
use noble_verify_ext::noble_ssa_ast::{
    parse_store_world_ssa, parse_store_world_ssa_with_resolver, BuiltinCalleeResolver,
    StoreWorldStmt,
};
use noble_verify_ext::refinement_types::{CanonicalRefinedType, RefinePrimType};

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

    // Leaf-only regalloc backend must reject non-leaf builtin calls fail-closed.
    let ra_err = compile_x86_regalloc_from_nfd1(&wire)
        .expect_err("leaf regalloc must reject builtin call sites");
    assert!(
        ra_err.contains("E_REGALLOC_NON_LEAF"),
        "expected E_REGALLOC_NON_LEAF, got: {ra_err}"
    );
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
        compile_wasm32_from_nfd1(&tamper_hdr),
    ] {
        let err = res.expect_err("1-bit header tamper must fail closed");
        assert!(
            err.contains(E_FLAT_DAG_DIGEST_MISMATCH),
            "expected {E_FLAT_DAG_DIGEST_MISMATCH}, got: {err}"
        );
    }

    // 2. 1-bit tamper in node payload (last byte of wire)
    let mut tamper_body = valid_wire.clone();
    let last_idx = tamper_body.len() - 1;
    tamper_body[last_idx] ^= 0x01;
    for res in [
        compile_x86_canonical_from_nfd1(&tamper_body),
        compile_x86_regalloc_from_nfd1(&tamper_body),
        compile_wasm32_from_nfd1(&tamper_body),
    ] {
        let err = res.expect_err("1-bit body tamper must fail closed");
        assert!(!err.is_empty(), "body tamper must report fail-closed error");
    }

    // 3. Bad magic prefix
    let mut bad_magic = valid_wire.clone();
    bad_magic[0..4].copy_from_slice(b"NOPE");
    for res in [
        compile_x86_canonical_from_nfd1(&bad_magic),
        compile_x86_regalloc_from_nfd1(&bad_magic),
        compile_wasm32_from_nfd1(&bad_magic),
    ] {
        let err = res.expect_err("bad magic must fail closed");
        assert!(
            err.contains(E_FLAT_DAG_MAGIC),
            "expected {E_FLAT_DAG_MAGIC}, got: {err}"
        );
    }

    // 4. Trailing garbage byte
    let mut trailing = valid_wire.clone();
    trailing.push(0x00);
    for res in [
        compile_x86_canonical_from_nfd1(&trailing),
        compile_x86_regalloc_from_nfd1(&trailing),
        compile_wasm32_from_nfd1(&trailing),
    ] {
        let err = res.expect_err("trailing byte must fail closed");
        assert!(
            err.contains(E_FLAT_DAG_TRAILING_BYTES),
            "expected {E_FLAT_DAG_TRAILING_BYTES}, got: {err}"
        );
    }

    // 5. Empty & truncated NFD1 buffers
    for bad_slice in [&[][..], &valid_wire[..16]] {
        assert!(compile_x86_canonical_from_nfd1(bad_slice).is_err());
        assert!(compile_x86_regalloc_from_nfd1(bad_slice).is_err());
        assert!(compile_wasm32_from_nfd1(bad_slice).is_err());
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
        compile_wasm32_from_nfd1(&refined_wire),
    ] {
        let err = res.expect_err("RefinedTypeRoot must fail closed");
        assert!(
            err.contains(E_FLAT_DAG_ROOT_TYPE_MISMATCH),
            "expected {E_FLAT_DAG_ROOT_TYPE_MISMATCH}, got: {err}"
        );
    }

    // 7. Wrong root kind: bare StoreWorldStmt (SwNop) instead of StoreWorldProgRoot
    let stmt_arena =
        FlatDagArena::from_store_world_stmt(&StoreWorldStmt::Nop).expect("lower bare stmt");
    let stmt_wire = stmt_arena.encode_nfd1().expect("encode bare stmt NFD1");
    for res in [
        compile_x86_canonical_from_nfd1(&stmt_wire),
        compile_x86_regalloc_from_nfd1(&stmt_wire),
        compile_wasm32_from_nfd1(&stmt_wire),
    ] {
        let err = res.expect_err("bare SwNop root must fail closed");
        assert!(
            err.contains(E_FLAT_DAG_ROOT_TYPE_MISMATCH),
            "expected {E_FLAT_DAG_ROOT_TYPE_MISMATCH}, got: {err}"
        );
    }
}
