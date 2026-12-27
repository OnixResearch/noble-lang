#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::path::PathBuf;

use noble_pcc_elf_core::blake3_core::blake3_hash_domain_nul_payload;
use noble_ssa_ast::{
    ast::{
        AstError, Blake3Hex, CalleeLookup, ResolvedBuiltinCallee, ResolvedSwCallee,
        ResolvedSwImport, ResolvedSwTarget, StoreWorldEntryPre, StoreWorldStmt,
    },
    builtins::BuiltinCalleeResolver,
    parser::{parse_store_world_ssa, parse_store_world_ssa_with_resolver},
};
use noble_verify_ext::{
    flat_ssa_dag::{
        count_canon_pred_tree_nodes, count_store_world_stmt_tree_nodes, FlatDagArena,
        E_FLAT_DAG_CAPACITY_EXCEEDED, E_FLAT_DAG_CYCLE, E_FLAT_DAG_DIGEST_MISMATCH,
        E_FLAT_DAG_DUPLICATE_NODE, E_FLAT_DAG_EMPTY, E_FLAT_DAG_INVALID_TAG, E_FLAT_DAG_MAGIC,
        E_FLAT_DAG_NON_CANONICAL_ORDER, E_FLAT_DAG_ROOT_TYPE_MISMATCH, E_FLAT_DAG_TRAILING_BYTES,
        E_FLAT_DAG_TRUNCATED, E_FLAT_DAG_VERSION, FLAT_DAG_NODE_DOMAIN, FLAT_DAG_WIRE_MAGIC,
        MAX_FLAT_DAG_ARITY, MAX_FLAT_DAG_BYTES, MAX_FLAT_DAG_NODES,
    },
    recipe::alpha_rename_nssa_ident,
    refinement_types::{
        canonicalize_pred_with_binder, parse_refine_pred, CanonCmpOp, CanonRefineExpr,
        CanonRefinePred, CanonicalRefinedType, PodFieldDecl, PodStructDecl, RefineBaseType,
        RefinePred, RefinePrimType, RefinedTypeRef, RefinementTypeEnv, E_REFINE_BINDER_CAPTURE,
        E_REFINE_CAPACITY_EXCEEDED, MAX_REFINE_STRUCT_FIELDS, MAX_REFINE_STRUCT_INVS,
    },
    vcgen_refine_pipeline::refinements::{
        desugar_and_check_refinement_module, ResolvedParamType,
        MAX_REFINE_STRUCT_INVS as VCGEN_MAX_REFINE_STRUCT_INVS,
    },
};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("crates/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

fn make_refined(
    prim: RefinePrimType,
    pred_src: &str,
    binder: Option<&str>,
    free_vars: &[&str],
) -> CanonicalRefinedType {
    let pred = parse_refine_pred(pred_src).expect("parse_refine_pred");
    let allowed: BTreeSet<String> = free_vars.iter().map(|s| (*s).to_string()).collect();
    canonicalize_pred_with_binder(prim, &pred, binder, &allowed).expect("canonicalize")
}

struct MockSwResolver;

impl CalleeLookup for MockSwResolver {
    fn resolve_builtin(
        &self,
        h: &str,
        arity: usize,
        idx: usize,
    ) -> Result<ResolvedBuiltinCallee, AstError> {
        BuiltinCalleeResolver::with_builtin_proved_kernels().resolve_builtin(h, arity, idx)
    }

    fn resolve_sw(&self, h: &str, arity: usize, idx: usize) -> Result<ResolvedSwTarget, AstError> {
        let mut ep = StoreWorldEntryPre::default();
        ep.writable_const.push((0, 64));
        if h.starts_with("11111111") {
            let dig = Blake3Hex::from_digest_bytes(&[0x11u8; 32]);
            Ok(ResolvedSwTarget::V1Callee(ResolvedSwCallee {
                callee_idx: idx,
                depth: 1,
                arity,
                static_stack_bytes: 64,
                canonical_name: "mock_v1_helper".to_string(),
                ssa_blake3: dig.clone(),
                raw_text_blake3: dig,
                entry_pre: ep,
            }))
        } else if h.starts_with("22222222") {
            let dig = Blake3Hex::from_digest_bytes(&[0x22u8; 32]);
            Ok(ResolvedSwTarget::V2Import(ResolvedSwImport {
                callee_idx: idx,
                depth: 1,
                arity,
                static_stack_bytes: 48,
                diagnostic_label: "mock_v2_import".to_string(),
                import_id_hex: dig,
                entry_pre: ep,
            }))
        } else {
            Err(AstError::new("E_SW_CALLEE_UNKNOWN_HASH", h))
        }
    }
}

#[test]
fn real_os_kernels_lossless_roundtrip_and_hash_consing_dedup() {
    let root = repo_root();
    let kernel_files = [
        "kernels/os/os_nvme_boot_init.nssa",
        "kernels/os/os_linear_ring.nssa",
        "kernels/os/os_cap_arena.nssa",
        "kernels/os/os_nvme_queue.nssa",
        "kernels/os/os_kv_engine.nssa",
    ];

    for rel in kernel_files {
        let path = root.join(rel);
        let src = std::fs::read_to_string(&path).expect("read .nssa kernel");
        let prog = parse_store_world_ssa(&src).expect("parse real OS kernel");

        let arena = FlatDagArena::from_store_world_prog(&prog).expect("lower to flat DAG");
        let wire = arena.encode_nfd1().expect("encode NFD1");
        assert!(wire.starts_with(FLAT_DAG_WIRE_MAGIC));

        let decoded = FlatDagArena::decode_nfd1(&wire).expect("decode NFD1");
        assert_eq!(
            decoded, arena,
            "decoded arena must match original for {rel}"
        );
        assert_eq!(decoded.root_digest(), arena.root_digest());

        let rebuilt = decoded
            .to_store_world_prog()
            .expect("reconstruct StoreWorld prog");
        assert_eq!(rebuilt.arity, prog.arity(), "arity mismatch for {rel}");
        assert_eq!(
            rebuilt.num_slots,
            prog.num_slots(),
            "num_slots mismatch for {rel}"
        );
        assert_eq!(
            rebuilt.frame_bytes,
            prog.frame_bytes(),
            "frame_bytes mismatch for {rel}"
        );
        assert_eq!(
            rebuilt.ret_slot,
            prog.ret_slot(),
            "ret_slot mismatch for {rel}"
        );
        assert_eq!(
            rebuilt.entry_pre,
            *prog.entry_pre(),
            "entry_pre mismatch for {rel}"
        );
        assert_eq!(rebuilt.body, *prog.body(), "body AST mismatch for {rel}");

        let rebuilt_hash = rebuilt
            .canonical_ssa_blake3()
            .expect("canonical_ssa_blake3");
        assert_eq!(
            rebuilt_hash.as_str(),
            prog.ssa_blake3(),
            "canonical_ssa_blake3 must match bit-for-bit for {rel}"
        );

        let tree_nodes = count_store_world_stmt_tree_nodes(prog.body());
        let stmt_arena = FlatDagArena::from_store_world_stmt(prog.body()).expect("lower stmt");
        assert!(
            stmt_arena.node_count() < tree_nodes,
            "expected structural hash-consing dedup on {rel}: stmt_dag_nodes={} tree_nodes={}",
            stmt_arena.node_count(),
            tree_nodes
        );
        // Full program arena adds SwEntryPre + StoreWorldProgRoot (+ callee nodes), so its total
        // node count is still strictly below `tree_nodes + 2 + callees`.
        let unconsed_prog_nodes = tree_nodes + 2 + prog.callees().len();
        assert!(
            arena.node_count() < unconsed_prog_nodes,
            "expected full-program hash-consing dedup on {rel}: dag_nodes={} unconsed={}",
            arena.node_count(),
            unconsed_prog_nodes
        );
    }
}

#[test]
fn store_world_full_feature_program_roundtrip_with_loops_calls_and_be_ops() {
    let src = r#"
@pre writable_const 0 256
@pre readable_const 1 128
@pre arg_bounds 2 0 16
fn full_feature_kernel(buf.u8 %dst, buf.u8 %src, %count: i64, %flag: i64) -> i64 {
  %c0 = const 0
  %c1 = const 1
  %c8 = const 8
  %c16 = const 16
  let mut %acc = copy %c0
  %h_builtin = call #4aff7e77(%src, %c16)
  %h_v1 = call_sw #11111111(%dst, %c8)
  %h_v2 = call_sw #22222222(%dst, %c8)
  %acc = i64.xor %h_builtin, %h_v1
  %acc = i64.add %acc, %h_v2
  for %i in 0..%count {
    %byte_off = i64.shl %i, %c1
    %v16 = buf.load_be.u16 %src, %byte_off
    buf.store_be.u16 %dst, %byte_off, %v16
    %is_zero = i64.eq %v16, %c0
    break_if %is_zero
    %acc = i64.add %acc, %v16
  }
  if %flag {
    buf.store.u64 %dst, %c0, %acc
  } else {
    buf.store.u64 %dst, %c8, %acc
  }
  ret %acc
}
"#;

    let prog =
        parse_store_world_ssa_with_resolver(src, &MockSwResolver).expect("parse full_feature");
    assert_eq!(prog.callees().len(), 1);
    assert_eq!(prog.sw_callees().len(), 1);
    assert_eq!(prog.sw_imports().len(), 1);

    let arena = FlatDagArena::from_store_world_prog(&prog).expect("lower full_feature");
    let wire = arena.encode_nfd1().expect("encode full_feature");
    let decoded = FlatDagArena::decode_nfd1(&wire).expect("decode full_feature");
    let rebuilt = decoded
        .to_store_world_prog()
        .expect("reconstruct full_feature");

    assert_eq!(rebuilt.body, *prog.body());
    assert_eq!(rebuilt.entry_pre, *prog.entry_pre());
    assert_eq!(rebuilt.callees, prog.callees());
    assert_eq!(rebuilt.sw_callees.len(), 1);
    assert_eq!(rebuilt.sw_imports.len(), 1);

    // P3-1: Verify every semantic field of sw_callees and sw_imports is preserved bit-identically
    // while non-semantic diagnostic labels are intentionally erased under alpha-canonicalization.
    let orig_swc = &prog.sw_callees()[0];
    let reb_swc = &rebuilt.sw_callees[0];
    assert_eq!(reb_swc.callee_idx, orig_swc.callee_idx);
    assert_eq!(reb_swc.depth, orig_swc.depth);
    assert_eq!(reb_swc.arity, orig_swc.arity);
    assert_eq!(reb_swc.static_stack_bytes, orig_swc.static_stack_bytes);
    assert_eq!(reb_swc.ssa_blake3, orig_swc.ssa_blake3);
    assert_eq!(reb_swc.raw_text_blake3, orig_swc.raw_text_blake3);
    assert_eq!(reb_swc.entry_pre, orig_swc.entry_pre);
    assert!(reb_swc.canonical_name.is_empty());

    let orig_imp = &prog.sw_imports()[0];
    let reb_imp = &rebuilt.sw_imports[0];
    assert_eq!(reb_imp.callee_idx, orig_imp.callee_idx);
    assert_eq!(reb_imp.depth, orig_imp.depth);
    assert_eq!(reb_imp.arity, orig_imp.arity);
    assert_eq!(reb_imp.static_stack_bytes, orig_imp.static_stack_bytes);
    assert_eq!(reb_imp.import_id_hex, orig_imp.import_id_hex);
    assert_eq!(reb_imp.entry_pre, orig_imp.entry_pre);
    assert!(reb_imp.diagnostic_label.is_empty());

    assert_eq!(
        rebuilt.canonical_ssa_blake3().expect("hash").as_str(),
        prog.ssa_blake3()
    );
}

#[test]
fn alpha_renamed_nssa_programs_produce_bit_identical_nfd1_and_root_digest() {
    let prog_a_src = r#"
// Original kernel with comments
@pre writable_const 0 256
@pre readable_const 1 256
fn alpha_orig(buf.u8 %out_buf, buf.u8 %in_buf, %iters: i64, %mode: i64) -> i64 {
  %zero = const 0
  %eight = const 8
  let mut %total = copy %zero
  for %step in 0..%iters {
    %word = buf.load.u64 %in_buf, %zero
    %total = i64.add %total, %word
    %stop = i64.eq %total, %zero
    break_if %stop
  }
  if %mode {
    buf.store.u64 %out_buf, %zero, %total
  } else {
    buf.store.u64 %out_buf, %eight, %total
  }
  ret %total
}
"#;

    let mut prog_b_src = prog_a_src.to_string();
    for (from, to) in [
        ("alpha_orig", "alpha_renamed_fn"),
        ("%out_buf", "%dst_region"),
        ("%in_buf", "%src_region"),
        ("%iters", "%loop_limit"),
        ("%mode", "%branch_sel"),
        ("%zero", "%k0"),
        ("%eight", "%k8"),
        ("%total", "%sum_acc"),
        ("%step", "%idx_var"),
        ("%word", "%loaded_qword"),
        ("%stop", "%done_flag"),
    ] {
        prog_b_src = alpha_rename_nssa_ident(&prog_b_src, from, to).expect("alpha_rename");
    }

    let prog_a = parse_store_world_ssa(prog_a_src).expect("parse A");
    let prog_b = parse_store_world_ssa(&prog_b_src).expect("parse B");
    assert_eq!(prog_a.ssa_blake3(), prog_b.ssa_blake3());

    let arena_a = FlatDagArena::from_store_world_prog(&prog_a).expect("lower A");
    let arena_b = FlatDagArena::from_store_world_prog(&prog_b).expect("lower B");
    let bytes_a = arena_a.encode_nfd1().expect("encode A");
    let bytes_b = arena_b.encode_nfd1().expect("encode B");

    assert_eq!(arena_a.root_digest(), arena_b.root_digest());
    assert_eq!(
        bytes_a, bytes_b,
        "alpha-renamed .nssa programs must produce bit-identical NFD1 bytes"
    );
}

#[test]
fn canonical_refined_types_roundtrip_dedup_and_alpha_invariance() {
    // 1. Complex predicate with repeated subexpression `(self + 1)` across 4 conjuncts.
    let complex_ty = make_refined(
        RefinePrimType::U64,
        "((self + 1) < 100) && ((self + 1) >= 2) && (((self + 1) & 1) == 0) && (((~self) ^ (self + 1)) != 0)",
        None,
        &[],
    );

    let arena = FlatDagArena::from_canonical_refined_type(&complex_ty).expect("lower refined");
    let wire = arena.encode_nfd1().expect("encode refined NFD1");
    let decoded = FlatDagArena::decode_nfd1(&wire).expect("decode refined NFD1");
    assert_eq!(decoded, arena);

    let rebuilt = decoded
        .to_canonical_refined_type()
        .expect("reconstruct CanonicalRefinedType");
    assert_eq!(rebuilt.base_prim(), complex_ty.base_prim());
    assert_eq!(rebuilt.canon_pred(), complex_ty.canon_pred());
    assert_eq!(rebuilt.canon_bytes(), complex_ty.canon_bytes());
    assert_eq!(rebuilt.refine_type_id(), complex_ty.refine_type_id());

    let tree_nodes = count_canon_pred_tree_nodes(complex_ty.canon_pred());
    assert!(
        arena.node_count() < tree_nodes,
        "hash-consing must deduplicate repeated `(self + 1)` subexpressions: dag={} tree={}",
        arena.node_count(),
        tree_nodes
    );

    // 2. Alpha-invariance & operator-orientation invariance on refinement types.
    let ty_x = make_refined(
        RefinePrimType::U32,
        "1 <= x && x <= 65535 && (x & 3) == 0",
        Some("x"),
        &[],
    );
    let ty_port = make_refined(
        RefinePrimType::U32,
        "0 == (3 & port) && 65535 >= port && port >= 1",
        Some("port"),
        &[],
    );
    let arena_x = FlatDagArena::from_canonical_refined_type(&ty_x).expect("lower x");
    let arena_port = FlatDagArena::from_canonical_refined_type(&ty_port).expect("lower port");
    assert_eq!(arena_x.root_digest(), arena_port.root_digest());
    assert_eq!(
        arena_x.encode_nfd1().expect("enc x"),
        arena_port.encode_nfd1().expect("enc port")
    );

    // 3. Outer variables, field projections, disjunctions, negation, and 20-conjunct balanced fold.
    let ty_fields = make_refined(
        RefinePrimType::U64,
        "(self.len <= hdr.cap && !(self.flags == 0 || hdr.ver < 2))",
        None,
        &["hdr"],
    );
    let f_wire = FlatDagArena::from_canonical_refined_type(&ty_fields)
        .expect("lower fields")
        .encode_nfd1()
        .expect("encode fields");
    let f_rebuilt = FlatDagArena::decode_nfd1(&f_wire)
        .expect("decode fields")
        .to_canonical_refined_type()
        .expect("lift fields");
    assert_eq!(f_rebuilt.refine_type_id(), ty_fields.refine_type_id());

    let many_clauses: Vec<String> = (1..=20).map(|k| format!("self != {k}")).collect();
    let many_ty = make_refined(RefinePrimType::U64, &many_clauses.join(" && "), None, &[]);
    let m_wire = FlatDagArena::from_canonical_refined_type(&many_ty)
        .expect("lower 20-conjunct")
        .encode_nfd1()
        .expect("encode 20-conjunct");
    let m_rebuilt = FlatDagArena::decode_nfd1(&m_wire)
        .expect("decode 20-conjunct")
        .to_canonical_refined_type()
        .expect("lift 20-conjunct");
    assert_eq!(m_rebuilt.refine_type_id(), many_ty.refine_type_id());
}

#[test]
fn fail_closed_negative_controls_for_nfd1_wire_decoding() {
    let ty = make_refined(RefinePrimType::U64, "1 <= self && self <= 1024", None, &[]);
    let arena = FlatDagArena::from_canonical_refined_type(&ty).expect("lower");
    let valid_wire = arena.encode_nfd1().expect("encode");

    // 1. Bad magic
    let mut bad_magic = valid_wire.clone();
    bad_magic[0] = b'X';
    assert_eq!(
        FlatDagArena::decode_nfd1(&bad_magic).unwrap_err().code,
        E_FLAT_DAG_MAGIC
    );

    // 2. Bad version
    let mut bad_version = valid_wire.clone();
    bad_version[4] = 2;
    assert_eq!(
        FlatDagArena::decode_nfd1(&bad_version).unwrap_err().code,
        E_FLAT_DAG_VERSION
    );

    // 3. Empty node_count == 0
    let mut empty_wire = Vec::new();
    empty_wire.extend_from_slice(FLAT_DAG_WIRE_MAGIC);
    empty_wire.extend_from_slice(&0u32.to_le_bytes());
    empty_wire.extend_from_slice(&0u32.to_le_bytes());
    empty_wire.extend_from_slice(&[0u8; 32]);
    assert_eq!(
        FlatDagArena::decode_nfd1(&empty_wire).unwrap_err().code,
        E_FLAT_DAG_EMPTY
    );

    // 4. Cycle: self-referential node (node 0 = ExprBitNot(0))
    let mut self_cycle = Vec::new();
    self_cycle.extend_from_slice(FLAT_DAG_WIRE_MAGIC);
    self_cycle.extend_from_slice(&1u32.to_le_bytes());
    self_cycle.extend_from_slice(&0u32.to_le_bytes());
    self_cycle.extend_from_slice(&[0u8; 32]);
    self_cycle.push(0x06); // TAG_EXPR_BITNOT
    self_cycle.extend_from_slice(&0u32.to_le_bytes()); // child_id == self_id (0)
    assert_eq!(
        FlatDagArena::decode_nfd1(&self_cycle).unwrap_err().code,
        E_FLAT_DAG_CYCLE
    );

    // 5. Forward cycle reference (node 0 references node 1)
    let mut fwd_cycle = Vec::new();
    fwd_cycle.extend_from_slice(FLAT_DAG_WIRE_MAGIC);
    fwd_cycle.extend_from_slice(&2u32.to_le_bytes());
    fwd_cycle.extend_from_slice(&1u32.to_le_bytes());
    fwd_cycle.extend_from_slice(&[0u8; 32]);
    fwd_cycle.push(0x06); // TAG_EXPR_BITNOT
    fwd_cycle.extend_from_slice(&1u32.to_le_bytes()); // child_id (1) > self_id (0)
    fwd_cycle.push(0x02); // TAG_EXPR_IMM
    fwd_cycle.extend_from_slice(&7u64.to_le_bytes());
    assert_eq!(
        FlatDagArena::decode_nfd1(&fwd_cycle).unwrap_err().code,
        E_FLAT_DAG_CYCLE
    );

    // 6. Duplicate un-consed node (node 0 = ExprImm(42), node 1 = ExprImm(42))
    let mut dup_wire = Vec::new();
    dup_wire.extend_from_slice(FLAT_DAG_WIRE_MAGIC);
    dup_wire.extend_from_slice(&2u32.to_le_bytes());
    dup_wire.extend_from_slice(&1u32.to_le_bytes());
    dup_wire.extend_from_slice(&[0u8; 32]);
    for _ in 0..2 {
        dup_wire.push(0x02); // TAG_EXPR_IMM
        dup_wire.extend_from_slice(&42u64.to_le_bytes());
    }
    assert_eq!(
        FlatDagArena::decode_nfd1(&dup_wire).unwrap_err().code,
        E_FLAT_DAG_DUPLICATE_NODE
    );

    // 7. 1-bit tamper in header root_digest -> E_FLAT_DAG_DIGEST_MISMATCH
    let mut tamper_hdr = valid_wire.clone();
    tamper_hdr[16] ^= 0x01;
    assert_eq!(
        FlatDagArena::decode_nfd1(&tamper_hdr).unwrap_err().code,
        E_FLAT_DAG_DIGEST_MISMATCH
    );

    // 8. 1-bit tamper in node payload (flip an immediate bit in the body) -> E_FLAT_DAG_DIGEST_MISMATCH
    let mut tamper_body = valid_wire.clone();
    // Node 0 starts at offset 48; flip a bit in the last payload byte of an ExprImm node.
    // Find the TAG_EXPR_IMM (0x02) node inside the wire payload.
    let imm_offset = valid_wire[48..]
        .windows(9)
        .position(|w| w[0] == 0x02 && u64::from_le_bytes(w[1..9].try_into().unwrap()) == 1024)
        .expect("locate imm 1024");
    tamper_body[48 + imm_offset + 1] ^= 0x01;
    assert_eq!(
        FlatDagArena::decode_nfd1(&tamper_body).unwrap_err().code,
        E_FLAT_DAG_DIGEST_MISMATCH
    );

    // 9. Smuggled dead node (node 0 = SwNop with valid root_digest, plus unreachable node 1 = SwSetConst)
    let nop_arena = FlatDagArena::from_store_world_stmt(&StoreWorldStmt::Nop).expect("nop");
    let mut dead_wire = Vec::new();
    dead_wire.extend_from_slice(FLAT_DAG_WIRE_MAGIC);
    dead_wire.extend_from_slice(&2u32.to_le_bytes());
    dead_wire.extend_from_slice(&0u32.to_le_bytes()); // root is node 0
    dead_wire.extend_from_slice(nop_arena.root_digest().as_bytes());
    dead_wire.push(0x20); // node 0: TAG_SW_NOP
    dead_wire.push(0x21); // node 1: TAG_SW_SET_CONST (dead!)
    dead_wire.extend_from_slice(&0u32.to_le_bytes());
    dead_wire.extend_from_slice(&99u64.to_le_bytes());
    assert_eq!(
        FlatDagArena::decode_nfd1(&dead_wire).unwrap_err().code,
        E_FLAT_DAG_DIGEST_MISMATCH
    );

    // 10. Truncated buffer at every prefix from 0..valid_wire.len()
    for cut in [0usize, 3, 7, 15, 47, 48, valid_wire.len() - 1] {
        assert_eq!(
            FlatDagArena::decode_nfd1(&valid_wire[..cut])
                .unwrap_err()
                .code,
            E_FLAT_DAG_TRUNCATED,
            "cut at {cut} must fail with E_FLAT_DAG_TRUNCATED"
        );
    }

    // 11. Trailing junk byte
    let mut trailing = valid_wire.clone();
    trailing.push(0x00);
    assert_eq!(
        FlatDagArena::decode_nfd1(&trailing).unwrap_err().code,
        E_FLAT_DAG_TRAILING_BYTES
    );

    // 12. Invalid node tag
    let mut bad_tag = Vec::new();
    bad_tag.extend_from_slice(FLAT_DAG_WIRE_MAGIC);
    bad_tag.extend_from_slice(&1u32.to_le_bytes());
    bad_tag.extend_from_slice(&0u32.to_le_bytes());
    bad_tag.extend_from_slice(&[0u8; 32]);
    bad_tag.push(0xFE);
    assert_eq!(
        FlatDagArena::decode_nfd1(&bad_tag).unwrap_err().code,
        E_FLAT_DAG_INVALID_TAG
    );

    // 13. Capacity exceeded: node_count > MAX_FLAT_DAG_NODES
    let mut too_many_nodes = Vec::new();
    too_many_nodes.extend_from_slice(FLAT_DAG_WIRE_MAGIC);
    too_many_nodes.extend_from_slice(&((MAX_FLAT_DAG_NODES as u32) + 1).to_le_bytes());
    too_many_nodes.extend_from_slice(&0u32.to_le_bytes());
    too_many_nodes.extend_from_slice(&[0u8; 32]);
    assert_eq!(
        FlatDagArena::decode_nfd1(&too_many_nodes).unwrap_err().code,
        E_FLAT_DAG_CAPACITY_EXCEEDED
    );

    // 14. Capacity exceeded: arity > MAX_FLAT_DAG_ARITY
    let mut too_many_args = Vec::new();
    too_many_args.extend_from_slice(FLAT_DAG_WIRE_MAGIC);
    too_many_args.extend_from_slice(&1u32.to_le_bytes());
    too_many_args.extend_from_slice(&0u32.to_le_bytes());
    too_many_args.extend_from_slice(&[0u8; 32]);
    too_many_args.push(0x0A); // TAG_PRED_AND
    too_many_args.extend_from_slice(&((MAX_FLAT_DAG_ARITY as u32) + 1).to_le_bytes());
    assert_eq!(
        FlatDagArena::decode_nfd1(&too_many_args).unwrap_err().code,
        E_FLAT_DAG_CAPACITY_EXCEEDED
    );

    // 15. Capacity exceeded: input bytes > MAX_FLAT_DAG_BYTES
    let oversized = vec![0u8; MAX_FLAT_DAG_BYTES + 1];
    assert_eq!(
        FlatDagArena::decode_nfd1(&oversized).unwrap_err().code,
        E_FLAT_DAG_CAPACITY_EXCEEDED
    );

    // 16. Root type mismatch (refined type vs StoreWorld program)
    assert_eq!(
        arena.to_store_world_prog().unwrap_err().code,
        E_FLAT_DAG_ROOT_TYPE_MISMATCH
    );
    let simple_prog =
        parse_store_world_ssa("fn f(%x: i64) -> i64 {\n  ret %x\n}\n").expect("parse simple");
    let sw_arena = FlatDagArena::from_store_world_prog(&simple_prog).expect("lower simple");
    assert_eq!(
        sw_arena.to_canonical_refined_type().unwrap_err().code,
        E_FLAT_DAG_ROOT_TYPE_MISMATCH
    );
}

#[test]
fn exponential_dag_expansion_bomb_rejected_without_oom() {
    // Construct a 25-node DAG of SwPair(i-1, i-1) whose expanded tree would have 2^25 - 1 = 33.5M nodes.
    // Encode using a valid bottom-up digest by iteratively building a small DAG? Even simpler:
    // Build a 19-level balanced tree of identical leaves (2^19 - 1 = 524,287 tree nodes > MAX_FLAT_DAG_TREE_NODES = 262,144),
    // wait: instead of building 2^19 Box nodes, build 18 levels (131,071 nodes? No, build 16 levels = 65,535? Better:
    // build a 19-node DAG directly in NFD1 by computing each node's digest via FlatDagArena!).
    // Even cleaner: build depth-12 (4095 nodes -> 13 DAG nodes), verify roundtrip, and construct a 20-node
    // valid NFD1 DAG directly using 20 iterative steps via `FlatDagArena`!
    // Wait: we can compute the exact digest of `SwPair(prev, prev)` by checking the error or building depth-18:
    // Depth 18 balanced identical `Pair(x, x)` has 2^18 - 1 = 262,143 nodes; depth 19 has 524,287 nodes (> 262,144)!
    // Build depth 19 in memory: 524,287 tiny Nop nodes would be fine in RAM (~16 MB), and lowers to ONLY 20 DAG nodes!
    let mut stmt = StoreWorldStmt::Nop;
    for _ in 0..19 {
        stmt = StoreWorldStmt::Pair(Box::new(stmt.clone()), Box::new(stmt));
    }
    let arena = FlatDagArena::from_store_world_stmt(&stmt).expect("lower 19-level DAG");
    assert_eq!(
        arena.node_count(),
        20,
        "19-level duplicated tree must hash-cons to exactly 20 DAG nodes"
    );
    let wire = arena.encode_nfd1().expect("encode 20-node DAG");
    assert!(
        wire.len() < 300,
        "20-node NFD1 payload should be tiny, got {} bytes",
        wire.len()
    );
    let decoded = FlatDagArena::decode_nfd1(&wire).expect("decode 20-node DAG");
    assert_eq!(decoded.node_count(), 20);
    // Lifting back to an expanded Box tree exceeds MAX_FLAT_DAG_TREE_NODES (262,144) and MUST fail closed!
    let err = decoded
        .to_store_world_stmt()
        .expect_err("must reject exponential tree expansion");
    assert_eq!(err.code, E_FLAT_DAG_CAPACITY_EXCEEDED);
}

/// Test-only raw `NFD1` wire builder that computes valid bottom-up BLAKE3 node digests so
/// adversarial payloads can be crafted cleanly without bypassing cryptographic verification.
struct RawNfd1Builder {
    wire_nodes: Vec<Vec<u8>>,
    digests: Vec<[u8; 32]>,
}

impl RawNfd1Builder {
    fn new() -> Self {
        Self {
            wire_nodes: Vec::new(),
            digests: Vec::new(),
        }
    }

    fn push_raw(&mut self, wire_body: Vec<u8>, digest_body: Vec<u8>) -> u32 {
        let idx = self.wire_nodes.len() as u32;
        let dig =
            blake3_hash_domain_nul_payload(FLAT_DAG_NODE_DOMAIN.as_bytes(), digest_body.as_slice());
        self.wire_nodes.push(wire_body);
        self.digests.push(dig);
        idx
    }

    fn push_leaf(&mut self, body: Vec<u8>) -> u32 {
        self.push_raw(body.clone(), body)
    }

    fn push_child_ref(&self, wire: &mut Vec<u8>, dig: &mut Vec<u8>, child: u32) {
        wire.extend_from_slice(&child.to_le_bytes());
        dig.extend_from_slice(&self.digests[child as usize]);
    }

    fn push_sw_nop(&mut self) -> u32 {
        self.push_leaf(vec![0x20])
    }

    fn push_sw_pair(&mut self, first: u32, second: u32) -> u32 {
        let mut w = vec![0x2D];
        let mut d = vec![0x2D];
        self.push_child_ref(&mut w, &mut d, first);
        self.push_child_ref(&mut w, &mut d, second);
        self.push_raw(w, d)
    }

    fn push_sw_for_loop(&mut self, count_slot: u32, iter_slot: u32, body: u32) -> u32 {
        let mut w = vec![0x2B];
        w.extend_from_slice(&count_slot.to_le_bytes());
        w.extend_from_slice(&iter_slot.to_le_bytes());
        let mut d = w.clone();
        self.push_child_ref(&mut w, &mut d, body);
        self.push_raw(w, d)
    }

    fn push_expr_imm(&mut self, imm: u64) -> u32 {
        let mut b = vec![0x02];
        b.extend_from_slice(&imm.to_le_bytes());
        self.push_leaf(b)
    }

    fn push_expr_debruijn(&mut self, k: u32) -> u32 {
        let mut b = vec![0x01];
        b.extend_from_slice(&k.to_le_bytes());
        self.push_leaf(b)
    }

    fn push_expr_var(&mut self, name: &str) -> u32 {
        let mut b = vec![0x03];
        b.extend_from_slice(&(name.len() as u32).to_le_bytes());
        b.extend_from_slice(name.as_bytes());
        self.push_leaf(b)
    }

    fn push_expr_field_ref_var(&mut self, base: &str, field: &str) -> u32 {
        let mut b = vec![0x04, 2];
        b.extend_from_slice(&(base.len() as u32).to_le_bytes());
        b.extend_from_slice(base.as_bytes());
        b.extend_from_slice(&(field.len() as u32).to_le_bytes());
        b.extend_from_slice(field.as_bytes());
        self.push_leaf(b)
    }

    fn push_expr_field_ref_debruijn(&mut self, k: u32, field: &str) -> u32 {
        let mut b = vec![0x04, 1];
        b.extend_from_slice(&k.to_le_bytes());
        b.extend_from_slice(&(field.len() as u32).to_le_bytes());
        b.extend_from_slice(field.as_bytes());
        self.push_leaf(b)
    }

    fn push_expr_binop(&mut self, op_tag: u8, lhs: u32, rhs: u32) -> u32 {
        let mut w = vec![0x05, op_tag];
        let mut d = vec![0x05, op_tag];
        self.push_child_ref(&mut w, &mut d, lhs);
        self.push_child_ref(&mut w, &mut d, rhs);
        self.push_raw(w, d)
    }

    fn push_pred_bool(&mut self, val: bool) -> u32 {
        self.push_leaf(vec![0x07, u8::from(val)])
    }

    fn push_pred_cmp(&mut self, op_tag: u8, lhs: u32, rhs: u32) -> u32 {
        let mut w = vec![0x08, op_tag];
        let mut d = vec![0x08, op_tag];
        self.push_child_ref(&mut w, &mut d, lhs);
        self.push_child_ref(&mut w, &mut d, rhs);
        self.push_raw(w, d)
    }

    fn push_pred_not(&mut self, inner: u32) -> u32 {
        let mut w = vec![0x09];
        let mut d = vec![0x09];
        self.push_child_ref(&mut w, &mut d, inner);
        self.push_raw(w, d)
    }

    fn push_pred_and(&mut self, items: &[u32]) -> u32 {
        let mut w = vec![0x0A];
        w.extend_from_slice(&(items.len() as u32).to_le_bytes());
        let mut d = w.clone();
        for &c in items {
            self.push_child_ref(&mut w, &mut d, c);
        }
        self.push_raw(w, d)
    }

    fn push_refined_type_root(&mut self, prim_tag: u8, pred: u32) -> u32 {
        let mut w = vec![0x0C, prim_tag];
        let mut d = vec![0x0C, prim_tag];
        self.push_child_ref(&mut w, &mut d, pred);
        self.push_raw(w, d)
    }

    fn finish(self, root: u32) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(FLAT_DAG_WIRE_MAGIC);
        out.extend_from_slice(&(self.wire_nodes.len() as u32).to_le_bytes());
        out.extend_from_slice(&root.to_le_bytes());
        out.extend_from_slice(&self.digests[root as usize]);
        for node in self.wire_nodes {
            out.extend_from_slice(&node);
        }
        out
    }
}

#[test]
fn p0_1_oom_amplification_payloads_fail_closed_immediately() {
    // 1. SwCall 16.4 KiB doubler: 4096-arg SwCall doubled 10 times (1024 copies = ~33.7 MiB > 16 MiB)
    //    while total lifted tree nodes is only 2047 << MAX_FLAT_DAG_TREE_NODES (262,144).
    let mut b_call = RawNfd1Builder::new();
    let mut call_leaf = vec![0x28]; // TAG_SW_CALL
    call_leaf.extend_from_slice(&0u32.to_le_bytes()); // dst
    call_leaf.extend_from_slice(&0u32.to_le_bytes()); // callee_idx
    call_leaf.extend_from_slice(&[0x11u8; 32]); // callee_hash
    call_leaf.extend_from_slice(&(MAX_FLAT_DAG_ARITY as u32).to_le_bytes());
    for i in 0..MAX_FLAT_DAG_ARITY {
        call_leaf.extend_from_slice(&(i as u32).to_le_bytes());
    }
    let mut cur = b_call.push_leaf(call_leaf);
    for _ in 0..10 {
        cur = b_call.push_sw_pair(cur, cur);
    }
    let wire_call = b_call.finish(cur);
    assert!(wire_call.len() < 20_000, "doubler payload should be tiny");
    let arena_call = FlatDagArena::decode_nfd1(&wire_call).expect("decode SwCall doubler");
    assert_eq!(
        arena_call.to_store_world_stmt().unwrap_err().code,
        E_FLAT_DAG_CAPACITY_EXCEEDED
    );

    // 2. StoreWorldProgRoot sharing a single 4096-entry SwEntryPre across 4096 SwImports
    //    (4096 * 131 KiB = ~536 MiB > 16 MiB).
    let mut b_prog = RawNfd1Builder::new();
    let body_id = b_prog.push_sw_nop();
    let mut ep_leaf = vec![0x30, 0]; // TAG_SW_ENTRY_PRE, has_world_token=false
    ep_leaf.extend_from_slice(&0u32.to_le_bytes()); // readable_const
    ep_leaf.extend_from_slice(&0u32.to_le_bytes()); // writable_const
    ep_leaf.extend_from_slice(&0u32.to_le_bytes()); // readable_slices
    ep_leaf.extend_from_slice(&(MAX_FLAT_DAG_ARITY as u32).to_le_bytes()); // writable_tables
    for i in 0..MAX_FLAT_DAG_ARITY {
        ep_leaf.extend_from_slice(&(i as u32).to_le_bytes()); // ptr_arg
        ep_leaf.extend_from_slice(&0u32.to_le_bytes()); // cap_arg
        ep_leaf.extend_from_slice(&8u64.to_le_bytes()); // elem_stride
        ep_leaf.extend_from_slice(&64u64.to_le_bytes()); // max_cap
    }
    ep_leaf.extend_from_slice(&0u32.to_le_bytes()); // arg_bounds
    let ep_id = b_prog.push_leaf(ep_leaf);

    let mut import_ids = Vec::with_capacity(MAX_FLAT_DAG_ARITY);
    for i in 0..MAX_FLAT_DAG_ARITY {
        let mut w = vec![0x33]; // TAG_SW_IMPORT
        w.extend_from_slice(&(i as u32).to_le_bytes()); // callee_idx (unique)
        w.extend_from_slice(&1u32.to_le_bytes()); // depth
        w.extend_from_slice(&0u32.to_le_bytes()); // arity
        w.extend_from_slice(&0u32.to_le_bytes()); // static_stack_bytes
        w.extend_from_slice(&[0x22u8; 32]); // import_id
        let mut d = w.clone();
        b_prog.push_child_ref(&mut w, &mut d, ep_id);
        import_ids.push(b_prog.push_raw(w, d));
    }

    let mut rw = vec![0x34]; // TAG_SW_PROG_ROOT
    for v in [0u32, 1u32, 0u32, 0u32] {
        rw.extend_from_slice(&v.to_le_bytes());
    }
    let mut rd = rw.clone();
    b_prog.push_child_ref(&mut rw, &mut rd, body_id);
    b_prog.push_child_ref(&mut rw, &mut rd, ep_id);
    // callees = []
    rw.extend_from_slice(&0u32.to_le_bytes());
    rd.extend_from_slice(&0u32.to_le_bytes());
    // sw_callees = []
    rw.extend_from_slice(&0u32.to_le_bytes());
    rd.extend_from_slice(&0u32.to_le_bytes());
    // sw_imports = import_ids
    rw.extend_from_slice(&(import_ids.len() as u32).to_le_bytes());
    rd.extend_from_slice(&(import_ids.len() as u32).to_le_bytes());
    for &iid in &import_ids {
        b_prog.push_child_ref(&mut rw, &mut rd, iid);
    }
    let prog_root = b_prog.push_raw(rw, rd);
    let wire_prog = b_prog.finish(prog_root);
    let arena_prog = FlatDagArena::decode_nfd1(&wire_prog).expect("decode shared SwEntryPre prog");
    assert_eq!(
        arena_prog.to_store_world_prog().unwrap_err().code,
        E_FLAT_DAG_CAPACITY_EXCEEDED
    );

    // 3. ExprFieldRef 8.4 KiB doubler: 4096-byte base + 4096-byte field doubled 12 times
    //    (4096 copies = ~33.8 MiB > 16 MiB) while node count is 8191 << 262,144.
    let mut b_field = RawNfd1Builder::new();
    let big_base = "a".repeat(4096);
    let big_field = "b".repeat(4096);
    let mut fcur = b_field.push_expr_field_ref_var(&big_base, &big_field);
    for _ in 0..12 {
        fcur = b_field.push_expr_binop(1, fcur, fcur); // Add
    }
    let pred_id = b_field.push_pred_cmp(1, fcur, fcur); // Eq
    let wire_field = b_field.finish(pred_id);
    assert!(
        wire_field.len() < 9_000,
        "ExprFieldRef doubler should be ~8.4 KiB"
    );
    let arena_field = FlatDagArena::decode_nfd1(&wire_field).expect("decode ExprFieldRef doubler");
    assert_eq!(
        arena_field.to_canon_refine_pred().unwrap_err().code,
        E_FLAT_DAG_CAPACITY_EXCEEDED
    );
}

#[test]
fn p0_2_deep_store_world_stmt_spines_fail_closed_without_stack_overflow() {
    // 1. 5,000-node right-leaning SwPair spine (> MAX_FLAT_DAG_SW_TREE_DEPTH = 4096).
    let mut b_pair = RawNfd1Builder::new();
    let nop = b_pair.push_sw_nop();
    let mut cur = nop;
    for _ in 0..5_000 {
        cur = b_pair.push_sw_pair(nop, cur);
    }
    let wire_pair = b_pair.finish(cur);
    let arena_pair = FlatDagArena::decode_nfd1(&wire_pair).expect("decode 5000-node Pair spine");
    assert_eq!(
        arena_pair.to_store_world_stmt().unwrap_err().code,
        E_FLAT_DAG_CAPACITY_EXCEEDED
    );

    // 2. 65-deep SwForLoop spine (> MAX_FLAT_DAG_SW_CF_DEPTH = 64).
    let mut b_loop = RawNfd1Builder::new();
    let mut lcur = b_loop.push_sw_nop();
    for _ in 0..65 {
        lcur = b_loop.push_sw_for_loop(0, 1, lcur);
    }
    let wire_loop = b_loop.finish(lcur);
    let arena_loop = FlatDagArena::decode_nfd1(&wire_loop).expect("decode 65-deep ForLoop spine");
    assert_eq!(
        arena_loop.to_store_world_stmt().unwrap_err().code,
        E_FLAT_DAG_CAPACITY_EXCEEDED
    );
}

#[test]
fn p1_1_forged_canonical_refined_type_witnesses_rejected() {
    let forged_cases: Vec<Vec<u8>> = vec![
        // 1. Lean injection in ExprVar
        {
            let mut b = RawNfd1Builder::new();
            let v = b.push_expr_var("x\naxiom evil : False");
            let z = b.push_expr_imm(0);
            let cmp = b.push_pred_cmp(3, v, z); // Lt
            let root = b.push_refined_type_root(4, cmp); // U64
            b.finish(root)
        },
        // 2. Empty ExprVar
        {
            let mut b = RawNfd1Builder::new();
            let v = b.push_expr_var("");
            let z = b.push_expr_imm(0);
            let cmp = b.push_pred_cmp(3, v, z);
            let root = b.push_refined_type_root(4, cmp);
            b.finish(root)
        },
        // 3. Forbidden keyword ExprVar("forall")
        {
            let mut b = RawNfd1Builder::new();
            let v = b.push_expr_var("forall");
            let z = b.push_expr_imm(0);
            let cmp = b.push_pred_cmp(3, v, z);
            let root = b.push_refined_type_root(4, cmp);
            b.finish(root)
        },
        // 4. Non-zero DeBruijn index ExprDeBruijn(42)
        {
            let mut b = RawNfd1Builder::new();
            let v = b.push_expr_debruijn(42);
            let z = b.push_expr_imm(0);
            let cmp = b.push_pred_cmp(3, v, z);
            let root = b.push_refined_type_root(4, cmp);
            b.finish(root)
        },
        // 5. Non-zero DeBruijn FieldRef base
        {
            let mut b = RawNfd1Builder::new();
            let v = b.push_expr_field_ref_debruijn(7, "len");
            let z = b.push_expr_imm(0);
            let cmp = b.push_pred_cmp(3, v, z);
            let root = b.push_refined_type_root(4, cmp);
            b.finish(root)
        },
        // 6. Non-normal-form Not(BoolLit(true))
        {
            let mut b = RawNfd1Builder::new();
            let t = b.push_pred_bool(true);
            let n = b.push_pred_not(t);
            let root = b.push_refined_type_root(4, n);
            b.finish(root)
        },
        // 7. Unsorted PredAnd([#0 != 2, #0 != 1])
        {
            let mut b = RawNfd1Builder::new();
            let db = b.push_expr_debruijn(0);
            let two = b.push_expr_imm(2);
            let c2 = b.push_pred_cmp(2, db, two); // Ne
            let one = b.push_expr_imm(1);
            let c1 = b.push_pred_cmp(2, db, one); // Ne
            let and = b.push_pred_and(&[c2, c1]);
            let root = b.push_refined_type_root(4, and);
            b.finish(root)
        },
    ];

    for (idx, wire) in forged_cases.into_iter().enumerate() {
        let decoded = FlatDagArena::decode_nfd1(&wire).expect("forged payload decodes as DAG");
        let err = decoded
            .to_canonical_refined_type()
            .expect_err("forged CanonicalRefinedType must fail closed");
        assert_eq!(
            err.code, E_FLAT_DAG_ROOT_TYPE_MISMATCH,
            "forged case #{idx} must fail with E_FLAT_DAG_ROOT_TYPE_MISMATCH"
        );
    }
}

#[test]
fn p1_2_deep_valid_alias_chained_refined_type_roundtrips_losslessly() {
    // 30 chained additions -> T0 has depth 31; T1 = T0 where self != 0 has depth 32;
    // T2 = T1 where self != 1 && ... && self != 20 still has flat-And depth 32 (would have
    // exploded to depth 36 under legacy binary fold_balanced_preds).
    let sum_30 = format!("self{}", " + 1".repeat(30));
    let extra_clauses: Vec<String> = (1..=20).map(|k| format!("self != {k}")).collect();
    let src = format!(
        "@type T0 = u64 where {sum_30} == 0\n\
         @type T1 = T0 where self != 0\n\
         @type T2 = T1 where {}\n",
        extra_clauses.join(" && ")
    );
    let (env, _sigs) = RefinementTypeEnv::parse_module_decls(&src).expect("parse deep aliases");

    for alias in ["T0", "T1", "T2"] {
        let orig = env.resolve_alias_canonical(alias).expect("resolve alias");
        let arena = FlatDagArena::from_canonical_refined_type(&orig).expect("lower deep alias");
        let wire = arena.encode_nfd1().expect("encode deep alias");
        let decoded = FlatDagArena::decode_nfd1(&wire).expect("decode deep alias");
        let rebuilt = decoded
            .to_canonical_refined_type()
            .expect("lossless deep CanonicalRefinedType lift");
        assert_eq!(
            rebuilt.refine_type_id(),
            orig.refine_type_id(),
            "refine_type_id mismatch for {alias}"
        );
        assert_eq!(rebuilt.canon_pred(), orig.canon_pred());
        assert_eq!(rebuilt.canon_bytes(), orig.canon_bytes());
    }
}

#[test]
fn p1_3_result_and_ret_binders_prevent_silent_variable_capture() {
    // 1. Parameter named `result` referencing earlier parameter `ret` MUST NOT collapse to `#0 <= #0`.
    let src_param = r#"
fn check(ret: u64, result: u64 where result >= ret) -> u64 {
  ret result
}
"#;
    let specs = desugar_and_check_refinement_module(src_param).expect("desugar check");
    assert_eq!(specs.len(), 1);
    let ResolvedParamType::Scalar(result_ty) = &specs[0].param_types()[1] else {
        panic!("expected scalar param type for `result`");
    };
    assert_eq!(
        result_ty.canon_pred(),
        &CanonRefinePred::Cmp {
            op: CanonCmpOp::Le,
            lhs: CanonRefineExpr::Var("ret".to_string()),
            rhs: CanonRefineExpr::DeBruijn(0),
        },
        "param `result >= ret` must bind `ret` to outer Var(\"ret\"), never `#0`"
    );

    // Contract ID must distinguish `result >= ret` from tautology `result >= result`.
    let (env_a, sigs_a) = RefinementTypeEnv::parse_module_decls(src_param).expect("parse A");
    let (env_b, sigs_b) = RefinementTypeEnv::parse_module_decls(
        "fn check(ret: u64, result: u64 where result >= result) -> u64 {\n  ret result\n}\n",
    )
    .expect("parse B");
    let cid_a = env_a
        .compute_signature_contract_id(&sigs_a[0], &[0xAAu8; 32])
        .expect("cid A");
    let cid_b = env_b
        .compute_signature_contract_id(&sigs_b[0], &[0xAAu8; 32])
        .expect("cid B");
    assert_ne!(
        cid_a, cid_b,
        "result >= ret must not equal result >= result"
    );

    // 2. Brace return binder `{ v: u64 | v >= 1 && ret <= 10 }` works cleanly when `ret` is not an outer param.
    let src_brace = r#"
fn f(x: u64) -> { v: u64 | v >= 1 && ret <= 10 } {
  %y = const.u64 5
  ret %y
}
"#;
    let brace_specs = desugar_and_check_refinement_module(src_brace).expect("desugar brace return");
    assert_eq!(brace_specs.len(), 1);

    // 3. Implicit return binder colliding with outer parameter `ret` MUST fail closed.
    let src_collide = r#"
fn collide(ret: u64) -> u64 where result >= ret {
  ret ret
}
"#;
    let collide_err = desugar_and_check_refinement_module(src_collide)
        .expect_err("implicit return binder must reject collision with outer `ret` param");
    assert_eq!(collide_err.code, E_REFINE_BINDER_CAPTURE);

    // 4. Explicit brace return binder `{ out: u64 | out >= ret }` avoids capture cleanly.
    let src_explicit = r#"
fn no_collide(ret: u64) -> { out: u64 | out >= ret } {
  ret ret
}
"#;
    let explicit_specs =
        desugar_and_check_refinement_module(src_explicit).expect("explicit brace return works");
    let ResolvedParamType::Scalar(ret_ty) = explicit_specs[0].return_type() else {
        panic!("expected scalar return type");
    };
    assert_eq!(
        ret_ty.canon_pred(),
        &CanonRefinePred::Cmp {
            op: CanonCmpOp::Le,
            lhs: CanonRefineExpr::Var("ret".to_string()),
            rhs: CanonRefineExpr::DeBruijn(0),
        }
    );
    // And returning an unproved constant `0` against `ret >= 1` MUST fail closed.
    let src_explicit_forged = r#"
fn forged_ret(ret: u64 where ret >= 1) -> { out: u64 | out >= ret } {
  %z = const.u64 0
  ret %z
}
"#;
    assert_eq!(
        desugar_and_check_refinement_module(src_explicit_forged)
            .expect_err("forged return 0 < ret must fail closed")
            .code,
        "E_REFINE_INVARIANT_FORGERY"
    );
}

#[test]
fn p2_1_non_canonical_sibling_permuted_nfd1_rejected() {
    // Node 0 = ExprImm(2), Node 1 = ExprImm(1), Node 2 = ExprBinOp(Add, lhs=1, rhs=0).
    // All nodes are reachable and topologically ordered, yet DFS post-order visits lhs(1) before rhs(0).
    let mut b = RawNfd1Builder::new();
    let n0 = b.push_expr_imm(2);
    let n1 = b.push_expr_imm(1);
    let root = b.push_expr_binop(1, n1, n0);
    let wire = b.finish(root);

    let err = FlatDagArena::decode_nfd1(&wire)
        .expect_err("sibling-permuted NFD1 must fail canonical post-order check");
    assert_eq!(err.code, E_FLAT_DAG_NON_CANONICAL_ORDER);
}

#[test]
fn p2_2_eager_node_sort_validation_rejects_mismatched_child_at_decode() {
    // Node 0 = SwNop (SwStmt), Node 1 = RefinedTypeRoot { U64, pred: 0 } (expects Pred).
    let mut b = RawNfd1Builder::new();
    let nop = b.push_sw_nop();
    let root = b.push_refined_type_root(4, nop);
    let wire = b.finish(root);

    let err = FlatDagArena::decode_nfd1(&wire)
        .expect_err("RefinedTypeRoot pointing to SwNop must fail decode_nfd1 eagerly");
    assert_eq!(err.code, E_FLAT_DAG_ROOT_TYPE_MISMATCH);
}

#[test]
fn p2_4_p2_5_p3_4_blake3hex_structural_pod_eq_caps_and_multiline_brace_struct() {
    // P2-4: RefineTypeId::to_hex() and DagDigest::to_hex() return strong Blake3Hex.
    let ty = make_refined(RefinePrimType::U64, "self >= 1", None, &[]);
    let ty_hex: Blake3Hex = ty.refine_type_id().to_hex();
    assert_eq!(ty_hex.as_str().len(), 64);
    let arena = FlatDagArena::from_canonical_refined_type(&ty).expect("lower");
    let dag_hex: Blake3Hex = arena.root_digest().to_hex();
    assert_eq!(dag_hex.as_str().len(), 64);

    // P3-4 + P2-4: Multi-line @struct with inline brace refinements (no trailing comma) parses
    // cleanly, and structural PartialEq on CanonicalPodStruct ignores nominal struct name.
    let struct_src = r#"
@struct Alpha {
    len: { v: u64 | v >= 1 && v <= 1500 },
    port: { p: u32 | p >= 1 && p <= 65535 }
    @inv self.len <= 1500
}

@struct Beta {
    len: { x: u64 | x <= 1500 && 1 <= x },
    port: { q: u32 | 65535 >= q && q >= 1 }
    @inv self.len <= 1500
}
"#;
    let (env, _sigs) = RefinementTypeEnv::parse_module_decls(struct_src).expect("parse structs");
    let alpha = env
        .resolve_struct_canonical("Alpha")
        .expect("resolve Alpha");
    let beta = env.resolve_struct_canonical("Beta").expect("resolve Beta");
    assert_eq!(alpha.struct_type_id(), beta.struct_type_id());
    assert_eq!(
        alpha, beta,
        "CanonicalPodStruct PartialEq must be alpha-invariant across struct renames"
    );

    // P2-5: add_struct enforces MAX_REFINE_STRUCT_FIELDS and MAX_REFINE_STRUCT_INVS, and
    // MAX_REFINE_STRUCT_INVS is re-exported from vcgen_refine_pipeline::refinements.
    assert_eq!(MAX_REFINE_STRUCT_INVS, VCGEN_MAX_REFINE_STRUCT_INVS);
    let mut cap_env = RefinementTypeEnv::new();
    let too_many_fields: Vec<PodFieldDecl> = (0..=MAX_REFINE_STRUCT_FIELDS)
        .map(|i| PodFieldDecl {
            name: format!("f{i}"),
            ty: RefinedTypeRef {
                base: RefineBaseType::Prim(RefinePrimType::U64),
                inline_binder: None,
                inline_pred: None,
            },
        })
        .collect();
    let err_fields = cap_env
        .add_struct(PodStructDecl {
            name: "TooManyFields".to_string(),
            fields: too_many_fields,
            invariants: Vec::new(),
        })
        .expect_err("must reject > MAX_REFINE_STRUCT_FIELDS");
    assert_eq!(err_fields.code, E_REFINE_CAPACITY_EXCEEDED);

    let too_many_invs = vec![RefinePred::BoolLit(true); MAX_REFINE_STRUCT_INVS + 1];
    let err_invs = cap_env
        .add_struct(PodStructDecl {
            name: "TooManyInvs".to_string(),
            fields: Vec::new(),
            invariants: too_many_invs,
        })
        .expect_err("must reject > MAX_REFINE_STRUCT_INVS");
    assert_eq!(err_invs.code, E_REFINE_CAPACITY_EXCEEDED);
}
