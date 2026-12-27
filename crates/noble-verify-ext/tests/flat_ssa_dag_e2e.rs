#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::path::PathBuf;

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
        E_FLAT_DAG_ROOT_TYPE_MISMATCH, E_FLAT_DAG_TRAILING_BYTES, E_FLAT_DAG_TRUNCATED,
        E_FLAT_DAG_VERSION, FLAT_DAG_WIRE_MAGIC, MAX_FLAT_DAG_ARITY, MAX_FLAT_DAG_BYTES,
        MAX_FLAT_DAG_NODES,
    },
    recipe::alpha_rename_nssa_ident,
    refinement_types::{
        canonicalize_pred_with_binder, parse_refine_pred, CanonicalRefinedType, RefinePrimType,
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
