//! Comprehensive E2E tests for all 3 tiers of Noble's 100x CA Store Noble DAG
//! (`crates/noble-store-core/src/merkle_world.rs` + `local_disk::ShardedDiskBlobStore`
//! + `local_disk::AtomicWorldRootRef`).

use std::collections::BTreeSet;

use noble_store_core::core::Blake3Hex32;
use noble_store_core::merkle_world::{
    check_dep_cut_unaffected, commit_world_root, decode_nmd1_any, decode_nmd1_node,
    diff_hamt_roots, encode_nmd1_node, hamt_collect_reachable, hamt_get, hamt_insert, hamt_remove,
    index_flat_dag_subgraphs, insert_pareto_candidate, load_world_root, lookup_equiv_edge,
    lookup_subgraph_proof, pareto_dominates, pareto_frontier_key, reconcile_world_from_peer,
    record_equiv_edge, resolve_pareto_optimal, world_collect_reachable, world_node_identity,
    MerkleHamtIndex, ParetoCandidate, ParetoCandidateInput, ParetoFrontierTable, WorldNodeKind,
    WorldRootCommitInput, E_MERKLE_WORLD_BLOB_NOT_FOUND, E_MERKLE_WORLD_CORRUPT_PARETO,
    E_MERKLE_WORLD_EQUIV_CONFLICT, E_MERKLE_WORLD_INVALID_BITMAP, E_MERKLE_WORLD_INVALID_CANDIDATE,
    E_MERKLE_WORLD_INVALID_GENERATION, E_MERKLE_WORLD_INVALID_NPKG, E_MERKLE_WORLD_INVALID_PATH,
    E_MERKLE_WORLD_KIND, E_MERKLE_WORLD_MAGIC, E_MERKLE_WORLD_MAX_DEPTH,
    E_MERKLE_WORLD_MVCC_DIVERGED, E_MERKLE_WORLD_MVCC_DOWNGRADE, E_MERKLE_WORLD_TRAILING_BYTES,
    E_MERKLE_WORLD_TRUNCATED, MAX_HAMT_DEPTH, NMD1_MAGIC, NPKG_V3_MAGIC,
};
use noble_store_core::storage_port::{
    ContractStoreEntry, InMemorySlotStorage, SlotStoragePort, StoreError,
};
use noble_verify_ext::flat_ssa_dag::FlatDagArena;
use noble_verify_ext::noble_ssa_ast::ast::{ScalarBinOp, StoreWorldStmt};

fn digest_of_label(label: &str) -> Blake3Hex32 {
    Blake3Hex32::of_bytes(label.as_bytes())
}

fn store_blob<S: SlotStoragePort>(storage: &mut S, bytes: &[u8]) -> Blake3Hex32 {
    let digest = Blake3Hex32::of_bytes(bytes);
    storage
        .put_blob_verified(&digest, bytes)
        .expect("store verified blob");
    digest
}

fn store_npkg_v3_blob<S: SlotStoragePort>(storage: &mut S, tag: &str) -> Blake3Hex32 {
    let mut bytes = Vec::from(NPKG_V3_MAGIC);
    bytes.extend_from_slice(tag.as_bytes());
    store_blob(storage, &bytes)
}

fn store_proof_blob<S: SlotStoragePort>(storage: &mut S, tag: &str) -> Blake3Hex32 {
    store_blob(storage, format!("lean-proof-payload:{tag}").as_bytes())
}

fn make_cand_in_storage<S: SlotStoragePort>(
    storage: &mut S,
    spec_id: &Blake3Hex32,
    isa: &str,
    npkg_tag: &str,
    step_bound: u64,
    stack_bytes: u64,
    code_bytes: u64,
    ct_level: u8,
    dep_cut_mask: u64,
) -> ParetoCandidate {
    let npkg_blob_blake3 = store_npkg_v3_blob(storage, npkg_tag);
    let proof_blob_blake3 = store_proof_blob(storage, npkg_tag);
    ParetoCandidate::validated(ParetoCandidateInput {
        spec_id: spec_id.clone(),
        isa_tag: isa.to_string(),
        npkg_blob_blake3,
        proof_blob_blake3,
        step_bound,
        stack_bytes,
        code_bytes,
        ct_level,
        dep_cut_mask,
    })
    .expect("valid pareto candidate")
}

// ---------------------------------------------------------------------------
// Tier 1: NMD1 Wire Codec, Persistent 16-way Merkle-HAMT, MVCC WorldRootSnapshot
// ---------------------------------------------------------------------------

#[test]
fn tier1_nmd1_wire_codec_roundtrip_and_fail_closed() {
    let all_kinds = [
        WorldNodeKind::SpecNfd1,
        WorldNodeKind::ProofNld1,
        WorldNodeKind::CodeNpkgV3,
        WorldNodeKind::EquivEdge,
        WorldNodeKind::HamtInternal,
        WorldNodeKind::HamtLeaf,
        WorldNodeKind::WorldRoot,
    ];
    let payload = b"noble-nmd1-deterministic-payload";
    for kind in all_kinds {
        let wire = encode_nmd1_node(kind, payload).expect("encode NMD1");
        assert_eq!(&wire[..8], &NMD1_MAGIC);
        let (dec_kind, dec_payload) = decode_nmd1_any(&wire).expect("decode any");
        assert_eq!(dec_kind, kind);
        assert_eq!(dec_payload, payload);
        let exact = decode_nmd1_node(&wire, kind).expect("decode exact kind");
        assert_eq!(exact, payload);
    }

    // Domain separation across kinds with identical payload.
    assert_ne!(
        world_node_identity(WorldNodeKind::SpecNfd1, payload),
        world_node_identity(WorldNodeKind::ProofNld1, payload)
    );

    // Fail-closed: wrong magic.
    let mut bad_magic = encode_nmd1_node(WorldNodeKind::WorldRoot, payload).expect("encode");
    bad_magic[0] = b'X';
    let err = decode_nmd1_any(&bad_magic).expect_err("bad magic must fail");
    assert!(err.to_string().contains(E_MERKLE_WORLD_MAGIC));

    // Fail-closed: unknown kind tag.
    let mut bad_kind = encode_nmd1_node(WorldNodeKind::WorldRoot, payload).expect("encode");
    bad_kind[8] = 0xFE;
    let err = decode_nmd1_any(&bad_kind).expect_err("bad kind must fail");
    assert!(err.to_string().contains(E_MERKLE_WORLD_KIND));

    // Fail-closed: mismatched expected kind.
    let leaf_wire = encode_nmd1_node(WorldNodeKind::HamtLeaf, payload).expect("encode");
    let err = decode_nmd1_node(&leaf_wire, WorldNodeKind::WorldRoot).expect_err("wrong kind");
    assert!(err.to_string().contains(E_MERKLE_WORLD_KIND));

    // Fail-closed: truncated payload.
    let truncated = &leaf_wire[..leaf_wire.len() - 1];
    let err = decode_nmd1_any(truncated).expect_err("truncated must fail");
    assert!(err.to_string().contains(E_MERKLE_WORLD_TRUNCATED));

    // Fail-closed: trailing bytes.
    let mut trailing = leaf_wire.clone();
    trailing.push(0x00);
    let err = decode_nmd1_any(&trailing).expect_err("trailing must fail");
    assert!(err.to_string().contains(E_MERKLE_WORLD_TRAILING_BYTES));
}

#[test]
fn tier1_merkle_hamt_insert_get_remove_canonical_and_reachable() {
    let mut storage = InMemorySlotStorage::new();
    let mut hamt = MerkleHamtIndex::empty();

    // Insert 256 distinct keys.
    for i in 0u32..256u32 {
        let k = digest_of_label(&format!("hamt-key-{i}"));
        let v = digest_of_label(&format!("hamt-val-{i}"));
        let _ = hamt.insert(&mut storage, &k, &v).expect("hamt insert");
    }
    let root_256 = hamt.root().expect("non-empty root").clone();

    // Every inserted key resolves accurately; missing keys return None.
    for i in 0u32..256u32 {
        let k = digest_of_label(&format!("hamt-key-{i}"));
        let expected_v = digest_of_label(&format!("hamt-val-{i}"));
        let got = hamt_get(&storage, Some(&root_256), &k).expect("hamt get");
        assert_eq!(got, Some(expected_v));
    }
    assert_eq!(
        hamt_get(&storage, Some(&root_256), &digest_of_label("absent-key")).expect("absent get"),
        None
    );

    // Immutability / MVCC: updating key 7 creates a new root while old root preserves old value.
    let k7 = digest_of_label("hamt-key-7");
    let v7_old = digest_of_label("hamt-val-7");
    let v7_new = digest_of_label("hamt-val-7-v2");
    let root_updated = hamt_insert(&mut storage, Some(&root_256), &k7, &v7_new).expect("update");
    assert_ne!(root_updated, root_256);
    assert_eq!(
        hamt_get(&storage, Some(&root_256), &k7).expect("old root"),
        Some(v7_old)
    );
    assert_eq!(
        hamt_get(&storage, Some(&root_updated), &k7).expect("new root"),
        Some(v7_new)
    );

    // History-independent canonical deletion: insert {a, b, c} then remove b == insert {a, c}.
    let ka = digest_of_label("canon-a");
    let va = digest_of_label("val-a");
    let kb = digest_of_label("canon-b");
    let vb = digest_of_label("val-b");
    let kc = digest_of_label("canon-c");
    let vc = digest_of_label("val-c");

    let r_ac = hamt_insert(&mut storage, None, &ka, &va).expect("ins a");
    let r_ac = hamt_insert(&mut storage, Some(&r_ac), &kc, &vc).expect("ins c");

    let r_abc = hamt_insert(&mut storage, None, &ka, &va).expect("ins a");
    let r_abc = hamt_insert(&mut storage, Some(&r_abc), &kb, &vb).expect("ins b");
    let r_abc = hamt_insert(&mut storage, Some(&r_abc), &kc, &vc).expect("ins c");
    let r_after_del = hamt_remove(&mut storage, Some(&r_abc), &kb)
        .expect("remove b")
        .expect("non-empty");
    assert_eq!(
        r_after_del, r_ac,
        "HAMT root must be canonical and history-independent after deletion"
    );

    // Removing remaining keys collapses cleanly to None.
    let r_only_c = hamt_remove(&mut storage, Some(&r_after_del), &ka)
        .expect("remove a")
        .expect("c remains");
    let r_empty = hamt_remove(&mut storage, Some(&r_only_c), &kc).expect("remove c");
    assert_eq!(r_empty, None);

    // Pure Merkle reachability marks live nodes + leaf values without directory scans.
    let mut reachable = BTreeSet::new();
    hamt_collect_reachable(&storage, &r_ac, &mut reachable).expect("collect reachable");
    assert!(reachable.contains(&r_ac));
    assert!(reachable.contains(&va));
    assert!(reachable.contains(&vc));
    assert!(!reachable.contains(&vb));
}

#[test]
fn tier1_world_root_snapshot_monotonic_mvcc_and_fail_closed() {
    let mut storage = InMemorySlotStorage::new();

    // Genesis generation must be 1.
    let bad_gen0 = commit_world_root(
        &mut storage,
        WorldRootCommitInput {
            generation: 0,
            parent_world_root: None,
            spec_subgraph_root: None,
            pareto_egraph_root: None,
            equiv_edges_root: None,
            vein_promotions_blob: None,
        },
    )
    .expect_err("gen 0 forbidden");
    assert!(bad_gen0
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_GENERATION));

    // Dangling subtree root must fail closed.
    let dangling = commit_world_root(
        &mut storage,
        WorldRootCommitInput::genesis(Some(digest_of_label("missing-subtree")), None, None, None),
    )
    .expect_err("dangling root forbidden");
    assert!(dangling.to_string().contains(E_MERKLE_WORLD_BLOB_NOT_FOUND));

    // Valid Gen-1 -> Gen-2 chain using real NFD1 subgraph indexing.
    let stmt1 = StoreWorldStmt::SetConst { dst: 0, imm: 11 };
    let arena1 = FlatDagArena::from_store_world_stmt(&stmt1).expect("arena1");
    let proof1 = store_proof_blob(&mut storage, "mvcc-proof-1");
    let idx1 = index_flat_dag_subgraphs(&mut storage, None, &arena1, &proof1).expect("idx1");
    let h1 = idx1.new_hamt_root().clone();
    let gen1 = commit_world_root(
        &mut storage,
        WorldRootCommitInput::genesis(Some(h1.clone()), None, None, None),
    )
    .expect("commit gen1");
    assert_eq!(gen1.generation(), 1);
    assert_eq!(gen1.parent_world_root(), None);

    // Non-monotonic generation jump (1 -> 3) must fail closed.
    let bad_jump = commit_world_root(
        &mut storage,
        WorldRootCommitInput {
            generation: 3,
            parent_world_root: Some(gen1.world_root_blake3().clone()),
            spec_subgraph_root: Some(h1.clone()),
            pareto_egraph_root: None,
            equiv_edges_root: None,
            vein_promotions_blob: None,
        },
    )
    .expect_err("non-monotonic generation must fail");
    assert!(bad_jump
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_GENERATION));

    let stmt2 = StoreWorldStmt::SetConst { dst: 1, imm: 22 };
    let arena2 = FlatDagArena::from_store_world_stmt(&stmt2).expect("arena2");
    let proof2 = store_proof_blob(&mut storage, "mvcc-proof-2");
    let idx2 = index_flat_dag_subgraphs(&mut storage, Some(&h1), &arena2, &proof2).expect("idx2");
    let h2 = idx2.new_hamt_root().clone();
    let gen2_input =
        WorldRootCommitInput::next_from(&gen1, Some(h2), None, None, None).expect("next_from gen1");
    let gen2 = commit_world_root(&mut storage, gen2_input).expect("commit gen2");
    assert_eq!(gen2.generation(), 2);
    assert_eq!(gen2.parent_world_root(), Some(gen1.world_root_blake3()));

    // Instant MVCC snapshot read / rollback by loading Gen-1 root hash directly.
    let loaded_gen1 = load_world_root(&storage, gen1.world_root_blake3()).expect("load gen1");
    assert_eq!(loaded_gen1, gen1);
    assert_eq!(
        lookup_subgraph_proof(
            &storage,
            loaded_gen1.spec_subgraph_root(),
            arena2.root_digest()
        )
        .expect("gen1 has no arena2"),
        None
    );

    let mut reach_gen1 = BTreeSet::new();
    world_collect_reachable(&storage, gen1.world_root_blake3(), &mut reach_gen1)
        .expect("reachable gen1");
    assert!(reach_gen1.contains(gen1.world_root_blake3()));
    assert!(reach_gen1.contains(&proof1));
    assert!(reach_gen1.contains(idx1.nfd1_blob_blake3()));
    assert!(reach_gen1.contains(idx1.spec_node_blob_blake3()));
    assert!(!reach_gen1.contains(&proof2));
}

// ---------------------------------------------------------------------------
// Tier 2A: Store-Wide NFD1 Subgraph Memoization
// ---------------------------------------------------------------------------

#[test]
fn tier2_nfd1_subgraph_memoization_reuses_shared_subgraphs_across_modules() {
    let mut storage = InMemorySlotStorage::new();

    // Shared sub-computation used by both Module A and Module B.
    let shared_block = StoreWorldStmt::Pair(
        Box::new(StoreWorldStmt::SetConst { dst: 1, imm: 42 }),
        Box::new(StoreWorldStmt::BinOp {
            op: ScalarBinOp::Add,
            dst: 2,
            lhs: 0,
            rhs: 1,
        }),
    );
    let mod_a_stmt = StoreWorldStmt::Pair(
        Box::new(shared_block.clone()),
        Box::new(StoreWorldStmt::SetConst { dst: 3, imm: 7 }),
    );
    let mod_b_stmt = StoreWorldStmt::Pair(
        Box::new(shared_block),
        Box::new(StoreWorldStmt::SetConst { dst: 3, imm: 99 }),
    );

    let arena_a = FlatDagArena::from_store_world_stmt(&mod_a_stmt).expect("arena a");
    let arena_b = FlatDagArena::from_store_world_stmt(&mod_b_stmt).expect("arena b");
    let proof_a = store_proof_blob(&mut storage, "lean-proof-module-a");
    let proof_b = store_proof_blob(&mut storage, "lean-proof-module-b");

    // First module: all subgraphs newly indexed.
    let rec_a =
        index_flat_dag_subgraphs(&mut storage, None, &arena_a, &proof_a).expect("index arena a");
    assert_eq!(rec_a.total_subgraphs(), arena_a.node_count());
    assert_eq!(rec_a.reused_subgraphs(), 0);
    assert_eq!(rec_a.newly_indexed_subgraphs(), arena_a.node_count());

    // Second module shares `shared_block` (SetConst 42, BinOp Add, Pair) -> O(1) memoization hits!
    let rec_b = index_flat_dag_subgraphs(
        &mut storage,
        Some(rec_a.new_hamt_root()),
        &arena_b,
        &proof_b,
    )
    .expect("index arena b");
    assert_eq!(rec_b.total_subgraphs(), arena_b.node_count());
    assert!(
        rec_b.reused_subgraphs() >= 3,
        "expected >= 3 reused shared subgraphs, got {}",
        rec_b.reused_subgraphs()
    );
    assert_eq!(
        rec_b.reused_subgraphs() + rec_b.newly_indexed_subgraphs(),
        rec_b.total_subgraphs()
    );

    // Re-indexing Module A hits 100% cache reuse.
    let rec_a2 = index_flat_dag_subgraphs(
        &mut storage,
        Some(rec_b.new_hamt_root()),
        &arena_a,
        &proof_a,
    )
    .expect("reindex a");
    assert_eq!(rec_a2.reused_subgraphs(), arena_a.node_count());
    assert_eq!(rec_a2.newly_indexed_subgraphs(), 0);
    assert_eq!(rec_a2.new_hamt_root(), rec_b.new_hamt_root());

    // O(1) lookup by DagDigest returns the memoized proof blob.
    assert_eq!(
        lookup_subgraph_proof(&storage, Some(rec_b.new_hamt_root()), arena_a.root_digest())
            .expect("lookup a"),
        Some(proof_a)
    );
    assert_eq!(
        lookup_subgraph_proof(&storage, Some(rec_b.new_hamt_root()), arena_b.root_digest())
            .expect("lookup b"),
        Some(proof_b)
    );
}

// ---------------------------------------------------------------------------
// Tier 2B & 2C: Proof-Carrying Pareto Frontier + E-Graph Equiv + Early Cutoff
// ---------------------------------------------------------------------------

#[test]
fn tier2_pareto_frontier_dominance_pruning_resolution_and_order_independence() {
    let mut storage = InMemorySlotStorage::new();
    let spec = digest_of_label("spec:blake3_compress");
    let isa = "x86_64_avx512";

    // Invalid candidate validation checks (fail-closed).
    let bad_isa = ParetoCandidate::validated(ParetoCandidateInput {
        spec_id: spec.clone(),
        isa_tag: "bad isa!".to_string(),
        npkg_blob_blake3: digest_of_label("npkg-bad"),
        proof_blob_blake3: digest_of_label("proof-bad"),
        step_bound: 100,
        stack_bytes: 0,
        code_bytes: 64,
        ct_level: 1,
        dep_cut_mask: 0,
    })
    .expect_err("invalid isa must fail");
    assert!(bad_isa
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_CANDIDATE));

    let bad_steps = ParetoCandidate::validated(ParetoCandidateInput {
        spec_id: spec.clone(),
        isa_tag: isa.to_string(),
        npkg_blob_blake3: digest_of_label("npkg-zero"),
        proof_blob_blake3: digest_of_label("proof-zero"),
        step_bound: 0,
        stack_bytes: 0,
        code_bytes: 64,
        ct_level: 1,
        dep_cut_mask: 0,
    })
    .expect_err("zero step_bound must fail");
    assert!(bad_steps
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_CANDIDATE));

    // Non-dominated tradeoff candidates (backed by real .npkg v3 + proof blobs):
    let fast_heavy_stack = make_cand_in_storage(
        &mut storage,
        &spec,
        isa,
        "npkg-fast-heavy",
        120,
        256,
        512,
        1,
        0b0011,
    );
    let compact_low_stack = make_cand_in_storage(
        &mut storage,
        &spec,
        isa,
        "npkg-compact",
        210,
        64,
        192,
        1,
        0b0011,
    );
    let ct_hardened = make_cand_in_storage(
        &mut storage,
        &spec,
        isa,
        "npkg-ct2",
        240,
        64,
        256,
        2,
        0b0101,
    );
    let dominated = make_cand_in_storage(
        &mut storage,
        &spec,
        isa,
        "npkg-dominated",
        300,
        128,
        300,
        1,
        0b0011,
    );
    let superopt_winner = make_cand_in_storage(
        &mut storage,
        &spec,
        isa,
        "npkg-superopt",
        100,
        64,
        192,
        1,
        0b0011,
    );

    assert!(pareto_dominates(&compact_low_stack, &dominated));
    assert!(!pareto_dominates(&fast_heavy_stack, &compact_low_stack));
    assert!(pareto_dominates(&superopt_winner, &fast_heavy_stack));
    assert!(pareto_dominates(&superopt_winner, &compact_low_stack));
    assert!(!pareto_dominates(&superopt_winner, &ct_hardened));

    let mut table = ParetoFrontierTable::empty();
    let r1 = table
        .insert_candidate(&mut storage, fast_heavy_stack.clone())
        .expect("ins 1");
    assert!(r1.admitted_to_frontier());
    assert_eq!(r1.frontier_len(), 1);

    let r2 = table
        .insert_candidate(&mut storage, compact_low_stack.clone())
        .expect("ins 2");
    assert!(r2.admitted_to_frontier());
    assert_eq!(r2.frontier_len(), 2);

    let r3 = table
        .insert_candidate(&mut storage, ct_hardened.clone())
        .expect("ins 3");
    assert!(r3.admitted_to_frontier());
    assert_eq!(r3.frontier_len(), 3);

    // Strictly dominated candidate is NOT admitted and does not change the HAMT root.
    let r4 = table
        .insert_candidate(&mut storage, dominated)
        .expect("ins dominated");
    assert!(!r4.admitted_to_frontier());
    assert_eq!(r4.evicted_dominated_count(), 0);
    assert_eq!(r4.frontier_len(), 3);
    assert_eq!(r4.new_pareto_root(), r3.new_pareto_root());

    // Budget-aware O(1) resolution before superopt:
    // Tight stack (<= 64 B), ct >= 1 -> picks `compact_low_stack` (210 steps).
    let best_tight = table
        .resolve_optimal(&storage, &spec, isa, 64, 1)
        .expect("resolve tight")
        .expect("found tight");
    assert_eq!(best_tight, compact_low_stack);

    // Generous stack (<= 512 B), ct >= 1 -> picks `fast_heavy_stack` (120 steps).
    let best_fast = table
        .resolve_optimal(&storage, &spec, isa, 512, 1)
        .expect("resolve fast")
        .expect("found fast");
    assert_eq!(best_fast, fast_heavy_stack);

    // Strict CT >= 2 -> picks `ct_hardened`.
    let best_ct2 = table
        .resolve_optimal(&storage, &spec, isa, 512, 2)
        .expect("resolve ct2")
        .expect("found ct2");
    assert_eq!(best_ct2, ct_hardened);

    // Superopt winner strictly dominates BOTH `fast_heavy_stack` and `compact_low_stack`,
    // evicting 2 incumbents while preserving `ct_hardened` (frontier_len: 3 -> 2)!
    let r5 = table
        .insert_candidate(&mut storage, superopt_winner.clone())
        .expect("ins superopt");
    assert!(r5.admitted_to_frontier());
    assert_eq!(r5.evicted_dominated_count(), 2);
    assert_eq!(r5.frontier_len(), 2);

    let best_after = resolve_pareto_optimal(&storage, table.root(), &spec, isa, 64, 1)
        .expect("resolve after")
        .expect("found");
    assert_eq!(best_after, superopt_winner);

    // Order independence: inserting {ct_hardened, superopt_winner} in reverse order yields the
    // exact same frontier blob & HAMT root.
    let mut storage_rev = InMemorySlotStorage::new();
    let _ = store_npkg_v3_blob(&mut storage_rev, "npkg-superopt");
    let _ = store_proof_blob(&mut storage_rev, "npkg-superopt");
    let _ = store_npkg_v3_blob(&mut storage_rev, "npkg-ct2");
    let _ = store_proof_blob(&mut storage_rev, "npkg-ct2");
    let r_a =
        insert_pareto_candidate(&mut storage_rev, None, superopt_winner.clone()).expect("rev 1");
    let r_b = insert_pareto_candidate(
        &mut storage_rev,
        Some(r_a.new_pareto_root()),
        ct_hardened.clone(),
    )
    .expect("rev 2");
    assert_eq!(r_b.frontier_blob_blake3(), r5.frontier_blob_blake3());
    assert_eq!(r_b.new_pareto_root(), r5.new_pareto_root());
    assert_eq!(pareto_frontier_key(&spec, isa), *r5.frontier_key());
}

#[test]
fn tier2_equiv_edges_and_early_cutoff_dep_mask() {
    let mut storage = InMemorySlotStorage::new();
    let spec_lhs = digest_of_label("spec:sha256_ref");
    let spec_rhs = digest_of_label("spec:sha256_unrolled_4x");
    let proof = store_proof_blob(&mut storage, "lean-equiv-proof-sha256");
    let dep_cut_mask = 0b0000_1010u64;

    let rec = record_equiv_edge(
        &mut storage,
        None,
        &spec_lhs,
        &spec_rhs,
        &proof,
        dep_cut_mask,
    )
    .expect("record equiv");
    // Symmetric O(1) lookup: (lhs, rhs) and (rhs, lhs) both find the exact same record.
    let fwd = lookup_equiv_edge(&storage, Some(rec.new_equiv_root()), &spec_lhs, &spec_rhs)
        .expect("fwd lookup")
        .expect("found");
    let rev = lookup_equiv_edge(&storage, Some(rec.new_equiv_root()), &spec_rhs, &spec_lhs)
        .expect("rev lookup")
        .expect("found");
    assert_eq!(fwd, rev);
    assert_eq!(fwd.proof_blob(), &proof);
    assert_eq!(fwd.dep_cut_mask(), dep_cut_mask);

    // Zero-reproof early-cutoff predicate: W1|_{D(f)} = W2|_{D(f)} => f(W1) = f(W2).
    assert!(check_dep_cut_unaffected(0b0000_0101, dep_cut_mask));
    assert!(check_dep_cut_unaffected(0, dep_cut_mask));
    assert!(!check_dep_cut_unaffected(0b0000_0010, dep_cut_mask));
    assert!(!check_dep_cut_unaffected(0b0000_1000, dep_cut_mask));
}

// ---------------------------------------------------------------------------
// Tier 3: Merkle Subtree Set-Reconciliation + Hostile Tamper Fail-Closed Control
// ---------------------------------------------------------------------------

struct TamperingPeerStorage {
    inner: InMemorySlotStorage,
    tamper_digest: Blake3Hex32,
}

impl SlotStoragePort for TamperingPeerStorage {
    fn put_contract(&mut self, entry: &ContractStoreEntry) -> Result<(), StoreError> {
        self.inner.put_contract(entry)
    }

    fn get_contract(
        &self,
        contract_id: &noble_store_core::core::ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        self.inner.get_contract(contract_id)
    }

    fn put_blob_verified(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
    ) -> Result<(), StoreError> {
        self.inner.put_blob_verified(expected_digest, bytes)
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        let Some(mut bytes) = self.inner.get_blob(digest)? else {
            return Ok(None);
        };
        if digest == &self.tamper_digest {
            if let Some(last) = bytes.last_mut() {
                *last ^= 0xFF;
            }
        }
        Ok(Some(bytes))
    }

    fn read_active_slot(
        &self,
        abi_id: &noble_store_core::core::AbiId,
    ) -> Result<Option<noble_store_core::core::VerifiedImplSlot>, StoreError> {
        self.inner.read_active_slot(abi_id)
    }

    fn commit_slot_atomic(
        &mut self,
        slot: noble_store_core::core::VerifiedImplSlot,
    ) -> Result<(), StoreError> {
        self.inner.commit_slot_atomic(slot)
    }
}

#[test]
fn tier3_merkle_subtree_reconciliation_skips_unchanged_subtrees_and_rejects_tamper() {
    let mut remote = InMemorySlotStorage::new();
    let mut local = InMemorySlotStorage::new();

    // Populate 200 distinct Pareto frontiers on Remote (Gen-1).
    let mut pareto = ParetoFrontierTable::empty();
    for i in 0u32..200u32 {
        let spec = digest_of_label(&format!("fleet-spec-{i}"));
        let cand = make_cand_in_storage(
            &mut remote,
            &spec,
            "x86_64_avx2",
            &format!("npkg-{i}-v1"),
            500 + u64::from(i),
            64,
            256,
            1,
            0x01,
        );
        let _ = pareto
            .insert_candidate(&mut remote, cand)
            .expect("insert remote");
    }
    let gen1 = commit_world_root(
        &mut remote,
        WorldRootCommitInput::genesis(None, pareto.root().cloned(), None, None),
    )
    .expect("commit remote gen1");

    // Initial full sync into empty Local.
    let sync1 = reconcile_world_from_peer(&mut local, None, &remote, gen1.world_root_blake3())
        .expect("initial sync");
    assert_eq!(sync1.new_world_root(), gen1.world_root_blake3());
    assert_eq!(sync1.new_world_snapshot(), &gen1);
    assert_eq!(sync1.new_generation(), 1);
    assert!(sync1.blobs_transferred() > 600);

    // Idempotent re-sync transfers ZERO blobs and skips the root immediately.
    let sync_noop = reconcile_world_from_peer(
        &mut local,
        Some(gen1.world_root_blake3()),
        &remote,
        gen1.world_root_blake3(),
    )
    .expect("noop sync");
    assert_eq!(sync_noop.blobs_transferred(), 0);
    assert_eq!(sync_noop.subtrees_skipped(), 1);

    // Remote advances to Gen-2 by updating ONLY 1 spec out of 200 + adding 1 equiv edge!
    let hot_spec = digest_of_label("fleet-spec-42");
    let hot_cand_v2 = make_cand_in_storage(
        &mut remote,
        &hot_spec,
        "x86_64_avx2",
        "npkg-42-v2",
        180,
        32,
        192,
        1,
        0x01,
    );
    let _ = pareto
        .insert_candidate(&mut remote, hot_cand_v2.clone())
        .expect("upgrade spec 42");
    let equiv_proof = store_proof_blob(&mut remote, "proof-equiv-42");
    let equiv = record_equiv_edge(
        &mut remote,
        None,
        &hot_spec,
        &digest_of_label("fleet-spec-42-alt"),
        &equiv_proof,
        0b1000,
    )
    .expect("equiv 42");
    let gen2_input = WorldRootCommitInput::next_from(
        &gen1,
        None,
        pareto.root().cloned(),
        Some(equiv.new_equiv_root().clone()),
        None,
    )
    .expect("gen2 input");
    let gen2 = commit_world_root(&mut remote, gen2_input).expect("commit remote gen2");

    // Verify diff_hamt_roots descends ONLY the modified path and skips > 10 unchanged subtrees!
    let diff = diff_hamt_roots(
        &local,
        gen1.pareto_egraph_root(),
        &remote,
        gen2.pareto_egraph_root(),
    )
    .expect("diff hamt");
    assert!(
        diff.subtrees_skipped >= 15,
        "expected >= 15 unchanged subtrees skipped, got {}",
        diff.subtrees_skipped
    );
    assert!(
        diff.missing_blobs.len() <= 16,
        "expected O(log_16 N) missing blobs (<= 16), got {}",
        diff.missing_blobs.len()
    );

    // Incremental reconcile transfers ONLY the tiny delta + its transitive .npkg/proof payloads!
    let sync2 = reconcile_world_from_peer(
        &mut local,
        Some(gen1.world_root_blake3()),
        &remote,
        gen2.world_root_blake3(),
    )
    .expect("incremental sync");
    assert_eq!(sync2.new_world_root(), gen2.world_root_blake3());
    assert_eq!(sync2.new_world_snapshot(), &gen2);
    assert_eq!(sync2.new_generation(), 2);
    assert!(sync2.subtrees_skipped() >= 15);
    assert!(
        sync2.blobs_transferred() <= 24,
        "expected <= 24 delta blobs, got {}",
        sync2.blobs_transferred()
    );
    // Transitive .npkg v3 + proof blobs for hot_cand_v2 and equiv edge MUST be present locally!
    assert!(local
        .get_blob(hot_cand_v2.npkg_blob_blake3())
        .expect("read npkg")
        .is_some());
    assert!(local
        .get_blob(hot_cand_v2.proof_blob_blake3())
        .expect("read proof")
        .is_some());
    assert!(local
        .get_blob(&equiv_proof)
        .expect("read equiv proof")
        .is_some());

    // Local resolves the upgraded Gen-2 candidate identically to Remote!
    let local_gen2 = load_world_root(&local, sync2.new_world_root()).expect("load local gen2");
    let resolved = resolve_pareto_optimal(
        &local,
        local_gen2.pareto_egraph_root(),
        &hot_spec,
        "x86_64_avx2",
        64,
        1,
    )
    .expect("resolve local")
    .expect("found");
    assert_eq!(resolved, hot_cand_v2);

    // Hostile peer tamper control: flipping 1 bit in a remote blob MUST fail closed!
    let mut fresh_local = InMemorySlotStorage::new();
    let tampered_peer = TamperingPeerStorage {
        inner: remote,
        tamper_digest: equiv.edge_blob_blake3().clone(),
    };
    let tamper_err = reconcile_world_from_peer(
        &mut fresh_local,
        None,
        &tampered_peer,
        gen2.world_root_blake3(),
    )
    .expect_err("tampered peer blob must fail closed");
    assert!(
        matches!(tamper_err, StoreError::BlobDigestMismatch { .. }),
        "expected BlobDigestMismatch, got {tamper_err:?}"
    );
    // Tampered blob must NEVER have been written into fresh_local.
    assert_eq!(
        fresh_local
            .get_blob(equiv.edge_blob_blake3())
            .expect("check absent"),
        None
    );
}

// ---------------------------------------------------------------------------
// Std On-Disk E2E: ShardedDiskBlobStore + AtomicWorldRootRef + Flat Fallback + GC
// ---------------------------------------------------------------------------

#[cfg(feature = "std")]
mod sharded_disk_e2e {
    use super::*;
    use std::fs;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    use noble_store_core::core::{BlobStorePort, BundleHash};
    use noble_store_core::local_disk::{AtomicWorldRootRef, DiskBlobStore, ShardedDiskBlobStore};

    static DIR_SEQ: AtomicU64 = AtomicU64::new(1);

    fn temp_test_dir(label: &str) -> PathBuf {
        let seq = DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble_merkle_world_100x_{label}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        dir
    }

    #[test]
    fn sharded_disk_store_layout_flat_fallback_mvcc_rollback_and_tamper() {
        let root = temp_test_dir("sharded_mvcc");
        let blobs_dir = root.join("blobs");

        // Write a legacy flat blob via DiskBlobStore to prove backward-compatible fallback read.
        let flat_store = DiskBlobStore::open(blobs_dir.clone()).expect("open flat");
        let legacy_bytes = b"legacy-flat-cas-blob-payload".to_vec();
        let legacy_hash = flat_store.put_blob(&legacy_bytes).expect("put flat");
        assert!(flat_store.blob_path(&legacy_hash).is_file());

        // Open ShardedDiskBlobStore over the exact same blobs_dir.
        let mut sharded = ShardedDiskBlobStore::open(blobs_dir.clone()).expect("open sharded");
        let read_legacy = SlotStoragePort::get_blob(&sharded, legacy_hash.as_digest())
            .expect("fallback read")
            .expect("legacy present");
        assert_eq!(read_legacy, legacy_bytes);

        // Commit Gen-1 and Gen-2 MVCC world roots into ShardedDiskBlobStore + AtomicWorldRootRef.
        let root_ref = AtomicWorldRootRef::open(root.clone()).expect("open world_root ref");
        assert_eq!(root_ref.read_current().expect("empty ref"), None);

        let spec1 = digest_of_label("disk-spec-1");
        let c1 = make_cand_in_storage(
            &mut sharded,
            &spec1,
            "x86_64_baseline",
            "disk-npkg-1",
            400,
            64,
            128,
            1,
            0x01,
        );
        let p1 = insert_pareto_candidate(&mut sharded, None, c1.clone()).expect("insert c1");
        let gen1 = commit_world_root(
            &mut sharded,
            WorldRootCommitInput::genesis(None, Some(p1.new_pareto_root().clone()), None, None),
        )
        .expect("commit disk gen1");

        // Verify exact 2-level sharded path `<root>/blobs/<ab>/<cd>/<64-hex>.blob` exists!
        let gen1_bundle_hash = BundleHash::from_digest(gen1.world_root_blake3().clone());
        let expected_sharded_path = sharded.sharded_blob_path(&gen1_bundle_hash);
        let hex = gen1.world_root_blake3().to_hex();
        assert_eq!(
            expected_sharded_path,
            blobs_dir
                .join(&hex[0..2])
                .join(&hex[2..4])
                .join(format!("{hex}.blob"))
        );
        assert!(expected_sharded_path.is_file());

        // CAS update on AtomicWorldRootRef succeeds on None -> Gen-1, rejects stale None -> Gen-2.
        root_ref.compare_and_swap(None, &gen1).expect("cas gen1");
        assert_eq!(
            root_ref.read_current().expect("read gen1"),
            Some(gen1.world_root_blake3().clone())
        );

        let c2 = make_cand_in_storage(
            &mut sharded,
            &spec1,
            "x86_64_baseline",
            "disk-npkg-2",
            200,
            32,
            96,
            1,
            0x01,
        );
        let p2 = insert_pareto_candidate(&mut sharded, Some(p1.new_pareto_root()), c2.clone())
            .expect("insert c2");
        let gen2 = commit_world_root(
            &mut sharded,
            WorldRootCommitInput::next_from(
                &gen1,
                None,
                Some(p2.new_pareto_root().clone()),
                None,
                None,
            )
            .expect("next_from"),
        )
        .expect("commit disk gen2");

        // Stale CAS must fail closed without changing world_root.hex.
        let stale_err = root_ref
            .compare_and_swap(None, &gen2)
            .expect_err("stale cas must fail closed");
        assert!(stale_err.to_string().contains("E_WORLD_ROOT_CAS_MISMATCH"));
        root_ref
            .compare_and_swap(Some(gen1.world_root_blake3()), &gen2)
            .expect("valid cas gen2");
        assert_eq!(
            root_ref.read_current().expect("read gen2"),
            Some(gen2.world_root_blake3().clone())
        );

        // Instant MVCC rollback back to Gen-1, then Merkle mark-and-sweep GC sweeps Gen-2 + legacy!
        root_ref.rollback_to(&gen1).expect("rollback to gen1");
        assert_eq!(
            root_ref.read_current().expect("after rollback"),
            Some(gen1.world_root_blake3().clone())
        );

        let mut reachable_gen1 = BTreeSet::new();
        world_collect_reachable(&sharded, gen1.world_root_blake3(), &mut reachable_gen1)
            .expect("collect gen1 reachable");
        assert!(reachable_gen1.contains(c1.npkg_blob_blake3()));
        assert!(reachable_gen1.contains(c1.proof_blob_blake3()));
        assert!(!reachable_gen1.contains(c2.npkg_blob_blake3()));
        let gc = sharded
            .gc_unreachable_blobs(&reachable_gen1)
            .expect("gc unreachable");
        assert!(
            gc.deleted_blobs >= 4,
            "expected Gen-2 + payloads + legacy swept"
        );
        assert!(
            gc.retained_blobs >= 5,
            "expected Gen-1 world + HAMT + frontier + npkg + proof retained"
        );

        // Gen-1 and its transitive .npkg v3 + proof payloads remain 100% readable after GC.
        assert!(SlotStoragePort::get_blob(&sharded, c1.npkg_blob_blake3())
            .expect("npkg retained")
            .is_some());
        assert!(SlotStoragePort::get_blob(&sharded, c1.proof_blob_blake3())
            .expect("proof retained")
            .is_some());
        let reloaded = load_world_root(&sharded, gen1.world_root_blake3()).expect("reload gen1");
        let resolved = resolve_pareto_optimal(
            &sharded,
            reloaded.pareto_egraph_root(),
            &spec1,
            "x86_64_baseline",
            64,
            1,
        )
        .expect("resolve gen1")
        .expect("found c1");
        assert_eq!(resolved, c1);

        // On-disk tamper control: corrupt 1 byte in Gen-1 sharded blob -> fail-closed!
        let mut raw = fs::read(&expected_sharded_path).expect("read sharded file");
        raw[0] ^= 0xFF;
        fs::write(&expected_sharded_path, &raw).expect("corrupt sharded file");
        let err = load_world_root(&sharded, gen1.world_root_blake3())
            .expect_err("corrupted on-disk blob must fail closed");
        assert!(
            matches!(err, StoreError::BlobDigestMismatch { .. }),
            "expected BlobDigestMismatch, got {err:?}"
        );

        let _ = fs::remove_dir_all(&root);
    }

    #[cfg(unix)]
    #[test]
    fn sharded_disk_rejects_symlink_world_root_ref() {
        use std::os::unix::fs::symlink;

        let root = temp_test_dir("symlink_reject");
        let decoy = root.join("decoy.hex");
        fs::write(&decoy, format!("{}\n", digest_of_label("decoy").to_hex())).expect("write decoy");
        symlink(&decoy, root.join("world_root.hex")).expect("create symlink");

        let err = AtomicWorldRootRef::open(root.clone())
            .expect_err("symlink world_root.hex must fail closed");
        assert!(err.to_string().contains("symlink"));

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn gc_preserves_all_transitive_payloads_and_cas_rejects_concurrent_race() {
        let root = temp_test_dir("gc_transitive_and_cas");
        let blobs_dir = root.join("blobs");
        let mut sharded = ShardedDiskBlobStore::open(blobs_dir).expect("open sharded");
        let root_ref = AtomicWorldRootRef::open(root.clone()).expect("open world_root ref");

        // Build full Gen-1 world containing SpecNfd1+NFD1+proof, Pareto+.npkg+proof, EquivEdge+proof,
        // and vein_promotions_blob, plus an unreferenced orphan blob.
        let stmt = StoreWorldStmt::SetConst { dst: 0, imm: 77 };
        let arena = FlatDagArena::from_store_world_stmt(&stmt).expect("arena");
        let nfd1_proof = store_proof_blob(&mut sharded, "nfd1-gc-proof");
        let spec_idx =
            index_flat_dag_subgraphs(&mut sharded, None, &arena, &nfd1_proof).expect("index nfd1");

        let spec_a = digest_of_label("gc-spec-a");
        let spec_b = digest_of_label("gc-spec-b");
        let cand = make_cand_in_storage(
            &mut sharded,
            &spec_a,
            "x86_64_avx2",
            "gc-npkg-a",
            150,
            32,
            128,
            2,
            0x01,
        );
        let p_rec = insert_pareto_candidate(&mut sharded, None, cand.clone()).expect("pareto");
        let equiv_proof = store_proof_blob(&mut sharded, "equiv-gc-proof");
        let e_rec = record_equiv_edge(&mut sharded, None, &spec_a, &spec_b, &equiv_proof, 0x04)
            .expect("equiv");
        let vein_blob = store_blob(&mut sharded, b"vein-promotions-payload");
        let orphan_blob = store_blob(&mut sharded, b"truly-unreachable-orphan-blob");

        let gen1 = commit_world_root(
            &mut sharded,
            WorldRootCommitInput::genesis(
                Some(spec_idx.new_hamt_root().clone()),
                Some(p_rec.new_pareto_root().clone()),
                Some(e_rec.new_equiv_root().clone()),
                Some(vein_blob.clone()),
            ),
        )
        .expect("commit gen1");
        root_ref.compare_and_swap(None, &gen1).expect("cas gen1");

        let mut reachable = BTreeSet::new();
        world_collect_reachable(&sharded, gen1.world_root_blake3(), &mut reachable)
            .expect("collect reachable");
        let gc = sharded.gc_unreachable_blobs(&reachable).expect("gc");
        assert_eq!(
            gc.deleted_blobs, 1,
            "only the 1 orphan blob should be swept"
        );
        assert!(SlotStoragePort::get_blob(&sharded, &orphan_blob)
            .expect("check orphan")
            .is_none());
        for live in [
            spec_idx.nfd1_blob_blake3(),
            spec_idx.spec_node_blob_blake3(),
            &nfd1_proof,
            cand.npkg_blob_blake3(),
            cand.proof_blob_blake3(),
            &equiv_proof,
            &vein_blob,
        ] {
            assert!(
                SlotStoragePort::get_blob(&sharded, live)
                    .expect("check live")
                    .is_some(),
                "live transitive payload {} must survive GC",
                live.to_hex()
            );
        }

        // Concurrent CAS race: two threads try to swap from Gen-1 -> Gen-2a / Gen-2b;
        // strictly ONE succeeds and the other fails closed with E_WORLD_ROOT_CAS_MISMATCH!
        let gen2a = commit_world_root(
            &mut sharded,
            WorldRootCommitInput::next_from(
                &gen1,
                Some(spec_idx.new_hamt_root().clone()),
                Some(p_rec.new_pareto_root().clone()),
                Some(e_rec.new_equiv_root().clone()),
                Some(vein_blob.clone()),
            )
            .expect("next 2a"),
        )
        .expect("commit 2a");
        let vein_b = store_blob(&mut sharded, b"vein-promotions-payload-b");
        let gen2b = commit_world_root(
            &mut sharded,
            WorldRootCommitInput::next_from(
                &gen1,
                Some(spec_idx.new_hamt_root().clone()),
                Some(p_rec.new_pareto_root().clone()),
                Some(e_rec.new_equiv_root().clone()),
                Some(vein_b),
            )
            .expect("next 2b"),
        )
        .expect("commit 2b");

        let barrier = std::sync::Arc::new(std::sync::Barrier::new(2));
        let ref_t1 = root_ref.clone();
        let ref_t2 = root_ref.clone();
        let exp1 = gen1.world_root_blake3().clone();
        let exp2 = gen1.world_root_blake3().clone();
        let b1 = std::sync::Arc::clone(&barrier);
        let b2 = std::sync::Arc::clone(&barrier);
        let g2a = gen2a.clone();
        let g2b = gen2b.clone();
        let t1 = std::thread::spawn(move || {
            b1.wait();
            ref_t1.compare_and_swap(Some(&exp1), &g2a)
        });
        let t2 = std::thread::spawn(move || {
            b2.wait();
            ref_t2.compare_and_swap(Some(&exp2), &g2b)
        });
        let r1 = t1.join().expect("t1 join");
        let r2 = t2.join().expect("t2 join");
        assert!(
            r1.is_ok() ^ r2.is_ok(),
            "exactly one concurrent CAS must succeed: r1={r1:?}, r2={r2:?}"
        );
        let err = if let Err(e) = r1 { e } else { r2.unwrap_err() };
        assert!(err.to_string().contains("E_WORLD_ROOT_CAS_MISMATCH"));

        let _ = fs::remove_dir_all(&root);
    }
}

// ---------------------------------------------------------------------------
// Security Audit Closure Regression Tests (P0-1..P0-4, P1-6..P1-8, P2-A)
// ---------------------------------------------------------------------------

fn encode_raw_world_root_blob<S: SlotStoragePort>(
    storage: &mut S,
    generation: u64,
    parent: Option<&Blake3Hex32>,
    spec_root: Option<&Blake3Hex32>,
    pareto_root: Option<&Blake3Hex32>,
    equiv_root: Option<&Blake3Hex32>,
    vein_blob: Option<&Blake3Hex32>,
) -> Blake3Hex32 {
    let mut payload = Vec::new();
    payload.extend_from_slice(&generation.to_le_bytes());
    for opt in [parent, spec_root, pareto_root, equiv_root, vein_blob] {
        match opt {
            None => payload.push(0u8),
            Some(d) => {
                payload.push(1u8);
                payload.extend_from_slice(d.as_bytes());
            }
        }
    }
    let wire = encode_nmd1_node(WorldNodeKind::WorldRoot, &payload).expect("encode world root");
    store_blob(storage, &wire)
}

#[test]
fn p0_4_hamt_17_blob_diamond_dag_bomb_rejected_instantaneously() {
    // Variant A: 17-blob diamond DAG where each internal node lists the same child 16 times.
    let mut storage_a = InMemorySlotStorage::new();
    let leaf_key = digest_of_label("diamond-leaf-key");
    let leaf_val = store_blob(&mut storage_a, b"diamond-val");
    let mut leaf_payload = Vec::with_capacity(64);
    leaf_payload.extend_from_slice(leaf_key.as_bytes());
    leaf_payload.extend_from_slice(leaf_val.as_bytes());
    let mut cur = store_blob(
        &mut storage_a,
        &encode_nmd1_node(WorldNodeKind::HamtLeaf, &leaf_payload).expect("encode leaf"),
    );
    for _ in 0..MAX_HAMT_DEPTH {
        let mut payload = Vec::with_capacity(2 + 16 * 32);
        payload.extend_from_slice(&0xFFFFu16.to_le_bytes());
        for _ in 0..16 {
            payload.extend_from_slice(cur.as_bytes());
        }
        cur = store_blob(
            &mut storage_a,
            &encode_nmd1_node(WorldNodeKind::HamtInternal, &payload).expect("encode internal"),
        );
    }
    let local = InMemorySlotStorage::new();
    let err_diff_a = diff_hamt_roots(&local, None, &storage_a, Some(&cur))
        .expect_err("17-blob duplicate-child diamond bomb must fail instantaneously");
    assert!(err_diff_a
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_BITMAP));
    let mut reach_a = BTreeSet::new();
    let err_reach_a = hamt_collect_reachable(&storage_a, &cur, &mut reach_a)
        .expect_err("reachable walk must reject duplicate-child bomb");
    assert!(err_reach_a
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_BITMAP));

    // Variant B: 2-distinct-nodes-per-level diamond DAG (no duplicate children within a single node,
    // yet 2^16 paths!). Rejected immediately on first shared node!
    let mut storage_b = InMemorySlotStorage::new();
    let val_b = store_blob(&mut storage_b, b"diamond-val-b");
    let k0 = [0u8; 32];
    let mut k1 = [0u8; 32];
    k1[31] = 1;
    let leaf0 = {
        let mut p = Vec::with_capacity(64);
        p.extend_from_slice(&k0);
        p.extend_from_slice(val_b.as_bytes());
        store_blob(
            &mut storage_b,
            &encode_nmd1_node(WorldNodeKind::HamtLeaf, &p).expect("leaf0"),
        )
    };
    let leaf1 = {
        let mut p = Vec::with_capacity(64);
        p.extend_from_slice(&k1);
        p.extend_from_slice(val_b.as_bytes());
        store_blob(
            &mut storage_b,
            &encode_nmd1_node(WorldNodeKind::HamtLeaf, &p).expect("leaf1"),
        )
    };
    let (mut left, mut right) = (leaf0, leaf1);
    for _ in 0..(MAX_HAMT_DEPTH - 1) {
        let mut p_left = Vec::with_capacity(66);
        p_left.extend_from_slice(&0b0011u16.to_le_bytes());
        p_left.extend_from_slice(left.as_bytes());
        p_left.extend_from_slice(right.as_bytes());
        let next_left = store_blob(
            &mut storage_b,
            &encode_nmd1_node(WorldNodeKind::HamtInternal, &p_left).expect("left"),
        );
        let mut p_right = Vec::with_capacity(66);
        p_right.extend_from_slice(&0b1100u16.to_le_bytes());
        p_right.extend_from_slice(left.as_bytes());
        p_right.extend_from_slice(right.as_bytes());
        let next_right = store_blob(
            &mut storage_b,
            &encode_nmd1_node(WorldNodeKind::HamtInternal, &p_right).expect("right"),
        );
        left = next_left;
        right = next_right;
    }
    let mut p_root = Vec::with_capacity(66);
    p_root.extend_from_slice(&0b0011u16.to_le_bytes());
    p_root.extend_from_slice(left.as_bytes());
    p_root.extend_from_slice(right.as_bytes());
    let root_b = store_blob(
        &mut storage_b,
        &encode_nmd1_node(WorldNodeKind::HamtInternal, &p_root).expect("root_b"),
    );

    let err_diff_b = diff_hamt_roots(&local, None, &storage_b, Some(&root_b))
        .expect_err("2-node-per-level diamond DAG must fail closed instantaneously");
    assert!(err_diff_b.to_string().contains(E_MERKLE_WORLD_INVALID_PATH));
    let mut reach_b = BTreeSet::new();
    let err_reach_b = hamt_collect_reachable(&storage_b, &root_b, &mut reach_b)
        .expect_err("reachable walk must reject 2-node diamond DAG");
    assert!(err_reach_b
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_PATH));
}

#[test]
fn p0_1_mvcc_u64_max_lockout_downgrade_and_diverged_rejected() {
    let mut remote = InMemorySlotStorage::new();
    let mut local = InMemorySlotStorage::new();

    // 1. u64::MAX commit-lockout world root rejected by load_world_root & reconcile.
    let bad_max = encode_raw_world_root_blob(&mut remote, u64::MAX, None, None, None, None, None);
    let err_max = load_world_root(&remote, &bad_max).expect_err("u64::MAX forbidden");
    assert!(err_max
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_GENERATION));
    let err_rec_max = reconcile_world_from_peer(&mut local, None, &remote, &bad_max)
        .expect_err("reconcile u64::MAX forbidden");
    assert!(err_rec_max
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_GENERATION));

    // 2. Non-genesis parent=None (gen=2) and parent=Some (gen=1) rejected.
    let bad_gen2_no_parent =
        encode_raw_world_root_blob(&mut remote, 2, None, None, None, None, None);
    assert!(load_world_root(&remote, &bad_gen2_no_parent)
        .expect_err("gen 2 parent None forbidden")
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_GENERATION));
    let dummy_parent = digest_of_label("dummy-parent");
    let bad_gen1_with_parent =
        encode_raw_world_root_blob(&mut remote, 1, Some(&dummy_parent), None, None, None, None);
    assert!(load_world_root(&remote, &bad_gen1_with_parent)
        .expect_err("gen 1 parent Some forbidden")
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_GENERATION));

    // 3. Valid Gen-1 -> Gen-2 chain on remote, synced to local.
    let v1 = store_blob(&mut remote, b"v1");
    let gen1 = commit_world_root(
        &mut remote,
        WorldRootCommitInput::genesis(None, None, None, Some(v1)),
    )
    .expect("gen1");
    let v2 = store_blob(&mut remote, b"v2");
    let gen2 = commit_world_root(
        &mut remote,
        WorldRootCommitInput::next_from(&gen1, None, None, None, Some(v2)).expect("next gen2"),
    )
    .expect("gen2");
    let _ = reconcile_world_from_peer(&mut local, None, &remote, gen2.world_root_blake3())
        .expect("sync gen2");

    // 4. Byzantine downgrade (Gen-2 -> Gen-1) MUST fail closed with E_MERKLE_WORLD_MVCC_DOWNGRADE.
    let err_down = reconcile_world_from_peer(
        &mut local,
        Some(gen2.world_root_blake3()),
        &remote,
        gen1.world_root_blake3(),
    )
    .expect_err("downgrade must fail closed");
    assert!(err_down.to_string().contains(E_MERKLE_WORLD_MVCC_DOWNGRADE));

    // 5. Divergent Gen-3 branch (rooted at a different Gen-1) MUST fail closed with DIVERGED.
    let v_alt = store_blob(&mut remote, b"alt-branch-v1");
    let alt_gen1 = commit_world_root(
        &mut remote,
        WorldRootCommitInput::genesis(None, None, None, Some(v_alt)),
    )
    .expect("alt gen1");
    let alt_gen2 = commit_world_root(
        &mut remote,
        WorldRootCommitInput::next_from(&alt_gen1, None, None, None, None).expect("alt gen2"),
    )
    .expect("alt gen2");
    let alt_gen3 = commit_world_root(
        &mut remote,
        WorldRootCommitInput::next_from(&alt_gen2, None, None, None, None).expect("alt gen3"),
    )
    .expect("alt gen3");
    let err_div = reconcile_world_from_peer(
        &mut local,
        Some(gen2.world_root_blake3()),
        &remote,
        alt_gen3.world_root_blake3(),
    )
    .expect_err("diverged branch must fail closed");
    assert!(err_div.to_string().contains(E_MERKLE_WORLD_MVCC_DIVERGED));
}

struct OmittingPeerStorage {
    inner: InMemorySlotStorage,
    omit_digest: Blake3Hex32,
}

impl SlotStoragePort for OmittingPeerStorage {
    fn put_contract(&mut self, entry: &ContractStoreEntry) -> Result<(), StoreError> {
        self.inner.put_contract(entry)
    }

    fn get_contract(
        &self,
        contract_id: &noble_store_core::core::ContractId,
    ) -> Result<Option<ContractStoreEntry>, StoreError> {
        self.inner.get_contract(contract_id)
    }

    fn put_blob_verified(
        &mut self,
        expected_digest: &Blake3Hex32,
        bytes: &[u8],
    ) -> Result<(), StoreError> {
        self.inner.put_blob_verified(expected_digest, bytes)
    }

    fn get_blob(&self, digest: &Blake3Hex32) -> Result<Option<Vec<u8>>, StoreError> {
        if digest == &self.omit_digest {
            return Ok(None);
        }
        self.inner.get_blob(digest)
    }

    fn read_active_slot(
        &self,
        abi_id: &noble_store_core::core::AbiId,
    ) -> Result<Option<noble_store_core::core::VerifiedImplSlot>, StoreError> {
        self.inner.read_active_slot(abi_id)
    }

    fn commit_slot_atomic(
        &mut self,
        slot: noble_store_core::core::VerifiedImplSlot,
    ) -> Result<(), StoreError> {
        self.inner.commit_slot_atomic(slot)
    }
}

#[test]
fn p0_2_p0_3_missing_leaf_or_transitive_payload_fails_closed() {
    let mut remote = InMemorySlotStorage::new();
    let spec = digest_of_label("omit-spec");
    let cand = make_cand_in_storage(
        &mut remote,
        &spec,
        "x86_64_baseline",
        "omit-npkg",
        100,
        32,
        64,
        1,
        0,
    );
    let p_rec = insert_pareto_candidate(&mut remote, None, cand.clone()).expect("insert cand");
    let gen1 = commit_world_root(
        &mut remote,
        WorldRootCommitInput::genesis(None, Some(p_rec.new_pareto_root().clone()), None, None),
    )
    .expect("commit");

    // 1. Missing frontier leaf value fails closed in both reconcile and world_collect_reachable.
    let omit_frontier = OmittingPeerStorage {
        inner: remote.clone(),
        omit_digest: p_rec.frontier_blob_blake3().clone(),
    };
    let mut local1 = InMemorySlotStorage::new();
    let err_rec_leaf =
        reconcile_world_from_peer(&mut local1, None, &omit_frontier, gen1.world_root_blake3())
            .expect_err("missing frontier leaf must fail closed");
    assert!(err_rec_leaf
        .to_string()
        .contains(E_MERKLE_WORLD_BLOB_NOT_FOUND));
    let mut reach1 = BTreeSet::new();
    let err_reach_leaf =
        world_collect_reachable(&omit_frontier, gen1.world_root_blake3(), &mut reach1)
            .expect_err("world_collect_reachable must fail closed on missing leaf");
    assert!(err_reach_leaf
        .to_string()
        .contains(E_MERKLE_WORLD_BLOB_NOT_FOUND));

    // 2. Missing transitive .npkg v3 blob fails closed in both reconcile and world_collect_reachable.
    let omit_npkg = OmittingPeerStorage {
        inner: remote,
        omit_digest: cand.npkg_blob_blake3().clone(),
    };
    let mut local2 = InMemorySlotStorage::new();
    let err_rec_npkg =
        reconcile_world_from_peer(&mut local2, None, &omit_npkg, gen1.world_root_blake3())
            .expect_err("missing transitive npkg must fail closed");
    assert!(err_rec_npkg
        .to_string()
        .contains(E_MERKLE_WORLD_BLOB_NOT_FOUND));
    let mut reach2 = BTreeSet::new();
    let err_reach_npkg = world_collect_reachable(&omit_npkg, gen1.world_root_blake3(), &mut reach2)
        .expect_err("world_collect_reachable must fail closed on missing npkg");
    assert!(err_reach_npkg
        .to_string()
        .contains(E_MERKLE_WORLD_BLOB_NOT_FOUND));
}

#[test]
fn p1_6_hamt_depth_16_update_succeeds_and_collision_fails_closed() {
    let mut storage = InMemorySlotStorage::new();
    // Construct two keys sharing first 15 nibbles (depth 0..14) and differing at depth 15 (16th nibble).
    let k_a = Blake3Hex32::from_bytes([0u8; 32]);
    let mut bytes_b = [0u8; 32];
    bytes_b[7] = 0x01; // depth 15 nibble differs -> leaves live at depth == 16 (MAX_HAMT_DEPTH)!
    let k_b = Blake3Hex32::from_bytes(bytes_b);
    let mut bytes_c = [0u8; 32];
    bytes_c[8] = 0x01; // shares ALL 16 prefix nibbles with k_a -> depth-16 collision!
    let k_c = Blake3Hex32::from_bytes(bytes_c);

    let v1 = digest_of_label("depth16-v1");
    let v2 = digest_of_label("depth16-v2");
    let v3 = digest_of_label("depth16-v3");

    let r1 = hamt_insert(&mut storage, None, &k_a, &v1).expect("ins a");
    let r2 = hamt_insert(&mut storage, Some(&r1), &k_b, &v2).expect("ins b at depth 16");
    // Updating existing key k_a at depth == 16 MUST succeed!
    let r3 = hamt_insert(&mut storage, Some(&r2), &k_a, &v3).expect("update a at depth 16");
    assert_eq!(
        hamt_get(&storage, Some(&r3), &k_a).expect("get a"),
        Some(v3)
    );
    assert_eq!(
        hamt_get(&storage, Some(&r3), &k_b).expect("get b"),
        Some(v2)
    );

    // Inserting a colliding distinct key k_c at depth == 16 MUST fail closed!
    let err = hamt_insert(&mut storage, Some(&r3), &k_c, &v1)
        .expect_err("depth-16 collision must fail closed");
    assert!(err.to_string().contains(E_MERKLE_WORLD_MAX_DEPTH));
}

#[test]
fn p1_7_corrupt_pareto_frontiers_rejected_and_tiebreak_is_total() {
    let mut storage = InMemorySlotStorage::new();
    let spec = digest_of_label("pareto-corrupt-spec");
    let isa = "x86_64_baseline";
    let key = pareto_frontier_key(&spec, isa);

    let encode_raw_frontier = |entries: &[(Blake3Hex32, Blake3Hex32, u64, u64, u64, u8, u64)]| {
        let mut p = Vec::new();
        p.extend_from_slice(spec.as_bytes());
        p.extend_from_slice(&(isa.len() as u32).to_le_bytes());
        p.extend_from_slice(isa.as_bytes());
        p.extend_from_slice(&(entries.len() as u32).to_le_bytes());
        for (npkg, proof, steps, stack, code, ct, mask) in entries {
            p.extend_from_slice(npkg.as_bytes());
            p.extend_from_slice(proof.as_bytes());
            p.extend_from_slice(&steps.to_le_bytes());
            p.extend_from_slice(&stack.to_le_bytes());
            p.extend_from_slice(&code.to_le_bytes());
            p.push(*ct);
            p.extend_from_slice(&mask.to_le_bytes());
        }
        encode_nmd1_node(WorldNodeKind::CodeNpkgV3, &p).expect("encode frontier")
    };

    let n1 = store_npkg_v3_blob(&mut storage, "p17-n1");
    let pr1 = store_proof_blob(&mut storage, "p17-p1");
    let n2 = store_npkg_v3_blob(&mut storage, "p17-n2");
    let pr2 = store_proof_blob(&mut storage, "p17-p2");

    // 1. Empty frontier (count == 0) rejected.
    let empty_blob = store_blob(&mut storage, &encode_raw_frontier(&[]));
    let r_empty = hamt_insert(&mut storage, None, &key, &empty_blob).expect("ins empty");
    let err = resolve_pareto_optimal(&storage, Some(&r_empty), &spec, isa, 1024, 0)
        .expect_err("empty frontier forbidden");
    assert!(err.to_string().contains(E_MERKLE_WORLD_CORRUPT_PARETO));

    // 2. Unsorted frontier rejected.
    let unsorted_blob = store_blob(
        &mut storage,
        &encode_raw_frontier(&[
            (n1.clone(), pr1.clone(), 200, 32, 100, 1, 0),
            (n2.clone(), pr2.clone(), 100, 64, 200, 1, 0),
        ]),
    );
    let r_unsorted = hamt_insert(&mut storage, None, &key, &unsorted_blob).expect("ins unsorted");
    let err = resolve_pareto_optimal(&storage, Some(&r_unsorted), &spec, isa, 1024, 0)
        .expect_err("unsorted frontier forbidden");
    assert!(err.to_string().contains(E_MERKLE_WORLD_CORRUPT_PARETO));

    // 3. Duplicate frontier entries rejected.
    let dup_blob = store_blob(
        &mut storage,
        &encode_raw_frontier(&[
            (n1.clone(), pr1.clone(), 100, 64, 200, 1, 0),
            (n1.clone(), pr1.clone(), 100, 64, 200, 1, 0),
        ]),
    );
    let r_dup = hamt_insert(&mut storage, None, &key, &dup_blob).expect("ins dup");
    let err = resolve_pareto_optimal(&storage, Some(&r_dup), &spec, isa, 1024, 0)
        .expect_err("duplicate frontier forbidden");
    assert!(err.to_string().contains(E_MERKLE_WORLD_CORRUPT_PARETO));

    // 4. Strictly dominated entry inside frontier blob rejected.
    let dom_blob = store_blob(
        &mut storage,
        &encode_raw_frontier(&[
            (n1.clone(), pr1.clone(), 100, 32, 100, 2, 0),
            (n2.clone(), pr2.clone(), 200, 64, 200, 1, 0),
        ]),
    );
    let r_dom = hamt_insert(&mut storage, None, &key, &dom_blob).expect("ins dom");
    let err = resolve_pareto_optimal(&storage, Some(&r_dom), &spec, isa, 1024, 0)
        .expect_err("dominated frontier forbidden");
    assert!(err.to_string().contains(E_MERKLE_WORLD_CORRUPT_PARETO));

    // 5. Total tie-break determinism on equal (step, code, stack, ct): smaller npkg digest wins.
    let (lo_n, hi_n) = if n1 < n2 { (n1, n2) } else { (n2, n1) };
    let cand_hi = ParetoCandidate::validated(ParetoCandidateInput {
        spec_id: spec.clone(),
        isa_tag: isa.to_string(),
        npkg_blob_blake3: hi_n,
        proof_blob_blake3: pr1.clone(),
        step_bound: 100,
        stack_bytes: 32,
        code_bytes: 64,
        ct_level: 1,
        dep_cut_mask: 0,
    })
    .expect("cand hi");
    let cand_lo = ParetoCandidate::validated(ParetoCandidateInput {
        spec_id: spec.clone(),
        isa_tag: isa.to_string(),
        npkg_blob_blake3: lo_n.clone(),
        proof_blob_blake3: pr1,
        step_bound: 100,
        stack_bytes: 32,
        code_bytes: 64,
        ct_level: 1,
        dep_cut_mask: 0,
    })
    .expect("cand lo");
    let mut tbl = ParetoFrontierTable::empty();
    let _ = tbl.insert_candidate(&mut storage, cand_hi).expect("ins hi");
    let _ = tbl.insert_candidate(&mut storage, cand_lo).expect("ins lo");
    let best = tbl
        .resolve_optimal(&storage, &spec, isa, 64, 1)
        .expect("resolve")
        .expect("found");
    assert_eq!(best.npkg_blob_blake3(), &lo_n);
}

#[test]
fn p1_8_pareto_npkg_magic_ct_bounds_and_equiv_anti_poisoning() {
    let mut storage = InMemorySlotStorage::new();
    let spec_a = digest_of_label("p18-spec-a");
    let spec_b = digest_of_label("p18-spec-b");
    let good_npkg = store_npkg_v3_blob(&mut storage, "p18-good");
    let bad_magic_npkg = store_blob(&mut storage, b"NOT_NPKG_V3_PAYLOAD");
    let good_proof = store_proof_blob(&mut storage, "p18-proof-1");
    let good_proof_2 = store_proof_blob(&mut storage, "p18-proof-2");
    let missing_blob = digest_of_label("p18-never-stored");

    // 1. Out-of-range ct_level > 2 rejected.
    let err_ct = ParetoCandidate::validated(ParetoCandidateInput {
        spec_id: spec_a.clone(),
        isa_tag: "x86_64_baseline".to_string(),
        npkg_blob_blake3: good_npkg.clone(),
        proof_blob_blake3: good_proof.clone(),
        step_bound: 10,
        stack_bytes: 0,
        code_bytes: 16,
        ct_level: 3,
        dep_cut_mask: 0,
    })
    .expect_err("ct_level 3 must fail");
    assert!(err_ct
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_CANDIDATE));

    // 2. Missing .npkg blob rejected.
    let cand_missing_npkg = ParetoCandidate::validated(ParetoCandidateInput {
        spec_id: spec_a.clone(),
        isa_tag: "x86_64_baseline".to_string(),
        npkg_blob_blake3: missing_blob.clone(),
        proof_blob_blake3: good_proof.clone(),
        step_bound: 10,
        stack_bytes: 0,
        code_bytes: 16,
        ct_level: 1,
        dep_cut_mask: 0,
    })
    .expect("valid struct");
    assert!(
        insert_pareto_candidate(&mut storage, None, cand_missing_npkg)
            .expect_err("missing npkg must fail")
            .to_string()
            .contains(E_MERKLE_WORLD_BLOB_NOT_FOUND)
    );

    // 3. Non-NPKG v3 magic rejected.
    let cand_bad_magic = ParetoCandidate::validated(ParetoCandidateInput {
        spec_id: spec_a.clone(),
        isa_tag: "x86_64_baseline".to_string(),
        npkg_blob_blake3: bad_magic_npkg,
        proof_blob_blake3: good_proof.clone(),
        step_bound: 10,
        stack_bytes: 0,
        code_bytes: 16,
        ct_level: 1,
        dep_cut_mask: 0,
    })
    .expect("valid struct");
    assert!(insert_pareto_candidate(&mut storage, None, cand_bad_magic)
        .expect_err("bad npkg magic must fail")
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_NPKG));

    // 4. Missing proof blob rejected.
    let cand_missing_proof = ParetoCandidate::validated(ParetoCandidateInput {
        spec_id: spec_a.clone(),
        isa_tag: "x86_64_baseline".to_string(),
        npkg_blob_blake3: good_npkg,
        proof_blob_blake3: missing_blob.clone(),
        step_bound: 10,
        stack_bytes: 0,
        code_bytes: 16,
        ct_level: 1,
        dep_cut_mask: 0,
    })
    .expect("valid struct");
    assert!(
        insert_pareto_candidate(&mut storage, None, cand_missing_proof)
            .expect_err("missing proof must fail")
            .to_string()
            .contains(E_MERKLE_WORLD_BLOB_NOT_FOUND)
    );

    // 5. EquivEdge rejects self-loop, missing proof, and conflicting overwrite (allows idempotent).
    assert!(
        record_equiv_edge(&mut storage, None, &spec_a, &spec_a, &good_proof, 0)
            .expect_err("self-loop must fail")
            .to_string()
            .contains(E_MERKLE_WORLD_INVALID_CANDIDATE)
    );
    assert!(
        record_equiv_edge(&mut storage, None, &spec_a, &spec_b, &missing_blob, 0)
            .expect_err("missing equiv proof must fail")
            .to_string()
            .contains(E_MERKLE_WORLD_BLOB_NOT_FOUND)
    );
    let rec = record_equiv_edge(&mut storage, None, &spec_a, &spec_b, &good_proof, 0x05)
        .expect("record valid equiv");
    let rec_idem = record_equiv_edge(
        &mut storage,
        Some(rec.new_equiv_root()),
        &spec_b,
        &spec_a,
        &good_proof,
        0x05,
    )
    .expect("idempotent re-record must succeed");
    assert_eq!(rec_idem.new_equiv_root(), rec.new_equiv_root());
    let err_conflict = record_equiv_edge(
        &mut storage,
        Some(rec.new_equiv_root()),
        &spec_a,
        &spec_b,
        &good_proof_2,
        0x05,
    )
    .expect_err("conflicting equiv overwrite must fail closed");
    assert!(err_conflict
        .to_string()
        .contains(E_MERKLE_WORLD_EQUIV_CONFLICT));
}

#[test]
fn p2_a_hamt_leaf_path_prefix_mismatch_fails_closed() {
    let mut storage = InMemorySlotStorage::new();
    // Leaf key starts with nibble 0x0, but we place it under internal slot nibble 0x1!
    let leaf_key = Blake3Hex32::from_bytes([0x00u8; 32]);
    let leaf_val = store_blob(&mut storage, b"misplaced-val");
    let mut leaf_p = Vec::with_capacity(64);
    leaf_p.extend_from_slice(leaf_key.as_bytes());
    leaf_p.extend_from_slice(leaf_val.as_bytes());
    let leaf_hash = store_blob(
        &mut storage,
        &encode_nmd1_node(WorldNodeKind::HamtLeaf, &leaf_p).expect("leaf"),
    );
    let mut root_p = Vec::with_capacity(34);
    root_p.extend_from_slice(&(1u16 << 1).to_le_bytes()); // nibble 1
    root_p.extend_from_slice(leaf_hash.as_bytes());
    let bad_root = store_blob(
        &mut storage,
        &encode_nmd1_node(WorldNodeKind::HamtInternal, &root_p).expect("internal"),
    );

    let probe_key = Blake3Hex32::from_bytes([0x10u8; 32]); // starts with nibble 1
    assert!(hamt_get(&storage, Some(&bad_root), &probe_key)
        .expect_err("hamt_get must reject misplaced leaf")
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_PATH));
    let mut reach = BTreeSet::new();
    assert!(hamt_collect_reachable(&storage, &bad_root, &mut reach)
        .expect_err("reachable must reject misplaced leaf")
        .to_string()
        .contains(E_MERKLE_WORLD_INVALID_PATH));
    let empty_local = InMemorySlotStorage::new();
    assert!(
        diff_hamt_roots(&empty_local, None, &storage, Some(&bad_root))
            .expect_err("diff must reject misplaced leaf")
            .to_string()
            .contains(E_MERKLE_WORLD_INVALID_PATH)
    );
}
