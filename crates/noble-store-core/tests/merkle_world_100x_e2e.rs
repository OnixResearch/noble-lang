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
    WorldRootCommitInput, E_MERKLE_WORLD_BLOB_NOT_FOUND, E_MERKLE_WORLD_INVALID_CANDIDATE,
    E_MERKLE_WORLD_INVALID_GENERATION, E_MERKLE_WORLD_KIND, E_MERKLE_WORLD_MAGIC,
    E_MERKLE_WORLD_TRAILING_BYTES, E_MERKLE_WORLD_TRUNCATED, NMD1_MAGIC,
};
use noble_store_core::storage_port::{
    ContractStoreEntry, InMemorySlotStorage, SlotStoragePort, StoreError,
};
use noble_verify_ext::flat_ssa_dag::FlatDagArena;
use noble_verify_ext::noble_ssa_ast::ast::{ScalarBinOp, StoreWorldStmt};

fn digest_of_label(label: &str) -> Blake3Hex32 {
    Blake3Hex32::of_bytes(label.as_bytes())
}

fn make_cand(
    spec_id: &Blake3Hex32,
    isa: &str,
    npkg_tag: &str,
    step_bound: u64,
    stack_bytes: u64,
    code_bytes: u64,
    ct_level: u8,
    dep_cut_mask: u64,
) -> ParetoCandidate {
    ParetoCandidate::validated(ParetoCandidateInput {
        spec_id: spec_id.clone(),
        isa_tag: isa.to_string(),
        npkg_blob_blake3: digest_of_label(npkg_tag),
        proof_blob_blake3: digest_of_label(&format!("proof:{npkg_tag}")),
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

    // Valid Gen-1 -> Gen-2 -> Gen-3 chain.
    let k1 = digest_of_label("spec-1");
    let v1 = digest_of_label("proof-1");
    let h1 = hamt_insert(&mut storage, None, &k1, &v1).expect("h1");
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

    let k2 = digest_of_label("spec-2");
    let v2 = digest_of_label("proof-2");
    let h2 = hamt_insert(&mut storage, Some(&h1), &k2, &v2).expect("h2");
    let gen2_input =
        WorldRootCommitInput::next_from(&gen1, Some(h2), None, None, None).expect("next_from gen1");
    let gen2 = commit_world_root(&mut storage, gen2_input).expect("commit gen2");
    assert_eq!(gen2.generation(), 2);
    assert_eq!(gen2.parent_world_root(), Some(gen1.world_root_blake3()));

    // Instant MVCC snapshot read / rollback by loading Gen-1 root hash directly.
    let loaded_gen1 = load_world_root(&storage, gen1.world_root_blake3()).expect("load gen1");
    assert_eq!(loaded_gen1, gen1);
    assert_eq!(
        hamt_get(&storage, loaded_gen1.spec_subgraph_root(), &k2).expect("gen1 has no k2"),
        None
    );

    let mut reach_gen1 = BTreeSet::new();
    world_collect_reachable(&storage, gen1.world_root_blake3(), &mut reach_gen1)
        .expect("reachable gen1");
    assert!(reach_gen1.contains(gen1.world_root_blake3()));
    assert!(reach_gen1.contains(&v1));
    assert!(!reach_gen1.contains(&v2));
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
    let proof_a = digest_of_label("lean-proof-module-a");
    let proof_b = digest_of_label("lean-proof-module-b");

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

    // Non-dominated tradeoff candidates:
    let fast_heavy_stack = make_cand(&spec, isa, "npkg-fast-heavy", 120, 256, 512, 1, 0b0011);
    let compact_low_stack = make_cand(&spec, isa, "npkg-compact", 210, 64, 192, 1, 0b0011);
    let ct_hardened = make_cand(&spec, isa, "npkg-ct2", 240, 64, 256, 2, 0b0101);
    let dominated = make_cand(&spec, isa, "npkg-dominated", 300, 128, 300, 1, 0b0011);
    let superopt_winner = make_cand(&spec, isa, "npkg-superopt", 100, 64, 192, 1, 0b0011);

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
    let proof = digest_of_label("lean-equiv-proof-sha256");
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
        let cand = make_cand(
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
    assert_eq!(sync1.new_generation(), 1);
    assert!(sync1.blobs_transferred() > 200);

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
    let hot_cand_v2 = make_cand(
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
    let equiv = record_equiv_edge(
        &mut remote,
        None,
        &hot_spec,
        &digest_of_label("fleet-spec-42-alt"),
        &digest_of_label("proof-equiv-42"),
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

    // Incremental reconcile transfers ONLY the tiny delta!
    let sync2 = reconcile_world_from_peer(
        &mut local,
        Some(gen1.world_root_blake3()),
        &remote,
        gen2.world_root_blake3(),
    )
    .expect("incremental sync");
    assert_eq!(sync2.new_world_root(), gen2.world_root_blake3());
    assert_eq!(sync2.new_generation(), 2);
    assert!(sync2.subtrees_skipped() >= 15);
    assert!(
        sync2.blobs_transferred() <= 20,
        "expected <= 20 delta blobs, got {}",
        sync2.blobs_transferred()
    );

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
        let c1 = make_cand(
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
        assert!(root_ref
            .compare_and_swap(None, gen1.world_root_blake3())
            .expect("cas gen1"));
        assert_eq!(
            root_ref.read_current().expect("read gen1"),
            Some(gen1.world_root_blake3().clone())
        );

        let c2 = make_cand(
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

        // Stale CAS must return false without changing world_root.hex.
        assert!(!root_ref
            .compare_and_swap(None, gen2.world_root_blake3())
            .expect("stale cas"));
        assert!(root_ref
            .compare_and_swap(Some(gen1.world_root_blake3()), gen2.world_root_blake3())
            .expect("valid cas gen2"));
        assert_eq!(
            root_ref.read_current().expect("read gen2"),
            Some(gen2.world_root_blake3().clone())
        );

        // Instant MVCC rollback back to Gen-1, then Merkle mark-and-sweep GC sweeps Gen-2 + legacy!
        root_ref
            .rollback_to(gen1.world_root_blake3())
            .expect("rollback to gen1");
        assert_eq!(
            root_ref.read_current().expect("after rollback"),
            Some(gen1.world_root_blake3().clone())
        );

        let mut reachable_gen1 = BTreeSet::new();
        world_collect_reachable(&sharded, gen1.world_root_blake3(), &mut reachable_gen1)
            .expect("collect gen1 reachable");
        let gc = sharded
            .gc_unreachable_blobs(&reachable_gen1)
            .expect("gc unreachable");
        assert!(gc.deleted_blobs >= 2, "expected Gen-2 + legacy blobs swept");
        assert!(
            gc.retained_blobs >= 3,
            "expected Gen-1 world + HAMT + frontier retained"
        );

        // Gen-1 remains 100% readable after GC.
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
}
