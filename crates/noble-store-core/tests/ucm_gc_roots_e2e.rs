#![cfg(feature = "std")]
#![forbid(unsafe_code)]
//! End-to-end tests for unified fail-closed GC root collection and sweeping across
//! `world_root.hex`, `ucm-branches/*.head` (with multi-generation `parent_snapshot` ancestry),
//! and `ucm-proof-cache.root` (`NPC1` HAMT + `.npkg` v3 + `NLD1` proof blobs).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use noble_store_core::core::{
    AbiId, AdmissionReceipt, AuthorId, Blake3Hex32, BlobStorePort, BundleHash, CalleeBindingParams,
    CalleeBindingRecord, CertifiedCheckerMetadata, ContractEntry, ContractEntryParams, ContractId,
    DocIndexEntry, DocIndexPort, DocKey, ImplBundle, ImplBundleParams, IsaTarget, PeakStackBinding,
    ProofContextId, SlotTablePort, SpecId, SwImportIdHex, VerifiedImplSlot,
};
use noble_store_core::flat_dag_store::put_store_world_prog_dag;
use noble_store_core::fs_slot::{
    is_noble_temp_filename, read_regular_file_nofollow_owner_only, AtomicFsSlotTable,
    ReadOwnerOnlyError,
};
use noble_store_core::local_disk::{
    acquire_store_gc_shared_barrier, collect_all_store_gc_roots,
    collect_all_store_gc_roots_with_policy, gc_unreferenced_blobs, write_ucm_branch_head_cas,
    AtomicWorldRootRef, DataDirLayout, DiskBlobStore, DiskDocIndex, GcExecutionMode,
    LocalOfflineStore, ProofCacheRootLock, ShardedDiskBlobStore, UcmBranchHeadLock, UcmBranchName,
    UcmGcHistoryPolicy, WorldStoreLock, E_GC_INVALID_HISTORY_LIMIT, MAX_UCM_GC_HISTORY_DEPTH,
};
use noble_store_core::merkle_world::{
    commit_world_root, insert_pareto_candidate_unadmitted, load_world_root, ParetoCandidate,
    ParetoCandidateMetrics, WorldRootCommitInput,
};
use noble_store_core::storage_port::SlotStoragePort;
use noble_store_core::ucm_namespace::{
    add_term, get_snapshot, put_snapshot, NamespaceSnapshot, TermBinding, UcmPath,
};
use noble_store_core::ucm_proof_cache::{
    get_proof_cache_entry, put_proof_cache_entry, ProofCacheEntry, ProofCacheKey, ProofCacheKind,
    ProofCachePayload, NANODA_STRICT_STACK_BYTES,
};
use noble_verify_core::evidence::{
    AdapterSoundnessMeta, CallerVisibleMemoryObligations, ConsumerAdmissionPolicy,
    EntryPreconditionWitness, EstablishedProperties, EvidenceIdentities, ExecutionModel,
    ProofScope, PropertyStatus, ReleaseProfile, ResearchEvidence, ResourceObserverKind,
    SpecAgreementEvidence, StackInitialStateAssumption, TheoremRef,
};
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, BaseCheckpointRoots, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes;
use noble_verify_core::resource_bound::{
    AccountingRule, BoundExpr, InputDomain, ProvenBound, ResourceEvidence, ResourceUnit,
};
use noble_verify_core::store_linked::StoreCasNode;
use noble_verify_ext::encode_delta_from_text_export;
use noble_verify_ext::noble_ssa_ast::parser::parse_store_world_ssa;
use noble_verify_ext::npkg_v3_builder::{
    build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol,
};

static TEST_DIR_COUNTER: AtomicU64 = AtomicU64::new(0);

fn temp_test_dir(tag: &str) -> PathBuf {
    let seq = TEST_DIR_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let dir = std::env::temp_dir().join(format!("noble-ucm-gc-roots-{tag}-{pid}-{seq}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn digest_of(tag: &str) -> Blake3Hex32 {
    Blake3Hex32::of_bytes(tag.as_bytes())
}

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

fn build_structural_npkg_v3(tag: &str) -> (Vec<u8>, Vec<u8>) {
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
    let target_root = format!("Noble.Gc.{tag}");
    let nld1 = build_minimal_nld1_delta(&target_root);
    let sym = NpkgV3BuildSymbol {
        name: "noble_gc_fn",
        exec_offset: 0,
        size_bytes: code.len() as u32,
        stack_bound_bytes: 32,
        isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
        spec_id: spec,
        target_root: &target_root,
        nld1_bytes: &nld1,
    };
    let npkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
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
    .expect("build structural .npkg v3");
    (npkg, nld1)
}

fn write_stale_tmp(dir: &Path, name: &str) -> PathBuf {
    let p = dir.join(name);
    fs::write(&p, b"stale-temp-garbage-payload").expect("write stale tmp");
    p
}

#[test]
fn sharded_gc_store_all_roots_pins_world_ucm_history_and_npc1_while_sweeping_orphans() {
    let store_dir = temp_test_dir("sharded_all_roots");
    let blobs_dir = store_dir.join("blobs");
    let mut sharded = ShardedDiskBlobStore::open(blobs_dir.clone()).expect("open sharded");

    // 1. Live world_root.hex with a Pareto candidate (.npkg v3 + proof_table blob).
    let (world_npkg, _world_nld1) = build_structural_npkg_v3("world_pareto");
    let world_view = verify_npkg_v3_structural_bytes(&world_npkg).expect("parse world npkg");
    let world_npkg_digest = Blake3Hex32::of_bytes(&world_npkg);
    let world_proof_table_digest = Blake3Hex32::from_bytes(*world_view.proof_table_blake3());
    sharded
        .put_blob_verified(&world_npkg_digest, &world_npkg)
        .expect("put world npkg");
    sharded
        .put_blob_verified(&world_proof_table_digest, world_view.proof_table_slice())
        .expect("put world proof_table");
    let cas_node = StoreCasNode::from_npkg_v3_structural_unadmitted(&world_npkg, Vec::new(), &[0])
        .expect("cas node");
    let cand = ParetoCandidate::from_store_cas_node_unadmitted(
        &cas_node,
        &world_npkg,
        ParetoCandidateMetrics {
            step_bound: 100,
            ct_level: 2,
            dep_cut_mask: 0,
        },
    )
    .expect("pareto cand");
    let p_rcpt =
        insert_pareto_candidate_unadmitted(&mut sharded, None, cand).expect("insert pareto");
    let world_snap = commit_world_root(
        &mut sharded,
        WorldRootCommitInput::genesis(None, Some(p_rcpt.new_pareto_root().clone()), None, None),
    )
    .expect("commit world root");
    let world_ref = AtomicWorldRootRef::open(store_dir.clone()).expect("open world ref");
    world_ref
        .swap_atomic(&world_snap)
        .expect("swap world_root.hex");

    // 2. Multiple UCM branches (`main` with 2-gen history + `feature` branch) referencing
    //    NFD1 dag_blobs and npkg_v3_blobs!
    let nssa_v1 = "\
@pre has_world_token false
fn add_v1(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  ret %s
}
";
    let nssa_v2 = "\
@pre has_world_token false
fn add_v2(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  %t = i64.xor %s, %a
  ret %t
}
";
    let dag1 = put_store_world_prog_dag(
        &mut sharded,
        &parse_store_world_ssa(nssa_v1).expect("parse v1"),
    )
    .expect("put dag1");
    let dag2 = put_store_world_prog_dag(
        &mut sharded,
        &parse_store_world_ssa(nssa_v2).expect("parse v2"),
    )
    .expect("put dag2");
    let (ucm_npkg, _ucm_nld1) = build_structural_npkg_v3("ucm_term_pkg");
    let ucm_npkg_digest = Blake3Hex32::of_bytes(&ucm_npkg);
    sharded
        .put_blob_verified(&ucm_npkg_digest, &ucm_npkg)
        .expect("put ucm npkg");

    let snap_gen0 = NamespaceSnapshot::empty();
    let snap_gen1 = add_term(
        &snap_gen0,
        &UcmPath::parse("math.add").expect("path"),
        TermBinding {
            dag_blob: dag1.wire_blob_blake3().clone(),
            dag_root: Blake3Hex32::from_bytes(*dag1.root_digest().as_bytes()),
            signature_digest: digest_of("sig:add_v1"),
            spec_id: Some(digest_of("spec:add")),
            npkg_v3_blob: Some(ucm_npkg_digest.clone()),
            callee_roots: Vec::new(),
            doc_summary: "gen1 add".to_string(),
        },
    )
    .expect("add gen1");
    let snap_gen1_digest = put_snapshot(&mut sharded, &snap_gen1).expect("put snap gen1");

    let mut snap_gen2 = add_term(
        &snap_gen1,
        &UcmPath::parse("math.add_xor").expect("path"),
        TermBinding {
            dag_blob: dag2.wire_blob_blake3().clone(),
            dag_root: Blake3Hex32::from_bytes(*dag2.root_digest().as_bytes()),
            signature_digest: digest_of("sig:add_v2"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "gen2 add_xor".to_string(),
        },
    )
    .expect("add gen2");
    snap_gen2.parent_snapshot = Some(snap_gen1_digest.clone());
    snap_gen2.generation = snap_gen1.generation + 1;
    let snap_gen2_digest = put_snapshot(&mut sharded, &snap_gen2).expect("put snap gen2");

    let main_branch = UcmBranchName::parse("main").expect("main");
    write_ucm_branch_head_cas(&store_dir, &main_branch, None, &snap_gen2_digest)
        .expect("write main head");
    let feat_branch = UcmBranchName::parse("feature-opt").expect("feature");
    write_ucm_branch_head_cas(&store_dir, &feat_branch, None, &snap_gen1_digest)
        .expect("write feature head");

    // 3. Live ucm-proof-cache.root with OptionBProof (.npkg v3 + NLD1) AND PureTest entries.
    let (cache_npkg, cache_nld1) = build_structural_npkg_v3("cache_opt_b");
    let cache_npkg_digest = Blake3Hex32::of_bytes(&cache_npkg);
    let cache_nld1_digest = Blake3Hex32::of_bytes(&cache_nld1);
    sharded
        .put_blob_verified(&cache_npkg_digest, &cache_npkg)
        .expect("put cache npkg");
    sharded
        .put_blob_verified(&cache_nld1_digest, &cache_nld1)
        .expect("put cache nld1");

    let proof_key = ProofCacheKey {
        dag_root: Blake3Hex32::from_bytes(*dag1.root_digest().as_bytes()),
        spec_id: digest_of("spec:cache_opt_b"),
        abi_id: digest_of("abi:cache_opt_b"),
        checker_id: "noble-pcc/lean4.35-nanoda-conron".to_string(),
        isa_tag: "x86_64-baseline".to_string(),
        kind: ProofCacheKind::OptionBProof,
    };
    let proof_entry = ProofCacheEntry::new(
        proof_key.clone(),
        ProofCachePayload::OptionBProof {
            npkg_v3_blob: cache_npkg_digest.clone(),
            proof_nld1_blob: cache_nld1_digest.clone(),
            semantics_blake3: digest_of("sem:x86"),
            nanoda_stack_bytes: NANODA_STRICT_STACK_BYTES,
            con_ron_verified: true,
            leanchecker_verified: true,
            proven_step_bound: 200,
            proven_stack_bytes: 32,
        },
    )
    .expect("proof entry");
    let pc1 = put_proof_cache_entry(&mut sharded, None, &proof_entry).expect("put proof entry");

    let test_key = ProofCacheKey {
        dag_root: Blake3Hex32::from_bytes(*dag2.root_digest().as_bytes()),
        spec_id: digest_of("spec:pure_test"),
        abi_id: digest_of("abi:pure_test"),
        checker_id: "noble-eval/v1".to_string(),
        isa_tag: "x86_64-baseline".to_string(),
        kind: ProofCacheKind::PureTest,
    };
    let test_entry = ProofCacheEntry::new(
        test_key.clone(),
        ProofCachePayload::PureTest {
            input_digest: digest_of("in:1"),
            output_digest: digest_of("out:1"),
            passed: true,
            step_count: 7,
        },
    )
    .expect("test entry");
    let pc2 = put_proof_cache_entry(&mut sharded, Some(pc1.new_cache_root()), &test_entry)
        .expect("put test entry");
    let cache_lock = ProofCacheRootLock::acquire(&store_dir).expect("acquire cache lock");
    cache_lock
        .write_root(pc2.new_cache_root())
        .expect("write ucm-proof-cache.root");
    drop(cache_lock);

    // 4. Plant 2 unreferenced orphan blobs + stale .tmp.* files (using dead PID 99999999).
    let orphan_a = sharded
        .put_blob(b"unreferenced-orphan-blob-alpha")
        .expect("put orphan a");
    let orphan_b = sharded
        .put_blob(b"unreferenced-orphan-blob-beta")
        .expect("put orphan b");
    let tmp_blob = write_stale_tmp(&blobs_dir, ".stale.blob.tmp.99999999.1");
    let tmp_root = write_stale_tmp(&store_dir, ".world_root.hex.tmp.99999999.2");
    let tmp_branch = write_stale_tmp(
        &store_dir.join("ucm-branches"),
        ".main.head.tmp.99999999.3",
    );

    // Collect roots directly to verify every live digest is pinned.
    let roots = collect_all_store_gc_roots(&store_dir, &sharded).expect("collect all roots");
    for live in [
        world_snap.world_root_blake3(),
        &world_npkg_digest,
        &world_proof_table_digest,
        &snap_gen1_digest,
        &snap_gen2_digest,
        dag1.wire_blob_blake3(),
        dag2.wire_blob_blake3(),
        &ucm_npkg_digest,
        pc2.new_cache_root(),
        pc1.entry_blob_blake3(),
        pc2.entry_blob_blake3(),
        &cache_npkg_digest,
        &cache_nld1_digest,
    ] {
        assert!(
            roots.contains(live),
            "live digest `{}` missing from unified GC roots",
            live.to_hex()
        );
    }

    // 5. Run unified sharded GC!
    let report = sharded
        .gc_store_all_roots(&store_dir)
        .expect("gc_store_all_roots");
    assert_eq!(report.deleted_blobs, 2, "exactly 2 orphan blobs deleted");
    assert_eq!(report.stale_tmps_deleted, 3, "all 3 stale .tmp.* files swept");
    assert!(report.retained_blobs >= 12);
    assert!(report.reclaimed_bytes > 0);

    // Orphans & stale tmps are gone.
    assert!(!sharded.contains_blob(&orphan_a).expect("check orphan_a"));
    assert!(!sharded.contains_blob(&orphan_b).expect("check orphan_b"));
    assert!(!tmp_blob.exists());
    assert!(!tmp_root.exists());
    assert!(!tmp_branch.exists());

    // 100% of live world, UCM history, NFD1 DAGs, .npkg v3, and NPC1 entries remain readable!
    assert_eq!(
        load_world_root(&sharded, world_snap.world_root_blake3())
            .expect("world root still readable")
            .world_root_blake3(),
        world_snap.world_root_blake3()
    );
    assert_eq!(
        get_snapshot(&sharded, &snap_gen2_digest).expect("gen2 readable"),
        snap_gen2
    );
    assert_eq!(
        get_snapshot(&sharded, &snap_gen1_digest).expect("gen1 history readable"),
        snap_gen1
    );
    assert!(sharded
        .contains_blob(&BundleHash::from_digest(dag1.wire_blob_blake3().clone()))
        .expect("dag1 intact"));
    assert!(sharded
        .contains_blob(&BundleHash::from_digest(dag2.wire_blob_blake3().clone()))
        .expect("dag2 intact"));
    assert!(sharded
        .contains_blob(&BundleHash::from_digest(ucm_npkg_digest))
        .expect("ucm npkg intact"));
    assert_eq!(
        get_proof_cache_entry(&sharded, Some(pc2.new_cache_root()), &proof_key)
            .expect("NPC1 OptionBProof still verifiable"),
        Some(proof_entry)
    );
    assert_eq!(
        get_proof_cache_entry(&sharded, Some(pc2.new_cache_root()), &test_key)
            .expect("NPC1 PureTest still readable"),
        Some(test_entry)
    );

    let _ = fs::remove_dir_all(&store_dir);
}

#[test]
fn flat_gc_unreferenced_blobs_retains_live_ucm_and_npc1_blobs_while_deleting_orphans() {
    let store_dir = temp_test_dir("flat_gc_ucm_npc1");
    let layout = DataDirLayout::open(store_dir.clone()).expect("open layout");
    let flat_blobs = DiskBlobStore::open(layout.blobs_dir().to_path_buf()).expect("open flat");
    let docs = DiskDocIndex::open_from_layout(&layout).expect("open docs");
    let slots = AtomicFsSlotTable::new(layout.slots_dir().to_path_buf()).expect("open slots");

    // Store UCM snapshot + NFD1 + NPC1 blobs directly as FLAT blobs in `<store>/blobs/<hex>.blob`!
    let nssa = "\
@pre has_world_token false
fn flat_fn(%x: i64) -> i64 {
  %c1 = const 1
  %r = i64.add %x, %c1
  ret %r
}
";
    let prog = parse_store_world_ssa(nssa).expect("parse");
    let arena = noble_verify_ext::flat_ssa_dag::FlatDagArena::from_store_world_prog(&prog)
        .expect("arena");
    let nfd1_wire = arena.encode_nfd1().expect("encode nfd1");
    let nfd1_hash = flat_blobs.put_blob(&nfd1_wire).expect("put flat nfd1");
    let dag_blob = nfd1_hash.as_digest().clone();

    let snap = add_term(
        &NamespaceSnapshot::empty(),
        &UcmPath::parse("math.flat_fn").expect("path"),
        TermBinding {
            dag_blob: dag_blob.clone(),
            dag_root: Blake3Hex32::from_bytes(*arena.root_digest().as_bytes()),
            signature_digest: digest_of("sig:flat_fn"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "flat fn".to_string(),
        },
    )
    .expect("add term");
    let snap_wire = snap.encode_wire().expect("encode snap");
    let snap_hash = flat_blobs.put_blob(&snap_wire).expect("put flat snap");
    let branch = UcmBranchName::parse("main").expect("main");
    write_ucm_branch_head_cas(&store_dir, &branch, None, snap_hash.as_digest())
        .expect("write main head");

    // Put a PureTest NPC1 entry into flat blobs + HAMT root (by writing HAMT via Sharded ->
    // read bytes -> copy to flat or using flat DiskBlobStore directly via a minimal HAMT leaf).
    let pure_key = ProofCacheKey {
        dag_root: Blake3Hex32::from_bytes(*arena.root_digest().as_bytes()),
        spec_id: digest_of("spec:flat_test"),
        abi_id: digest_of("abi:flat_test"),
        checker_id: "noble-eval/v1".to_string(),
        isa_tag: "x86_64-baseline".to_string(),
        kind: ProofCacheKind::PureTest,
    };
    let pure_entry = ProofCacheEntry::new(
        pure_key.clone(),
        ProofCachePayload::PureTest {
            input_digest: digest_of("in:flat"),
            output_digest: digest_of("out:flat"),
            passed: true,
            step_count: 3,
        },
    )
    .expect("pure entry");
    let entry_wire = pure_entry.encode_npc1().expect("encode npc1");
    let entry_hash = flat_blobs.put_blob(&entry_wire).expect("put flat npc1");
    let hamt_key = noble_store_core::ucm_proof_cache::cache_hamt_key(&pure_key).expect("hamt key");
    let mut leaf_payload = Vec::with_capacity(64);
    leaf_payload.extend_from_slice(hamt_key.as_bytes());
    leaf_payload.extend_from_slice(entry_hash.as_digest().as_bytes());
    let leaf_wire = noble_store_core::merkle_world::encode_nmd1_node(
        noble_store_core::merkle_world::WorldNodeKind::HamtLeaf,
        &leaf_payload,
    )
    .expect("encode hamt leaf");
    let leaf_hash = flat_blobs.put_blob(&leaf_wire).expect("put flat hamt leaf");
    let cache_lock = ProofCacheRootLock::acquire(&store_dir).expect("cache lock");
    cache_lock
        .write_root(leaf_hash.as_digest())
        .expect("write proof cache root");
    drop(cache_lock);

    // Plant an unreferenced flat orphan blob and a stale tmp in ucm-branches.
    let orphan = flat_blobs
        .put_blob(b"flat-orphan-must-be-deleted")
        .expect("put flat orphan");
    let stale_branch_tmp = write_stale_tmp(
        &store_dir.join("ucm-branches"),
        ".main.head.tmp.99999999.7",
    );

    let report =
        gc_unreferenced_blobs(&layout, &flat_blobs, &docs, &slots, &[]).expect("flat gc");
    assert_eq!(report.deleted_blobs, 1, "orphan flat blob deleted");
    assert_eq!(report.retained_blobs, 4, "snap + nfd1 + hamt leaf + npc1 entry retained");
    assert_eq!(report.stale_tmps_deleted, 1, "ucm-branches stale tmp swept");
    assert!(!flat_blobs.contains_blob(&orphan).expect("orphan gone"));
    assert!(!stale_branch_tmp.exists());
    assert!(flat_blobs.contains_blob(&nfd1_hash).expect("nfd1 retained"));
    assert!(flat_blobs.contains_blob(&snap_hash).expect("snap retained"));
    assert!(flat_blobs.contains_blob(&leaf_hash).expect("hamt leaf retained"));
    assert!(flat_blobs.contains_blob(&entry_hash).expect("npc1 entry retained"));

    let _ = fs::remove_dir_all(&store_dir);
}

#[test]
fn gc_store_all_roots_fails_closed_on_corrupt_or_symlink_head_without_deleting_blobs() {
    // 1. Corrupt .head file -> fail closed, ZERO blobs deleted!
    let store_corrupt = temp_test_dir("corrupt_head");
    let sharded_c = ShardedDiskBlobStore::open(store_corrupt.join("blobs")).expect("open");
    let canary_c = sharded_c
        .put_blob(b"canary-must-survive-corrupt-head")
        .expect("put canary");
    let branches_c = store_corrupt.join("ucm-branches");
    fs::create_dir_all(&branches_c).expect("mkdir ucm-branches");
    fs::write(branches_c.join("main.head"), b"not-a-64-char-hex-digest\n").expect("write corrupt");

    let err = sharded_c
        .gc_store_all_roots(&store_corrupt)
        .expect_err("corrupt .head must fail closed");
    assert!(
        err.to_string().contains("digest")
            || err.to_string().contains("hex")
            || err.to_string().contains("64"),
        "unexpected error: {err}"
    );
    assert!(
        sharded_c.contains_blob(&canary_c).expect("check canary"),
        "canary blob MUST NOT be deleted when GC fails closed on corrupt .head"
    );
    let _ = fs::remove_dir_all(&store_corrupt);

    // 2. Symlink inside ucm-branches/*.head -> fail closed, ZERO blobs deleted!
    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        let store_sym = temp_test_dir("symlink_head");
        let sharded_s = ShardedDiskBlobStore::open(store_sym.join("blobs")).expect("open");
        let canary_s = sharded_s
            .put_blob(b"canary-must-survive-symlink-head")
            .expect("put canary");
        let branches_s = store_sym.join("ucm-branches");
        fs::create_dir_all(&branches_s).expect("mkdir ucm-branches");
        let decoy = store_sym.join("decoy.head");
        fs::write(&decoy, format!("{}\n", digest_of("decoy").to_hex())).expect("write decoy");
        symlink(&decoy, branches_s.join("evil.head")).expect("symlink evil.head");

        let err_s = sharded_s
            .gc_store_all_roots(&store_sym)
            .expect_err("symlink .head must fail closed");
        assert!(
            err_s.to_string().contains("symlink"),
            "expected symlink rejection, got: {err_s}"
        );
        assert!(
            sharded_s.contains_blob(&canary_s).expect("check canary"),
            "canary blob MUST NOT be deleted when GC fails closed on symlink .head"
        );
        let _ = fs::remove_dir_all(&store_sym);
    }
}

fn build_test_impl_bundle_and_slot(tag: u8) -> (ImplBundle, VerifiedImplSlot) {
    let spec_id = SpecId::from_digest(Blake3Hex32::from_bytes([tag; 32]));
    let contract_id = ContractId::from_digest(Blake3Hex32::from_bytes([tag.wrapping_add(1); 32]));
    let abi_id = AbiId::from_digest(Blake3Hex32::from_bytes([tag.wrapping_add(2); 32]));
    let artifact_bytes = vec![0x90u8, 0x90, 0x90, 0xc3, tag, tag.wrapping_add(1), 0x90, 0xc3];
    let bundle = ImplBundle::build(ImplBundleParams {
        spec_id,
        contract_id,
        abi_id,
        isa_required: IsaTarget::X86_64Baseline,
        claimed_step_bound: 24,
        claimed_stack_bytes: 64,
        artifact_bytes,
        witness_payload: format!("gc-slot-test-{tag}"),
    })
    .expect("build impl bundle");
    let checker = *blake3::hash(b"gc-slot-test-checker").as_bytes();
    let policy = ConsumerAdmissionPolicy::strict(checker).expect("policy");
    let dom = InputDomain::new("unit", BTreeMap::new()).expect("dom");
    let step_b = ProvenBound::new(
        ResourceUnit::InclusiveNativeInstructions,
        dom.clone(),
        BoundExpr::Const(bundle.claimed_step_bound()),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::InclusiveNativeInsnCount,
        "GcSlotTest.step",
    )
    .expect("step");
    let stack_b = ProvenBound::new(
        ResourceUnit::StackBytes,
        dom,
        BoundExpr::Const(bundle.claimed_stack_bytes()),
        ExecutionModel::X86_64StoreWorld,
        AccountingRule::StaticPeakStackBytes,
        "GcSlotTest.stack",
    )
    .expect("stack");
    let thm = |n: &str| {
        TheoremRef::new("GcSlotTest", n, *blake3::hash(n.as_bytes()).as_bytes()).expect("thm")
    };
    let spec_bytes = *bundle.spec_id().as_digest().as_bytes();
    let auth = policy
        .mint_verified_authority(*blake3::hash(bundle.artifact_bytes()).as_bytes())
        .expect("auth");
    let ev = ResearchEvidence::new(
        EvidenceIdentities {
            kernel_name: "gc_slot_test".to_string(),
            artifact_blake3: *bundle.artifact_blake3().as_bytes(),
            source_ssa_blake3: *blake3::hash(b"gc_slot_ssa").as_bytes(),
            spec_id: Some(spec_bytes),
            checker_digest: checker,
            statement_authority: auth,
        },
        ExecutionModel::X86_64StoreWorld,
        ProofScope::UnboundedSymbolic,
        AdapterSoundnessMeta {
            stack_mem_initial: StackInitialStateAssumption::ArbitraryStackMem0,
            entry_precondition: EntryPreconditionWitness::Inhabited(thm("entry")),
            resource_observer: ResourceObserverKind::ConcreteComputable,
        },
        EstablishedProperties {
            return_value: PropertyStatus::Established(thm("ret")),
            final_memory: CallerVisibleMemoryObligations {
                output_bytes_match_source: PropertyStatus::Established(thm("out")),
                preservation_outside_write_footprint: PropertyStatus::Established(thm("pres")),
                private_frame_extent: PropertyStatus::Established(thm("frame")),
                stack_safety: PropertyStatus::Established(thm("ss")),
                return_slot_integrity: PropertyStatus::Established(thm("ret_slot")),
                region_frame_disjointness: PropertyStatus::Established(thm("reg_disj")),
                stack_bound: PropertyStatus::Established(stack_b.clone()),
            },
            spec_agreement: PropertyStatus::Established(SpecAgreementEvidence {
                spec_id: spec_bytes,
                behavioral_spec_ref: thm("spec"),
            }),
            termination: PropertyStatus::Established(thm("term")),
            execution_bound: ResourceEvidence::proven(step_b),
            access_safety: PropertyStatus::Established(thm("acc")),
            abi_restoration: PropertyStatus::Established(thm("abi")),
            leakage: None,
        },
    )
    .expect("evidence");
    let cap = policy
        .authorize(&ev, ReleaseProfile::CallableCallee)
        .expect("cap");
    let callee_binding = CalleeBindingRecord::new(CalleeBindingParams {
        entry_precondition: "SWEntryPreSat".to_string(),
        target_offset: 0,
        callee_bytes_blake3: bundle.artifact_blake3().clone(),
        contract_id: bundle.contract_id().clone(),
        exec_fn: "ExecStoreWorldLinked".to_string(),
        peak_stack_fn: PeakStackBinding::new("gc_slot_peak_stack", 64).expect("peak"),
        transitive_deps: Vec::new(),
    })
    .expect("callee_binding");
    let receipt = AdmissionReceipt::from_capability(
        &cap,
        CertifiedCheckerMetadata {
            spec_id: bundle.spec_id().clone(),
            contract_id: bundle.contract_id().clone(),
            abi_id: bundle.abi_id().clone(),
            bundle_blake3: bundle.bundle_blake3().clone(),
            required_isa: bundle.isa_required(),
            proven_stack_bound: stack_b,
            callee_binding,
            checker_summary: "gc-slot-unit-ok".to_string(),
        },
    )
    .expect("receipt");
    let slot = VerifiedImplSlot::admit(bundle.clone(), receipt, None).expect("admit slot");
    (bundle, slot)
}

#[test]
fn p0_1_gc_store_all_roots_pins_local_offline_store_contract_impl_docs_slots_and_ucm_world_npc1() {
    let store_dir = temp_test_dir("p0_1_shared_offline_and_ucm");
    let offline = LocalOfflineStore::open(store_dir.clone()).expect("open offline store");
    let mut sharded =
        ShardedDiskBlobStore::open(offline.layout().blobs_dir().to_path_buf()).expect("sharded");
    let author = AuthorId::parse("gc-p0-test").expect("author");

    // 1. contract/ root
    let contract_entry = ContractEntry::build(ContractEntryParams {
        spec_id: SpecId::from_digest(digest_of("p0:contract:spec")),
        contract_id: ContractId::from_digest(digest_of("p0:contract:id")),
        abi_id: AbiId::from_digest(digest_of("p0:contract:abi")),
        sw_import_id: SwImportIdHex::from_digest(digest_of("p0:contract:sw")),
        proof_context_id: ProofContextId::from_digest(digest_of("p0:contract:ctx")),
        isa_required: IsaTarget::X86_64Baseline,
        max_stack_bytes: 128,
        required_leakage_policy: None,
    })
    .expect("contract entry");
    let contract_blob = offline
        .write_contract(author.clone(), &contract_entry)
        .expect("write contract");

    // 2. impl/ candidate root
    let (cand_bundle, _cand_slot) = build_test_impl_bundle_and_slot(0x51);
    let cand_ref = offline
        .write_impl_candidate(
            author.clone(),
            &cand_bundle,
            SwImportIdHex::from_digest(digest_of("p0:impl:sw")),
            ProofContextId::from_digest(digest_of("p0:impl:ctx")),
        )
        .expect("write impl candidate");

    // 3. docs/ Spec index root
    let spec_blob_bytes = b"p0-spec-dossier-payload";
    let spec_blob = offline.blobs().put_blob(spec_blob_bytes).expect("put spec");
    offline
        .docs()
        .publish_entry(DocIndexEntry {
            key: DocKey::Spec {
                spec_id: SpecId::from_digest(digest_of("p0:doc:spec")),
            },
            author,
            blob_hash: spec_blob.clone(),
            claimed_len: spec_blob_bytes.len() as u64,
        })
        .expect("publish spec doc");

    // 4. slots/ committed slot whose ImplBundle blob exists ONLY in blobs/ (no doc/candidate entry)
    let (slot_only_bundle, slot_only_verified) = build_test_impl_bundle_and_slot(0x62);
    let slot_only_wire = slot_only_bundle.to_wire_bytes().expect("wire");
    let slot_only_blob = offline
        .blobs()
        .put_blob(&slot_only_wire)
        .expect("put slot-only bundle blob");
    let mut slot_table =
        AtomicFsSlotTable::new(offline.layout().slots_dir().to_path_buf()).expect("slot table");
    let _ = slot_table
        .install_or_swap(slot_only_verified)
        .expect("install slot-only bundle");

    // 5. world_root.hex + ucm-branches/main.head + ucm-proof-cache.root
    let world_snap = commit_world_root(
        &mut sharded,
        WorldRootCommitInput::genesis(None, None, None, None),
    )
    .expect("commit world");
    let world_ref = AtomicWorldRootRef::open(store_dir.clone()).expect("world ref");
    world_ref.swap_atomic(&world_snap).expect("swap world");

    let nssa = "@pre has_world_token false\nfn f(%x: i64) -> i64 {\n  ret %x\n}\n";
    let dag = put_store_world_prog_dag(&mut sharded, &parse_store_world_ssa(nssa).expect("parse"))
        .expect("put dag");
    let snap = add_term(
        &NamespaceSnapshot::empty(),
        &UcmPath::parse("p0.f").expect("path"),
        TermBinding {
            dag_blob: dag.wire_blob_blake3().clone(),
            dag_root: Blake3Hex32::from_bytes(*dag.root_digest().as_bytes()),
            signature_digest: digest_of("sig:p0.f"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "p0 f".to_string(),
        },
    )
    .expect("add term");
    let snap_digest = put_snapshot(&mut sharded, &snap).expect("put snap");
    let main_branch = UcmBranchName::parse("main").expect("main");
    write_ucm_branch_head_cas(&store_dir, &main_branch, None, &snap_digest).expect("head");

    let test_key = ProofCacheKey {
        dag_root: Blake3Hex32::from_bytes(*dag.root_digest().as_bytes()),
        spec_id: digest_of("p0:cache:spec"),
        abi_id: digest_of("p0:cache:abi"),
        checker_id: "noble-eval/v1".to_string(),
        isa_tag: "x86_64-baseline".to_string(),
        kind: ProofCacheKind::PureTest,
    };
    let test_entry = ProofCacheEntry::new(
        test_key.clone(),
        ProofCachePayload::PureTest {
            input_digest: digest_of("p0:in"),
            output_digest: digest_of("p0:out"),
            passed: true,
            step_count: 1,
        },
    )
    .expect("test entry");
    let pc = put_proof_cache_entry(&mut sharded, None, &test_entry).expect("put cache");
    {
        let cache_lock = ProofCacheRootLock::acquire(&store_dir).expect("cache lock");
        cache_lock
            .write_root(pc.new_cache_root())
            .expect("write cache root");
    }

    // 6. Plant orphans: 1 flat, 1 sharded, 1 stray L1 .blob + 1 stray L1 dead-PID .tmp.*
    let flat_orphan = offline
        .blobs()
        .put_blob(b"p0-flat-orphan")
        .expect("flat orphan");
    let sharded_orphan = sharded
        .put_blob(b"p0-sharded-orphan")
        .expect("sharded orphan");
    let l1_dir = offline.layout().blobs_dir().join("aa");
    fs::create_dir_all(&l1_dir).expect("mkdir l1");
    let l1_orphan_digest = digest_of("p0-l1-stray-blob");
    let l1_stray_blob = l1_dir.join(format!("{}.blob", l1_orphan_digest.to_hex()));
    fs::write(&l1_stray_blob, b"stray-l1-blob").expect("write l1 stray blob");
    let l1_stray_tmp = write_stale_tmp(&l1_dir, ".stray.blob.tmp.99999999.9");

    let report = sharded
        .gc_store_all_roots(&store_dir)
        .expect("gc_store_all_roots");
    assert_eq!(report.deleted_blobs, 3, "flat + sharded + L1 stray deleted");
    assert_eq!(report.stale_tmps_deleted, 1, "L1 stray tmp swept");
    assert!(!sharded.contains_blob(&flat_orphan).expect("flat gone"));
    assert!(!sharded.contains_blob(&sharded_orphan).expect("sharded gone"));
    assert!(!l1_stray_blob.exists());
    assert!(!l1_stray_tmp.exists());

    // 100% of live blobs across ALL 7 subsystems survived!
    assert!(sharded.contains_blob(&contract_blob).expect("contract survived"));
    assert!(sharded
        .contains_blob(&cand_ref.bundle_hash)
        .expect("impl candidate survived"));
    assert!(sharded.contains_blob(&spec_blob).expect("docs spec survived"));
    assert!(sharded
        .contains_blob(&slot_only_blob)
        .expect("slots-only ImplBundle survived"));
    assert_eq!(
        load_world_root(&sharded, world_snap.world_root_blake3())
            .expect("world survived")
            .world_root_blake3(),
        world_snap.world_root_blake3()
    );
    assert_eq!(
        get_snapshot(&sharded, &snap_digest).expect("ucm snap survived"),
        snap
    );
    assert_eq!(
        get_proof_cache_entry(&sharded, Some(pc.new_cache_root()), &test_key)
            .expect("npc1 survived"),
        Some(test_entry)
    );

    let _ = fs::remove_dir_all(&store_dir);
}

#[test]
fn p0_1_gc_store_all_roots_rejects_mismatched_store_root_deleting_zero_blobs() {
    let store_a = temp_test_dir("mismatch_a");
    let store_b = temp_test_dir("mismatch_b");
    let sharded_a = ShardedDiskBlobStore::open(store_a.join("blobs")).expect("open a");
    let canary = sharded_a
        .put_blob(b"canary-must-not-be-deleted-by-wrong-store-root")
        .expect("put canary");

    let err = sharded_a
        .gc_store_all_roots(&store_b)
        .expect_err("mismatched store_root MUST fail closed");
    assert!(
        err.to_string().contains("E_GC_STORE_ROOT_MISMATCH"),
        "expected E_GC_STORE_ROOT_MISMATCH, got: {err}"
    );
    assert!(
        sharded_a.contains_blob(&canary).expect("canary check"),
        "ZERO blobs may be deleted on store_root mismatch"
    );

    let _ = fs::remove_dir_all(&store_a);
    let _ = fs::remove_dir_all(&store_b);
}

#[test]
fn p1_3_gc_unreferenced_blobs_sweeps_sharded_orphans_while_retaining_sharded_ucm_and_npc1() {
    let store_dir = temp_test_dir("p1_3_dual_layout");
    let layout = DataDirLayout::open(store_dir.clone()).expect("layout");
    let flat_blobs = DiskBlobStore::open(layout.blobs_dir().to_path_buf()).expect("flat");
    let docs = DiskDocIndex::open_from_layout(&layout).expect("docs");
    let slots = AtomicFsSlotTable::new(layout.slots_dir().to_path_buf()).expect("slots");
    let mut sharded = ShardedDiskBlobStore::open(layout.blobs_dir().to_path_buf()).expect("sharded");

    let nssa = "@pre has_world_token false\nfn sh(%x: i64) -> i64 {\n  ret %x\n}\n";
    let dag = put_store_world_prog_dag(&mut sharded, &parse_store_world_ssa(nssa).expect("parse"))
        .expect("put dag");
    let snap = add_term(
        &NamespaceSnapshot::empty(),
        &UcmPath::parse("dual.sh").expect("path"),
        TermBinding {
            dag_blob: dag.wire_blob_blake3().clone(),
            dag_root: Blake3Hex32::from_bytes(*dag.root_digest().as_bytes()),
            signature_digest: digest_of("sig:dual.sh"),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "sharded ucm".to_string(),
        },
    )
    .expect("add term");
    let snap_digest = put_snapshot(&mut sharded, &snap).expect("put snap");
    let main_branch = UcmBranchName::parse("main").expect("main");
    write_ucm_branch_head_cas(&store_dir, &main_branch, None, &snap_digest).expect("head");

    let key = ProofCacheKey {
        dag_root: Blake3Hex32::from_bytes(*dag.root_digest().as_bytes()),
        spec_id: digest_of("spec:dual"),
        abi_id: digest_of("abi:dual"),
        checker_id: "noble-eval/v1".to_string(),
        isa_tag: "x86_64-baseline".to_string(),
        kind: ProofCacheKind::PureTest,
    };
    let entry = ProofCacheEntry::new(
        key.clone(),
        ProofCachePayload::PureTest {
            input_digest: digest_of("in:dual"),
            output_digest: digest_of("out:dual"),
            passed: true,
            step_count: 5,
        },
    )
    .expect("entry");
    let pc = put_proof_cache_entry(&mut sharded, None, &entry).expect("put cache");
    {
        let cache_lock = ProofCacheRootLock::acquire(&store_dir).expect("cache lock");
        cache_lock
            .write_root(pc.new_cache_root())
            .expect("write root");
    }

    let sharded_orphan = sharded
        .put_blob(b"sharded-orphan-swept-by-gc-unreferenced-blobs")
        .expect("sharded orphan");
    let flat_orphan = flat_blobs
        .put_blob(b"flat-orphan-swept-by-gc-unreferenced-blobs")
        .expect("flat orphan");

    let report =
        gc_unreferenced_blobs(&layout, &flat_blobs, &docs, &slots, &[]).expect("dual-layout gc");
    assert_eq!(report.deleted_blobs, 2, "both sharded and flat orphans deleted");
    assert_eq!(report.retained_blobs, 4, "sharded snap + dag + hamt leaf + npc1 retained");
    assert!(!sharded.contains_blob(&sharded_orphan).expect("sharded gone"));
    assert!(!sharded.contains_blob(&flat_orphan).expect("flat gone"));
    assert_eq!(get_snapshot(&sharded, &snap_digest).expect("snap intact"), snap);
    assert_eq!(
        get_proof_cache_entry(&sharded, Some(pc.new_cache_root()), &key).expect("npc1 intact"),
        Some(entry)
    );

    let _ = fs::remove_dir_all(&store_dir);
}

#[test]
fn p1_2_ucm_branch_gc_checks_monotonicity_cycle_virtual_genesis_and_shallow_pull() {
    // 1. Non-monotonic generation (`parent.generation >= child.generation`) fails closed.
    {
        let dir = temp_test_dir("p1_2_non_monotonic");
        let mut sharded = ShardedDiskBlobStore::open(dir.join("blobs")).expect("open");
        let canary = sharded.put_blob(b"canary-non-monotonic").expect("canary");
        let genesis = NamespaceSnapshot::empty();
        let genesis_digest = put_snapshot(&mut sharded, &genesis).expect("put genesis");
        let parent = NamespaceSnapshot {
            generation: 5,
            parent_snapshot: Some(genesis_digest),
            terms: BTreeMap::new(),
            patches: Vec::new(),
        };
        let parent_digest = put_snapshot(&mut sharded, &parent).expect("put parent");
        let child = NamespaceSnapshot {
            generation: 5,
            parent_snapshot: Some(parent_digest),
            terms: BTreeMap::new(),
            patches: Vec::new(),
        };
        let child_wire = child.encode_wire().expect("encode child wire");
        let child_digest = sharded
            .put_blob(&child_wire)
            .expect("store raw hostile child blob")
            .as_digest()
            .clone();
        let main_br = UcmBranchName::parse("main").expect("main");
        write_ucm_branch_head_cas(&dir, &main_br, None, &child_digest).expect("write head");

        let err = sharded
            .gc_store_all_roots(&dir)
            .expect_err("non-monotonic generation must fail closed");
        assert!(
            err.to_string().contains("E_UCM_GC_GENERATION_NON_MONOTONIC"),
            "expected E_UCM_GC_GENERATION_NON_MONOTONIC, got: {err}"
        );
        assert!(sharded.contains_blob(&canary).expect("canary survived"));
        let _ = fs::remove_dir_all(&dir);
    }

    // 2. Tampered cyclic parent_snapshot (A -> B -> A on disk) fails closed with 0 blobs deleted.
    {
        let dir = temp_test_dir("p1_2_tampered_cycle");
        let mut sharded = ShardedDiskBlobStore::open(dir.join("blobs")).expect("open");
        let canary = sharded.put_blob(b"canary-cycle").expect("canary");
        let snap_b = NamespaceSnapshot::empty();
        let hash_b = put_snapshot(&mut sharded, &snap_b).expect("put b");
        let snap_a = NamespaceSnapshot {
            generation: 2,
            parent_snapshot: Some(hash_b.clone()),
            terms: BTreeMap::new(),
            patches: Vec::new(),
        };
        let hash_a = put_snapshot(&mut sharded, &snap_a).expect("put a");
        // Overwrite B's on-disk blob with a cyclic parent pointing back to A.
        let cyclic_b = NamespaceSnapshot {
            generation: 1,
            parent_snapshot: Some(hash_a.clone()),
            terms: BTreeMap::new(),
            patches: Vec::new(),
        };
        let b_path = sharded.sharded_blob_path(&BundleHash::from_digest(hash_b));
        fs::write(&b_path, cyclic_b.encode_wire().expect("encode cyclic b")).expect("tamper b");
        let main_br = UcmBranchName::parse("main").expect("main");
        write_ucm_branch_head_cas(&dir, &main_br, None, &hash_a).expect("write head");

        let _err = sharded
            .gc_store_all_roots(&dir)
            .expect_err("cyclic tampered snapshot must fail closed");
        assert!(sharded.contains_blob(&canary).expect("canary survived"));
        let _ = fs::remove_dir_all(&dir);
    }

    // 3. Virtual empty_genesis_digest on branch_a MUST NOT mask dangling branch_b.head!
    {
        let dir = temp_test_dir("p1_2_virtual_genesis_isolation");
        let mut sharded = ShardedDiskBlobStore::open(dir.join("blobs")).expect("open");
        let canary = sharded.put_blob(b"canary-vgenesis").expect("canary");
        let empty_digest = NamespaceSnapshot::empty()
            .snapshot_digest()
            .expect("empty digest");
        // Note: empty_digest blob is intentionally NOT stored in CAS!
        let snap_a = NamespaceSnapshot {
            generation: 1,
            parent_snapshot: Some(empty_digest.clone()),
            terms: BTreeMap::new(),
            patches: Vec::new(),
        };
        let hash_a = put_snapshot(&mut sharded, &snap_a).expect("put snap_a");
        let br_a = UcmBranchName::parse("a-good").expect("br_a");
        let br_b = UcmBranchName::parse("b-dangling").expect("br_b");
        write_ucm_branch_head_cas(&dir, &br_a, None, &hash_a).expect("write br_a");
        write_ucm_branch_head_cas(&dir, &br_b, None, &empty_digest).expect("write br_b");

        let err = sharded
            .gc_store_all_roots(&dir)
            .expect_err("dangling branch_b.head MUST fail closed even if branch_a hit empty_genesis");
        assert!(
            err.to_string().contains("E_UCM_SNAPSHOT_NOT_FOUND"),
            "expected E_UCM_SNAPSHOT_NOT_FOUND, got: {err}"
        );
        assert!(sharded.contains_blob(&canary).expect("canary survived"));
        let _ = fs::remove_dir_all(&dir);
    }

    // 4. Shallow-pulled branch (missing depth > 0 ancestor) GCs cleanly pinning local head + DAG!
    {
        let dir = temp_test_dir("p1_2_shallow_pull");
        let mut sharded = ShardedDiskBlobStore::open(dir.join("blobs")).expect("open");
        let nssa = "@pre has_world_token false\nfn shallow_fn(%x: i64) -> i64 {\n  ret %x\n}\n";
        let dag = put_store_world_prog_dag(&mut sharded, &parse_store_world_ssa(nssa).expect("parse"))
            .expect("put dag");
        let mut shallow_snap = add_term(
            &NamespaceSnapshot::empty(),
            &UcmPath::parse("shallow.fn1").expect("path"),
            TermBinding {
                dag_blob: dag.wire_blob_blake3().clone(),
                dag_root: Blake3Hex32::from_bytes(*dag.root_digest().as_bytes()),
                signature_digest: digest_of("sig:shallow"),
                spec_id: None,
                npkg_v3_blob: None,
                callee_roots: Vec::new(),
                doc_summary: "shallow".to_string(),
            },
        )
        .expect("add term");
        shallow_snap.generation = 5;
        shallow_snap.parent_snapshot = Some(digest_of("unfetched-remote-gen4-ancestor"));
        let head_digest = put_snapshot(&mut sharded, &shallow_snap).expect("put shallow snap");
        let br = UcmBranchName::parse("shallow").expect("branch");
        write_ucm_branch_head_cas(&dir, &br, None, &head_digest).expect("write shallow head");
        let orphan = sharded.put_blob(b"shallow-orphan").expect("orphan");

        let report = sharded
            .gc_store_all_roots(&dir)
            .expect("shallow-pulled branch must GC cleanly");
        assert_eq!(report.deleted_blobs, 1);
        assert_eq!(report.retained_blobs, 2);
        assert!(!sharded.contains_blob(&orphan).expect("orphan gone"));
        assert_eq!(
            get_snapshot(&sharded, &head_digest).expect("shallow head survived"),
            shallow_snap
        );
        assert!(sharded
            .contains_blob(&BundleHash::from_digest(dag.wire_blob_blake3().clone()))
            .expect("shallow dag survived"));
        let _ = fs::remove_dir_all(&dir);
    }
}

#[cfg(unix)]
#[test]
fn p2_1_and_p2_2_two_phase_sweep_deletes_zero_blobs_on_later_symlink_and_preserves_fresh_unparsed_tmp() {
    use std::os::unix::fs::symlink;

    let dir = temp_test_dir("p2_two_phase");
    let sharded = ShardedDiskBlobStore::open(dir.join("blobs")).expect("open");

    // Plant an orphan blob in early shard 00/00/ and a symlink in late shard ff/ff/.
    let early_dir = dir.join("blobs").join("00").join("00");
    let late_dir = dir.join("blobs").join("ff").join("ff");
    fs::create_dir_all(&early_dir).expect("mkdir 00/00");
    fs::create_dir_all(&late_dir).expect("mkdir ff/ff");
    let early_hex = format!("0000{}", "a".repeat(60));
    let early_orphan = early_dir.join(format!("{early_hex}.blob"));
    fs::write(&early_orphan, b"early-shard-orphan-blob").expect("write early orphan");

    let decoy = dir.join("decoy.txt");
    fs::write(&decoy, b"decoy").expect("write decoy");
    let evil_symlink = late_dir.join("evil.blob");
    symlink(&decoy, &evil_symlink).expect("symlink in ff/ff");

    // Phase 1 MUST reject the late symlink BEFORE deleting the early orphan!
    let err = sharded
        .gc_store_all_roots(&dir)
        .expect_err("symlink in later shard must fail closed");
    assert!(
        err.to_string().contains("symlink"),
        "expected symlink error, got: {err}"
    );
    assert!(
        early_orphan.is_file(),
        "two-phase sweep MUST delete 0 earlier orphan blobs when a later shard fails validation"
    );

    // Remove the symlink; now verify dead-PID .tmp.* is swept while fresh unparsed .tmp.* survives!
    fs::remove_file(&evil_symlink).expect("remove symlink");
    let fresh_unparsed = write_stale_tmp(&dir, ".custom.tmp.not-a-pid");
    let dead_pid_tmp = write_stale_tmp(&dir, ".stale.tmp.99999999.1");

    let report = sharded
        .gc_store_all_roots(&dir)
        .expect("gc after removing symlink");
    assert_eq!(report.deleted_blobs, 1);
    assert_eq!(report.stale_tmps_deleted, 1);
    assert!(!early_orphan.exists());
    assert!(!dead_pid_tmp.exists());
    assert!(
        fresh_unparsed.is_file(),
        "brand-new unparsed .tmp.* without numeric PID must not be prematurely deleted"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn p1_1_transactional_locks_world_cas_under_lock_and_parallel_branch_locks() {
    let store_a = temp_test_dir("p1_1_tx_a");
    let store_b = temp_test_dir("p1_1_tx_b");
    let mut sharded_a = ShardedDiskBlobStore::open(store_a.join("blobs")).expect("open a");
    let _sharded_b = ShardedDiskBlobStore::open(store_b.join("blobs")).expect("open b");
    let world_ref_a = AtomicWorldRootRef::open(store_a.clone()).expect("world ref a");

    let world_snap = commit_world_root(
        &mut sharded_a,
        WorldRootCommitInput::genesis(None, None, None, None),
    )
    .expect("commit world");

    // Wrong-store WorldStoreLock MUST fail closed in compare_and_swap_under_lock.
    let wrong_lock = WorldStoreLock::acquire(&store_b).expect("lock b");
    let err = world_ref_a
        .compare_and_swap_under_lock(&wrong_lock, None, &world_snap)
        .expect_err("wrong-store lock must be rejected");
    assert!(
        err.to_string().contains("E_WORLD_ROOT_CAS_MISMATCH"),
        "unexpected err: {err}"
    );
    drop(wrong_lock);

    // Canonical lock hierarchy: StoreWriteBarrier -> WorldStoreLock -> ProofCacheRootLock ->
    // distinct UcmBranchHeadLock (main + dev concurrently!).
    let barrier = acquire_store_gc_shared_barrier(&store_a).expect("shared gc barrier");
    assert_eq!(barrier.store_root(), store_a.as_path());
    let world_lock = WorldStoreLock::acquire(&store_a).expect("world lock");
    let cache_lock = ProofCacheRootLock::acquire(&store_a).expect("cache lock");
    let br_main = UcmBranchName::parse("main").expect("main");
    let br_dev = UcmBranchName::parse("dev").expect("dev");
    let lock_main = UcmBranchHeadLock::acquire(&store_a, &br_main).expect("main lock");
    let lock_dev = UcmBranchHeadLock::acquire(&store_a, &br_dev).expect("dev lock");

    world_ref_a
        .compare_and_swap_under_lock(&world_lock, None, &world_snap)
        .expect("transactional world CAS under held WorldStoreLock");
    assert_eq!(
        world_ref_a.read_current().expect("read world"),
        Some(world_snap.world_root_blake3().clone())
    );

    drop(lock_dev);
    drop(lock_main);
    drop(cache_lock);
    drop(world_lock);
    drop(barrier);

    let report = sharded_a
        .gc_store_all_roots(&store_a)
        .expect("gc after releasing all writer locks");
    assert_eq!(report.deleted_blobs, 0);
    assert_eq!(report.retained_blobs, 1);

    let _ = fs::remove_dir_all(&store_a);
    let _ = fs::remove_dir_all(&store_b);
}

#[test]
fn p2_1_branch_named_exp_tmp_99999999_lockfile_survives_gc_store_all_roots() {
    let dir = temp_test_dir("p2_1_branch_tmp_lock");
    let mut sharded = ShardedDiskBlobStore::open(dir.join("blobs")).expect("open sharded");

    let snap = NamespaceSnapshot::empty();
    let snap_digest = put_snapshot(&mut sharded, &snap).expect("put empty snap");
    let branch = UcmBranchName::parse("exp.tmp.99999999").expect("parse branch");
    write_ucm_branch_head_cas(&dir, &branch, None, &snap_digest).expect("write branch head");

    let lock_file = dir.join("ucm-branches").join(".exp.tmp.99999999.lock");
    assert!(lock_file.is_file(), "branch lockfile must exist before GC");
    assert!(!is_noble_temp_filename(".exp.tmp.99999999.lock"));
    assert!(is_noble_temp_filename(".exp.head.tmp.99999999.1"));

    let report = sharded
        .gc_store_all_roots(&dir)
        .expect("gc_store_all_roots must succeed");
    assert_eq!(
        report.stale_tmps_deleted, 0,
        "branch .lock file containing .tmp.<pid> MUST NEVER be unlinked"
    );
    assert!(
        lock_file.is_file(),
        ".exp.tmp.99999999.lock must remain intact after GC"
    );
    assert_eq!(report.retained_blobs, 1);

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn p1_2_collect_all_store_gc_roots_is_readonly_and_retains_slot_only_impl_bundle() {
    let store_dir = temp_test_dir("p1_2_readonly_collect_roots");
    let offline = LocalOfflineStore::open(store_dir.clone()).expect("open offline");
    let sharded = ShardedDiskBlobStore::open(offline.layout().blobs_dir().to_path_buf())
        .expect("open sharded");

    // Store an ImplBundle blob ONLY via blobs/ + committed slot in slots/ (zero doc/candidate refs).
    let (slot_only_bundle, slot_only_verified) = build_test_impl_bundle_and_slot(0x73);
    let slot_only_wire = slot_only_bundle.to_wire_bytes().expect("wire");
    let slot_only_blob = offline
        .blobs()
        .put_blob(&slot_only_wire)
        .expect("put slot-only wire blob");
    let mut slot_table =
        AtomicFsSlotTable::new(offline.layout().slots_dir().to_path_buf()).expect("slot table");
    let _ = slot_table
        .install_or_swap(slot_only_verified)
        .expect("commit slot");

    let orphan_blob = sharded
        .put_blob(b"orphan-blob-for-gc-unreachable-check")
        .expect("put orphan");

    // Plant an unparsed temp file inside slots/ to prove collect_all_store_gc_roots never unlinks.
    let planted_tmp = write_stale_tmp(offline.layout().slots_dir(), ".custom.tmp.not-a-pid");

    let roots = collect_all_store_gc_roots(&store_dir, &sharded).expect("collect roots");
    assert!(
        planted_tmp.is_file(),
        "collect_all_store_gc_roots MUST be 100% read-only and never delete slots/.custom.tmp.not-a-pid"
    );
    assert!(
        roots.contains(slot_only_blob.as_digest()),
        "collect_all_store_gc_roots MUST resolve slots/-only ImplBundle wire blob digest"
    );

    // Passing collect_all_store_gc_roots output into gc_unreachable_blobs retains slot-only bundle!
    let report = sharded
        .gc_unreachable_blobs(&roots)
        .expect("gc_unreachable_blobs");
    assert_eq!(report.deleted_blobs, 1, "only orphan deleted");
    assert!(!sharded.contains_blob(&orphan_blob).expect("orphan gone"));
    assert!(
        sharded
            .contains_blob(&slot_only_blob)
            .expect("slot-only blob retained"),
        "slots/-only ImplBundle wire blob MUST survive gc_unreachable_blobs"
    );

    let _ = fs::remove_dir_all(&store_dir);
}

#[cfg(unix)]
#[test]
fn p1_2_two_phase_gc_preserves_slots_tmp_on_late_shard_symlink_failure() {
    use std::os::unix::fs::symlink;

    let store_dir = temp_test_dir("p1_2_two_phase_slots");
    let offline = LocalOfflineStore::open(store_dir.clone()).expect("open offline");
    let sharded = ShardedDiskBlobStore::open(offline.layout().blobs_dir().to_path_buf())
        .expect("open sharded");

    let slots_unparsed_tmp =
        write_stale_tmp(offline.layout().slots_dir(), ".custom.tmp.not-a-pid");
    let slots_dead_pid_tmp =
        write_stale_tmp(offline.layout().slots_dir(), ".stale.slot.tmp.99999999.1");

    let late_dir = offline.layout().blobs_dir().join("ff").join("ff");
    fs::create_dir_all(&late_dir).expect("mkdir ff/ff");
    let decoy = store_dir.join("decoy.txt");
    fs::write(&decoy, b"decoy").expect("write decoy");
    let evil_symlink = late_dir.join("evil.blob");
    symlink(&decoy, &evil_symlink).expect("symlink in ff/ff");

    // Fail-closed in Phase 1 -> ZERO deletions anywhere, including in slots/!
    let err = sharded
        .gc_store_all_roots(&store_dir)
        .expect_err("late shard symlink must fail closed");
    assert!(
        err.to_string().contains("symlink"),
        "expected symlink error, got: {err}"
    );
    assert!(
        slots_unparsed_tmp.is_file(),
        "slots/.custom.tmp.not-a-pid MUST NOT be deleted when GC fails closed"
    );
    assert!(
        slots_dead_pid_tmp.is_file(),
        "slots/.stale.slot.tmp.99999999.1 MUST NOT be deleted in Phase 1 when GC fails closed"
    );

    // After removing the symlink, Phase 2 sweeps dead-PID slots tmp while fresh unparsed survives.
    fs::remove_file(&evil_symlink).expect("remove symlink");
    let report = sharded
        .gc_store_all_roots(&store_dir)
        .expect("gc after symlink removal");
    assert_eq!(report.stale_tmps_deleted, 1);
    assert!(!slots_dead_pid_tmp.exists());
    assert!(slots_unparsed_tmp.is_file());

    let _ = fs::remove_dir_all(&store_dir);
}

#[test]
fn p2_2_gc_unreferenced_blobs_rejects_foreign_doc_index_or_slot_table() {
    let dir_a = temp_test_dir("p2_2_foreign_a");
    let dir_b = temp_test_dir("p2_2_foreign_b");
    let layout_a = DataDirLayout::open(dir_a.clone()).expect("layout a");
    let layout_b = DataDirLayout::open(dir_b.clone()).expect("layout b");
    let blobs_a = DiskBlobStore::open(layout_a.blobs_dir().to_path_buf()).expect("blobs a");
    let docs_a = DiskDocIndex::open_from_layout(&layout_a).expect("docs a");
    let docs_b = DiskDocIndex::open_from_layout(&layout_b).expect("docs b");
    let slots_a = AtomicFsSlotTable::new(layout_a.slots_dir().to_path_buf()).expect("slots a");
    let slots_b = AtomicFsSlotTable::new(layout_b.slots_dir().to_path_buf()).expect("slots b");

    let canary = blobs_a
        .put_blob(b"canary-must-survive-foreign-gc-args")
        .expect("put canary");
    let foreign_tmp = write_stale_tmp(layout_b.slots_dir(), ".foreign.tmp.99999999.1");

    // Foreign doc_index outside layout_a.root_dir() -> E_GC_STORE_ROOT_MISMATCH
    let err_doc = gc_unreferenced_blobs(&layout_a, &blobs_a, &docs_b, &slots_a, &[])
        .expect_err("foreign doc_index must be rejected");
    assert!(
        err_doc.to_string().contains("E_GC_STORE_ROOT_MISMATCH"),
        "expected E_GC_STORE_ROOT_MISMATCH, got: {err_doc}"
    );

    // Foreign slot_table outside layout_a.root_dir() -> E_GC_STORE_ROOT_MISMATCH
    let err_slot = gc_unreferenced_blobs(&layout_a, &blobs_a, &docs_a, &slots_b, &[])
        .expect_err("foreign slot_table must be rejected");
    assert!(
        err_slot.to_string().contains("E_GC_STORE_ROOT_MISMATCH"),
        "expected E_GC_STORE_ROOT_MISMATCH, got: {err_slot}"
    );

    assert!(blobs_a.contains_blob(&canary).expect("canary survived"));
    assert!(foreign_tmp.is_file(), "foreign dir must be untouched");

    let _ = fs::remove_dir_all(&dir_a);
    let _ = fs::remove_dir_all(&dir_b);
}

#[cfg(unix)]
#[test]
fn p2_5_read_regular_file_nofollow_owner_only_enforces_mode_and_symlink_on_single_fd() {
    use std::os::unix::fs::{symlink, PermissionsExt};

    let dir = temp_test_dir("p2_5_owner_only");
    let secret_ok = dir.join("secret-0600.key");
    fs::write(&secret_ok, b"owner-only-key-bytes").expect("write 0600");
    fs::set_permissions(&secret_ok, fs::Permissions::from_mode(0o600)).expect("chmod 0600");

    let got = read_regular_file_nofollow_owner_only(&secret_ok, 1024).expect("0600 succeeds");
    assert_eq!(got, b"owner-only-key-bytes");

    // TooLarge check on the same 0600 file.
    assert_eq!(
        read_regular_file_nofollow_owner_only(&secret_ok, 4),
        Err(ReadOwnerOnlyError::TooLarge)
    );

    // Mode 0o644 -> PermissionsTooOpen!
    let world_readable = dir.join("secret-0644.key");
    fs::write(&world_readable, b"too-open").expect("write 0644");
    fs::set_permissions(&world_readable, fs::Permissions::from_mode(0o644)).expect("chmod 0644");
    let perm_err = read_regular_file_nofollow_owner_only(&world_readable, 1024)
        .expect_err("0644 must be rejected");
    assert!(
        matches!(perm_err, ReadOwnerOnlyError::PermissionsTooOpen(_)),
        "expected PermissionsTooOpen, got: {perm_err:?}"
    );

    // Symlink -> SymlinkAttack!
    let link_path = dir.join("secret-symlink.key");
    symlink(&secret_ok, &link_path).expect("create symlink");
    let sym_err = read_regular_file_nofollow_owner_only(&link_path, 1024)
        .expect_err("symlink must be rejected");
    assert!(
        matches!(sym_err, ReadOwnerOnlyError::SymlinkAttack(_)),
        "expected SymlinkAttack, got: {sym_err:?}"
    );

    // Missing path -> NotFound!
    assert_eq!(
        read_regular_file_nofollow_owner_only(&dir.join("absent.key"), 1024),
        Err(ReadOwnerOnlyError::NotFound)
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn p3_4_and_p2_4_single_barrier_sublocks_and_compensating_rollback_helpers() {
    let dir_a = temp_test_dir("p3_4_barrier_a");
    let dir_b = temp_test_dir("p3_4_barrier_b");
    let mut sharded_a = ShardedDiskBlobStore::open(dir_a.join("blobs")).expect("open a");
    let _sharded_b = ShardedDiskBlobStore::open(dir_b.join("blobs")).expect("open b");

    let world_ref = AtomicWorldRootRef::open(dir_a.clone()).expect("world ref");
    let snap1 = commit_world_root(
        &mut sharded_a,
        WorldRootCommitInput::genesis(None, None, None, None),
    )
    .expect("snap1");
    let snap2 = commit_world_root(
        &mut sharded_a,
        WorldRootCommitInput::next_from(&snap1, None, None, None, None).expect("next"),
    )
    .expect("snap2");

    let barrier_a = acquire_store_gc_shared_barrier(&dir_a).expect("barrier a");
    let barrier_b = acquire_store_gc_shared_barrier(&dir_b).expect("barrier b");

    // Wrong barrier root MUST fail closed with E_GC_STORE_ROOT_MISMATCH on all 3 sub-locks.
    let br_main = UcmBranchName::parse("main").expect("main");
    assert!(WorldStoreLock::acquire_under_barrier(&dir_a, &barrier_b)
        .err()
        .is_some_and(|e| e.to_string().contains("E_GC_STORE_ROOT_MISMATCH")));
    assert!(
        ProofCacheRootLock::acquire_existing_under_barrier(&dir_a, &barrier_b)
            .err()
            .is_some_and(|e| e.to_string().contains("E_GC_STORE_ROOT_MISMATCH"))
    );
    assert!(
        UcmBranchHeadLock::acquire_under_barrier(&dir_a, &br_main, &barrier_b)
            .err()
            .is_some_and(|e| e.to_string().contains("E_GC_STORE_ROOT_MISMATCH"))
    );

    // Matching barrier root acquires all 3 sub-locks cleanly without re-opening .gc.lock.
    let world_lock =
        WorldStoreLock::acquire_under_barrier(&dir_a, &barrier_a).expect("world under barrier");
    let cache_lock = ProofCacheRootLock::acquire_existing_under_barrier(&dir_a, &barrier_a)
        .expect("cache under barrier");
    let _branch_lock = UcmBranchHeadLock::acquire_under_barrier(&dir_a, &br_main, &barrier_a)
        .expect("branch under barrier");

    // Compensating rollback for world_root.hex (Some -> restore, None -> remove) and cache root.
    world_ref
        .swap_atomic_under_lock(&world_lock, &snap2)
        .expect("write snap2");
    world_ref
        .restore_root_under_lock(&world_lock, Some(&snap1))
        .expect("restore snap1");
    assert_eq!(
        world_ref.read_current().expect("read restored"),
        Some(snap1.world_root_blake3().clone())
    );
    world_ref
        .restore_root_under_lock(&world_lock, None)
        .expect("remove world_root.hex");
    assert_eq!(world_ref.read_current().expect("read removed"), None);
    // Idempotent when already absent.
    world_ref
        .restore_root_under_lock(&world_lock, None)
        .expect("idempotent remove");

    let dummy_cache_root = digest_of("p2_4:cache_root");
    cache_lock
        .write_root(&dummy_cache_root)
        .expect("write cache root");
    assert_eq!(
        cache_lock.read_root().expect("read cache"),
        Some(dummy_cache_root)
    );
    cache_lock.remove_root().expect("remove cache root");
    assert_eq!(cache_lock.read_root().expect("read removed cache"), None);
    cache_lock.remove_root().expect("idempotent remove cache");

    let _ = fs::remove_dir_all(&dir_a);
    let _ = fs::remove_dir_all(&dir_b);
}

fn store_commit_with_distinct_nfd1(
    sharded: &mut ShardedDiskBlobStore,
    generation: u64,
    parent: Option<Blake3Hex32>,
    const_val: u64,
    tag: &str,
) -> (Blake3Hex32, Blake3Hex32, NamespaceSnapshot) {
    let nssa = format!(
        "@pre has_world_token false\nfn step_{tag}(%x: i64) -> i64 {{\n  %c = const {const_val}\n  %r = i64.add %x, %c\n  ret %r\n}}\n"
    );
    let dag = put_store_world_prog_dag(sharded, &parse_store_world_ssa(&nssa).expect("parse nssa"))
        .expect("put dag");
    let dag_blob = dag.wire_blob_blake3().clone();
    let mut terms = BTreeMap::new();
    terms.insert(
        UcmPath::parse("math.step").expect("path").to_string(),
        TermBinding {
            dag_blob: dag_blob.clone(),
            dag_root: Blake3Hex32::from_bytes(*dag.root_digest().as_bytes()),
            signature_digest: digest_of(&format!("sig:{tag}:{const_val}")),
            spec_id: None,
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: format!("commit {tag}"),
        },
    );
    let snap = NamespaceSnapshot {
        generation,
        parent_snapshot: parent,
        terms,
        patches: Vec::new(),
    };
    let snap_digest = put_snapshot(sharded, &snap).expect("put snapshot");
    (snap_digest, dag_blob, snap)
}

#[test]
fn gc_keep_last_compacts_old_snapshots_and_dry_run_preserves_disk() {
    let store_dir = temp_test_dir("keep_last_compaction");
    let mut sharded = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open sharded");

    // Build a 6-commit chain (`c1 -> c2 -> c3 -> c4 -> c5 -> c6`) with a distinct NFD1 DAG blob
    // per commit. Branch `main` points at `c6`; branch `release` shares `c3`.
    let mut commits: Vec<(Blake3Hex32, Blake3Hex32, NamespaceSnapshot)> = Vec::new();
    let mut prev: Option<Blake3Hex32> = None;
    for gen in 0u64..6u64 {
        let num = gen.saturating_add(1);
        let (snap_hash, dag_blob, snap) = store_commit_with_distinct_nfd1(
            &mut sharded,
            gen,
            prev.clone(),
            num.saturating_mul(10),
            &format!("c{num}"),
        );
        prev = Some(snap_hash.clone());
        commits.push((snap_hash, dag_blob, snap));
    }

    let main_br = UcmBranchName::parse("main").expect("main");
    let release_br = UcmBranchName::parse("release").expect("release");
    write_ucm_branch_head_cas(&store_dir, &main_br, None, &commits[5].0).expect("write main");
    write_ucm_branch_head_cas(&store_dir, &release_br, None, &commits[2].0).expect("write release");

    let main_head_path = store_dir.join("ucm-branches").join("main.head");
    let release_head_path = store_dir.join("ucm-branches").join("release.head");
    let main_head_before = fs::read(&main_head_path).expect("read main.head");
    let release_head_before = fs::read(&release_head_path).expect("read release.head");

    let orphan = sharded
        .put_blob(b"orphan-blob-alongside-shallow-compaction")
        .expect("put orphan");
    let stale_tmp = write_stale_tmp(
        &store_dir.join("ucm-branches"),
        ".release.head.tmp.99999999.4",
    );

    // Under KeepLast(2):
    // - `main` pins commits #6 (idx 5) and #5 (idx 4) + their NFD1 blobs (4 blobs).
    // - `release` pins commits #3 (idx 2) and #2 (idx 1) + their NFD1 blobs (4 blobs).
    // - Commits #4 (idx 3) and #1 (idx 0) + their NFD1 blobs + `orphan` = 5 reclaimable blobs.
    let policy = UcmGcHistoryPolicy::KeepLast(2);
    let roots = collect_all_store_gc_roots_with_policy(&store_dir, &sharded, policy)
        .expect("collect roots with KeepLast(2)");
    assert_eq!(roots.len(), 8);
    for keep_idx in [1usize, 2, 4, 5] {
        assert!(roots.contains(&commits[keep_idx].0));
        assert!(roots.contains(&commits[keep_idx].1));
    }
    for drop_idx in [0usize, 3] {
        assert!(!roots.contains(&commits[drop_idx].0));
        assert!(!roots.contains(&commits[drop_idx].1));
    }

    // 1. Dry-run predicts exact deletions/reclaimed_bytes while deleting ZERO files on disk.
    let dry_report = sharded
        .gc_store_with_policy(&store_dir, policy, GcExecutionMode::DryRun)
        .expect("dry-run KeepLast(2)");
    assert_eq!(dry_report.retained_blobs, 8);
    assert_eq!(dry_report.deleted_blobs, 5);
    assert_eq!(dry_report.stale_tmps_deleted, 1);
    assert!(dry_report.reclaimed_bytes > 0);
    for (snap_hash, dag_blob, _) in &commits {
        assert!(sharded
            .contains_blob(&BundleHash::from_digest(snap_hash.clone()))
            .expect("dry-run preserves snap"));
        assert!(sharded
            .contains_blob(&BundleHash::from_digest(dag_blob.clone()))
            .expect("dry-run preserves dag"));
    }
    assert!(sharded.contains_blob(&orphan).expect("dry-run preserves orphan"));
    assert!(stale_tmp.is_file(), "dry-run must preserve stale tmp");

    // 2. Real KeepLast(2) compaction matches dry-run report byte-for-byte.
    let real_report = sharded
        .gc_store_with_policy(&store_dir, policy, GcExecutionMode::Execute)
        .expect("real KeepLast(2)");
    assert_eq!(real_report, dry_report);

    // Latest 2 commits on BOTH branches survive 100% readable.
    for keep_idx in [1usize, 2, 4, 5] {
        assert_eq!(
            get_snapshot(&sharded, &commits[keep_idx].0).expect("kept snap readable"),
            commits[keep_idx].2
        );
        assert!(sharded
            .contains_blob(&BundleHash::from_digest(commits[keep_idx].1.clone()))
            .expect("kept dag exists"));
    }
    // Older superseded commits (#4 and #1) + their DAGs + orphan + stale tmp are reclaimed.
    for drop_idx in [0usize, 3] {
        assert!(!sharded
            .contains_blob(&BundleHash::from_digest(commits[drop_idx].0.clone()))
            .expect("dropped snap gone"));
        assert!(!sharded
            .contains_blob(&BundleHash::from_digest(commits[drop_idx].1.clone()))
            .expect("dropped dag gone"));
    }
    assert!(!sharded.contains_blob(&orphan).expect("orphan gone"));
    assert!(!stale_tmp.exists());

    // `.head` files are byte-identical (no hash rewrites, no head mutations).
    assert_eq!(fs::read(&main_head_path).expect("read main.head after"), main_head_before);
    assert_eq!(
        fs::read(&release_head_path).expect("read release.head after"),
        release_head_before
    );

    // 3. Subsequent `gc_store_all_roots` (`FullBounded`) succeeds cleanly across both shallow
    //    boundaries without errors or extra deletions!
    let followup = sharded
        .gc_store_all_roots(&store_dir)
        .expect("FullBounded GC after shallow compaction must succeed");
    assert_eq!(followup.retained_blobs, 8);
    assert_eq!(followup.deleted_blobs, 0);
    assert_eq!(followup.stale_tmps_deleted, 0);
    assert_eq!(followup.reclaimed_bytes, 0);

    let _ = fs::remove_dir_all(&store_dir);
}

#[test]
fn gc_keep_last_shared_ancestor_memoization_never_truncates_shallower_branch() {
    let store_dir = temp_test_dir("keep_last_shared_memo");
    let mut sharded = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open sharded");

    // Shared base chain: s1 (gen 0) -> s2 (gen 1) -> s3 (gen 2).
    let (s1, d1, _snap1) = store_commit_with_distinct_nfd1(&mut sharded, 0, None, 101, "s1");
    let (s2, d2, snap2) =
        store_commit_with_distinct_nfd1(&mut sharded, 1, Some(s1.clone()), 102, "s2");
    let (s3, d3, snap3) =
        store_commit_with_distinct_nfd1(&mut sharded, 2, Some(s2.clone()), 103, "s3");

    // Branch `a-deep`: a2 (gen 4) -> a1 (gen 3) -> s3 -> s2 -> s1.
    // Under KeepLast(3), `a-deep` walks `a2` (depth 0), `a1` (depth 1), `s3` (depth 2, rem=1),
    // and stops before `s2`.
    let (a1, da1, snap_a1) =
        store_commit_with_distinct_nfd1(&mut sharded, 3, Some(s3.clone()), 104, "a1");
    let (a2, da2, snap_a2) =
        store_commit_with_distinct_nfd1(&mut sharded, 4, Some(a1.clone()), 105, "a2");

    // Branch `b-shallow`: b1 (gen 3) -> s3 -> s2 -> s1.
    // Under KeepLast(3), `b-shallow` walks `b1` (depth 0), `s3` (depth 1, rem=2), `s2` (depth 2).
    // Even though `a-deep` already visited `s3`, its `cached_remaining = 1 < 2`, so `b-shallow`
    // MUST continue through `s3` and pin `s2` + `d2`!
    let (b1, db1, snap_b1) =
        store_commit_with_distinct_nfd1(&mut sharded, 3, Some(s3.clone()), 106, "b1");

    let br_a = UcmBranchName::parse("a-deep").expect("a-deep");
    let br_b = UcmBranchName::parse("b-shallow").expect("b-shallow");
    write_ucm_branch_head_cas(&store_dir, &br_a, None, &a2).expect("write a-deep");
    write_ucm_branch_head_cas(&store_dir, &br_b, None, &b1).expect("write b-shallow");

    let report = sharded
        .gc_store_with_policy(&store_dir, UcmGcHistoryPolicy::KeepLast(3), GcExecutionMode::Execute)
        .expect("KeepLast(3) across shared ancestor");
    // Surviving: a2, a1, b1, s3, s2 + their 5 DAGs = 10 blobs. Dropped: s1 + d1 = 2 blobs.
    assert_eq!(report.retained_blobs, 10);
    assert_eq!(report.deleted_blobs, 2);
    assert_eq!(get_snapshot(&sharded, &a2).expect("a2"), snap_a2);
    assert_eq!(get_snapshot(&sharded, &a1).expect("a1"), snap_a1);
    assert_eq!(get_snapshot(&sharded, &b1).expect("b1"), snap_b1);
    assert_eq!(get_snapshot(&sharded, &s3).expect("s3"), snap3);
    assert_eq!(get_snapshot(&sharded, &s2).expect("s2"), snap2);
    for kept_dag in [da2, da1, db1, d3, d2] {
        assert!(sharded
            .contains_blob(&BundleHash::from_digest(kept_dag))
            .expect("kept dag"));
    }
    assert!(!sharded
        .contains_blob(&BundleHash::from_digest(s1))
        .expect("s1 reclaimed"));
    assert!(!sharded
        .contains_blob(&BundleHash::from_digest(d1))
        .expect("d1 reclaimed"));

    let _ = fs::remove_dir_all(&store_dir);
}

#[test]
fn gc_keep_last_rejects_zero_and_above_max() {
    let store_dir = temp_test_dir("keep_last_invalid_limits");
    let mut sharded = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open sharded");
    let canary = sharded
        .put_blob(b"canary-must-survive-invalid-history-limit")
        .expect("put canary");

    let invalid_policies = [
        UcmGcHistoryPolicy::KeepLast(0),
        UcmGcHistoryPolicy::KeepLast(MAX_UCM_GC_HISTORY_DEPTH.saturating_add(1)),
    ];

    // Check both before and after ucm-branches/ exists.
    for round in 0..2 {
        if round == 1 {
            let (s1, _d1, _snap1) =
                store_commit_with_distinct_nfd1(&mut sharded, 0, None, 7, "inv");
            let main_br = UcmBranchName::parse("main").expect("main");
            write_ucm_branch_head_cas(&store_dir, &main_br, None, &s1).expect("write head");
        }
        for policy in invalid_policies {
            let err_val = policy
                .validated_limit()
                .expect_err("invalid policy must fail validated_limit");
            assert!(
                err_val.to_string().contains(E_GC_INVALID_HISTORY_LIMIT),
                "expected {E_GC_INVALID_HISTORY_LIMIT}, got: {err_val}"
            );

            let err_roots = collect_all_store_gc_roots_with_policy(&store_dir, &sharded, policy)
                .expect_err("invalid policy must fail root collection");
            assert!(
                err_roots.to_string().contains(E_GC_INVALID_HISTORY_LIMIT),
                "expected {E_GC_INVALID_HISTORY_LIMIT}, got: {err_roots}"
            );

            for mode in [GcExecutionMode::DryRun, GcExecutionMode::Execute] {
                let err_gc = sharded
                    .gc_store_with_policy(&store_dir, policy, mode)
                    .expect_err("invalid policy must fail gc_store_with_policy");
                assert!(
                    err_gc.to_string().contains(E_GC_INVALID_HISTORY_LIMIT),
                    "expected {E_GC_INVALID_HISTORY_LIMIT}, got: {err_gc}"
                );
            }
            assert!(
                sharded.contains_blob(&canary).expect("canary check"),
                "ZERO blobs may be deleted when history limit is invalid"
            );
        }
    }

    let _ = fs::remove_dir_all(&store_dir);
}

fn collect_lockfiles_recursively(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in fs::read_dir(dir).expect("read_dir") {
        let entry = entry.expect("dir entry");
        let path = entry.path();
        let meta = fs::symlink_metadata(&path).expect("lstat");
        if meta.is_dir() {
            collect_lockfiles_recursively(&path, out);
        } else if entry
            .file_name()
            .to_string_lossy()
            .ends_with(".lock")
        {
            out.push(path);
        }
    }
}

#[cfg(unix)]
struct ReadOnlyDirsGuard {
    dirs: Vec<PathBuf>,
}

#[cfg(unix)]
impl ReadOnlyDirsGuard {
    fn lock_tree_readonly(root: &Path) -> Self {
        use std::os::unix::fs::PermissionsExt;

        let mut dirs = Vec::new();
        fn gather(dir: &Path, out: &mut Vec<PathBuf>) {
            out.push(dir.to_path_buf());
            for entry in fs::read_dir(dir).expect("read_dir") {
                let path = entry.expect("entry").path();
                if fs::symlink_metadata(&path).expect("lstat").is_dir() {
                    gather(&path, out);
                }
            }
        }
        gather(root, &mut dirs);
        // Set children read-only before parents so traversal succeeds.
        for dir in dirs.iter().rev() {
            fs::set_permissions(dir, fs::Permissions::from_mode(0o555))
                .expect("chmod 0555 dir");
        }
        Self { dirs }
    }
}

#[cfg(unix)]
impl Drop for ReadOnlyDirsGuard {
    fn drop(&mut self) {
        use std::os::unix::fs::PermissionsExt;

        // Restore parents before children so every directory becomes writable again.
        for dir in &self.dirs {
            let _ = fs::set_permissions(dir, fs::Permissions::from_mode(0o700));
        }
    }
}

#[test]
fn gc_dry_run_creates_zero_lockfiles_and_succeeds_on_readonly_store() {
    let store_dir = temp_test_dir("dry_run_readonly_zero_locks");
    let mut sharded = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open sharded");

    let (snap_hash, _dag_blob, _snap) =
        store_commit_with_distinct_nfd1(&mut sharded, 0, None, 42, "ro");
    let main_br = UcmBranchName::parse("main").expect("main");
    write_ucm_branch_head_cas(&store_dir, &main_br, None, &snap_hash).expect("write main head");
    let _orphan = sharded
        .put_blob(b"orphan-blob-for-readonly-dry-run")
        .expect("put orphan");
    let _stale_tmp = write_stale_tmp(
        &store_dir.join("ucm-branches"),
        ".main.head.tmp.99999999.11",
    );

    // Strip all lockfiles written during fixture setup so the store starts with 0 lockfiles.
    let mut setup_locks = Vec::new();
    collect_lockfiles_recursively(&store_dir, &mut setup_locks);
    for lock_path in setup_locks {
        fs::remove_file(&lock_path).expect("remove setup lockfile");
    }
    let mut before_locks = Vec::new();
    collect_lockfiles_recursively(&store_dir, &mut before_locks);
    assert!(
        before_locks.is_empty(),
        "fixture must begin with zero lockfiles"
    );

    // 1. DryRun on a fresh lockfile-free store MUST create ZERO lockfiles!
    let dry_fresh = sharded
        .gc_store_with_policy(
            &store_dir,
            UcmGcHistoryPolicy::FullBounded,
            GcExecutionMode::DryRun,
        )
        .expect("dry-run on lockfile-free store");
    assert_eq!(dry_fresh.retained_blobs, 2);
    assert_eq!(dry_fresh.deleted_blobs, 1);
    assert_eq!(dry_fresh.stale_tmps_deleted, 1);
    assert!(dry_fresh.reclaimed_bytes > 0);

    let mut after_locks = Vec::new();
    collect_lockfiles_recursively(&store_dir, &mut after_locks);
    assert!(
        after_locks.is_empty(),
        "DryRun GC must create 0 lockfiles, found: {after_locks:?}"
    );

    // 2. DryRun on a `chmod 0o555` read-only store MUST succeed identically!
    #[cfg(unix)]
    {
        let _ro_guard = ReadOnlyDirsGuard::lock_tree_readonly(&store_dir);
        let ro_sharded = ShardedDiskBlobStore::open_existing(store_dir.join("blobs"))
            .expect("open_existing on chmod 0555 store");
        let dry_ro = ro_sharded
            .gc_store_with_policy(
                &store_dir,
                UcmGcHistoryPolicy::FullBounded,
                GcExecutionMode::DryRun,
            )
            .expect("DryRun GC must succeed on chmod 0555 read-only store");
        assert_eq!(dry_ro, dry_fresh);
        let mut ro_locks = Vec::new();
        collect_lockfiles_recursively(&store_dir, &mut ro_locks);
        assert!(
            ro_locks.is_empty(),
            "read-only DryRun GC must create 0 lockfiles, found: {ro_locks:?}"
        );
    }

    let _ = fs::remove_dir_all(&store_dir);
}

#[test]
fn gc_full_bounded_depth_enforcement_is_branch_order_independent() {
    let store_dir = temp_test_dir("full_bounded_order_indep");
    let blobs_dir = store_dir.join("blobs");
    let branches_dir = store_dir.join("ucm-branches");
    fs::create_dir_all(&blobs_dir).expect("mkdir blobs");
    fs::create_dir_all(&branches_dir).expect("mkdir ucm-branches");

    // Build a chain of MAX_UCM_GC_HISTORY_DEPTH + 1 (4097) minimal snapshots as flat blobs
    // (fast, zero fsync overhead; ShardedDiskBlobStore reads flat blobs transparently).
    let mut prev: Option<Blake3Hex32> = None;
    let mut snap_exact_max: Option<Blake3Hex32> = None;
    let mut snap_over_max: Option<Blake3Hex32> = None;
    let total = MAX_UCM_GC_HISTORY_DEPTH.saturating_add(1);
    for idx in 0..total {
        let snap = NamespaceSnapshot {
            generation: idx as u64,
            parent_snapshot: prev.clone(),
            terms: BTreeMap::new(),
            patches: Vec::new(),
        };
        let wire = snap.encode_wire().expect("encode snap");
        let digest = Blake3Hex32::of_bytes(&wire);
        fs::write(blobs_dir.join(format!("{}.blob", digest.to_hex())), &wire)
            .expect("write flat snap blob");
        if idx.saturating_add(1) == MAX_UCM_GC_HISTORY_DEPTH {
            snap_exact_max = Some(digest.clone());
        }
        if idx.saturating_add(1) == total {
            snap_over_max = Some(digest.clone());
        }
        prev = Some(digest);
    }
    let exact_head = snap_exact_max.expect("exact max head");
    let over_head = snap_over_max.expect("over max head");
    let sharded = ShardedDiskBlobStore::open_existing(blobs_dir).expect("open sharded");

    // Order 1: shorter valid branch (`a-exact`, len=4096) sorts BEFORE overflowing branch
    // (`z-overflow`, len=4097). FullBounded MUST still fail closed!
    let a_exact = branches_dir.join("a-exact.head");
    let z_over = branches_dir.join("z-overflow.head");
    fs::write(&a_exact, format!("{}\n", exact_head.to_hex())).expect("write a-exact");
    fs::write(&z_over, format!("{}\n", over_head.to_hex())).expect("write z-overflow");
    let err1 = collect_all_store_gc_roots_with_policy(
        &store_dir,
        &sharded,
        UcmGcHistoryPolicy::FullBounded,
    )
    .expect_err("order 1 (exact before overflow) must fail closed");
    assert!(
        err1.to_string().contains("MAX_UCM_GC_HISTORY_DEPTH"),
        "expected depth error in order 1, got: {err1}"
    );
    fs::remove_file(&a_exact).expect("rm a-exact");
    fs::remove_file(&z_over).expect("rm z-overflow");

    // Order 2: overflowing branch (`a-overflow`, len=4097) sorts BEFORE valid branch
    // (`z-exact`, len=4096). Must fail identically!
    let a_over = branches_dir.join("a-overflow.head");
    let z_exact = branches_dir.join("z-exact.head");
    fs::write(&a_over, format!("{}\n", over_head.to_hex())).expect("write a-overflow");
    fs::write(&z_exact, format!("{}\n", exact_head.to_hex())).expect("write z-exact");
    let err2 = collect_all_store_gc_roots_with_policy(
        &store_dir,
        &sharded,
        UcmGcHistoryPolicy::FullBounded,
    )
    .expect_err("order 2 (overflow before exact) must fail closed");
    assert!(
        err2.to_string().contains("MAX_UCM_GC_HISTORY_DEPTH"),
        "expected depth error in order 2, got: {err2}"
    );
    fs::remove_file(&a_over).expect("rm a-overflow");

    // Removing the overflowing branch leaves exact-max (4096), which succeeds cleanly!
    let roots = collect_all_store_gc_roots_with_policy(
        &store_dir,
        &sharded,
        UcmGcHistoryPolicy::FullBounded,
    )
    .expect("exact MAX_UCM_GC_HISTORY_DEPTH chain must succeed");
    assert_eq!(roots.len(), MAX_UCM_GC_HISTORY_DEPTH);

    let _ = fs::remove_dir_all(&store_dir);
}
