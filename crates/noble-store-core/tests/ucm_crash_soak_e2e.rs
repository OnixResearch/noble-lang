#![cfg(feature = "std")]
#![forbid(unsafe_code)]
//! Blocker #5 End-to-End Crash-Recovery (`SIGKILL`), Multi-Threaded Lock Contention,
//! Scale Soak (1,024 Terms + 512 `NPC1` Entries), and Fail-Closed Truncation Suite
//! for `noble-store-core` UCM persistence.

use std::collections::BTreeMap;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::{Duration, Instant};

use noble_store_core::core::{Blake3Hex32, BundleHash, CoreError};
use noble_store_core::flat_dag_store::put_store_world_prog_dag;
use noble_store_core::local_disk::{
    read_proof_cache_root_file, read_ucm_branch_head, write_ucm_branch_head_locked,
    AtomicWorldRootRef, ProofCacheRootLock, ShardedDiskBlobStore, UcmBranchHeadLock,
    UcmBranchName, WorldStoreLock,
};
use noble_store_core::merkle_world::{commit_world_root, load_world_root, WorldRootCommitInput};
use noble_store_core::storage_port::StoreError;
use noble_store_core::ucm_effects::{
    compute_transitive_term_effects, EffectMask, EFFECT_BOUNDED_LOOP, EFFECT_MEM_READ,
};
use noble_store_core::ucm_namespace::{
    add_term, get_snapshot, put_snapshot, NamespaceSnapshot, TermBinding, UcmPath,
};
use noble_store_core::ucm_proof_cache::{
    collect_proof_cache_stats, get_proof_cache_entry, put_proof_cache_entry, ProofCacheEntry,
    ProofCacheKey, ProofCacheKind, ProofCachePayload,
};
use noble_store_core::ucm_verified_cutoff::plan_abstract_cutoff_eligibility;
use noble_verify_ext::noble_ssa_ast::parser::parse_store_world_ssa;

const CHILD_DIR_ENV: &str = "NOBLE_UCM_CRASH_CHILD_DIR";
static TEMP_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempTestDir {
    path: PathBuf,
}

impl TempTestDir {
    fn new(label: &str) -> Self {
        let seq = TEMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("noble-ucm-crash-soak-{label}-{pid}-{seq}"));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp test dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        self.path.as_path()
    }
}

impl Drop for TempTestDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn digest_of(tag: &str) -> Blake3Hex32 {
    Blake3Hex32::of_bytes(tag.as_bytes())
}

fn pure_nssa_src(fn_name: &str, imm: u64) -> String {
    format!(
        "@pre has_world_token false\n\
         fn {fn_name}(%a: i64, %b: i64) -> i64 {{\n\
           %k = const {imm}\n\
           %s = i64.add %a, %b\n\
           %r = i64.xor %s, %k\n\
           ret %r\n\
         }}\n"
    )
}

fn leaf_read_loop_nssa_src() -> &'static str {
    "@pre has_world_token false\n\
     @pre readable_const 0 64\n\
     fn soak_shared_leaf(buf.u8 %src, %n: i64) -> i64 {\n\
       %acc = const 0\n\
       %c8 = const 8\n\
       %mask = const 56\n\
       for %i in 0..%n {\n\
         %off0 = i64.mul %i, %c8\n\
         %off = i64.and %off0, %mask\n\
         %v = buf.load.u64 %src, %off\n\
         %acc = i64.add %acc, %v\n\
       }\n\
       ret %acc\n\
     }\n"
}

fn store_nssa_dag(blobs: &mut ShardedDiskBlobStore, src: &str) -> (Blake3Hex32, Blake3Hex32) {
    let prog = parse_store_world_ssa(src).expect("parse .nssa");
    let receipt = put_store_world_prog_dag(blobs, &prog).expect("store NFD1 DAG");
    let dag_blob = receipt.wire_blob_blake3().clone();
    let dag_root = Blake3Hex32::from_bytes(*receipt.root_digest().as_bytes());
    (dag_blob, dag_root)
}

fn make_pure_test_entry(tag: &str, step_count: u64) -> (ProofCacheKey, ProofCacheEntry) {
    let key = ProofCacheKey {
        dag_root: digest_of(&format!("dag:{tag}")),
        spec_id: digest_of(&format!("spec:{tag}")),
        abi_id: digest_of(&format!("abi:{tag}")),
        checker_id: "noble-pcc/crash-soak-v1".to_string(),
        isa_tag: "x86_64-baseline".to_string(),
        kind: ProofCacheKind::PureTest,
    };
    let payload = ProofCachePayload::PureTest {
        input_digest: digest_of(&format!("in:{tag}")),
        output_digest: digest_of(&format!("out:{tag}")),
        passed: true,
        step_count,
    };
    let entry = ProofCacheEntry::new(key.clone(), payload).expect("valid PureTest entry");
    (key, entry)
}

fn run_sigkill_victim_child(store_dir: &Path) {
    let branch = UcmBranchName::parse("main").expect("valid branch name");
    // Acquire ALL THREE locks in canonical order:
    // WorldStoreLock -> ProofCacheRootLock -> UcmBranchHeadLock.
    let _world_lock =
        WorldStoreLock::acquire(store_dir).expect("victim child acquire WorldStoreLock");
    let _cache_lock =
        ProofCacheRootLock::acquire(store_dir).expect("victim child acquire ProofCacheRootLock");
    let _branch_lock = UcmBranchHeadLock::acquire(store_dir, &branch)
        .expect("victim child acquire UcmBranchHeadLock");

    let pid = std::process::id();
    let branches_tmp = store_dir
        .join("ucm-branches")
        .join(format!(".main.head.tmp.{pid}.1"));
    fs::write(&branches_tmp, b"PARTIAL_HEAD_BYTES_BEFORE_SIGKILL")
        .expect("victim child write partial branch tmp");

    let blobs_tmp = store_dir
        .join("blobs")
        .join(format!(".deadbeef.blob.tmp.{pid}.2"));
    fs::write(&blobs_tmp, b"\x00\xffPARTIAL_BLOB_BEFORE_SIGKILL")
        .expect("victim child write partial blob tmp");

    let mut out = std::io::stdout().lock();
    out.write_all(b"READY\n").expect("write READY sentinel");
    out.flush().expect("flush READY sentinel");
    drop(out);

    // Park deterministically on stdin until the parent sends real POSIX SIGKILL.
    let mut buf = [0u8; 16];
    let _ = std::io::stdin().read(&mut buf);
}

#[test]
fn test1_sigkill_mid_lock_and_tmp_file_recovery() {
    if let Ok(child_dir) = std::env::var(CHILD_DIR_ENV) {
        run_sigkill_victim_child(Path::new(&child_dir));
        return;
    }

    let started = Instant::now();
    let tmp = TempTestDir::new("sigkill");
    let store_dir = tmp.path();
    let branch = UcmBranchName::parse("main").expect("valid branch");
    let mut blobs = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open blob store");

    // 1. Seed valid UCM branch (`main` with 2 terms) + valid NPC1 proof cache (2 entries).
    let (blob_a, root_a) = store_nssa_dag(&mut blobs, &pure_nssa_src("seed_a", 11));
    let (blob_b, root_b) = store_nssa_dag(&mut blobs, &pure_nssa_src("seed_b", 22));

    let empty = NamespaceSnapshot::empty();
    let _empty_digest = put_snapshot(&mut blobs, &empty).expect("put empty snapshot");
    let snap1 = add_term(
        &empty,
        &UcmPath::parse("math.seed_a").expect("path a"),
        TermBinding {
            dag_blob: blob_a,
            dag_root: root_a,
            signature_digest: digest_of("sig:seed_a"),
            spec_id: Some(digest_of("spec:seed_a")),
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "seed term a".to_string(),
        },
    )
    .expect("add seed_a");
    let _ = put_snapshot(&mut blobs, &snap1).expect("put snap1");
    let pre_crash_snap = add_term(
        &snap1,
        &UcmPath::parse("math.seed_b").expect("path b"),
        TermBinding {
            dag_blob: blob_b,
            dag_root: root_b,
            signature_digest: digest_of("sig:seed_b"),
            spec_id: Some(digest_of("spec:seed_b")),
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "seed term b".to_string(),
        },
    )
    .expect("add seed_b");
    let pre_crash_head = put_snapshot(&mut blobs, &pre_crash_snap).expect("put pre-crash snapshot");
    {
        let branch_lock = UcmBranchHeadLock::acquire(store_dir, &branch).expect("seed branch lock");
        write_ucm_branch_head_locked(store_dir, &branch, &branch_lock, &pre_crash_head)
            .expect("write seed branch head");
    }

    let (seed_k0, seed_e0) = make_pure_test_entry("sigkill_seed_0", 10);
    let (seed_k1, seed_e1) = make_pure_test_entry("sigkill_seed_1", 20);
    let pre_crash_cache_root = {
        let cache_lock = ProofCacheRootLock::acquire(store_dir).expect("seed cache lock");
        let r0 = put_proof_cache_entry(&mut blobs, None, &seed_e0).expect("put seed cache 0");
        let r1 = put_proof_cache_entry(&mut blobs, Some(r0.new_cache_root()), &seed_e1)
            .expect("put seed cache 1");
        cache_lock
            .write_root(r1.new_cache_root())
            .expect("write seed cache root");
        r1.new_cache_root().clone()
    };

    let world_ref = AtomicWorldRootRef::open(store_dir.to_path_buf()).expect("open world ref");
    let pre_crash_world = commit_world_root(
        &mut blobs,
        WorldRootCommitInput::genesis(None, None, None, None),
    )
    .expect("commit pre-crash world root");
    world_ref
        .compare_and_swap(None, &pre_crash_world)
        .expect("seed world_root.hex");

    // 2. Spawn re-exec victim child that acquires ALL THREE kernel flock(2) locks in canonical
    //    order (`WorldStoreLock -> ProofCacheRootLock -> UcmBranchHeadLock`) and writes partial tmps.
    let current_exe = std::env::current_exe().expect("resolve current test exe");
    let mut child = Command::new(current_exe)
        .arg("--exact")
        .arg("test1_sigkill_mid_lock_and_tmp_file_recovery")
        .arg("--nocapture")
        .env(CHILD_DIR_ENV, store_dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn sigkill victim child");

    let victim_pid = child.id();
    let _child_stdin = child.stdin.take().expect("child stdin handle");
    let child_stdout = child.stdout.take().expect("child stdout handle");
    let mut reader = BufReader::new(child_stdout);
    let mut line = String::new();
    let mut saw_ready = false;
    while reader.read_line(&mut line).expect("read child stdout") > 0 {
        if line.trim() == "READY" {
            saw_ready = true;
            break;
        }
        line.clear();
    }
    assert!(
        saw_ready,
        "victim child exited before emitting READY sentinel"
    );

    // 3. Prove the child genuinely holds ALL THREE kernel flock(2) locks before SIGKILL.
    let world_contention = WorldStoreLock::acquire(store_dir)
        .err()
        .expect("parent world lock MUST fail while child holds flock");
    assert!(
        world_contention
            .to_string()
            .contains("E_WORLD_STORE_LOCK_TIMEOUT"),
        "expected E_WORLD_STORE_LOCK_TIMEOUT, got: {world_contention}"
    );
    let cache_contention = ProofCacheRootLock::acquire(store_dir)
        .err()
        .expect("parent cache lock MUST fail while child holds flock");
    assert!(
        cache_contention
            .to_string()
            .contains("E_NPC1_CACHE_LOCK_TIMEOUT"),
        "expected E_NPC1_CACHE_LOCK_TIMEOUT, got: {cache_contention}"
    );
    let branch_contention = UcmBranchHeadLock::acquire(store_dir, &branch)
        .err()
        .expect("parent branch lock MUST fail while child holds flock");
    assert!(
        branch_contention
            .to_string()
            .contains("E_UCM_BRANCH_LOCK_TIMEOUT"),
        "expected E_UCM_BRANCH_LOCK_TIMEOUT, got: {branch_contention}"
    );

    // 4. Real POSIX SIGKILL + wait!
    child.kill().expect("send POSIX SIGKILL to victim child");
    let exit_status = child.wait().expect("reap SIGKILL victim child");
    assert!(
        !exit_status.success(),
        "SIGKILL victim child must terminate abnormally"
    );
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        assert_eq!(
            exit_status.signal(),
            Some(9),
            "victim child must be terminated by signal 9 (SIGKILL)"
        );
    }

    // Confirm orphan partial `.tmp.<victim_pid>.*` artifacts were left behind by the crash.
    let victim_branch_tmp = store_dir
        .join("ucm-branches")
        .join(format!(".main.head.tmp.{victim_pid}.1"));
    let victim_blob_tmp = store_dir
        .join("blobs")
        .join(format!(".deadbeef.blob.tmp.{victim_pid}.2"));
    assert!(victim_branch_tmp.is_file());
    assert!(victim_blob_tmp.is_file());

    // 5. Immediately acquire ALL THREE locks in canonical order post-SIGKILL (kernel flock(2)
    //    auto-released, ZERO `.world-store.lock` wedge!).
    let post_world_lock = WorldStoreLock::acquire(store_dir)
        .expect("immediate world lock recovery after SIGKILL");
    let post_cache_lock = ProofCacheRootLock::acquire(store_dir)
        .expect("immediate cache lock recovery after SIGKILL");
    let post_branch_lock = UcmBranchHeadLock::acquire(store_dir, &branch)
        .expect("immediate branch lock recovery after SIGKILL");

    // 6. Verify pre-crash world root, branch snapshot, and NPC1 proof cache are 100% intact.
    assert_eq!(
        world_ref.read_current().expect("read world post-crash"),
        Some(pre_crash_world.world_root_blake3().clone())
    );
    let observed_head = read_ucm_branch_head(store_dir, &branch)
        .expect("read head post-crash")
        .expect("head exists post-crash");
    assert_eq!(observed_head, pre_crash_head);
    let recovered_snap = get_snapshot(&blobs, &observed_head).expect("load snapshot post-crash");
    assert_eq!(recovered_snap, pre_crash_snap);
    assert_eq!(recovered_snap.generation, 2);
    assert_eq!(recovered_snap.terms.len(), 2);

    let observed_cache_root = post_cache_lock
        .read_root()
        .expect("read cache root post-crash")
        .expect("cache root exists post-crash");
    assert_eq!(observed_cache_root, pre_crash_cache_root);
    let pre_stats = collect_proof_cache_stats(&blobs, Some(&observed_cache_root))
        .expect("collect pre-crash stats");
    assert_eq!(pre_stats.total_entries, 2);
    assert_eq!(pre_stats.pure_tests, 2);
    assert_eq!(
        get_proof_cache_entry(&blobs, Some(&observed_cache_root), &seed_k0)
            .expect("get seed_k0")
            .as_ref(),
        Some(&seed_e0)
    );
    assert_eq!(
        get_proof_cache_entry(&blobs, Some(&observed_cache_root), &seed_k1)
            .expect("get seed_k1")
            .as_ref(),
        Some(&seed_e1)
    );

    // 7. Commit a NEW snapshot + NEW NPC1 entry cleanly under the recovered locks.
    let (blob_c, root_c) = store_nssa_dag(&mut blobs, &pure_nssa_src("post_crash_c", 33));
    let post_crash_snap = add_term(
        &recovered_snap,
        &UcmPath::parse("math.post_crash_c").expect("path c"),
        TermBinding {
            dag_blob: blob_c,
            dag_root: root_c,
            signature_digest: digest_of("sig:post_crash_c"),
            spec_id: Some(digest_of("spec:post_crash_c")),
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "post-crash commit c".to_string(),
        },
    )
    .expect("add post_crash_c");
    let post_head = put_snapshot(&mut blobs, &post_crash_snap).expect("put post-crash snapshot");
    write_ucm_branch_head_locked(store_dir, &branch, &post_branch_lock, &post_head)
        .expect("commit post-crash branch head");

    let (post_k2, post_e2) = make_pure_test_entry("sigkill_post_2", 30);
    let r2 = put_proof_cache_entry(&mut blobs, Some(&observed_cache_root), &post_e2)
        .expect("put post-crash NPC1 entry");
    let post_world = commit_world_root(
        &mut blobs,
        WorldRootCommitInput::next_from(&pre_crash_world, None, None, None, None)
            .expect("next world input"),
    )
    .expect("commit post-crash world root");
    world_ref
        .compare_and_swap_under_lock(
            &post_world_lock,
            Some(pre_crash_world.world_root_blake3()),
            &post_world,
        )
        .expect("commit post-crash world root under WorldStoreLock");

    post_cache_lock
        .write_root(r2.new_cache_root())
        .expect("commit post-crash cache root");
    drop(post_branch_lock);
    drop(post_cache_lock);
    drop(post_world_lock);

    // 7b. Run unified GC post-SIGKILL proving ZERO `.world-store.lock` / `.gc.lock` wedge and
    //     full sweep of victim dead-PID `.tmp.*` artifacts!
    let gc_report = blobs
        .gc_store_all_roots(store_dir)
        .expect("gc_store_all_roots must succeed cleanly post-SIGKILL");
    assert_eq!(
        gc_report.stale_tmps_deleted, 2,
        "both victim dead-PID partial .tmp.* artifacts must be swept by post-SIGKILL GC"
    );
    assert!(!victim_branch_tmp.exists());
    assert!(!victim_blob_tmp.exists());

    // 8. Re-open fresh read-only store handle and verify final post-crash state bit-for-bit.
    let fresh_blobs =
        ShardedDiskBlobStore::open_existing(store_dir.join("blobs")).expect("reopen blobs");
    assert_eq!(
        load_world_root(&fresh_blobs, post_world.world_root_blake3())
            .expect("reload post-crash world after GC")
            .world_root_blake3(),
        post_world.world_root_blake3()
    );
    let final_head = read_ucm_branch_head(store_dir, &branch)
        .expect("read final head")
        .expect("final head exists");
    assert_eq!(final_head, post_head);
    let final_snap = get_snapshot(&fresh_blobs, &final_head).expect("load final snapshot");
    assert_eq!(final_snap.generation, 3);
    assert_eq!(final_snap.terms.len(), 3);
    assert!(final_snap.terms.contains_key("math.post_crash_c"));

    let final_cache_root = read_proof_cache_root_file(store_dir)
        .expect("read final cache root")
        .expect("final cache root exists");
    assert_eq!(final_cache_root, *r2.new_cache_root());
    let final_stats = collect_proof_cache_stats(&fresh_blobs, Some(&final_cache_root))
        .expect("final cache stats");
    assert_eq!(final_stats.total_entries, 3);
    assert_eq!(final_stats.pure_tests, 3);
    assert_eq!(
        get_proof_cache_entry(&fresh_blobs, Some(&final_cache_root), &post_k2)
            .expect("get post_k2")
            .as_ref(),
        Some(&post_e2)
    );

    eprintln!(
        "[ucm_crash_soak] test1_sigkill_mid_lock_and_tmp_file_recovery passed in {:?}",
        started.elapsed()
    );
}

#[test]
fn test2_multithreaded_lock_contention_zero_lost_updates() {
    let started = Instant::now();
    let tmp = TempTestDir::new("contention");
    let store_dir = tmp.path().to_path_buf();
    let branch = UcmBranchName::parse("main").expect("valid branch");

    let mut init_blobs =
        ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open blob store");
    let (shared_dag_blob, shared_dag_root) =
        store_nssa_dag(&mut init_blobs, &pure_nssa_src("conc_base", 7));
    let genesis = NamespaceSnapshot::empty();
    let initial_gen = genesis.generation;
    let genesis_digest = put_snapshot(&mut init_blobs, &genesis).expect("put genesis snapshot");
    {
        let lock = UcmBranchHeadLock::acquire(&store_dir, &branch).expect("init branch lock");
        write_ucm_branch_head_locked(&store_dir, &branch, &lock, &genesis_digest)
            .expect("write genesis head");
    }

    let barrier = Arc::new(Barrier::new(8));
    let mut handles = Vec::with_capacity(8);

    // 4 branch-writer threads x 25 concurrent commits = 100 unique terms.
    for tid in 0..4usize {
        let dir = store_dir.clone();
        let b = Arc::clone(&barrier);
        let dag_blob = shared_dag_blob.clone();
        let dag_root = shared_dag_root.clone();
        handles.push(thread::spawn(move || {
            let mut blobs = ShardedDiskBlobStore::open(dir.join("blobs")).expect("thread blobs");
            let br = UcmBranchName::parse("main").expect("branch");
            b.wait();
            for step in 0..25usize {
                let lock = UcmBranchHeadLock::acquire(&dir, &br)
                    .unwrap_or_else(|e| panic!("branch thread {tid} step {step} lock: {e}"));
                let head = read_ucm_branch_head(&dir, &br)
                    .expect("read head under lock")
                    .expect("head present");
                let snap = get_snapshot(&blobs, &head).expect("load snapshot under lock");
                let path_str = format!("conc.t{tid}_s{step:02}");
                let binding = TermBinding {
                    dag_blob: dag_blob.clone(),
                    dag_root: dag_root.clone(),
                    signature_digest: digest_of(&format!("sig:{path_str}")),
                    spec_id: Some(digest_of(&format!("spec:{path_str}"))),
                    npkg_v3_blob: None,
                    callee_roots: Vec::new(),
                    doc_summary: format!("t{tid}s{step}"),
                };
                let next =
                    add_term(&snap, &UcmPath::parse(&path_str).expect("path"), binding)
                        .expect("add_term under lock");
                let next_digest = put_snapshot(&mut blobs, &next).expect("put_snapshot under lock");
                write_ucm_branch_head_locked(&dir, &br, &lock, &next_digest)
                    .expect("write_head under lock");
            }
        }));
    }

    // 4 proof-cache-writer threads x 25 concurrent commits = 100 unique NPC1 PureTest entries.
    for tid in 0..4usize {
        let dir = store_dir.clone();
        let b = Arc::clone(&barrier);
        handles.push(thread::spawn(move || {
            let mut blobs = ShardedDiskBlobStore::open(dir.join("blobs")).expect("thread blobs");
            b.wait();
            for step in 0..25usize {
                let tag = format!("conc_cache_t{tid}_s{step:02}");
                let (_, entry) = make_pure_test_entry(&tag, (tid * 100 + step + 1) as u64);
                let lock = ProofCacheRootLock::acquire(&dir)
                    .unwrap_or_else(|e| panic!("cache thread {tid} step {step} lock: {e}"));
                let cur_root = lock.read_root().expect("read cache root under lock");
                let receipt = put_proof_cache_entry(&mut blobs, cur_root.as_ref(), &entry)
                    .expect("put_proof_cache_entry under lock");
                lock.write_root(receipt.new_cache_root())
                    .expect("write cache root under lock");
            }
        }));
    }

    for h in handles {
        h.join().expect("worker thread completed without panic");
    }

    // Verify zero lost updates across both branch head and NPC1 proof cache!
    let verify_blobs =
        ShardedDiskBlobStore::open_existing(store_dir.join("blobs")).expect("reopen blobs");
    let final_head = read_ucm_branch_head(&store_dir, &branch)
        .expect("read final head")
        .expect("final head exists");
    let final_snap = get_snapshot(&verify_blobs, &final_head).expect("load final snapshot");
    final_snap.validate().expect("final snapshot valid");
    assert_eq!(final_snap.generation, initial_gen + 100);
    assert_eq!(final_snap.terms.len(), 100);
    for tid in 0..4usize {
        for step in 0..25usize {
            let key = format!("conc.t{tid}_s{step:02}");
            let b = final_snap
                .terms
                .get(&key)
                .unwrap_or_else(|| panic!("missing concurrent term `{key}`"));
            assert_eq!(b.signature_digest, digest_of(&format!("sig:{key}")));
        }
    }

    let final_cache_root = read_proof_cache_root_file(&store_dir)
        .expect("read final cache root")
        .expect("final cache root exists");
    let stats = collect_proof_cache_stats(&verify_blobs, Some(&final_cache_root))
        .expect("collect final NPC1 stats");
    assert_eq!(stats.total_entries, 100);
    assert_eq!(stats.pure_tests, 100);
    assert!(!stats.execution_admitted);
    for tid in 0..4usize {
        for step in 0..25usize {
            let tag = format!("conc_cache_t{tid}_s{step:02}");
            let (key, expected_entry) = make_pure_test_entry(&tag, (tid * 100 + step + 1) as u64);
            let got = get_proof_cache_entry(&verify_blobs, Some(&final_cache_root), &key)
                .expect("get concurrent NPC1 entry");
            assert_eq!(got.as_ref(), Some(&expected_entry));
        }
    }

    eprintln!(
        "[ucm_crash_soak] test2_multithreaded_lock_contention_zero_lost_updates passed in {:?}",
        started.elapsed()
    );
}

#[test]
fn test3_scale_soak_1024_terms_and_512_npc1_entries() {
    let started = Instant::now();
    let tmp = TempTestDir::new("scale");
    let store_dir = tmp.path();
    let mut blobs = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open blob store");

    let empty = NamespaceSnapshot::empty();
    let empty_digest = put_snapshot(&mut blobs, &empty).expect("put empty parent snapshot");

    let mut terms: BTreeMap<String, TermBinding> = BTreeMap::new();

    // 1. Shared leaf term (`soak.leaf`) with real NFD1 DAG (mem-read + bounded loop -> CT1).
    let (leaf_blob, leaf_root) = store_nssa_dag(&mut blobs, leaf_read_loop_nssa_src());
    let leaf_spec = digest_of("spec:soak.leaf");
    terms.insert(
        "soak.leaf".to_string(),
        TermBinding {
            dag_blob: leaf_blob,
            dag_root: leaf_root.clone(),
            signature_digest: digest_of("sig:soak.leaf"),
            spec_id: Some(leaf_spec),
            npkg_v3_blob: None,
            callee_roots: Vec::new(),
            doc_summary: "leaf".to_string(),
        },
    );

    // 2. Depth-8 caller -> callee DAG chain (`soak.chain_1` .. `soak.chain_8`) rooted at `soak.leaf`.
    let mut prev_root = leaf_root.clone();
    for depth in 1..=8usize {
        let name = format!("soak.chain_{depth}");
        let fn_name = format!("chain_hop_{depth}");
        let (dag_blob, dag_root) =
            store_nssa_dag(&mut blobs, &pure_nssa_src(&fn_name, 1000 + depth as u64));
        terms.insert(
            name.clone(),
            TermBinding {
                dag_blob,
                dag_root: dag_root.clone(),
                signature_digest: digest_of(&format!("sig:{name}")),
                spec_id: Some(digest_of(&format!("spec:{name}"))),
                npkg_v3_blob: None,
                callee_roots: vec![prev_root],
                doc_summary: "hop".to_string(),
            },
        );
        prev_root = dag_root;
    }

    // 3. 64 callers of `soak.leaf` (32 direct + 32 second-hop -> 72 total transitive callers >= 64).
    let mut direct_caller_roots: Vec<Blake3Hex32> = Vec::with_capacity(32);
    for idx in 0..32usize {
        let name = format!("soak.dcaller_{idx:02}");
        let fn_name = format!("dcaller_{idx:02}");
        let (dag_blob, dag_root) =
            store_nssa_dag(&mut blobs, &pure_nssa_src(&fn_name, 2000 + idx as u64));
        terms.insert(
            name.clone(),
            TermBinding {
                dag_blob,
                dag_root: dag_root.clone(),
                signature_digest: digest_of(&format!("sig:{name}")),
                spec_id: Some(digest_of(&format!("spec:{name}"))),
                npkg_v3_blob: None,
                callee_roots: vec![leaf_root.clone()],
                doc_summary: "dc".to_string(),
            },
        );
        direct_caller_roots.push(dag_root);
    }
    for idx in 0..32usize {
        let name = format!("soak.tcaller_{idx:02}");
        let fn_name = format!("tcaller_{idx:02}");
        let (dag_blob, dag_root) =
            store_nssa_dag(&mut blobs, &pure_nssa_src(&fn_name, 3000 + idx as u64));
        terms.insert(
            name.clone(),
            TermBinding {
                dag_blob,
                dag_root,
                signature_digest: digest_of(&format!("sig:{name}")),
                spec_id: Some(digest_of(&format!("spec:{name}"))),
                npkg_v3_blob: None,
                callee_roots: vec![direct_caller_roots[idx].clone()],
                doc_summary: "tc".to_string(),
            },
        );
    }

    // 4. Fill remaining 951 terms to hit exact 1,024 terms using a pool of 16 verified NFD1 blobs.
    let mut pool: Vec<(Blake3Hex32, Blake3Hex32)> = Vec::with_capacity(16);
    for p in 0..16usize {
        pool.push(store_nssa_dag(
            &mut blobs,
            &pure_nssa_src(&format!("pool_fn_{p:02}"), 4000 + p as u64),
        ));
    }
    let remaining = 1_024usize - terms.len();
    for idx in 0..remaining {
        let name = format!("soak.t{idx:04}");
        let (dag_blob, dag_root) = &pool[idx % pool.len()];
        terms.insert(
            name.clone(),
            TermBinding {
                dag_blob: dag_blob.clone(),
                dag_root: dag_root.clone(),
                signature_digest: digest_of(&format!("sig:{name}")),
                spec_id: None,
                npkg_v3_blob: None,
                callee_roots: Vec::new(),
                doc_summary: "t".to_string(),
            },
        );
    }
    assert_eq!(terms.len(), 1_024);

    let built_snap = NamespaceSnapshot {
        generation: 1,
        parent_snapshot: Some(empty_digest),
        terms,
        patches: Vec::new(),
    };
    let snap_digest = put_snapshot(&mut blobs, &built_snap).expect("put 1024-term snapshot");
    let loaded_snap = get_snapshot(&blobs, &snap_digest).expect("get 1024-term snapshot");
    assert_eq!(loaded_snap.terms.len(), 1_024);
    assert_eq!(loaded_snap, built_snap);
    assert_eq!(
        loaded_snap.snapshot_digest().expect("rehash loaded"),
        snap_digest
    );

    // Transitive effect analysis across the depth-8 verified NFD1 DAG chain!
    let eff = compute_transitive_term_effects(&blobs, &loaded_snap, "soak.chain_8")
        .expect("compute_transitive_term_effects depth-8");
    assert_eq!(eff.callee_chain_count(), 8);
    assert!(eff.direct_effects().is_pure());
    let expected_leaf_mask =
        EffectMask::from_raw_checked(EFFECT_MEM_READ | EFFECT_BOUNDED_LOOP).expect("mask");
    assert_eq!(eff.transitive_effects(), expected_leaf_mask);
    assert_eq!(eff.static_ct_level(), 1);
    assert!(!eff.execution_admitted());

    // Abstract-spec cutoff eligibility planning on `soak.leaf` with >= 64 transitive callers!
    let plan = plan_abstract_cutoff_eligibility(
        &loaded_snap,
        &UcmPath::parse("soak.leaf").expect("leaf path"),
        Some(256),
    )
    .expect("plan_abstract_cutoff_eligibility");
    assert!(
        plan.transitive_downstream_callers().len() >= 64,
        "expected >= 64 transitive callers, got {}",
        plan.transitive_downstream_callers().len()
    );
    assert_eq!(plan.transitive_downstream_callers().len(), 72);
    assert_eq!(plan.abstract_eligible_direct_callers(), 33);
    assert_eq!(plan.concrete_reproof_direct_callers(), 0);
    assert_eq!(plan.downstream_reproofs_saveable(), 72);
    assert!(!plan.execution_admitted());

    // 5. Build a 512-entry NPC1 HAMT in the same ShardedDiskBlobStore.
    let mut cache_root: Option<Blake3Hex32> = None;
    let mut entries: Vec<(ProofCacheKey, ProofCacheEntry)> = Vec::with_capacity(512);
    for idx in 0..512usize {
        let tag = format!("soak_npc1_{idx:04}");
        let (key, entry) = make_pure_test_entry(&tag, (idx + 1) as u64);
        let receipt = put_proof_cache_entry(&mut blobs, cache_root.as_ref(), &entry)
            .unwrap_or_else(|e| panic!("put_proof_cache_entry {idx}: {e}"));
        assert!(!receipt.execution_admitted());
        cache_root = Some(receipt.new_cache_root().clone());
        entries.push((key, entry));
    }
    let final_root = cache_root.expect("non-empty 512-entry HAMT root");
    {
        let cache_lock = ProofCacheRootLock::acquire(store_dir).expect("acquire soak cache lock");
        cache_lock
            .write_root(&final_root)
            .expect("persist soak cache root");
    }

    let stats =
        collect_proof_cache_stats(&blobs, Some(&final_root)).expect("collect 512-entry stats");
    assert_eq!(stats.total_entries, 512);
    assert_eq!(stats.pure_tests, 512);
    assert_eq!(stats.option_b_proofs, 0);
    assert_eq!(stats.silicon_fuzz, 0);
    assert!(!stats.execution_admitted);

    // Random-access deterministic lookups across 64 strided indices + boundary entries.
    for probe in 0..64usize {
        let idx = (probe * 73 + 19) % 512;
        let (ref key, ref expected) = entries[idx];
        let got = get_proof_cache_entry(&blobs, Some(&final_root), key)
            .expect("random-access NPC1 get");
        assert_eq!(got.as_ref(), Some(expected));
    }
    for boundary in [0usize, 1, 255, 256, 511] {
        let (ref key, ref expected) = entries[boundary];
        let got = get_proof_cache_entry(&blobs, Some(&final_root), key)
            .expect("boundary NPC1 get");
        assert_eq!(got.as_ref(), Some(expected));
    }

    let elapsed = started.elapsed();
    assert!(
        elapsed < Duration::from_secs(30),
        "scale soak exceeded 30s bound: {elapsed:?}"
    );
    eprintln!(
        "[ucm_crash_soak] test3_scale_soak_1024_terms_and_512_npc1_entries passed in {:?}",
        elapsed
    );
}

#[test]
fn test4_truncated_and_corrupt_head_fail_closed() {
    let tmp = TempTestDir::new("corrupt");
    let store_dir = tmp.path();
    let branch = UcmBranchName::parse("main").expect("valid branch");
    let mut blobs = ShardedDiskBlobStore::open(store_dir.join("blobs")).expect("open blob store");

    let empty = NamespaceSnapshot::empty();
    let snap_digest = put_snapshot(&mut blobs, &empty).expect("put empty snapshot");
    {
        let lock = UcmBranchHeadLock::acquire(store_dir, &branch).expect("branch lock");
        write_ucm_branch_head_locked(store_dir, &branch, &lock, &snap_digest)
            .expect("write valid head");
    }

    let (_, entry) = make_pure_test_entry("corrupt_seed", 42);
    let receipt = put_proof_cache_entry(&mut blobs, None, &entry).expect("put cache entry");
    {
        let lock = ProofCacheRootLock::acquire(store_dir).expect("cache lock");
        lock.write_root(receipt.new_cache_root())
            .expect("write valid cache root");
    }

    let head_path = store_dir.join("ucm-branches").join("main.head");
    let root_path = store_dir.join("ucm-proof-cache.root");
    let valid_head_hex = snap_digest.to_hex();
    let valid_root_hex = receipt.new_cache_root().to_hex();

    // 1. Half-written (truncated 32-char), empty (0-byte), and non-UTF-8 branch `.head` files
    //    MUST fail closed with `Err(...)` — NEVER `Ok(None)` and NEVER panic!
    for (label, bytes) in [
        ("half_hex", valid_head_hex[..32].as_bytes()),
        ("empty", b"".as_slice()),
        ("non_utf8", &[0xffu8, 0xfe, 0x00, 0xab]),
    ] {
        fs::write(&head_path, bytes).expect("overwrite head with corrupt payload");
        let err: CoreError = read_ucm_branch_head(store_dir, &branch)
            .expect_err(&format!("corrupt branch head ({label}) MUST fail closed"));
        assert!(
            matches!(err, CoreError::InvalidDigest(_)),
            "expected InvalidDigest for branch head ({label}), got: {err:?}"
        );
    }

    // 2. Half-written (truncated 32-char), empty (0-byte), and non-UTF-8 `ucm-proof-cache.root`
    //    MUST fail closed with `Err(...)` — NEVER `Ok(None)` and NEVER panic!
    for (label, bytes) in [
        ("half_hex", valid_root_hex[..32].as_bytes()),
        ("empty", b"".as_slice()),
        ("non_utf8", &[0xffu8, 0xfe, 0x00, 0xab]),
    ] {
        fs::write(&root_path, bytes).expect("overwrite cache root with corrupt payload");
        let err: CoreError = read_proof_cache_root_file(store_dir)
            .expect_err(&format!("corrupt cache root ({label}) MUST fail closed"));
        assert!(
            matches!(err, CoreError::InvalidDigest(_)),
            "expected InvalidDigest for cache root ({label}), got: {err:?}"
        );
    }

    // 3. Bit-flipped CAS snapshot blob on disk MUST fail closed with `BlobDigestMismatch`!
    let snap_blob_path = blobs.sharded_blob_path(&BundleHash::from_digest(snap_digest.clone()));
    let mut raw = fs::read(&snap_blob_path).expect("read snapshot blob");
    raw[0] ^= 0x01;
    fs::write(&snap_blob_path, &raw).expect("corrupt snapshot blob on disk");
    let snap_err = get_snapshot(&blobs, &snap_digest)
        .expect_err("corrupted snapshot blob MUST fail closed");
    assert!(
        matches!(
            snap_err,
            StoreError::BlobDigestMismatch {
                expected: _,
                actual: _
            }
        ),
        "expected BlobDigestMismatch, got: {snap_err:?}"
    );

    // 4. Missing head on a fresh nonexistent branch still cleanly returns `Ok(None)` (sanity).
    let fresh_branch = UcmBranchName::parse("fresh-empty").expect("fresh branch");
    assert_eq!(
        read_ucm_branch_head(store_dir, &fresh_branch).expect("missing branch Ok(None)"),
        None
    );
}
