#![cfg(feature = "std")]
#![forbid(unsafe_code)]
//! End-to-end integration tests for store-native `#![no_std]` Flat Hash-Consed Binary SSA DAG
//! (`NFD1`) persistence over `InMemorySlotStorage` and crash-safe `LocalOfflineStore`.

use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_store_core::core::{Blake3Hex32, BundleHash};
use noble_store_core::flat_dag_store::{
    get_flat_dag, get_refined_type_dag, get_store_world_prog_dag, put_flat_dag,
    put_refined_type_dag, put_store_world_prog_dag, E_FLAT_DAG_BLOB_NOT_FOUND,
    E_FLAT_DAG_ROOT_MISMATCH,
};
use noble_store_core::local_disk::LocalOfflineStore;
use noble_store_core::storage_port::{InMemorySlotStorage, StoreError};
use noble_verify_ext::flat_ssa_dag::{FlatDagArena, E_FLAT_DAG_ROOT_TYPE_MISMATCH};
use noble_verify_ext::noble_ssa_ast::parser::parse_store_world_ssa;
use noble_verify_ext::recipe::alpha_rename_nssa_ident;
use noble_verify_ext::refinement_types::{
    canonicalize_pred_with_binder, parse_refine_pred, CanonicalRefinedType, RefinePrimType,
};

static TMP_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(tag: &str) -> Self {
        let seq = TMP_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "noble-flat-dag-store-e2e-{tag}-{}-{seq}",
            std::process::id()
        ));
        if path.exists() {
            let _ = fs::remove_dir_all(&path);
        }
        fs::create_dir_all(&path).expect("create isolated test dir");
        Self { path }
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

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
    canonicalize_pred_with_binder(prim, &pred, binder, &allowed).expect("canonicalize refined type")
}

#[test]
fn in_memory_real_nssa_kernels_roundtrip_bit_identical_ssa_blake3() {
    let root = repo_root();
    let kernel_files = [
        "kernels/os/os_nvme_boot_init.nssa",
        "kernels/os/os_linear_ring.nssa",
        "kernels/os/os_cap_arena.nssa",
        "kernels/os/os_nvme_queue.nssa",
        "kernels/os/os_kv_engine.nssa",
    ];

    let mut storage = InMemorySlotStorage::new();
    for rel in kernel_files {
        let src = fs::read_to_string(root.join(rel)).expect("read real .nssa kernel");
        let prog = parse_store_world_ssa(&src).expect("parse real .nssa kernel");
        let direct_arena = FlatDagArena::from_store_world_prog(&prog).expect("lower flat DAG");

        let receipt = put_store_world_prog_dag(&mut storage, &prog).expect("put prog DAG");
        assert_eq!(receipt.root_digest(), direct_arena.root_digest());
        assert_eq!(receipt.node_count(), direct_arena.node_count());
        assert!(receipt.wire_len() > 0);
        assert!(receipt.node_count() > 0);

        let loaded_arena =
            get_flat_dag(&storage, receipt.wire_blob_blake3(), receipt.root_digest())
                .expect("get raw flat DAG arena");
        assert_eq!(loaded_arena, direct_arena);

        let rebuilt =
            get_store_world_prog_dag(&storage, receipt.wire_blob_blake3(), receipt.root_digest())
                .expect("get reconstructed StoreWorld prog");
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
        assert_eq!(rebuilt.entry_pre, *prog.entry_pre(), "entry_pre mismatch");
        assert_eq!(rebuilt.body, *prog.body(), "body AST mismatch for {rel}");

        let rebuilt_hash = rebuilt
            .canonical_ssa_blake3()
            .expect("canonical_ssa_blake3");
        assert_eq!(
            rebuilt_hash.as_str(),
            prog.ssa_blake3(),
            "canonical_ssa_blake3 must match bit-for-bit for {rel}"
        );

        let wrong_kind_err =
            get_refined_type_dag(&storage, receipt.wire_blob_blake3(), receipt.root_digest())
                .expect_err("program root must be rejected as refined type");
        match wrong_kind_err {
            StoreError::Storage(msg) => assert!(
                msg.contains(E_FLAT_DAG_ROOT_TYPE_MISMATCH),
                "expected {E_FLAT_DAG_ROOT_TYPE_MISMATCH}, got: {msg}"
            ),
            other => panic!("expected StoreError::Storage, got: {other:?}"),
        }
    }
    assert_eq!(storage.blob_count(), kernel_files.len());
}

#[test]
fn in_memory_alpha_renamed_nssa_programs_deduplicate_to_single_cas_blob() {
    let src_a = r#"
@pre writable_const 0 64
@pre readable_const 1 64
fn alpha_kernel_v1(buf.u8 %dst, buf.u8 %src, %idx: i64) -> i64 {
  %c0 = const 0
  %c8 = const 8
  %val = buf.load.u64 %src, %idx
  %sum = i64.add %val, %c8
  buf.store.u64 %dst, %c0, %sum
  ret %sum
}
"#;
    let src_b =
        alpha_rename_nssa_ident(src_a, "alpha_kernel_v1", "renamed_kernel_v2").expect("rename fn");
    let src_b = alpha_rename_nssa_ident(&src_b, "%dst", "%out_buf").expect("rename dst");
    let src_b = alpha_rename_nssa_ident(&src_b, "%src", "%in_buf").expect("rename src");
    let src_b = alpha_rename_nssa_ident(&src_b, "%idx", "%offset_slot").expect("rename idx");
    let src_b = alpha_rename_nssa_ident(&src_b, "%val", "%loaded_word").expect("rename val");
    let src_b = alpha_rename_nssa_ident(&src_b, "%sum", "%result_word").expect("rename sum");
    assert_ne!(src_a, src_b);

    let prog_a = parse_store_world_ssa(src_a).expect("parse prog_a");
    let prog_b = parse_store_world_ssa(&src_b).expect("parse prog_b");
    assert_eq!(prog_a.ssa_blake3(), prog_b.ssa_blake3());

    let mut storage = InMemorySlotStorage::new();
    let receipt_a = put_store_world_prog_dag(&mut storage, &prog_a).expect("put prog_a");
    let receipt_b = put_store_world_prog_dag(&mut storage, &prog_b).expect("put prog_b");

    assert_eq!(receipt_a.wire_blob_blake3(), receipt_b.wire_blob_blake3());
    assert_eq!(receipt_a.root_digest(), receipt_b.root_digest());
    assert_eq!(receipt_a, receipt_b);
    assert_eq!(
        storage.blob_count(),
        1,
        "alpha-renamed .nssa programs must deduplicate to exactly 1 CAS blob"
    );

    let rebuilt = get_store_world_prog_dag(
        &storage,
        receipt_b.wire_blob_blake3(),
        receipt_b.root_digest(),
    )
    .expect("load deduplicated prog");
    assert_eq!(
        rebuilt
            .canonical_ssa_blake3()
            .expect("canonical_ssa_blake3")
            .as_str(),
        prog_a.ssa_blake3()
    );
}

#[test]
fn in_memory_refined_type_cas_roundtrip_and_alpha_dedup() {
    let ty_a = make_refined(
        RefinePrimType::U64,
        "x > 0 && x <= 4096 && (x & 7) == 0",
        Some("x"),
        &[],
    );
    let ty_b = make_refined(
        RefinePrimType::U64,
        "len > 0 && len <= 4096 && (len & 7) == 0",
        Some("len"),
        &[],
    );
    let ty_c = make_refined(
        RefinePrimType::U32,
        "hdr.len > 0 && hdr.len <= cap",
        Some("hdr"),
        &["cap"],
    );

    let mut storage = InMemorySlotStorage::new();
    let receipt_a = put_refined_type_dag(&mut storage, &ty_a).expect("put ty_a");
    let receipt_b = put_refined_type_dag(&mut storage, &ty_b).expect("put ty_b");
    assert_eq!(receipt_a, receipt_b);
    assert_eq!(receipt_a.wire_blob_blake3(), receipt_b.wire_blob_blake3());
    assert_eq!(receipt_a.root_digest(), receipt_b.root_digest());
    assert_eq!(storage.blob_count(), 1);

    let receipt_c = put_refined_type_dag(&mut storage, &ty_c).expect("put ty_c");
    assert_ne!(receipt_a.wire_blob_blake3(), receipt_c.wire_blob_blake3());
    assert_ne!(receipt_a.root_digest(), receipt_c.root_digest());
    assert_eq!(storage.blob_count(), 2);

    let loaded_a = get_refined_type_dag(
        &storage,
        receipt_a.wire_blob_blake3(),
        receipt_a.root_digest(),
    )
    .expect("get ty_a");
    assert_eq!(loaded_a, ty_a);
    assert_eq!(loaded_a.refine_type_id(), ty_a.refine_type_id());
    assert_eq!(loaded_a.refine_type_id(), ty_b.refine_type_id());

    let loaded_c = get_refined_type_dag(
        &storage,
        receipt_c.wire_blob_blake3(),
        receipt_c.root_digest(),
    )
    .expect("get ty_c");
    assert_eq!(loaded_c, ty_c);
    assert_eq!(loaded_c.refine_type_id(), ty_c.refine_type_id());

    let wrong_kind_err = get_store_world_prog_dag(
        &storage,
        receipt_a.wire_blob_blake3(),
        receipt_a.root_digest(),
    )
    .expect_err("refined type root must be rejected as StoreWorld prog");
    match wrong_kind_err {
        StoreError::Storage(msg) => assert!(
            msg.contains(E_FLAT_DAG_ROOT_TYPE_MISMATCH),
            "expected {E_FLAT_DAG_ROOT_TYPE_MISMATCH}, got: {msg}"
        ),
        other => panic!("expected StoreError::Storage, got: {other:?}"),
    }

    let missing_digest = Blake3Hex32::of_bytes(b"absent-nfd1-blob");
    let missing_err = get_flat_dag(&storage, &missing_digest, receipt_a.root_digest())
        .expect_err("missing blob must fail closed");
    match missing_err {
        StoreError::Storage(msg) => assert!(
            msg.contains(E_FLAT_DAG_BLOB_NOT_FOUND),
            "expected {E_FLAT_DAG_BLOB_NOT_FOUND}, got: {msg}"
        ),
        other => panic!("expected StoreError::Storage, got: {other:?}"),
    }
}

#[test]
fn local_offline_store_disk_roundtrip_wrong_root_and_1bit_corruption_fail_closed() {
    let guard = TempDirGuard::new("local-disk");
    let root = repo_root();
    let kernel_src = fs::read_to_string(root.join("kernels/os/os_linear_ring.nssa"))
        .expect("read os_linear_ring.nssa");
    let prog = parse_store_world_ssa(&kernel_src).expect("parse os_linear_ring.nssa");
    let refined = make_refined(RefinePrimType::U64, "n >= 16 && n <= 65536", Some("n"), &[]);

    let (prog_receipt, refined_receipt) = {
        let mut store = LocalOfflineStore::open(guard.path.clone()).expect("open disk store");
        let prog_r = put_store_world_prog_dag(&mut store, &prog).expect("persist prog DAG");
        let ref_r = put_refined_type_dag(&mut store, &refined).expect("persist refined DAG");
        // Idempotent re-put via put_flat_dag must succeed and return identical receipt.
        let arena = FlatDagArena::from_store_world_prog(&prog).expect("lower prog arena");
        let prog_r2 = put_flat_dag(&mut store, &arena).expect("idempotent put_flat_dag");
        assert_eq!(prog_r, prog_r2);
        (prog_r, ref_r)
    };

    // Reopen fresh store handle to prove crash-safe on-disk persistence.
    let reopened = LocalOfflineStore::open(guard.path.clone()).expect("reopen disk store");
    let rebuilt_prog = get_store_world_prog_dag(
        &reopened,
        prog_receipt.wire_blob_blake3(),
        prog_receipt.root_digest(),
    )
    .expect("load prog from disk");
    assert_eq!(
        rebuilt_prog
            .canonical_ssa_blake3()
            .expect("canonical_ssa_blake3")
            .as_str(),
        prog.ssa_blake3()
    );
    assert_eq!(rebuilt_prog.body, *prog.body());

    let rebuilt_refined = get_refined_type_dag(
        &reopened,
        refined_receipt.wire_blob_blake3(),
        refined_receipt.root_digest(),
    )
    .expect("load refined type from disk");
    assert_eq!(rebuilt_refined.refine_type_id(), refined.refine_type_id());

    // Negative control 1: valid blob digest paired with wrong expected_root MUST fail closed.
    let wrong_root_err = get_store_world_prog_dag(
        &reopened,
        prog_receipt.wire_blob_blake3(),
        refined_receipt.root_digest(),
    )
    .expect_err("mismatched expected_root must fail closed");
    match wrong_root_err {
        StoreError::Storage(msg) => assert!(
            msg.contains(E_FLAT_DAG_ROOT_MISMATCH),
            "expected {E_FLAT_DAG_ROOT_MISMATCH}, got: {msg}"
        ),
        other => panic!("expected StoreError::Storage with root mismatch, got: {other:?}"),
    }

    // Negative control 2: 1-bit disk blob corruption MUST fail closed with BlobDigestMismatch.
    let blob_path = reopened.blobs().blob_path(&BundleHash::from_digest(
        prog_receipt.wire_blob_blake3().clone(),
    ));
    let mut disk_bytes = fs::read(&blob_path).expect("read persisted NFD1 blob");
    assert!(!disk_bytes.is_empty());
    let last_idx = disk_bytes.len() - 1;
    disk_bytes[last_idx] ^= 0x01;
    let corrupted_digest = Blake3Hex32::of_bytes(&disk_bytes);
    fs::write(&blob_path, &disk_bytes).expect("write 1-bit corrupted blob");

    let corrupt_err = get_store_world_prog_dag(
        &reopened,
        prog_receipt.wire_blob_blake3(),
        prog_receipt.root_digest(),
    )
    .expect_err("1-bit disk blob corruption must fail closed");
    assert_eq!(
        corrupt_err,
        StoreError::BlobDigestMismatch {
            expected: prog_receipt.wire_blob_blake3().clone(),
            actual: corrupted_digest,
        }
    );
}
