#![forbid(unsafe_code)]
//! Integration tests for content-addressed refinement subtyping certificate edges
//! (`r[NLINK-SUBTYPE-01]`) persisted in `noble-iroh-store::subtype_edge_store`.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use noble_iroh_store::disk_store::{DataDirLayout, DiskBlobStore};
use noble_iroh_store::nsto_subtype_edges::{
    parse_canonical_refined_type, UntrustedNstoUpgradeCertWire, E_NSTO_SUBTYPE_DIGEST_MISMATCH,
};
use noble_iroh_store::subtype_edge_store::DiskSubtypeEdgeStore;
use noble_verify_core::vcgen_refine_pipeline::refinements::{
    RefinePrimType, RefinementCalleeContract, E_NSTO_SUBTYPE_VARIANCE_VIOLATION,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

fn temp_test_dir(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "noble-iroh-subtype-edges-{tag}-{}-{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

#[test]
fn disk_and_blob_subtype_edge_store_roundtrip_and_tamper_rejection() {
    let root = temp_test_dir("roundtrip");
    let layout = DataDirLayout::open(root.clone()).expect("open data dir layout");
    let mut blob_store = DiskBlobStore::open(layout.blobs_dir().to_path_buf()).expect("blob store");
    let edge_store =
        DiskSubtypeEdgeStore::open(root.join("subtype_edges")).expect("open subtype edge store");

    // C: (u64 where self <= 1024) -> (u64 where self <= 4096)
    let in_c = parse_canonical_refined_type(RefinePrimType::U64, "self <= 1024").expect("in_c");
    let out_c = parse_canonical_refined_type(RefinePrimType::U64, "self <= 4096").expect("out_c");
    let old_callee = RefinementCalleeContract {
        param_types: vec![in_c.clone()],
        return_type: out_c.clone(),
        max_stack_bytes: 256,
        max_insn_bound: 500,
    };

    // C': (u64 where self <= 4096) -> (u64 where self <= 1024), tighter bounds.
    // Note: both input edge (1024 <: 4096) and output edge (1024 <: 4096) share the exact same
    // content-addressed edge_digest_blake3, proving content-addressed deduplication!
    let in_c_prime =
        parse_canonical_refined_type(RefinePrimType::U64, "self <= 4096").expect("in_c'");
    let out_c_prime =
        parse_canonical_refined_type(RefinePrimType::U64, "self <= 1024").expect("out_c'");
    let new_callee = RefinementCalleeContract {
        param_types: vec![in_c_prime.clone()],
        return_type: out_c_prime.clone(),
        max_stack_bytes: 128,
        max_insn_bound: 300,
    };

    // Also prove a distinct second edge (`self <= 512 <: self <= 2048`) persists alongside it.
    let sub_512 = parse_canonical_refined_type(RefinePrimType::U64, "self <= 512").expect("512");
    let sup_2048 = parse_canonical_refined_type(RefinePrimType::U64, "self <= 2048").expect("2048");
    let distinct_edge = edge_store
        .prove_and_put_edge(&sub_512, &sup_2048)
        .expect("prove & persist 512 <: 2048");

    // 1. Prove & persist upgrade cert + constituent edges to disk.
    let cert = edge_store
        .prove_and_put_upgrade_cert(&old_callee, &new_callee)
        .expect("prove & persist C -> C'");
    assert_eq!(
        cert.input_edges()[0].edge_digest_blake3(),
        cert.output_edge().edge_digest_blake3(),
        "identical canonical subtyping edge must deduplicate by BLAKE3 digest"
    );

    // 2. Re-load entire catalog from disk (every edge & cert semantically re-verified!).
    let catalog = edge_store
        .load_verified_catalog()
        .expect("load verified catalog from disk");
    assert_eq!(catalog.upgrade_cert_count(), 1);
    assert_eq!(catalog.edge_count(), 2);
    assert!(catalog
        .get_edge_by_digest(&distinct_edge.edge_digest_blake3())
        .is_some());
    let authorized = catalog
        .authorize_zero_reproof_upgrade(&old_callee, &new_callee)
        .expect("reloaded catalog authorizes C -> C'");
    assert_eq!(authorized.certificate_blake3(), cert.certificate_blake3());

    // 3. Publish & fetch via DiskBlobStore (Iroh content-addressed blob replication path).
    let cert_blob_hash =
        DiskSubtypeEdgeStore::publish_upgrade_cert_to_blob_store(&mut blob_store, &cert)
            .expect("publish upgrade cert blob");
    let fetched_cert = DiskSubtypeEdgeStore::fetch_and_verify_upgrade_cert_from_blob_store(
        &blob_store,
        &cert_blob_hash,
    )
    .expect("fetch & verify upgrade cert blob");
    assert_eq!(fetched_cert.certificate_blake3(), cert.certificate_blake3());

    let in_edge = edge_store
        .prove_and_put_edge(&in_c, &in_c_prime)
        .expect("prove in_c <: in_c'");
    let edge_blob_hash =
        DiskSubtypeEdgeStore::publish_edge_to_blob_store(&mut blob_store, &in_edge)
            .expect("publish edge blob");
    let fetched_edge =
        DiskSubtypeEdgeStore::fetch_and_verify_edge_from_blob_store(&blob_store, &edge_blob_hash)
            .expect("fetch & verify edge blob");
    assert_eq!(fetched_edge.edge_digest_blake3(), in_edge.edge_digest_blake3());

    // 4. Negative control: weakened C'' returning `self <= 8192` rejected BEFORE touching disk!
    let out_weak =
        parse_canonical_refined_type(RefinePrimType::U64, "self <= 8192").expect("out_weak");
    let weak_callee = RefinementCalleeContract {
        param_types: vec![in_c_prime],
        return_type: out_weak,
        max_stack_bytes: 128,
        max_insn_bound: 300,
    };
    let err_weak = edge_store
        .prove_and_put_upgrade_cert(&old_callee, &weak_callee)
        .expect_err("weakened C'' MUST fail closed");
    assert_eq!(err_weak.code, E_NSTO_SUBTYPE_VARIANCE_VIOLATION);

    // 5. Negative control: hostile on-disk tamper of a persisted upgrade certificate fails closed!
    let cert_path = edge_store.upgrade_cert_path(&cert.certificate_blake3());
    let raw = fs::read(&cert_path).expect("read cert file");
    let mut wire: UntrustedNstoUpgradeCertWire = serde_json::from_slice(&raw).expect("parse wire");
    wire.new_callee.return_type.pred_expr = "(self <= 8192)".to_string();
    fs::write(&cert_path, serde_json::to_vec(&wire).expect("ser")).expect("overwrite tampered");

    let err_tamper = edge_store
        .get_verified_upgrade_cert(&cert.certificate_blake3())
        .expect_err("tampered on-disk upgrade cert MUST fail closed");
    assert_eq!(err_tamper.code, E_NSTO_SUBTYPE_DIGEST_MISMATCH);

    let err_catalog = edge_store
        .load_verified_catalog()
        .expect_err("catalog load MUST fail closed when any file on disk is tampered");
    assert_eq!(err_catalog.code, E_NSTO_SUBTYPE_DIGEST_MISMATCH);

    let _ = fs::remove_dir_all(&root);
}
