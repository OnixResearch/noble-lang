//! Wave D2 End-to-End Native `.npkg` v3 Crypto Ports, SQLite Delta Index, Verified Parsers &
//! Live `noble-execd` (`--require-con-ron`) Backstop Proof Suite:
//!
//! 1. `AdmittedNpkgHashKernel` (`impl HashKernelPort`) executing admitted native x86-64
//!    `noble_blake3_compress` across 0 B .. 10,000 B (single-block, multi-block, multi-chunk
//!    Merkle tree) with 100% bit-exact parity vs `RustHashKernel`.
//! 2. `AdmittedNpkgLmsVerifier` (`impl LmsVerifierPort`) executing admitted native x86-64
//!    `lms_ct_root_eq_exec` over real SP 800-208 1-level LMS (`H5`) and 2-level HSS (`H5xH5`)
//!    signatures + 1-bit tamper fail-closed rejections (`rc = -33`, zeroed auth token).
//! 3. `DogfoodSqliteDeltaIndex` executing admitted native x86-64 `sql_btree_search`,
//!    `sql_wal_checksum`, `sql_varint_decode`, `noble_http1_req_parse`, and `noble_dns_wire_parse`
//!    over 64 content-addressed `NLD1` records + WAL tamper detection + HTTP/1.1 smuggling (`-7`)
//!    + DNS compression self-loop (`-3`).
//! 4. Live `noble_execd::admit::verify_npkg_v3_bytes_for_daemon_with_con_ron` running the pinned
//!    Aeneas-verified `con-ron --verified --jobs=1` backstop on a real code-bound `.npkg` v3
//!    container alongside `AdmittedStoreWorldRuntime`.

#![cfg(all(feature = "std", unix, target_arch = "x86_64"))]

mod dogfood_harness;

use std::fs;
use std::sync::Arc;

use dogfood_harness::repo_root;
use noble_code_bind_fixture::CodeBindFixture;
use noble_execd::admit::verify_npkg_v3_bytes_for_daemon_with_con_ron;
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_verify_abi::{
    AdmittedNpkgHashKernel, AdmittedNpkgLmsVerifier, AdmittedStoreWorldRuntime,
    DogfoodSqliteDeltaIndex, E_SQLITE_WAL_CORRUPT,
};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth,
};
use noble_verify_core::ports::{HashKernelPort, LmsVerifierPort, RustHashKernel, RustLmsVerifier};
use noble_verify_core::pqc_lms::{
    shake256_32, HssPublicKey, HssSignature, LmsPublicKey, LmsSignature, LMOTS_P,
    LMOTS_SHAKE_N32_W8, LMS_MAX_LEAVES, LMS_SHAKE_M32_H5, LMS_TREE_HEIGHT,
};

fn build_and_admit_d2_npkg_v3(
    bundle_tag: &str,
    symbols: &[(&str, Vec<u8>)],
) -> AdmittedStoreWorldRuntime {
    dogfood_harness::build_and_admit_x86_npkg_v3("d2", bundle_tag, symbols)
}

// ---------------------------------------------------------------------------
// Deterministic Test SP 800-208 LMS (`H5`) + 2-Level HSS (`H5xH5`) Signer
// ---------------------------------------------------------------------------

const LMS_D_PBLC: [u8; 2] = [0x80, 0x80];
const LMS_D_MESG: [u8; 2] = [0x81, 0x81];
const LMS_D_LEAF: [u8; 2] = [0x82, 0x82];
const LMS_D_INTR: [u8; 2] = [0x83, 0x83];

struct TestLmsH5Signer {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl TestLmsH5Signer {
    fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(tmp);
        shake256_32(&buf)
    }

    fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..LMS_MAX_LEAVES {
            let q_be = q.to_be_bytes();
            let mut kc_buf = [0u8; 22 + LMOTS_P * 32];
            kc_buf[0..16].copy_from_slice(&tree_i);
            kc_buf[16..20].copy_from_slice(&q_be);
            kc_buf[20..22].copy_from_slice(&LMS_D_PBLC);
            for i in 0..LMOTS_P {
                let i_u16 = i as u16;
                let mut tmp = Self::ots_secret(&seed, &tree_i, q, i_u16);
                for j in 0..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i_u16, j, &tmp);
                }
                kc_buf[22 + i * 32..22 + (i + 1) * 32].copy_from_slice(&tmp);
            }
            let kc = shake256_32(&kc_buf);
            let node_idx = (LMS_MAX_LEAVES + q) as usize;
            let mut leaf_buf = [0u8; 54];
            leaf_buf[0..16].copy_from_slice(&tree_i);
            leaf_buf[16..20].copy_from_slice(&(node_idx as u32).to_be_bytes());
            leaf_buf[20..22].copy_from_slice(&LMS_D_LEAF);
            leaf_buf[22..54].copy_from_slice(&kc);
            nodes[node_idx] = shake256_32(&leaf_buf);
        }
        for r in (1..LMS_MAX_LEAVES as usize).rev() {
            let mut intr = [0u8; 86];
            intr[0..16].copy_from_slice(&tree_i);
            intr[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            intr[20..22].copy_from_slice(&LMS_D_INTR);
            intr[22..54].copy_from_slice(&nodes[2 * r]);
            intr[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&intr);
        }
        Self { tree_i, seed, nodes }
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut wire = [0u8; 56];
        wire[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        wire[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        wire[8..24].copy_from_slice(&self.tree_i);
        wire[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&wire).expect("valid test LMS pubkey")
    }

    fn sign(&self, q: u32, msg: &[u8]) -> LmsSignature {
        let q_be = q.to_be_bytes();
        let mut c_seed = [0u8; 52];
        c_seed[0..16].copy_from_slice(&self.tree_i);
        c_seed[16..20].copy_from_slice(&q_be);
        c_seed[20..52].copy_from_slice(&self.seed);
        let c = shake256_32(&c_seed);

        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&LMS_D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let q_with_cksm = noble_pcc_elf_core::pqc_lms_core::lmots_q_with_cksm(&q_hash);

        let mut wire = Vec::new();
        wire.extend_from_slice(&q_be);
        wire.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        wire.extend_from_slice(&c);
        for (i, &a) in q_with_cksm.iter().enumerate() {
            let i_u16 = i as u16;
            let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i_u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i_u16, j, &tmp);
            }
            wire.extend_from_slice(&tmp);
        }
        wire.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_num = (LMS_MAX_LEAVES + q) as usize;
        for _ in 0..LMS_TREE_HEIGHT {
            wire.extend_from_slice(&self.nodes[node_num ^ 1]);
            node_num >>= 1;
        }
        LmsSignature::from_bytes(&wire).expect("valid test LMS signature")
    }
}

// ---------------------------------------------------------------------------
// Test 1: Wave D2.1 — Live Admitted Native `.npkg` v3 Crypto Ports
// ---------------------------------------------------------------------------

#[test]
fn d2_native_blake3_and_lms_hss_crypto_ports_e2e() {
    let root = repo_root();
    let b3_src = fs::read_to_string(root.join("kernels/crypto/blake3_compress.nssa"))
        .expect("read blake3_compress");
    let lms_src = fs::read_to_string(root.join("kernels/crypto/lms_ct_root_eq.nssa"))
        .expect("read lms_ct_root_eq");

    let b3_art = compile_store_world_ssa_regalloc(&b3_src, None).expect("compile blake3");
    let lms_art = compile_store_world_ssa_regalloc(&lms_src, None).expect("compile lms_ct");

    let runtime = Arc::new(build_and_admit_d2_npkg_v3(
        "crypto",
        &[
            ("noble_blake3_compress", b3_art.text_bytes),
            ("lms_ct_root_eq_exec", lms_art.text_bytes),
        ],
    ));

    // 1. BLAKE3-256 bit-exact parity across empty, single-block, multi-block, and multi-chunk trees.
    let native_hash = AdmittedNpkgHashKernel::new(Arc::clone(&runtime)).expect("native hash port");
    let rust_hash = RustHashKernel::new();
    for len in [0usize, 1, 3, 63, 64, 65, 511, 1023, 1024, 1025, 2048, 4096, 8192, 10_000] {
        let input: Vec<u8> = (0..len)
            .map(|i| ((i.wrapping_mul(251)).wrapping_add(17) & 0xFF) as u8)
            .collect();
        let got = native_hash.blake3_256(&input);
        let expected = rust_hash.blake3_256(&input);
        assert_eq!(got, expected, "BLAKE3-256 native parity mismatch at len={len}");
    }

    // 2. SP 800-208 1-level LMS + 2-level HSS verification through admitted native `lms_ct_root_eq_exec`.
    let native_lms = AdmittedNpkgLmsVerifier::new(Arc::clone(&runtime)).expect("native lms port");
    let rust_lms = RustLmsVerifier::new();

    let parent = TestLmsH5Signer::from_seed([0x11; 16], [0x22; 32]);
    let child = TestLmsH5Signer::from_seed([0x33; 16], [0x44; 32]);
    let parent_pk = parent.public_key();
    let child_pk = child.public_key();

    let msg = b"noble-dogfood-d2-authenticated-payload";
    let lms_sig = child.sign(3, msg);
    assert!(rust_lms.verify_lms(&child_pk, msg, &lms_sig).is_ok());
    assert!(native_lms.verify_lms(&child_pk, msg, &lms_sig).is_ok());

    // Tampered message MUST fail closed with `E_LMS_ROOT_MISMATCH` via native rc=-33.
    let mut bad_msg = msg.to_vec();
    bad_msg[0] ^= 0x01;
    let err = native_lms
        .verify_lms(&child_pk, &bad_msg, &lms_sig)
        .expect_err("tampered LMS message must fail closed");
    assert_eq!(err.code, "E_LMS_ROOT_MISMATCH");

    // 2-level HSS (`L = 2`): parent signs child_pk, child signs msg.
    let mut hss_pk_wire = Vec::with_capacity(60);
    hss_pk_wire.extend_from_slice(&2u32.to_be_bytes());
    hss_pk_wire.extend_from_slice(&parent_pk.to_bytes());
    let hss_pk = HssPublicKey::from_bytes(&hss_pk_wire).expect("hss pk");

    let parent_sig = parent.sign(1, &child_pk.to_bytes());
    let hss_sig = HssSignature::from_parts(parent_sig, child_pk.clone(), lms_sig)
        .expect("build hss sig");
    assert!(rust_lms.verify_hss(&hss_pk, msg, &hss_sig).is_ok());
    assert!(native_lms.verify_hss(&hss_pk, msg, &hss_sig).is_ok());
    assert!(
        native_lms.verify_hss(&hss_pk, &bad_msg, &hss_sig).is_err(),
        "tampered HSS message must fail closed"
    );
}

// ---------------------------------------------------------------------------
// Test 2: Wave D2.2 — Native SQLite Delta Index + HTTP/1.1 & DNS Wire Parsers
// ---------------------------------------------------------------------------

#[test]
fn d2_native_sqlite_delta_index_and_verified_parsers_e2e() {
    let root = repo_root();
    let specs = [
        ("sql_btree_search", "kernels/sqlite/sql_btree_search.nssa"),
        ("sql_wal_checksum", "kernels/sqlite/sql_wal_checksum.nssa"),
        ("sql_varint_decode", "kernels/sqlite/sql_varint_decode.nssa"),
        ("noble_http1_req_parse", "kernels/parse/http1_req_parse.nssa"),
        ("noble_dns_wire_parse", "kernels/parse/dns_wire_parse.nssa"),
    ];
    let mut compiled = Vec::new();
    for (name, rel) in specs {
        let src = fs::read_to_string(root.join(rel)).expect("read d2 kernel");
        let art = compile_store_world_ssa_regalloc(&src, None).expect("compile d2 kernel");
        compiled.push((name, art.text_bytes));
    }

    let runtime = Arc::new(build_and_admit_d2_npkg_v3("sqlite_parsers", &compiled));
    let mut index = DogfoodSqliteDeltaIndex::new(Arc::clone(&runtime)).expect("init sqlite index");

    // 1. Insert 64 out-of-order content-addressed delta records (testing varint boundaries too).
    let special_lens = [0u64, 1, 127, 128, 16_383, 16_384, (1u64 << 56) - 1, u64::MAX];
    for i in 0..64u64 {
        let key = ((i.wrapping_mul(37)) ^ 0x5A) + 1000;
        let payload_blake3 = *blake3::hash(format!("nld1-delta-record-{key}").as_bytes()).as_bytes();
        let payload_len = special_lens[(i as usize) % special_lens.len()];
        index
            .insert_record(key, payload_blake3, payload_len)
            .expect("insert record via native btree+wal+varint");
    }
    assert_eq!(index.len(), 64);

    // 2. Native `sql_btree_search` lookup hits and misses.
    for i in 0..64u64 {
        let key = ((i.wrapping_mul(37)) ^ 0x5A) + 1000;
        let expected_hash = *blake3::hash(format!("nld1-delta-record-{key}").as_bytes()).as_bytes();
        let rec = index.lookup(key).expect("lookup").expect("record exists");
        assert_eq!(rec.key, key);
        assert_eq!(rec.payload_blake3, expected_hash);
    }
    assert!(index.lookup(42).expect("miss lookup").is_none());
    assert!(index.lookup(999_999).expect("miss high lookup").is_none());

    // 3. Native `sql_wal_checksum` full-log integrity + 1-bit tamper detection.
    let (s0, s1) = index.verify_wal_integrity().expect("clean WAL verifies");
    assert_eq!((s0, s1), index.wal_checksum());
    index.flip_wal_byte_for_tamper_test(13);
    let tamper_err = index
        .verify_wal_integrity()
        .expect_err("1-bit WAL flip must fail closed");
    assert_eq!(tamper_err.code, E_SQLITE_WAL_CORRUPT);

    // 4. Native `noble_http1_req_parse` on valid + hostile smuggling requests.
    let ok_http = b"GET /v1/deltas HTTP/1.1\r\nHost: noble.local\r\nContent-Length: 4\r\n\r\nPING";
    let v_ok = index.parse_http1_request_native(ok_http).expect("parse ok http");
    assert_eq!(v_ok.decision_code, 0);
    assert_eq!(v_ok.content_length_count, 1);
    assert_eq!(v_ok.transfer_encoding_count, 0);

    let smuggle_http = b"POST /admit HTTP/1.1\r\nHost: noble\r\nContent-Length: 5\r\nTransfer-Encoding: chunked\r\n\r\n";
    let v_smug = index.parse_http1_request_native(smuggle_http).expect("parse smuggle");
    assert_eq!(v_smug.decision_code, -7, "CL+TE smuggling must fail closed with -7");

    let bare_lf_http = b"GET / HTTP/1.1\nHost: noble\n\n";
    let v_lf = index.parse_http1_request_native(bare_lf_http).expect("parse bare lf");
    assert_eq!(v_lf.decision_code, -2, "bare LF must fail closed with -2");

    // 5. Native `noble_dns_wire_parse` on valid RFC 1035 packet + compression self-loop (-3).
    let valid_dns: &[u8] = &[
        0x12, 0x34, 0x01, 0x00, // ID, flags
        0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // QD=1, AN/NS/AR=0
        0x05, b'n', b'o', b'b', b'l', b'e', 0x03, b'd', b'e', b'v', 0x00, // noble.dev.
        0x00, 0x01, 0x00, 0x01, // QTYPE=A, QCLASS=IN
    ];
    let dns_ok = index.parse_dns_packet_native(valid_dns).expect("parse valid dns");
    assert_eq!(dns_ok.decision_code, 0);
    assert_eq!(dns_ok.qdcount, 1);

    let loop_dns: &[u8] = &[
        0x12, 0x34, 0x01, 0x00, // ID, flags
        0x00, 0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, // QD=1
        0xC0, 0x0C, // self-loop compression pointer to offset 12!
        0x00, 0x01, 0x00, 0x01,
    ];
    let dns_loop = index.parse_dns_packet_native(loop_dns).expect("parse loop dns");
    assert_eq!(dns_loop.decision_code, -3, "DNS self-loop must fail closed with -3");
}

// ---------------------------------------------------------------------------
// Test 3: Wave D2.3 — Live `noble-execd` (`--require-con-ron`) + Native Execution
// ---------------------------------------------------------------------------

#[test]
fn d2_live_execd_con_ron_backstop_with_native_runtime_e2e() {
    let fx = CodeBindFixture::get();
    let x86_code = noble_code_bind_fixture::X86_ZERO_RET_FORMS[0];
    let fat = fx.fat_npkg_v3(x86_code, "execd_zero_fn");

    let view = verify_npkg_v3_structural_bytes(&fat.bytes).expect("structural view");
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &fat.statements,
        symbol_bindings: &fat.bindings,
        limits: fx.limits,
    };

    // 1. Live daemon admission via `noble-execd` WITH pinned Aeneas `con-ron --verified --jobs=1`.
    let (daemon_adm, _payload) = verify_npkg_v3_bytes_for_daemon_with_con_ron(
        &fat.bytes,
        &auth,
        &policy,
        fx.base_ndjson.as_bytes(),
        None,
        60_000,
    )
    .expect("noble-execd con-ron backstop admission must succeed");
    assert!(daemon_adm.is_live_replayed());
    assert!(
        daemon_adm.is_independent_kernel_verified(),
        "con-ron --verified backstop must set independent_kernel_verified=true"
    );

    // 2. Seal & execute the exact same admitted container natively via `AdmittedStoreWorldRuntime`.
    let rt = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &fat.bytes,
        &auth,
        &policy,
        1024 * 1024,
    )
    .expect("admit and seal runtime");
    let b0 = [0u8; 8];
    let mut b1 = [0u8; 8];
    let rc = unsafe { rt.call_symbol_ro0("execd_zero_fn", &b0, &mut b1, 0, 0) }
        .expect("execute admitted zero_fn");
    assert_eq!(rc, 0);
}
