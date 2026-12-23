//! Wave D5 End-to-End Native `.npkg` v3 Dogfooding for 10 MORE Proved Fleet, Stdlib, Crypto &
//! Gatekeeper Kernels (expanding live OS-W^X native dogfooded kernels from 22 -> 32, reaching
//! 100% of `kernels/fleet/` (5/5) and 100% of `kernels/stdlib/` (4/4)!):
//!
//! Compiles all 10 pure `.nssa` kernels to real x86-64 machine code via `noble-lower`, packages
//! them into ONE real Lean 4.35 code-bound `.npkg` v3 container, admits + seals RX into
//! `AdmittedStoreWorldRuntime`, and executes every kernel natively with positive KATs, hostile
//! fail-closed negative controls, and 100% bit-exact parity against reference specs:
//!  1. `kernels/fleet/aspen_quorum_auth.nssa` (`aspen_quorum_auth`)
//!  2. `kernels/fleet/mantle_seal_verify.nssa` (`mantle_seal_verify`)
//!  3. `kernels/fleet/onixos_rescue_guard.nssa` (`onixos_rescue_guard`)
//!  4. `kernels/stdlib/sha256_compress.nssa` (`noble_stdlib_sha256_compress`)
//!  5. `kernels/stdlib/lz4_decompress.nssa` (`noble_stdlib_lz4_decompress`)
//!  6. `kernels/crypto/chacha20_block.nssa` (`rfc8439_chacha20_exec`)
//!  7. `kernels/crypto/poly1305_mac.nssa` (`rfc8439_poly1305_exec`)
//!  8. `kernels/crypto/rfc8439_ct_verify.nssa` (`rfc8439_ct_verify_exec`)
//!  9. `kernels/crypto/keccak_f1600.nssa` (`keccak_f1600_exec`)
//! 10. `kernels/gatekeeper/agent_eval_admit.nssa` (`agent_eval_admit`)

#![cfg(all(feature = "std", unix, target_arch = "x86_64"))]

mod dogfood_harness;

use std::fs;
use std::sync::Arc;

use dogfood_harness::{build_and_admit_x86_npkg_v3, repo_root};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_ssa_ast::parse_store_world_ssa;
use noble_tools::self_dogfood_gate::{
    eval_agent_eval_admit_raw, AgentEvalManifest, AgentEvalPolicy, AGENT_EVAL_FLAG_DRY_RUN,
    AGENT_EVAL_HEADER_BYTES, AGENT_EVAL_MAGIC, AGENT_EVAL_VERSION,
};
use noble_verify_abi::AdmittedFleetCryptoRuntime;
use noble_verify_core::pqc_lms::{
    keccak_f1600 as ref_keccak_f1600, sha3_384 as ref_sha3_384, sha3_512 as ref_sha3_512,
    shake256 as ref_shake256,
};

fn put_u64_le(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn hex_decode(hex: &str) -> Vec<u8> {
    let clean: String = hex.chars().filter(|c| !c.is_whitespace()).collect();
    assert_eq!(clean.len() % 2, 0, "even hex len");
    (0..clean.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&clean[i..i + 2], 16).expect("hex byte"))
        .collect()
}

fn build_valid_aspen_quorum_req() -> [u8; 128] {
    let mut req = [0u8; 128];
    put_u64_le(&mut req, 0, 2); // action_tier = ROOT_CRITICAL
    put_u64_le(&mut req, 8, 1_700_000_000); // now_epoch_secs
    put_u64_le(&mut req, 16, 1_700_001_800); // expires_at_secs (+1800s)
    put_u64_le(&mut req, 24, 1_800); // requested_ttl_secs
    put_u64_le(&mut req, 32, 900); // approved_ttl_secs
    put_u64_le(&mut req, 40, 3_600); // max_ttl_secs
    put_u64_le(&mut req, 48, 42); // nonce_seq
    put_u64_le(&mut req, 56, 41); // last_seen_nonce
    put_u64_le(&mut req, 64, 0xA5A5_0000_0000_0003); // expected_host_tag
    put_u64_le(&mut req, 72, 0xA5A5_0000_0000_0003); // signed_host_tag
    put_u64_le(&mut req, 80, 2); // sig_count = 2
    // slot 0: shard=0 (iPhone_SE), verified=1
    put_u64_le(&mut req, 88, (1u64 << 32) | 0u64);
    // slot 1: shard=2 (YubiKey_FIDO2), verified=1
    put_u64_le(&mut req, 96, (1u64 << 32) | 2u64);
    put_u64_le(&mut req, 120, 0); // reserved_zero
    req
}

fn build_valid_mantle_seal_req(symlink: &[u8]) -> [u8; 512] {
    let mut req = [0u8; 512];
    put_u64_le(&mut req, 0, 101); // builder_a_id
    put_u64_le(&mut req, 8, 202); // builder_b_id (!= a)
    let nar = *blake3::hash(b"mantle-double-build-closure-v1").as_bytes();
    req[16..48].copy_from_slice(&nar);
    req[48..80].copy_from_slice(&nar);
    put_u64_le(&mut req, 80, 1); // uki_pcr_verified
    put_u64_le(&mut req, 88, 0); // closure_has_nix_binary = 0
    put_u64_le(&mut req, 96, symlink.len() as u64);
    put_u64_le(&mut req, 104, 1); // sig_verified
    put_u64_le(&mut req, 112, 0); // reserved_zero[0]
    put_u64_le(&mut req, 120, 0); // reserved_zero[1]
    req[128..128 + symlink.len()].copy_from_slice(symlink);
    req
}

fn build_valid_rescue_guard_req(kind: u64, watchdog: u64) -> [u8; 64] {
    let mut req = [0u8; 64];
    put_u64_le(&mut req, 0, kind);
    put_u64_le(&mut req, 8, 0x3F); // all 6 mandatory protected bits
    put_u64_le(&mut req, 16, 0x100); // disjoint target_disable_mask
    put_u64_le(&mut req, 24, 3); // remaining_rescue_channels >= 2
    put_u64_le(&mut req, 32, 0); // gc_targets_blessed_or_current == 0
    put_u64_le(&mut req, 40, watchdog);
    put_u64_le(&mut req, 48, 1); // iphone_se_quorum_preserved
    put_u64_le(&mut req, 56, 0); // reserved_zero
    req
}

#[test]
fn d5_ten_proved_fleet_stdlib_crypto_gatekeeper_kernels_native_npkg_v3_e2e() {
    let root = repo_root();
    let specs = [
        ("aspen_quorum_auth", "kernels/fleet/aspen_quorum_auth.nssa"),
        ("mantle_seal_verify", "kernels/fleet/mantle_seal_verify.nssa"),
        ("onixos_rescue_guard", "kernels/fleet/onixos_rescue_guard.nssa"),
        ("noble_stdlib_sha256_compress", "kernels/stdlib/sha256_compress.nssa"),
        ("noble_stdlib_lz4_decompress", "kernels/stdlib/lz4_decompress.nssa"),
        ("rfc8439_chacha20_exec", "kernels/crypto/chacha20_block.nssa"),
        ("rfc8439_poly1305_exec", "kernels/crypto/poly1305_mac.nssa"),
        ("rfc8439_ct_verify_exec", "kernels/crypto/rfc8439_ct_verify.nssa"),
        ("keccak_f1600_exec", "kernels/crypto/keccak_f1600.nssa"),
        ("agent_eval_admit", "kernels/gatekeeper/agent_eval_admit.nssa"),
    ];

    let mut compiled = Vec::with_capacity(specs.len());
    for (sym, rel) in specs {
        let src = fs::read_to_string(root.join(rel))
            .unwrap_or_else(|e| panic!("read {rel}: {e}"));
        let art = compile_store_world_ssa_regalloc(&src, None)
            .unwrap_or_else(|e| panic!("compile {rel}: {e}"));
        assert!(
            !art.text_bytes.is_empty(),
            "compiled {sym} from {rel} must be non-empty"
        );
        compiled.push((sym, art.text_bytes));
    }

    let rt = Arc::new(build_and_admit_x86_npkg_v3(
        "d5",
        "fleet_crypto_gatekeeper_10",
        &compiled,
    ));
    assert_eq!(rt.replayed_symbol_count(), 10);
    let d5 = AdmittedFleetCryptoRuntime::new(rt).expect("construct AdmittedFleetCryptoRuntime");

    // -----------------------------------------------------------------------
    // 1. `aspen_quorum_auth` — 2-of-4 HW threshold quorum + non-escalation
    // -----------------------------------------------------------------------
    let valid_quorum = build_valid_aspen_quorum_req();
    let qa = d5.aspen_quorum_auth(&valid_quorum, 128, 0).expect("valid quorum");
    assert_eq!(qa.rc, 0);
    assert_eq!(qa.decision_code, 0);
    assert_eq!(qa.field1, 0b0101, "shards 0 and 2 mask");
    assert_eq!(qa.field2, 2, "distinct_count");
    assert_eq!(qa.field3, 900, "approved_ttl_secs");

    assert_eq!(d5.aspen_quorum_auth(&valid_quorum, 64, 0).unwrap().rc, -1, "E_BAD_LEN");
    let mut replay_q = valid_quorum;
    put_u64_le(&mut replay_q, 48, 41); // nonce == last_seen
    assert_eq!(d5.aspen_quorum_auth(&replay_q, 128, 0).unwrap().rc, -5, "E_REPLAY_NONCE");
    let mut bad_host = valid_quorum;
    put_u64_le(&mut bad_host, 72, 0xDEAD);
    assert_eq!(d5.aspen_quorum_auth(&bad_host, 128, 0).unwrap().rc, -6, "E_HOST_MISMATCH");
    let mut unverified_sig = valid_quorum;
    put_u64_le(&mut unverified_sig, 96, 2u64); // verified bit = 0
    assert_eq!(d5.aspen_quorum_auth(&unverified_sig, 128, 0).unwrap().rc, -8, "E_UNVERIFIED_SIG");
    let mut dup_shard = valid_quorum;
    put_u64_le(&mut dup_shard, 96, (1u64 << 32) | 0u64); // duplicate shard 0
    assert_eq!(d5.aspen_quorum_auth(&dup_shard, 128, 0).unwrap().rc, -10, "E_DUPLICATE_SHARD");
    let mut no_iphone_t0 = valid_quorum;
    put_u64_le(&mut no_iphone_t0, 0, 0); // Tier 0 (CONTINUITY) requires iPhone SE
    put_u64_le(&mut no_iphone_t0, 88, (1u64 << 32) | 1u64); // MacPro + YubiKey, no iPhone SE
    assert_eq!(d5.aspen_quorum_auth(&no_iphone_t0, 128, 0).unwrap().rc, -11, "E_IPHONE_SE_REQUIRED");
    let mut bad_approver_t1 = valid_quorum;
    put_u64_le(&mut bad_approver_t1, 0, 1); // Tier 1 (LEASE_APPROVAL) requires iPhone or YubiKey
    put_u64_le(&mut bad_approver_t1, 80, 1);
    put_u64_le(&mut bad_approver_t1, 88, (1u64 << 32) | 1u64); // MacPro only
    put_u64_le(&mut bad_approver_t1, 96, 0);
    assert_eq!(d5.aspen_quorum_auth(&bad_approver_t1, 128, 0).unwrap().rc, -12, "E_APPROVER_NOT_AUTHORIZED");
    let mut single_t2 = valid_quorum;
    put_u64_le(&mut single_t2, 80, 1); // Tier 2 (ROOT_CRITICAL) requires >= 2 distinct shards
    put_u64_le(&mut single_t2, 96, 0);
    assert_eq!(d5.aspen_quorum_auth(&single_t2, 128, 0).unwrap().rc, -13, "E_QUORUM_NOT_MET");
    let mut dirty_rsv = valid_quorum;
    put_u64_le(&mut dirty_rsv, 120, 1);
    assert_eq!(d5.aspen_quorum_auth(&dirty_rsv, 128, 0).unwrap().rc, -14, "E_NONZERO_RESERVED");

    // -----------------------------------------------------------------------
    // 2. `mantle_seal_verify` — Double-build, Zero-Nix, `/dev/null` mask & symlink safety
    // -----------------------------------------------------------------------
    let m_devnull = build_valid_mantle_seal_req(b"/dev/null");
    let mv1 = d5.mantle_seal_verify(&m_devnull, 512, 0).expect("mantle /dev/null");
    assert_eq!(mv1.rc, 0);
    assert_eq!(mv1.field2, 1, "SYMLINK_CLASS_DEV_NULL_MASK");
    assert_eq!(mv1.field3, 3, "Zero-Nix + Double-Build enforced");

    let m_store = build_valid_mantle_seal_req(b"/nix/store/0123456789abcdef-noble");
    let mv2 = d5.mantle_seal_verify(&m_store, 512, 0).expect("mantle /nix/store");
    assert_eq!(mv2.rc, 0);
    assert_eq!(mv2.field2, 2, "SYMLINK_CLASS_NIX_STORE");

    assert_eq!(d5.mantle_seal_verify(&m_devnull, 511, 0).unwrap().rc, -1, "E_BAD_LEN");
    let mut m_single = m_devnull;
    put_u64_le(&mut m_single, 8, 101); // builder_b == builder_a
    assert_eq!(d5.mantle_seal_verify(&m_single, 512, 0).unwrap().rc, -2, "E_SINGLE_BUILDER");
    let mut m_diff = m_devnull;
    m_diff[48] ^= 0x01; // 1-bit flip in nar_blake3_b
    assert_eq!(d5.mantle_seal_verify(&m_diff, 512, 0).unwrap().rc, -3, "E_DOUBLE_BUILD_MISMATCH");
    let mut m_no_uki = m_devnull;
    put_u64_le(&mut m_no_uki, 80, 0);
    assert_eq!(d5.mantle_seal_verify(&m_no_uki, 512, 0).unwrap().rc, -4, "E_UKI_ATTEST_MISSING");
    let mut m_nix = m_devnull;
    put_u64_le(&mut m_nix, 88, 1);
    assert_eq!(d5.mantle_seal_verify(&m_nix, 512, 0).unwrap().rc, -5, "E_ZERO_NIX_VIOLATION");
    let m_trav = build_valid_mantle_seal_req(b"/nix/store/../etc/shadow");
    assert_eq!(d5.mantle_seal_verify(&m_trav, 512, 0).unwrap().rc, -10, "E_PATH_TRAVERSAL");
    let m_esc = build_valid_mantle_seal_req(b"/etc/passwd");
    assert_eq!(d5.mantle_seal_verify(&m_esc, 512, 0).unwrap().rc, -11, "E_SYMLINK_ESCAPE");
    assert_eq!(d5.mantle_seal_verify(&m_devnull, 512, 4).unwrap().rc, -12, "E_BAD_FLAGS");

    // -----------------------------------------------------------------------
    // 3. `onixos_rescue_guard` — 4 OnixOS Anti-Lockout Safety Laws
    // -----------------------------------------------------------------------
    let rg_deploy = build_valid_rescue_guard_req(1, 1);
    let rg1 = d5.onixos_rescue_guard(&rg_deploy, 64, 0).expect("valid deploy");
    assert_eq!(rg1.rc, 0);
    assert_eq!(rg1.field2, 3);
    assert_eq!(rg1.field3, 1);

    let rg_gc = build_valid_rescue_guard_req(3, 0); // GC_PLAN allows watchdog=0
    assert_eq!(d5.onixos_rescue_guard(&rg_gc, 64, 0).unwrap().rc, 0);

    assert_eq!(d5.onixos_rescue_guard(&rg_deploy, 63, 0).unwrap().rc, -1, "E_BAD_LEN");
    let mut rg_weak = rg_deploy;
    put_u64_le(&mut rg_weak, 8, 0x1F); // dropped bit 5 offline-fido2-slot
    assert_eq!(d5.onixos_rescue_guard(&rg_weak, 64, 0).unwrap().rc, -2, "E_ALLOWLIST_WEAKENED");
    let mut rg_sshd = rg_deploy;
    put_u64_le(&mut rg_sshd, 16, 1); // targets sshd
    assert_eq!(d5.onixos_rescue_guard(&rg_sshd, 64, 0).unwrap().rc, -3, "E_PROTECTED_RESCUE_TARGETED");
    let mut rg_ch = rg_deploy;
    put_u64_le(&mut rg_ch, 24, 1); // < 2 channels
    assert_eq!(d5.onixos_rescue_guard(&rg_ch, 64, 0).unwrap().rc, -4, "E_INSUFFICIENT_RESCUE_CHANNELS");
    let mut rg_gcp = rg_deploy;
    put_u64_le(&mut rg_gcp, 32, 1);
    assert_eq!(d5.onixos_rescue_guard(&rg_gcp, 64, 0).unwrap().rc, -5, "E_GC_PROTECTED_GEN");
    let mut rg_nowd = rg_deploy;
    put_u64_le(&mut rg_nowd, 40, 0);
    assert_eq!(d5.onixos_rescue_guard(&rg_nowd, 64, 0).unwrap().rc, -6, "E_NO_ROLLBACK_WATCHDOG");
    let mut rg_noq = rg_deploy;
    put_u64_le(&mut rg_noq, 48, 0);
    assert_eq!(d5.onixos_rescue_guard(&rg_noq, 64, 0).unwrap().rc, -7, "E_QUORUM_LOCKOUT");
    assert_eq!(d5.onixos_rescue_guard(&rg_deploy, 64, 1).unwrap().rc, -8, "E_NONZERO_RESERVED");

    // -----------------------------------------------------------------------
    // 4. `noble_stdlib_sha256_compress` — FIPS 180-4 SHA-256 KATs + fail-closed checks
    // -----------------------------------------------------------------------
    let sha_empty = d5.sha256_digest(b"").expect("sha256 empty");
    assert_eq!(
        sha_empty.as_slice(),
        hex_decode("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855").as_slice()
    );
    let sha_abc = d5.sha256_digest(b"abc").expect("sha256 abc");
    assert_eq!(
        sha_abc.as_slice(),
        hex_decode("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad").as_slice()
    );
    let sha_2blk = d5
        .sha256_digest(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
        .expect("sha256 2-block");
    assert_eq!(
        sha_2blk.as_slice(),
        hex_decode("248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1").as_slice()
    );
    let mut state_keep = sha_abc;
    assert_eq!(d5.sha256_compress_blocks_raw(&mut state_keep, &[], 99, 0).unwrap(), -44);
    assert_eq!(d5.sha256_compress_blocks_raw(&mut state_keep, &[], 1, 1025).unwrap(), -1);
    assert_eq!(state_keep, sha_abc, "fail-closed SHA-256 must not mutate state");

    // -----------------------------------------------------------------------
    // 5. `noble_stdlib_lz4_decompress` — Literals, overlapping RLE, 8B match + negatives
    // -----------------------------------------------------------------------
    let lz4_lit = [0x50u8, b'h', b'e', b'l', b'l', b'o'];
    let (rc_lit, out_lit) = d5.lz4_decompress_raw(&lz4_lit, 64, lz4_lit.len() as i64).unwrap();
    assert_eq!(rc_lit, 5);
    assert_eq!(out_lit, b"hello");

    // Overlapping RLE match: "A" + match(offset=1, len=10) -> "AAAAAAAAAAA" (11 B)
    let lz4_rle = [0x16u8, b'A', 0x01, 0x00];
    let (rc_rle, out_rle) = d5.lz4_decompress_raw(&lz4_rle, 64, lz4_rle.len() as i64).unwrap();
    assert_eq!(rc_rle, 11);
    assert_eq!(out_rle, b"AAAAAAAAAAA");

    // Fast 8-byte non-overlapping match: "ABCDEFGH" + match(offset=8, len=8)
    let lz4_8b = [0x84u8, b'A', b'B', b'C', b'D', b'E', b'F', b'G', b'H', 0x08, 0x00];
    let (rc_8b, out_8b) = d5.lz4_decompress_raw(&lz4_8b, 64, lz4_8b.len() as i64).unwrap();
    assert_eq!(rc_8b, 16);
    assert_eq!(out_8b, b"ABCDEFGHABCDEFGH");

    assert_eq!(d5.lz4_decompress_raw(&lz4_lit, 70_000, lz4_lit.len() as i64).unwrap().0, -1);
    assert_eq!(d5.lz4_decompress_raw(&[0x10, b'A', 0x00, 0x00], 64, 4).unwrap().0, -2, "zero offset");
    assert_eq!(d5.lz4_decompress_raw(&[0x10, b'A', 0x05, 0x00], 64, 4).unwrap().0, -3, "OOB offset");
    assert_eq!(d5.lz4_decompress_raw(&lz4_lit, 3, lz4_lit.len() as i64).unwrap().0, -4, "dst overflow");
    assert_eq!(d5.lz4_decompress_raw(&[0x50, b'h', b'e'], 64, 3).unwrap().0, -5, "truncated src");

    // -----------------------------------------------------------------------
    // 6. `rfc8439_chacha20_exec` — RFC 8439 §2.3.2 block & §2.4.2 Sunscreen KAT
    // -----------------------------------------------------------------------
    let cc_key: [u8; 32] = (0u8..32u8).collect::<Vec<u8>>().try_into().unwrap();
    let cc_nonce_232: [u8; 12] = [0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00];
    let cc_blk = d5.chacha20_block(&cc_key, &cc_nonce_232, 1).expect("RFC 8439 §2.3.2");
    let expected_cc_blk = hex_decode(
        "10f1e7e4d13b5915500fdd1fa32071c4\
         c7d1f4c733c068030422aa9ac3d46c4e\
         d2826446079faa0914c2d705d98b02a2\
         b5129cd1de164eb9cbd083e8a2503c4e",
    );
    assert_eq!(cc_blk.as_slice(), expected_cc_blk.as_slice());

    let cc_nonce_242: [u8; 12] = [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00];
    let sunscreen = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let expected_ct = hex_decode(
        "6e2e359a2568f98041ba0728dd0d6981\
         e97e7aec1d4360c20a27afccfd9fae0b\
         f91b65c5524733ab8f593dabcd62b357\
         1639d624e65152ab8f530c359f0861d8\
         07ca0dbf500d6a6156a38e088a22b65e\
         52bc514d16ccf806818ce91ab7793736\
         5af90bbf74a35be6b40b8eedf2785e42\
         874d",
    );
    let ct = d5.chacha20_xor(&cc_key, &cc_nonce_242, 1, sunscreen).expect("RFC 8439 §2.4.2 enc");
    assert_eq!(ct, expected_ct);
    let pt_back = d5.chacha20_xor(&cc_key, &cc_nonce_242, 1, &ct).expect("RFC 8439 §2.4.2 dec");
    assert_eq!(pt_back, sunscreen);
    assert_eq!(d5.chacha20_raw_rc(99, 0).unwrap(), -44);
    assert_eq!(d5.chacha20_raw_rc(2, 1025).unwrap(), -1);

    // -----------------------------------------------------------------------
    // 7. `rfc8439_poly1305_exec` — RFC 8439 §2.5.2 exact 16-byte MAC KAT + CT verify
    // -----------------------------------------------------------------------
    let poly_key: [u8; 32] = hex_decode(
        "85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b",
    )
    .try_into()
    .unwrap();
    let poly_msg = b"Cryptographic Forum Research Group";
    let expected_tag: [u8; 16] = hex_decode("a8061dc1305136c6c22b8baf0c0127a9")
        .try_into()
        .unwrap();
    let got_tag = d5.poly1305_mac(&poly_key, poly_msg).expect("RFC 8439 §2.5.2 MAC");
    assert_eq!(got_tag, expected_tag);
    assert_eq!(d5.poly1305_verify(&poly_key, poly_msg, &expected_tag).unwrap(), 0);
    let mut bad_tag = expected_tag;
    bad_tag[15] ^= 0x01;
    assert_eq!(d5.poly1305_verify(&poly_key, poly_msg, &bad_tag).unwrap(), -33);

    // -----------------------------------------------------------------------
    // 8. `rfc8439_ct_verify_exec` — Match preserves output; every 1-bit flip zeroes output
    // -----------------------------------------------------------------------
    let mut pt_ok = *b"NOBLE_SECRET_016";
    assert_eq!(d5.rfc8439_ct_verify(&expected_tag, &expected_tag, &mut pt_ok).unwrap(), 0);
    assert_eq!(&pt_ok, b"NOBLE_SECRET_016");
    for byte_idx in 0..16usize {
        let mut flipped = expected_tag;
        flipped[byte_idx] ^= 1 << (byte_idx % 8);
        let mut out_blk = *b"MUST_BE_ZEROED!!";
        assert_eq!(
            d5.rfc8439_ct_verify(&flipped, &expected_tag, &mut out_blk).unwrap(),
            -33,
            "1-bit flip at byte {byte_idx} must reject"
        );
        assert_eq!(out_blk, [0u8; 16], "fail-closed must zero output block");
    }

    // -----------------------------------------------------------------------
    // 9. `keccak_f1600_exec` — 100% parity vs Verus-backed `noble_verify_core::pqc_lms`
    // -----------------------------------------------------------------------
    let mut st_in = [0u8; 200];
    for (i, b) in st_in.iter_mut().enumerate() {
        *b = ((i * 73 + 19) & 0xFF) as u8;
    }
    let got_perm = d5.keccak_f1600_permute(&st_in).expect("keccak permute");
    let mut ref_lanes = [0u64; 25];
    for i in 0..25 {
        ref_lanes[i] = u64::from_le_bytes(st_in[i * 8..i * 8 + 8].try_into().unwrap());
    }
    ref_keccak_f1600(&mut ref_lanes);
    let mut ref_perm = [0u8; 200];
    for i in 0..25 {
        ref_perm[i * 8..i * 8 + 8].copy_from_slice(&ref_lanes[i].to_le_bytes());
    }
    assert_eq!(got_perm, ref_perm, "Keccak-f[1600] 24-round parity");

    let long_msg: Vec<u8> = (0..300usize).map(|i| ((i * 29 + 7) & 0xFF) as u8).collect();
    for msg in [b"".as_slice(), b"abc".as_slice(), long_msg.as_slice()] {
        assert_eq!(d5.sha3_384(msg).unwrap(), ref_sha3_384(msg), "SHA3-384 parity len={}", msg.len());
        assert_eq!(d5.sha3_512(msg).unwrap(), ref_sha3_512(msg), "SHA3-512 parity len={}", msg.len());
        let mut ref_xof = vec![0u8; 96];
        ref_shake256(msg, &mut ref_xof);
        assert_eq!(d5.shake256(msg, 96).unwrap(), ref_xof, "SHAKE256 parity len={}", msg.len());
    }

    // -----------------------------------------------------------------------
    // 10. `agent_eval_admit` — 100% parity vs `noble_tools::self_dogfood_gate::eval_agent_eval_admit_raw`
    // -----------------------------------------------------------------------
    let admit_src = fs::read_to_string(root.join("kernels/gatekeeper/agent_eval_admit.nssa"))
        .expect("read agent_eval_admit.nssa");
    let admit_prog = parse_store_world_ssa(&admit_src).expect("parse agent_eval_admit.nssa");
    let art_digest = *blake3::hash(b"wave-d5-admitted-artifact").as_bytes();

    let base_manifest = AgentEvalManifest {
        magic: AGENT_EVAL_MAGIC,
        version: AGENT_EVAL_VERSION,
        header_bytes: AGENT_EVAL_HEADER_BYTES as u32,
        declared_total_len: AGENT_EVAL_HEADER_BYTES as u64 + 16,
        reserved_zero_0: 0,
        artifact_blake3: art_digest,
        req_rights: 0b0101,
        req_stack_bytes: 4096,
        req_mem_bytes: 65_536,
        req_fuel: 100_000,
        required_isa: 0b0011,
        nonce: 10,
        trailer_len: 16,
        reserved_zero_1: 0,
        trailer: b"wave-d5-trailer!".to_vec(),
    };
    let base_policy = AgentEvalPolicy {
        expected_blake3: art_digest,
        grant_rights: 0b1111,
        max_stack_bytes: 16_384,
        max_mem_bytes: 1_048_576,
        max_fuel: 1_000_000,
        host_isa_mask: 0b0111,
        policy_max_manifest_bytes: 4096,
        reserved_policy_flags: 0,
        last_seen_nonce: 9,
    };

    let cases: Vec<(&str, AgentEvalManifest, u64, i64)> = vec![
        ("valid_allow", base_manifest.clone(), 0, 0),
        ("valid_dry_run", base_manifest.clone(), AGENT_EVAL_FLAG_DRY_RUN, 0),
        (
            "bad_magic",
            {
                let mut m = base_manifest.clone();
                m.magic ^= 1;
                m
            },
            0,
            -3,
        ),
        (
            "digest_mismatch",
            {
                let mut m = base_manifest.clone();
                m.artifact_blake3[0] ^= 0x80;
                m
            },
            0,
            -6,
        ),
        (
            "cap_escalation",
            {
                let mut m = base_manifest.clone();
                m.req_rights = 0b10000;
                m
            },
            0,
            -7,
        ),
        (
            "stack_exceeded",
            {
                let mut m = base_manifest.clone();
                m.req_stack_bytes = 32_768;
                m
            },
            0,
            -8,
        ),
        (
            "mem_exceeded",
            {
                let mut m = base_manifest.clone();
                m.req_mem_bytes = 2_000_000;
                m
            },
            0,
            -9,
        ),
        (
            "fuel_exceeded",
            {
                let mut m = base_manifest.clone();
                m.req_fuel = 2_000_000;
                m
            },
            0,
            -10,
        ),
        (
            "isa_mismatch",
            {
                let mut m = base_manifest.clone();
                m.required_isa = 0b1000;
                m
            },
            0,
            -11,
        ),
        (
            "replay_nonce",
            {
                let mut m = base_manifest.clone();
                m.nonce = 9;
                m
            },
            0,
            -12,
        ),
        ("bad_flags", base_manifest.clone(), 2, -13),
    ];

    for (label, manifest, flags, want_rc) in cases {
        let wire = manifest.encode();
        let mut ref_pol = base_policy.clone();
        let ref_dec = eval_agent_eval_admit_raw(
            &admit_prog,
            &wire,
            wire.len() as u64,
            &mut ref_pol,
            flags,
        )
        .unwrap_or_else(|e| panic!("ref eval {label}: {e}"));

        let mut nat_pol_buf: [u8; 128] = base_policy.encode().try_into().unwrap();
        let nat_dec = d5
            .agent_eval_admit(&wire, wire.len() as i64, &mut nat_pol_buf, flags as i64)
            .unwrap_or_else(|e| panic!("native eval {label}: {e}"));

        assert_eq!(nat_dec.decision, want_rc, "{label}: native decision");
        assert_eq!(nat_dec.decision, nat_dec.audit_decision, "{label}: audit decision");
        assert_eq!(nat_dec.decision, ref_dec.decision, "{label}: parity decision");
        assert_eq!(nat_dec.failed_check_mask, ref_dec.failed_check_mask, "{label}: parity fail_mask");
        assert_eq!(nat_dec.effective_rights, ref_dec.effective_rights, "{label}: parity rights");
        assert_eq!(nat_dec.accepted_nonce, ref_dec.accepted_nonce, "{label}: parity accepted_nonce");
        assert_eq!(
            nat_dec.updated_last_seen_nonce, ref_dec.updated_last_seen_nonce,
            "{label}: parity updated_last_seen_nonce"
        );
    }
}
