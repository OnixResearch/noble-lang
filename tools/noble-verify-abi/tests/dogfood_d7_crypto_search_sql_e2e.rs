//! Wave D7 End-to-End Native `.npkg` v3 Dogfooding for 11 Brand-New Proved Crypto, Search &
//! SQLite Kernels — Completing **100% (`21/21`) of `kernels/crypto/`** and **100% (`3/3`) of
//! `kernels/search/`** (expanding distinct live OS-W^X native `.nssa` kernels from 42 -> 53!):
//!
//!  1. `kernels/crypto/lms_verify.nssa` (`lms_verify_exec`)
//!  2. `kernels/crypto/mlkem1024_poly.nssa` (`mlkem1024_poly_exec`)
//!  3. `kernels/crypto/mlkem1024_ntt_fast.nssa` (`mlkem1024_ntt_fast_exec`)
//!  4. `kernels/crypto/mlkem1024_acvp_codec.nssa` (`mlkem1024_acvp_codec_exec`)
//!  5. `kernels/crypto/ml_dsa87_poly.nssa` (`ml_dsa87_poly_exec`)
//!  6. `kernels/crypto/ml_dsa87_ntt_fast.nssa` (`ml_dsa87_ntt_fast_exec`)
//!  7. `kernels/crypto/mldsa87_acvp_codec.nssa` (`mldsa87_acvp_codec_exec`)
//!  8. `kernels/crypto/pq_tls13_record_handshake.nssa` (`pq_tls13_record_exec`)
//!  9. `kernels/search/levenshtein_scalar.nssa` (`noble_levenshtein_scalar`)
//! 10. `kernels/search/levenshtein.nssa` (`noble_levenshtein`)
//! 11. `kernels/sqlite/sql_filter_agg.nssa` (`sql_filter_agg`)

#![cfg(all(feature = "std", unix, target_arch = "x86_64"))]

mod dogfood_harness;

use std::fs;
use std::sync::Arc;

use dogfood_harness::{build_and_admit_x86_npkg_v3, repo_root};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_verify_abi::AdmittedCryptoCompleteRuntime;
use noble_verify_core::pqc_lms::{
    shake256_32, verify_lms_signature, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8,
    LMS_SHAKE_M32_H5,
};

fn put_u16_le(buf: &mut [u8], off: usize, v: u16) {
    buf[off..off + 2].copy_from_slice(&v.to_le_bytes());
}

fn get_u16_le(buf: &[u8], off: usize) -> u16 {
    u16::from_le_bytes(buf[off..off + 2].try_into().unwrap())
}

fn put_u32_le(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn get_u32_le(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(buf[off..off + 4].try_into().unwrap())
}

/// Deterministic SP 800-208 `LMS_SHAKE_M32_H5` / `LMOTS_SHAKE_N32_W8` signer for KAT parity.
struct TestLmsH5 {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl TestLmsH5 {
    fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xFF;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn chain_step(tree_i: &[u8; 16], q: u32, i: u16, j: u8, x: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(x);
        shake256_32(&buf)
    }

    fn lmots_pub(seed: &[u8; 32], tree_i: &[u8; 16], q: u32) -> [u8; 32] {
        let mut buf = Vec::with_capacity(22 + LMOTS_P * 32);
        buf.extend_from_slice(tree_i);
        buf.extend_from_slice(&q.to_be_bytes());
        buf.extend_from_slice(&[0x80, 0x80]); // D_PBLC
        for i in 0..LMOTS_P {
            let mut tmp = Self::ots_secret(seed, tree_i, q, i as u16);
            for j in 0u8..255 {
                tmp = Self::chain_step(tree_i, q, i as u16, j, &tmp);
            }
            buf.extend_from_slice(&tmp);
        }
        shake256_32(&buf)
    }

    fn new(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0..32u32 {
            let k = Self::lmots_pub(&seed, &tree_i, q);
            let r = 32 + q;
            let mut leaf = [0u8; 54];
            leaf[0..16].copy_from_slice(&tree_i);
            leaf[16..20].copy_from_slice(&r.to_be_bytes());
            leaf[20..22].copy_from_slice(&[0x82, 0x82]); // D_LEAF
            leaf[22..54].copy_from_slice(&k);
            nodes[r as usize] = shake256_32(&leaf);
        }
        for r in (1..32u32).rev() {
            let mut intr = [0u8; 86];
            intr[0..16].copy_from_slice(&tree_i);
            intr[16..20].copy_from_slice(&r.to_be_bytes());
            intr[20..22].copy_from_slice(&[0x83, 0x83]); // D_INTR
            intr[22..54].copy_from_slice(&nodes[(2 * r) as usize]);
            intr[54..86].copy_from_slice(&nodes[(2 * r + 1) as usize]);
            nodes[r as usize] = shake256_32(&intr);
        }
        Self { tree_i, seed, nodes }
    }

    fn pubkey_bytes(&self) -> [u8; 56] {
        let mut out = [0u8; 56];
        out[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        out[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        out[8..24].copy_from_slice(&self.tree_i);
        out[24..56].copy_from_slice(&self.nodes[1]);
        out
    }

    fn sign(&self, q: u32, msg: &[u8]) -> [u8; 1292] {
        let mut c_in = [0u8; 52];
        c_in[0..16].copy_from_slice(&self.tree_i);
        c_in[16..20].copy_from_slice(&q.to_be_bytes());
        c_in[20..52].copy_from_slice(&self.seed);
        let c = shake256_32(&c_in);

        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q.to_be_bytes());
        q_in.extend_from_slice(&[0x81, 0x81]); // D_MESG
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);

        let mut sum: u16 = 0;
        for &b in &q_hash {
            sum = sum.wrapping_add(255u16 - u16::from(b));
        }
        let mut q_cksm = [0u8; 34];
        q_cksm[0..32].copy_from_slice(&q_hash);
        q_cksm[32..34].copy_from_slice(&sum.to_be_bytes());

        let mut sig = [0u8; 1292];
        sig[0..4].copy_from_slice(&q.to_be_bytes());
        sig[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig[8..40].copy_from_slice(&c);
        for i in 0..LMOTS_P {
            let a = q_cksm[i];
            let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, q, i as u16, j, &tmp);
            }
            sig[40 + i * 32..40 + (i + 1) * 32].copy_from_slice(&tmp);
        }
        sig[1128..1132].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut node_num = 32 + q;
        for h in 0..5usize {
            let sib = node_num ^ 1;
            sig[1132 + h * 32..1132 + (h + 1) * 32].copy_from_slice(&self.nodes[sib as usize]);
            node_num >>= 1;
        }
        sig
    }
}

fn ref_levenshtein(a: &[u8], b: &[u8]) -> i64 {
    let mut prev: Vec<usize> = (0..=b.len()).collect();
    let mut cur = vec![0usize; b.len() + 1];
    for (i, &ca) in a.iter().enumerate() {
        cur[0] = i + 1;
        for (j, &cb) in b.iter().enumerate() {
            let cost = usize::from(ca != cb);
            cur[j + 1] = (prev[j + 1] + 1).min(cur[j] + 1).min(prev[j] + cost);
        }
        std::mem::swap(&mut prev, &mut cur);
    }
    prev[b.len()] as i64
}

#[test]
fn d7_eleven_crypto_search_sql_kernels_100pct_crypto_and_search_native_npkg_v3_e2e() {
    let root = repo_root();
    let specs = [
        ("lms_verify_exec", "kernels/crypto/lms_verify.nssa"),
        ("mlkem1024_poly_exec", "kernels/crypto/mlkem1024_poly.nssa"),
        ("mlkem1024_ntt_fast_exec", "kernels/crypto/mlkem1024_ntt_fast.nssa"),
        ("mlkem1024_acvp_codec_exec", "kernels/crypto/mlkem1024_acvp_codec.nssa"),
        ("ml_dsa87_poly_exec", "kernels/crypto/ml_dsa87_poly.nssa"),
        ("ml_dsa87_ntt_fast_exec", "kernels/crypto/ml_dsa87_ntt_fast.nssa"),
        ("mldsa87_acvp_codec_exec", "kernels/crypto/mldsa87_acvp_codec.nssa"),
        ("pq_tls13_record_exec", "kernels/crypto/pq_tls13_record_handshake.nssa"),
        ("noble_levenshtein_scalar", "kernels/search/levenshtein_scalar.nssa"),
        ("noble_levenshtein", "kernels/search/levenshtein.nssa"),
        ("sql_filter_agg", "kernels/sqlite/sql_filter_agg.nssa"),
    ];

    let mut compiled = Vec::with_capacity(specs.len());
    for (sym, rel) in specs {
        let src = fs::read_to_string(root.join(rel))
            .unwrap_or_else(|e| panic!("read {rel}: {e}"));
        let art = compile_store_world_ssa_regalloc(&src, None)
            .unwrap_or_else(|e| panic!("compile {rel}: {e}"));
        assert!(!art.text_bytes.is_empty(), "empty text for {sym}");
        compiled.push((sym, art.text_bytes));
    }

    let rt = Arc::new(build_and_admit_x86_npkg_v3(
        "d7",
        "crypto_complete_search_sql_11",
        &compiled,
    ));
    assert_eq!(rt.replayed_symbol_count(), 11);
    let d7 = AdmittedCryptoCompleteRuntime::new(rt).expect("construct AdmittedCryptoCompleteRuntime");

    // -----------------------------------------------------------------------
    // 1. Full SP 800-208 LMS Verifier (`lms_verify_exec`) + Verus core parity
    // -----------------------------------------------------------------------
    let signer = TestLmsH5::new(*b"NOBLE-D7-LMS-I01", *blake3::hash(b"wave-d7-lms-seed").as_bytes());
    let pub_bytes = signer.pubkey_bytes();
    let msg = b"Wave D7 native .npkg v3 SP 800-208 LMS verification message";
    let sig_bytes = signer.sign(7, msg);
    let parsed_pk = LmsPublicKey::from_bytes(&pub_bytes).expect("parse LMS pubkey");
    let parsed_sig = LmsSignature::from_bytes(&sig_bytes).expect("parse LMS sig");
    verify_lms_signature(&parsed_pk, &parsed_sig, msg).expect("Verus core LMS verify");
    assert_eq!(d7.lms_verify(&pub_bytes, &sig_bytes, msg, 1).unwrap(), 0, "native LMS valid");

    let mut bad_sig = sig_bytes;
    bad_sig[100] ^= 0x01;
    assert_eq!(d7.lms_verify(&pub_bytes, &bad_sig, msg, 1).unwrap(), -33, "1-bit sig tamper");
    let mut bad_msg = msg.to_vec();
    bad_msg[0] ^= 0x80;
    assert_eq!(d7.lms_verify(&pub_bytes, &sig_bytes, &bad_msg, 1).unwrap(), -33, "1-bit msg tamper");
    let mut bad_pk = pub_bytes;
    bad_pk[3] ^= 0x01;
    assert_eq!(d7.lms_verify(&bad_pk, &sig_bytes, msg, 1).unwrap(), -2, "bad pubkey typecode");
    let mut bad_q = sig_bytes;
    bad_q[0..4].copy_from_slice(&32u32.to_be_bytes());
    assert_eq!(d7.lms_verify(&pub_bytes, &bad_q, msg, 1).unwrap(), -4, "leaf q >= 32");
    assert_eq!(d7.lms_verify(&pub_bytes, &sig_bytes, msg, 99).unwrap(), -44, "bad op");

    // -----------------------------------------------------------------------
    // 2. FIPS 203 ML-KEM-1024 Polynomial Codec (`mlkem1024_poly_exec`)
    // -----------------------------------------------------------------------
    let mut kp_io = [0u8; 1024];
    for i in 0..256usize {
        put_u16_le(&mut kp_io, i * 2, ((i * 59 + 7) % 3329) as u16);
    }
    let kp_orig = kp_io[0..512].to_vec();
    assert_eq!(d7.mlkem1024_poly_op(&mut kp_io, 3, 0).unwrap(), 384, "ByteEncode_12");
    kp_io[0..512].fill(0);
    assert_eq!(d7.mlkem1024_poly_op(&mut kp_io, 4, 0).unwrap(), 0, "ByteDecode_12");
    assert_eq!(&kp_io[0..512], kp_orig.as_slice());
    // Inject invalid >= 3329 12-bit coeff (0xFFF = 4095) -> -22 + full zero scrub!
    kp_io[512] = 0xFF;
    kp_io[513] |= 0x0F;
    assert_eq!(d7.mlkem1024_poly_op(&mut kp_io, 4, 0).unwrap(), -22);
    assert!(kp_io[0..512].iter().all(|&b| b == 0), "invalid ByteDecode_12 must scrub");
    // Compress_1 / Decompress_1 roundtrip on {0, 1665}
    kp_io[0..512].fill(0);
    put_u16_le(&mut kp_io, 0, 0);
    put_u16_le(&mut kp_io, 2, 1665);
    assert_eq!(d7.mlkem1024_poly_op(&mut kp_io, 1, 1).unwrap(), 0);
    assert_eq!(get_u16_le(&kp_io, 0), 0);
    assert_eq!(get_u16_le(&kp_io, 2), 1);
    assert_eq!(d7.mlkem1024_poly_op(&mut kp_io, 2, 1).unwrap(), 0);
    assert_eq!(get_u16_le(&kp_io, 0), 0);
    assert_eq!(get_u16_le(&kp_io, 2), 1665);
    assert_eq!(d7.mlkem1024_poly_op(&mut kp_io, 1, 7).unwrap(), -1, "invalid d");
    // SamplePolyCBD_2
    for (i, b) in kp_io[512..640].iter_mut().enumerate() {
        *b = (i as u8).wrapping_mul(37).wrapping_add(11);
    }
    assert_eq!(d7.mlkem1024_poly_op(&mut kp_io, 5, 0).unwrap(), 0);
    for i in 0..256usize {
        let c = get_u16_le(&kp_io, i * 2);
        assert!(matches!(c, 0 | 1 | 2 | 3327 | 3328), "CBD_2 coeff[{i}]={c}");
    }

    // -----------------------------------------------------------------------
    // 3. FIPS 203 ML-KEM-1024 Fast Cached-Zeta NTT (`mlkem1024_ntt_fast_exec`)
    // -----------------------------------------------------------------------
    let mut k_ctx = [0u8; 1024];
    let mut k_io = [0u8; 2048];
    for i in 0..256usize {
        put_u16_le(&mut k_io, i * 2, ((i * 113 + 29) % 3329) as u16);
    }
    let k_poly0 = k_io[0..512].to_vec();
    assert_eq!(d7.mlkem1024_ntt_fast_op(&mut k_ctx, &mut k_io, 10, 0).unwrap(), 0, "init zeta");
    assert_eq!(d7.mlkem1024_ntt_fast_op(&mut k_ctx, &mut k_io, 11, 0).unwrap(), 0, "cached NTT");
    assert_eq!(d7.mlkem1024_ntt_fast_op(&mut k_ctx, &mut k_io, 12, 0).unwrap(), 0, "cached INTT");
    assert_eq!(&k_io[0..512], k_poly0.as_slice(), "ML-KEM fast NTT/INTT roundtrip");
    assert_eq!(d7.mlkem1024_ntt_fast_op(&mut k_ctx, &mut k_io, 5, 987_654).unwrap(), 987_654 % 3329);

    // -----------------------------------------------------------------------
    // 4. FIPS 203 ML-KEM-1024 ACVP Codec + SampleNTT (`mlkem1024_acvp_codec_exec`)
    // -----------------------------------------------------------------------
    let mut ka_ctx = [0u8; 64];
    let mut ka_io = [0u8; 1536];
    for i in 0..840usize {
        ka_io[512 + i] = ((i * 41 + 17) & 0xFF) as u8;
    }
    let n_sampled = d7.mlkem1024_acvp_codec_op(&mut ka_ctx, &mut ka_io, 6, 280).unwrap();
    assert_eq!(n_sampled, 256, "SampleNTT must fill 256 coeffs");
    for i in 0..256usize {
        assert!(get_u16_le(&ka_io, i * 2) < 3329);
    }

    // -----------------------------------------------------------------------
    // 5. FIPS 204 ML-DSA-87 Polynomial Decomposition/Hints (`ml_dsa87_poly_exec`)
    // -----------------------------------------------------------------------
    const Q_DSA: u64 = 8_380_417;
    let mut dp_io = [0u8; 4096];
    for i in 0..256usize {
        let r = if i == 0 {
            (Q_DSA - 1) as u32 // critical q-1 wraparound!
        } else {
            ((i as u64 * 32_749 + 1_009) % Q_DSA) as u32
        };
        put_u32_le(&mut dp_io, i * 4, r);
    }
    assert_eq!(d7.ml_dsa87_poly_op(&mut dp_io, 1, 0).unwrap(), 0, "Power2Round");
    for i in 0..256usize {
        let r = get_u32_le(&dp_io, i * 4) as i64;
        let r1 = get_u32_le(&dp_io, 1024 + i * 4) as i64;
        let r0 = (get_u32_le(&dp_io, 2048 + i * 4) as i32) as i64;
        assert_eq!(r1 * 8192 + r0, r, "Power2Round[{i}]");
    }
    assert_eq!(d7.ml_dsa87_poly_op(&mut dp_io, 2, 0).unwrap(), 0, "Decompose");
    assert_eq!(get_u32_le(&dp_io, 1024), 0, "Decompose(q-1) r1 == 0");
    assert_eq!(get_u32_le(&dp_io, 2048) as i32, -1, "Decompose(q-1) r0 == -1");
    for i in 0..256usize {
        let r = get_u32_le(&dp_io, i * 4) as i64;
        let r1 = get_u32_le(&dp_io, 1024 + i * 4) as i64;
        let r0 = (get_u32_le(&dp_io, 2048 + i * 4) as i32) as i64;
        let recon = (r1 * 523_776 + r0).rem_euclid(Q_DSA as i64);
        assert_eq!(recon, r, "Decompose[{i}]");
    }
    // CheckNorm + CheckHintWt
    dp_io.fill(0);
    put_u32_le(&mut dp_io, 0, 524_167);
    assert_eq!(d7.ml_dsa87_poly_op(&mut dp_io, 7, 0).unwrap(), 0);
    put_u32_le(&mut dp_io, 0, 524_168);
    assert_eq!(d7.ml_dsa87_poly_op(&mut dp_io, 7, 0).unwrap(), -55);
    dp_io.fill(0);
    for i in 0..75usize {
        put_u32_le(&mut dp_io, 2048 + i * 4, 1);
    }
    assert_eq!(d7.ml_dsa87_poly_op(&mut dp_io, 8, 0).unwrap(), 0);
    put_u32_le(&mut dp_io, 2048 + 75 * 4, 1);
    assert_eq!(d7.ml_dsa87_poly_op(&mut dp_io, 8, 0).unwrap(), -55);

    // -----------------------------------------------------------------------
    // 6. FIPS 204 ML-DSA-87 Fast Cached-Zeta NTT (`ml_dsa87_ntt_fast_exec`)
    // -----------------------------------------------------------------------
    let mut d_ctx = [0u8; 2048];
    let mut d_io = [0u8; 4096];
    for i in 0..256usize {
        put_u32_le(&mut d_io, i * 4, ((i as u64 * 99_991 + 42) % Q_DSA) as u32);
    }
    let d_poly0 = d_io[0..1024].to_vec();
    assert_eq!(d7.ml_dsa87_ntt_fast_op(&mut d_ctx, &mut d_io, 10, 0).unwrap(), 0, "DSA init zeta");
    assert_eq!(d7.ml_dsa87_ntt_fast_op(&mut d_ctx, &mut d_io, 11, 0).unwrap(), 0, "DSA cached NTT");
    assert_eq!(d7.ml_dsa87_ntt_fast_op(&mut d_ctx, &mut d_io, 12, 0).unwrap(), 0, "DSA cached INTT");
    assert_eq!(&d_io[0..1024], d_poly0.as_slice(), "ML-DSA fast NTT/INTT roundtrip");

    // -----------------------------------------------------------------------
    // 7. FIPS 204 ML-DSA-87 ACVP BitPack + ZNormGate (`mldsa87_acvp_codec_exec`)
    // -----------------------------------------------------------------------
    let mut da_ctx = [0u8; 64];
    let mut da_io = [0u8; 4096];
    for i in 0..256usize {
        put_u32_le(&mut da_io, i * 4, ((i * 23 + 5) % 1024) as u32);
    }
    let t1_orig = da_io[0..1024].to_vec();
    assert_eq!(d7.mldsa87_acvp_codec_op(&mut da_ctx, &mut da_io, 1, 0).unwrap(), 320, "SimpleBitPack_10");
    da_io[0..1024].fill(0);
    assert_eq!(d7.mldsa87_acvp_codec_op(&mut da_ctx, &mut da_io, 2, 0).unwrap(), 0, "SimpleBitUnpack_10");
    assert_eq!(&da_io[0..1024], t1_orig.as_slice());
    put_u32_le(&mut da_io, 0, 1024); // out of range!
    assert_eq!(d7.mldsa87_acvp_codec_op(&mut da_ctx, &mut da_io, 1, 0).unwrap(), -55);
    // BitPack_20 / BitUnpack_20 roundtrip
    for i in 0..256usize {
        let v = if i % 2 == 0 {
            (i as u32 * 1000) % 524_288
        } else {
            (Q_DSA as u32) - ((i as u32 * 1000) % 524_287 + 1)
        };
        put_u32_le(&mut da_io, i * 4, v);
    }
    let z_orig = da_io[0..1024].to_vec();
    assert_eq!(d7.mldsa87_acvp_codec_op(&mut da_ctx, &mut da_io, 3, 0).unwrap(), 640, "BitPack_20");
    da_io[0..1024].fill(0);
    assert_eq!(d7.mldsa87_acvp_codec_op(&mut da_ctx, &mut da_io, 4, 0).unwrap(), 0, "BitUnpack_20");
    assert_eq!(&da_io[0..1024], z_orig.as_slice());
    assert_eq!(d7.mldsa87_acvp_codec_op(&mut da_ctx, &mut da_io, 6, 0).unwrap(), 0, "ZNormGate valid");

    // -----------------------------------------------------------------------
    // 8. Hybrid PQ TLS 1.3 Record & Handshake Layer (`pq_tls13_record_exec`)
    // -----------------------------------------------------------------------
    let mut cli_world = [0u8; 4096];
    let mut srv_world = [0u8; 4096];
    let mut tls_io = [0u8; 4096];
    let mlkem_ss = *blake3::hash(b"pq-tls13-mlkem1024-ss").as_bytes();
    let x25519_ss = *blake3::hash(b"pq-tls13-x25519-ss").as_bytes();
    let transcript = *blake3::hash(b"pq-tls13-handshake-transcript").as_bytes();

    assert_eq!(d7.pq_tls13_op(&mut cli_world, &mut tls_io, 1, 0).unwrap(), 0, "INIT client");
    assert_eq!(d7.pq_tls13_op(&mut srv_world, &mut tls_io, 1, 1).unwrap(), 0, "INIT server");
    // Premature SEAL before HANDSHAKE_DONE -> -404
    assert_eq!(d7.pq_tls13_op(&mut cli_world, &mut tls_io, 4, 8).unwrap(), -404);
    // Degenerate zero ML-KEM SS -> -401
    tls_io[0..96].fill(0);
    tls_io[32..64].copy_from_slice(&x25519_ss);
    assert_eq!(d7.pq_tls13_op(&mut cli_world, &mut tls_io, 2, 0).unwrap(), -401);

    tls_io[0..32].copy_from_slice(&mlkem_ss);
    tls_io[32..64].copy_from_slice(&x25519_ss);
    tls_io[64..96].copy_from_slice(&transcript);
    assert_eq!(d7.pq_tls13_op(&mut cli_world, &mut tls_io, 2, 0).unwrap(), 1, "client derive -> HANDSHAKE_DONE");
    assert_eq!(d7.pq_tls13_op(&mut srv_world, &mut tls_io, 2, 0).unwrap(), 1, "server derive -> HANDSHAKE_DONE");
    assert_eq!(d7.pq_tls13_op(&mut cli_world, &mut tls_io, 3, 0).unwrap(), 2, "client finish -> APP_DATA");
    assert_eq!(d7.pq_tls13_op(&mut srv_world, &mut tls_io, 3, 0).unwrap(), 2, "server finish -> APP_DATA");

    // Client -> Server encrypted record
    let c2s_msg = b"GET /verified-npkg-v3 HTTP/1.1\r\nHost: aspen3.local\r\n\r\n";
    tls_io[..c2s_msg.len()].copy_from_slice(c2s_msg);
    let wire_len = d7.pq_tls13_op(&mut cli_world, &mut tls_io, 4, c2s_msg.len() as i64).unwrap();
    assert_eq!(wire_len, (5 + c2s_msg.len() + 16) as i64);
    let saved_wire = tls_io[1024..1024 + wire_len as usize].to_vec();

    // Tampered 1-bit wire record -> -403 bad_record_mac & zeroed plaintext!
    tls_io[0..64].fill(0xCC);
    tls_io[1024 + 10] ^= 0x01;
    assert_eq!(d7.pq_tls13_op(&mut srv_world, &mut tls_io, 5, wire_len).unwrap(), -403);
    assert!(tls_io[0..c2s_msg.len()].iter().all(|&b| b == 0));

    // Authentic wire record opens cleanly on server, and replay is rejected (-403)!
    tls_io[1024..1024 + saved_wire.len()].copy_from_slice(&saved_wire);
    let opened_len = d7.pq_tls13_op(&mut srv_world, &mut tls_io, 5, wire_len).unwrap();
    assert_eq!(opened_len, c2s_msg.len() as i64);
    assert_eq!(&tls_io[..c2s_msg.len()], c2s_msg);
    tls_io[1024..1024 + saved_wire.len()].copy_from_slice(&saved_wire);
    assert_eq!(d7.pq_tls13_op(&mut srv_world, &mut tls_io, 5, wire_len).unwrap(), -403, "replay denied");

    // -----------------------------------------------------------------------
    // 9 & 10. Levenshtein Scalar == Myers Bit-Parallel Fast (`noble_levenshtein*`)
    // -----------------------------------------------------------------------
    let long_a = b"The quick brown fox jumps over the lazy dog and proves every byte in Lean 4.35!!";
    let long_b = b"The quick red fox leaps over a very lazy dog and proves each byte in Lean 4.35 with Verus!";
    for (a, b) in [
        (b"".as_slice(), b"".as_slice()),
        (b"".as_slice(), b"abc".as_slice()),
        (b"kitten".as_slice(), b"sitting".as_slice()),
        (b"saturday".as_slice(), b"sunday".as_slice()),
        (b"identical".as_slice(), b"identical".as_slice()),
        (long_a.as_slice(), long_b.as_slice()),
    ] {
        let want = ref_levenshtein(a, b);
        let got_scalar = d7.levenshtein_scalar(a, b).expect("levenshtein_scalar");
        let got_fast = d7.levenshtein_fast(a, b).expect("levenshtein_fast");
        assert_eq!(got_scalar, want, "scalar mismatch");
        assert_eq!(got_fast, want, "fast Myers mismatch");
    }

    // -----------------------------------------------------------------------
    // 11. SQLite Columnar Range Filter + Aggregate (`sql_filter_agg`)
    // -----------------------------------------------------------------------
    let col = [-50i64, -10, 0, 5, 10, 25, 100, -100, 15, 10];
    let (rc, cnt, sum) = d7.sql_filter_agg(&col, -10, 15, 0).expect("sql_filter_agg");
    assert_eq!(rc, 6);
    assert_eq!(cnt, 6);
    assert_eq!(sum, -10 + 0 + 5 + 10 + 15 + 10);
    assert_eq!(d7.sql_filter_agg(&col, 50, 10, 0).unwrap(), (0, 0, 0), "empty lo > hi");
    assert_eq!(d7.sql_filter_agg(&col, -10, 15, 1).unwrap(), (-1, 0, 0), "bad flags");
}
