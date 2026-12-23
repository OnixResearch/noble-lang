//! Wave D6 End-to-End Native `.npkg` v3 Dogfooding for 11 Brand-New Proved PQC, AEAD, BLAKE3-Tree,
//! Arena, Graph, Gatekeeper, Search & Fast-UTF-8 Kernels (expanding distinct live OS-W^X native
//! `.nssa` kernels from 31 -> 42, reaching 100% of `parse/`, `gatekeeper/`, `data/`, `graph/`,
//! `fleet/`, `stdlib/`, `dogfood/`, and `verify/`):
//!
//!  1. `kernels/crypto/chacha20_poly1305_aead.nssa` (`rfc8439_aead_exec`)
//!  2. `kernels/crypto/blake3_streaming_tree.nssa` (`blake3_streaming_tree_exec`)
//!  3. `kernels/crypto/mlkem1024_ct_select.nssa` (`mlkem1024_ct_select_exec`)
//!  4. `kernels/crypto/mlkem1024_ntt.nssa` (`mlkem1024_ntt_exec`)
//!  5. `kernels/crypto/ml_dsa87_ntt.nssa` (`ml_dsa87_ntt_exec`)
//!  6. `kernels/crypto/ml_dsa87_verify_gate.nssa` (`ml_dsa87_verify_gate_exec`)
//!  7. `kernels/data/packed_relptr_arena.nssa` (`packed_relptr_arena_exec`)
//!  8. `kernels/graph/csr_bfs_checkfree.nssa` (`csr_bfs_checkfree_exec`)
//!  9. `kernels/gatekeeper/mcp_egress_filter.nssa` (`mcp_egress_filter`)
//! 10. `kernels/search/literal_find.nssa` (`noble_literal_find`)
//! 11. `kernels/parse/utf8_validate_simd.nssa` (`noble_utf8_validate_fast`)

#![cfg(all(feature = "std", unix, target_arch = "x86_64"))]

mod dogfood_harness;

use std::fs;
use std::sync::Arc;

use dogfood_harness::{build_and_admit_x86_npkg_v3, repo_root};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_verify_abi::stdlib_cabi::{noble_stdlib_utf8_validate, NobleStdlibUtf8Out};
use noble_verify_abi::AdmittedPqcGraphRuntime;

fn hex_decode(hex: &str) -> Vec<u8> {
    let clean: String = hex.chars().filter(|c| !c.is_whitespace()).collect();
    assert_eq!(clean.len() % 2, 0);
    (0..clean.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&clean[i..i + 2], 16).expect("hex byte"))
        .collect()
}

fn put_u32_le(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

fn put_u64_le(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn get_u32_le(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes(buf[off..off + 4].try_into().unwrap())
}

#[test]
fn d6_eleven_proved_pqc_aead_blake3_arena_graph_search_kernels_native_npkg_v3_e2e() {
    let root = repo_root();
    let specs = [
        ("rfc8439_aead_exec", "kernels/crypto/chacha20_poly1305_aead.nssa"),
        ("blake3_streaming_tree_exec", "kernels/crypto/blake3_streaming_tree.nssa"),
        ("mlkem1024_ct_select_exec", "kernels/crypto/mlkem1024_ct_select.nssa"),
        ("mlkem1024_ntt_exec", "kernels/crypto/mlkem1024_ntt.nssa"),
        ("ml_dsa87_ntt_exec", "kernels/crypto/ml_dsa87_ntt.nssa"),
        ("ml_dsa87_verify_gate_exec", "kernels/crypto/ml_dsa87_verify_gate.nssa"),
        ("packed_relptr_arena_exec", "kernels/data/packed_relptr_arena.nssa"),
        ("csr_bfs_checkfree_exec", "kernels/graph/csr_bfs_checkfree.nssa"),
        ("mcp_egress_filter", "kernels/gatekeeper/mcp_egress_filter.nssa"),
        ("noble_literal_find", "kernels/search/literal_find.nssa"),
        ("noble_utf8_validate_fast", "kernels/parse/utf8_validate_simd.nssa"),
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
        "d6",
        "pqc_aead_graph_search_11",
        &compiled,
    ));
    assert_eq!(rt.replayed_symbol_count(), 11);
    let d6 = AdmittedPqcGraphRuntime::new(rt).expect("construct AdmittedPqcGraphRuntime");

    // -----------------------------------------------------------------------
    // 1. RFC 8439 §2.8.2 AEAD_CHACHA20_POLY1305 (`rfc8439_aead_exec`)
    // -----------------------------------------------------------------------
    let aead_key: [u8; 32] = hex_decode(
        "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f",
    )
    .try_into()
    .unwrap();
    let aead_nonce: [u8; 12] = hex_decode("070000004041424344454647").try_into().unwrap();
    let aead_aad = hex_decode("50515253c0c1c2c3c4c5c6c7");
    let aead_pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let expected_ct = hex_decode(
        "d31a8d34648e60db7b86afbc53ef7ec2\
         a4aded51296e08fea9e2b5a736ee62d6\
         3dbea45e8ca9671282fafb69da92728b\
         1a71de0a9e060b2905d6a5b67ecd3b36\
         92ddbd7f2d778b8c9803aee328091b58\
         fab324e4fad675945585808b4831d7bc\
         3ff4def08e4b7a9de576d26586cec64b\
         6116",
    );
    let expected_tag: [u8; 16] = hex_decode("1ae10b594f09e26a7e902ecbd0600691")
        .try_into()
        .unwrap();

    let (ct, tag) = d6
        .aead_seal(&aead_key, &aead_nonce, &aead_aad, aead_pt)
        .expect("RFC 8439 §2.8.2 SEAL");
    assert_eq!(ct, expected_ct, "RFC 8439 §2.8.2 ciphertext");
    assert_eq!(tag, expected_tag, "RFC 8439 §2.8.2 tag");

    let (open_rc, open_pt) = d6
        .aead_open(&aead_key, &aead_nonce, &aead_aad, &ct, &tag)
        .expect("RFC 8439 §2.8.2 OPEN");
    assert_eq!(open_rc, 0);
    assert_eq!(open_pt, aead_pt);

    // 1-bit tamper in tag -> -33 and fail-closed zeroed output!
    let mut bad_tag = tag;
    bad_tag[7] ^= 0x01;
    let (bad_rc, bad_out) = d6
        .aead_open(&aead_key, &aead_nonce, &aead_aad, &ct, &bad_tag)
        .expect("tampered tag open");
    assert_eq!(bad_rc, -33);
    assert!(bad_out.iter().all(|&b| b == 0), "AEAD OPEN tamper must zero plaintext");

    // -----------------------------------------------------------------------
    // 2. BLAKE3 Full Streaming Tree & XOF (`blake3_streaming_tree_exec`)
    // -----------------------------------------------------------------------
    let multi_chunk: Vec<u8> = (0..3_000usize).map(|i| ((i * 53 + 11) & 0xFF) as u8).collect();
    for msg in [b"".as_slice(), b"abc".as_slice(), &[0x5Au8; 64], &[0xA5u8; 1024], multi_chunk.as_slice()] {
        let got_xof = d6.blake3_streaming_xof(msg, 2).expect("blake3 streaming xof");
        let mut h = blake3::Hasher::new();
        h.update(msg);
        let mut want_xof = vec![0u8; 128];
        h.finalize_xof().fill(&mut want_xof);
        assert_eq!(got_xof, want_xof, "BLAKE3 streaming tree + XOF parity len={}", msg.len());
    }

    // -----------------------------------------------------------------------
    // 3. FIPS 203 ML-KEM-1024 CT Implicit Rejection (`mlkem1024_ct_select_exec`)
    // -----------------------------------------------------------------------
    let k_real: [u8; 32] = *blake3::hash(b"mlkem-real-ss").as_bytes();
    let k_rej: [u8; 32] = *blake3::hash(b"mlkem-rej-kbar").as_bytes();
    let (rc_eq, sel_real) = d6.mlkem1024_ct_select(&k_real, &k_rej, 0).unwrap();
    assert_eq!(rc_eq, 1);
    assert_eq!(sel_real, k_real);
    for nonzero in [1i64, -1, 0x8000, i64::MAX] {
        let (rc_ne, sel_rej) = d6.mlkem1024_ct_select(&k_real, &k_rej, nonzero).unwrap();
        assert_eq!(rc_ne, 0);
        assert_eq!(sel_rej, k_rej);
    }

    // -----------------------------------------------------------------------
    // 4. FIPS 203 ML-KEM-1024 NTT / INTT / MultiplyNTTs (`mlkem1024_ntt_exec`)
    // -----------------------------------------------------------------------
    let mut kem_io = [0u8; 2048];
    let mut poly_f = [0u16; 256];
    let mut poly_g = [0u16; 256];
    for i in 0..256usize {
        poly_f[i] = ((i * 97 + 13) % 3329) as u16;
        poly_g[i] = if i == 0 { 1 } else if i == 1 { 2 } else { 0 };
        kem_io[i * 2..i * 2 + 2].copy_from_slice(&poly_f[i].to_le_bytes());
    }
    assert_eq!(d6.mlkem1024_ntt_op(1, 0, &mut kem_io).unwrap(), 0, "ML-KEM Forward NTT");
    let mut kem_ntt_f = [0u8; 512];
    kem_ntt_f.copy_from_slice(&kem_io[0..512]);
    assert_eq!(d6.mlkem1024_ntt_op(2, 0, &mut kem_io).unwrap(), 0, "ML-KEM Inverse NTT");
    for i in 0..256usize {
        let got = u16::from_le_bytes(kem_io[i * 2..i * 2 + 2].try_into().unwrap());
        assert_eq!(got, poly_f[i], "ML-KEM INTT(NTT(f))[{i}] roundtrip");
    }
    // Multiply f * (1 + 2X) mod (X^256 + 1) in NTT domain and verify INTT matches schoolbook!
    kem_io.fill(0);
    for i in 0..256usize {
        kem_io[i * 2..i * 2 + 2].copy_from_slice(&poly_g[i].to_le_bytes());
    }
    assert_eq!(d6.mlkem1024_ntt_op(1, 0, &mut kem_io).unwrap(), 0, "NTT(g)");
    let mut kem_ntt_g = [0u8; 512];
    kem_ntt_g.copy_from_slice(&kem_io[0..512]);
    kem_io[0..512].copy_from_slice(&kem_ntt_f);
    kem_io[512..1024].copy_from_slice(&kem_ntt_g);
    assert_eq!(d6.mlkem1024_ntt_op(3, 0, &mut kem_io).unwrap(), 0, "MultiplyNTTs");
    kem_io.copy_within(1024..1536, 0);
    assert_eq!(d6.mlkem1024_ntt_op(2, 0, &mut kem_io).unwrap(), 0, "INTT(prod)");
    for i in 0..256usize {
        let got = u16::from_le_bytes(kem_io[i * 2..i * 2 + 2].try_into().unwrap()) as u32;
        let want = if i == 0 {
            (u32::from(poly_f[0]) + 3329 * 2 - 2 * u32::from(poly_f[255])) % 3329
        } else {
            (u32::from(poly_f[i]) + 2 * u32::from(poly_f[i - 1])) % 3329
        };
        assert_eq!(got, want, "ML-KEM negacyclic poly mul[{i}]");
    }
    assert_eq!(d6.mlkem1024_ntt_op(5, 1_000_000, &mut kem_io).unwrap(), 1_000_000 % 3329);
    assert_eq!(d6.mlkem1024_ntt_op(99, 0, &mut kem_io).unwrap(), -44);

    // -----------------------------------------------------------------------
    // 5. FIPS 204 ML-DSA-87 NTT / INTT / Barrett (`ml_dsa87_ntt_exec`)
    // -----------------------------------------------------------------------
    let mut dsa_io = [0u8; 4096];
    let mut dsa_f = [0u32; 256];
    for i in 0..256usize {
        dsa_f[i] = ((i as u64 * 123_457 + 7_919) % 8_380_417) as u32;
        put_u32_le(&mut dsa_io, i * 4, dsa_f[i]);
    }
    assert_eq!(d6.ml_dsa87_ntt_op(1, 0, &mut dsa_io).unwrap(), 0, "ML-DSA Forward NTT");
    assert_eq!(d6.ml_dsa87_ntt_op(2, 0, &mut dsa_io).unwrap(), 0, "ML-DSA Inverse NTT");
    for i in 0..256usize {
        assert_eq!(get_u32_le(&dsa_io, i * 4), dsa_f[i], "ML-DSA INTT(NTT(f))[{i}]");
    }
    assert_eq!(
        d6.ml_dsa87_ntt_op(5, 1_234_567_890, &mut dsa_io).unwrap(),
        1_234_567_890 % 8_380_417
    );
    assert_eq!(d6.ml_dsa87_ntt_op(99, 0, &mut dsa_io).unwrap(), -44);

    // -----------------------------------------------------------------------
    // 6. FIPS 204 ML-DSA-87 Constant-Time Verify Gate (`ml_dsa87_verify_gate_exec`)
    // -----------------------------------------------------------------------
    let mut c_tilde = [0u8; 64];
    for (i, b) in c_tilde.iter_mut().enumerate() {
        *b = (i as u8).wrapping_mul(17).wrapping_add(3);
    }
    assert_eq!(d6.ml_dsa87_verify_gate(&c_tilde, &c_tilde, 524_167, 75).unwrap(), (0, 1));
    assert_eq!(d6.ml_dsa87_verify_gate(&c_tilde, &c_tilde, 524_168, 75).unwrap(), (-55, 0), "z_norm boundary");
    assert_eq!(d6.ml_dsa87_verify_gate(&c_tilde, &c_tilde, 100, 76).unwrap(), (-55, 0), "hint_cnt boundary");
    let mut bad_ct = c_tilde;
    bad_ct[63] ^= 0x80;
    assert_eq!(d6.ml_dsa87_verify_gate(&c_tilde, &bad_ct, 100, 10).unwrap(), (-55, 0), "1-bit c_tilde flip");

    // -----------------------------------------------------------------------
    // 7. Packed Relative-Pointer BST & Shape Arena (`packed_relptr_arena_exec`)
    // -----------------------------------------------------------------------
    let mut arena = [0u8; 4096];
    let mut a_io = [0u8; 4096];
    put_u32_le(&mut arena, 0, 0x4E52_454C); // "NREL"
    put_u32_le(&mut arena, 4, 0); // count = 0
    put_u32_le(&mut arena, 8, 64); // capacity = 64
    for key in [50i64, 20, 80, 10, 35, 65, 95] {
        assert_eq!(d6.packed_relptr_op(&mut arena, &mut a_io, 1, key).unwrap(), 0);
    }
    assert_eq!(d6.packed_relptr_op(&mut arena, &mut a_io, 2, 35).unwrap(), 4);
    assert_eq!(d6.packed_relptr_op(&mut arena, &mut a_io, 2, 999).unwrap(), -1);
    assert_eq!(d6.packed_relptr_op(&mut arena, &mut a_io, 3, 0).unwrap(), 7, "verify_from_bytes count");
    // Corrupt BST ordering -> fail-closed -22!
    let mut bad_arena = arena;
    put_u32_le(&mut bad_arena, 16 + 12, 99); // left child key 99 > root key 50
    assert_eq!(d6.packed_relptr_op(&mut bad_arena, &mut a_io, 3, 0).unwrap(), -22);
    // Append Dot(1) + Circle(r=5 -> 25) + Rect(4x7 -> 28) -> total score = 54!
    let mut cur = 0i64;
    put_u64_le(&mut arena, 3104, 0);
    cur = d6.packed_relptr_op(&mut arena, &mut a_io, 4, cur).unwrap();
    assert_eq!(cur, 1);
    put_u64_le(&mut arena, 3104, 1);
    put_u64_le(&mut arena, 3112, 5);
    cur = d6.packed_relptr_op(&mut arena, &mut a_io, 4, cur).unwrap();
    assert_eq!(cur, 10);
    put_u64_le(&mut arena, 3104, 2);
    put_u64_le(&mut arena, 3112, 4);
    put_u64_le(&mut arena, 3120, 7);
    cur = d6.packed_relptr_op(&mut arena, &mut a_io, 4, cur).unwrap();
    assert_eq!(cur, 27);
    assert_eq!(d6.packed_relptr_op(&mut arena, &mut a_io, 5, cur).unwrap(), 54);
    assert_eq!(d6.packed_relptr_op(&mut arena, &mut a_io, 5, cur - 1).unwrap(), -22, "truncated stream");

    // -----------------------------------------------------------------------
    // 8. Verified `checkfree` CSR Graph BFS (`csr_bfs_checkfree_exec`)
    // -----------------------------------------------------------------------
    // 5 nodes: 0 -> {1, 2}, 1 -> {3}, 2 -> {3}, 3 -> {}, 4 (isolated unreachable)
    let mut graph = [0u8; 20_496];
    put_u32_le(&mut graph, 0, 5); // num_nodes
    put_u32_le(&mut graph, 4, 4); // num_edges
    for (u, off) in [0u32, 2, 3, 4, 4, 4].iter().enumerate() {
        put_u32_le(&mut graph, 8 + 4 * u, *off);
    }
    for (e, dst) in [1u32, 2, 3, 3].iter().enumerate() {
        put_u32_le(&mut graph, 4112 + 4 * e, *dst);
    }
    let mut work1 = [0u8; 8192];
    let mut work2 = [0u8; 8192];
    assert_eq!(d6.csr_bfs_op(&graph, &mut work1, 0, 0).unwrap(), 0, "validate_csr");
    let reach1 = d6.csr_bfs_op(&graph, &mut work1, 1, 0).unwrap();
    let reach2 = d6.csr_bfs_op(&graph, &mut work2, 2, 0).unwrap();
    assert_eq!(reach1, 4);
    assert_eq!(reach2, 4);
    assert_eq!(&work1[0..20], &work2[0..20], "checkfree BFS == checked BFS");
    assert_eq!(get_u32_le(&work1, 0), 0);
    assert_eq!(get_u32_le(&work1, 4), 1);
    assert_eq!(get_u32_le(&work1, 8), 1);
    assert_eq!(get_u32_le(&work1, 12), 2);
    assert_eq!(get_u32_le(&work1, 16), u32::MAX, "node 4 unreachable");
    // OOB col_idx -> validate_csr fails closed -22!
    let mut bad_graph = graph;
    put_u32_le(&mut bad_graph, 4112, 99);
    assert_eq!(d6.csr_bfs_op(&bad_graph, &mut work1, 0, 0).unwrap(), -22);

    // -----------------------------------------------------------------------
    // 9. MCP / JSON-RPC Egress Gatekeeper (`mcp_egress_filter`)
    // -----------------------------------------------------------------------
    let mut mcp_pol = [0u8; 128];
    put_u64_le(&mut mcp_pol, 0, 10); // min_len
    put_u64_le(&mut mcp_pol, 8, 512); // max_len
    put_u64_le(&mut mcp_pol, 16, 2); // slot_count = 2
    put_u64_le(&mut mcp_pol, 24, 11); // prefix_offset = after `{"method":"`
    let s0 = b"tools/call";
    mcp_pol[32] = s0.len() as u8;
    mcp_pol[33..33 + s0.len()].copy_from_slice(s0);
    let s1 = b"tools/list";
    mcp_pol[48] = s1.len() as u8;
    mcp_pol[49..49 + s1.len()].copy_from_slice(s1);

    let ok_req = br#"{"method":"tools/call","params":{"name":"read"}}"#;
    let v_ok = d6.mcp_egress_filter(ok_req, ok_req.len() as i64, &mut mcp_pol, 1).unwrap();
    assert_eq!(v_ok.decision, 0);
    assert_eq!(v_ok.matched_slot, 0);

    let bad_method = br#"{"method":"shell/exec","params":{}}"#;
    assert_eq!(d6.mcp_egress_filter(bad_method, bad_method.len() as i64, &mut mcp_pol, 1).unwrap().decision, -5);
    let bad_trav = br#"{"method":"tools/call","path":"../etc/passwd"}"#;
    assert_eq!(d6.mcp_egress_filter(bad_trav, bad_trav.len() as i64, &mut mcp_pol, 1).unwrap().decision, -4);
    let bad_semi = br#"{"method":"tools/call","cmd":"ls;id"}"#;
    assert_eq!(d6.mcp_egress_filter(bad_semi, bad_semi.len() as i64, &mut mcp_pol, 1).unwrap().decision, -3);
    let bad_frame = br#"["method":"tools/call"]"#;
    assert_eq!(d6.mcp_egress_filter(bad_frame, bad_frame.len() as i64, &mut mcp_pol, 1).unwrap().decision, -2);
    assert_eq!(d6.mcp_egress_filter(b"{}", 2, &mut mcp_pol, 1).unwrap().decision, -1);

    // -----------------------------------------------------------------------
    // 10. SWAR Literal Substring Finder (`noble_literal_find`)
    // -----------------------------------------------------------------------
    let hay = b"0123456789abcdef_NOBLE_VERIFIED_KERNEL_tail_bytes_0123456789";
    assert_eq!(d6.literal_find(b"NOBLE_VERIFIED", hay, 1).unwrap(), 17);
    assert_eq!(d6.literal_find(b"0123", hay, 1).unwrap(), 0);
    assert_eq!(d6.literal_find(b"6789", hay, 1).unwrap(), 6);
    assert_eq!(d6.literal_find(b"MISSING_NEEDLE", hay, 1).unwrap(), -2);
    assert_eq!(d6.literal_find(b"", hay, 1).unwrap(), -1);
    assert_eq!(d6.literal_find(b"a", hay, 99).unwrap(), -44);

    // -----------------------------------------------------------------------
    // 11. RFC 3629 Fast UTF-8 Validator (`noble_utf8_validate_fast`) + Verus C-ABI Parity
    // -----------------------------------------------------------------------
    let utf8_cases: &[(&[u8], bool)] = &[
        (b"", true),
        (b"Pure ASCII fast-path 0123456789abcdefghijklmnopqrstuvwxyz", true),
        ("héllo 世界 🚀 noble-lang".as_bytes(), true),
        (&[0xC0, 0xAF], false),             // 2-byte overlong
        (&[0xE0, 0x80, 0xAF], false),       // 3-byte overlong
        (&[0xED, 0xA0, 0x80], false),       // UTF-16 surrogate U+D800
        (&[0xF4, 0x90, 0x80, 0x80], false), // > U+10FFFF
        (&[0xE2, 0x82], false),             // truncated 3-byte
        (&[0x80], false),                   // lone continuation
    ];
    for &(input, expect_ok) in utf8_cases {
        let rc = d6.utf8_validate_fast(input, 1).unwrap();
        let mut verus_out = NobleStdlibUtf8Out {
            valid: 0,
            reserved: 0,
            scalar_count: 0,
            offending_offset: 0,
        };
        let verus_rc = unsafe {
            noble_stdlib_utf8_validate(input.as_ptr(), input.len(), &mut verus_out)
        };
        if expect_ok {
            assert_eq!(rc, 0, "valid UTF-8 must return 0");
            assert_eq!(verus_rc, 0);
            assert_eq!(verus_out.valid, 1);
        } else {
            assert_eq!(rc, -2, "invalid UTF-8 must return -2");
            assert!(verus_rc != 0 || verus_out.valid == 0);
        }
    }
    assert_eq!(d6.utf8_validate_fast(b"ok", 99).unwrap(), -44);
}
