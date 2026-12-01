#![forbid(unsafe_code)]
//! `noble-nssa1-call`: Generic Scalar-with-`call` Noble SSA Compiler & Unison-Style BLAKE3
//! Hash-Bound Callee Linker (`NSSA-1B`).

pub mod callees;
pub mod elf;
pub mod error;
pub mod nssa_call_emit;
pub mod nssa_call_ir;

#[cfg(test)]
mod tests {
    use crate::callees::{BuiltinCalleeKind, CalleeRegistry};
    use crate::nssa_call_emit::{
        compile_and_link_scalar_call, verify_linked_image, PROLOGUE_LEN,
    };
    use crate::nssa_call_ir::{eval_scalar_call_fn, parse_nssa_call_fn};

    #[test]
    fn builtin_registry_has_all_four_proved_kernels_with_exact_hashes() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        assert_eq!(reg.all().len(), 4);

        let fnv = reg.get_builtin(BuiltinCalleeKind::Fnv1aHashU8);
        assert_eq!(fnv.text_bytes.len(), 47);
        assert_eq!(fnv.arity, 2);
        assert_eq!(fnv.static_stack_bytes, 0);
        assert_eq!(
            fnv.raw_text_blake3,
            "4aff7e77c88a4e9775a1dee5b0f42f2211a6bebdbf502f668df13ca25c708858"
        );

        let eq = reg.get_builtin(BuiltinCalleeKind::BytesEqAvx512);
        assert_eq!(eq.text_bytes.len(), 134);
        assert_eq!(eq.arity, 3);
        assert_eq!(eq.static_stack_bytes, 0);
        assert_eq!(
            eq.raw_text_blake3,
            "1686a304de07f40a0ec2e736d7f3aeb2642c7791875d5e1671c5d4d89e23f8f8"
        );

        let cksum = reg.get_builtin(BuiltinCalleeKind::Rfc1071CksumU8);
        assert_eq!(cksum.text_bytes.len(), 215);
        assert_eq!(cksum.arity, 3);
        assert_eq!(cksum.static_stack_bytes, 0);
        assert_eq!(
            cksum.raw_text_blake3,
            "19d7c52c719b4bbbb35eff4f45f5c3dd0becddec8ef57a212317e7df048f63d6"
        );

        let resp = reg.get_builtin(BuiltinCalleeKind::RespIndexLfAvx512);
        assert_eq!(resp.text_bytes.len(), 191);
        assert_eq!(resp.arity, 4);
        assert_eq!(resp.static_stack_bytes, 0);
        assert_eq!(
            resp.raw_text_blake3,
            "1d823bea0ade3006df3d14677a16b532aabc415bcf5746f5aea131cf417a1320"
        );

        // Resolving by both ssa_blake3 prefix and raw_text_blake3 prefix works identically.
        let r1 = reg
            .resolve_by_hash(&fnv.ssa_blake3[..12], 2)
            .expect("resolve by ssa prefix");
        let r2 = reg
            .resolve_by_hash(&fnv.raw_text_blake3[..12], 2)
            .expect("resolve by raw prefix");
        assert_eq!(r1.raw_text_blake3, r2.raw_text_blake3);
    }

    #[test]
    fn alpha_normalized_blake3_is_invariant_to_renaming_and_formatting() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv_hash = &reg.get_builtin(BuiltinCalleeKind::Fnv1aHashU8).raw_text_blake3[..16];

        let src_a = format!(
            r#"
fn hash_plus_one(buf.u8 %buf, %len: i64) -> i64 {{
  // compute fnv1a then add 1
  %h = call @fnv1a_hash_u8#{fnv_hash}(%buf, %len)
  %out = i64.add %h, 1
  ret %out
}}
"#
        );

        let src_b = format!(
            r#"
fn totally_different_name(buf.u8 %ptr_x, %n_bytes: i64) -> i64 {{
  %digest_val = call @renamed_label#{fnv_hash}(%ptr_x, %n_bytes)
  %final_res = i64.add %digest_val, 1
  ret %final_res
}}
"#
        );

        let pa = parse_nssa_call_fn(&src_a, &reg).expect("parse A");
        let pb = parse_nssa_call_fn(&src_b, &reg).expect("parse B");
        assert_eq!(pa.canonical_ssa_blake3, pb.canonical_ssa_blake3);
        assert_eq!(pa.prog, pb.prog);
    }

    #[test]
    fn fail_closed_on_unknown_hash_arity_mismatch_and_tampered_callee() {
        let mut reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv_hash = reg
            .get_builtin(BuiltinCalleeKind::Fnv1aHashU8)
            .raw_text_blake3
            .clone();

        // 1. Unknown callee hash
        let bad_hash_src = r#"
fn bad_hash(buf.u8 %buf, %n: i64) -> i64 {
  %h = call @ghost#deadbeefdeadbeef(%buf, %n)
  ret %h
}
"#;
        let err = parse_nssa_call_fn(bad_hash_src, &reg).unwrap_err();
        assert_eq!(err.code, "E_CALL_UNKNOWN_HASH");

        // 2. Arity mismatch (passing 3 args to 2-arg fnv1a_hash_u8)
        let bad_arity_src = format!(
            r#"
fn bad_arity(buf.u8 %buf, %n: i64, %extra: i64) -> i64 {{
  %h = call @fnv1a_hash_u8#{}(%buf, %n, %extra)
  ret %h
}}
"#,
            &fnv_hash[..16]
        );
        let err = parse_nssa_call_fn(&bad_arity_src, &reg).unwrap_err();
        assert_eq!(err.code, "E_CALL_ARITY_MISMATCH");

        // 3. Tampered callee .text byte in registry
        reg.record_mut(BuiltinCalleeKind::Fnv1aHashU8)
            .unwrap()
            .text_bytes[0] ^= 0x01;
        let good_src = format!(
            r#"
fn good_caller(buf.u8 %buf, %n: i64) -> i64 {{
  %h = call @fnv1a_hash_u8#{}(%buf, %n)
  ret %h
}}
"#,
            &fnv_hash[..16]
        );
        let err = parse_nssa_call_fn(&good_src, &reg).unwrap_err();
        assert_eq!(err.code, "E_CALL_CALLEE_HASH_MISMATCH");
    }

    #[test]
    fn compile_link_verify_and_fail_closed_on_rel32_and_callee_tamper() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let fnv_hash = &reg.get_builtin(BuiltinCalleeKind::Fnv1aHashU8).raw_text_blake3[..16];
        let src = format!(
            r#"
fn demo_hash_twice(buf.u8 %buf, %n: i64) -> i64 {{
  %h1 = call @fnv1a_hash_u8#{fnv_hash}(%buf, %n)
  %h2 = call @fnv1a_hash_u8#{fnv_hash}(%buf, %n)
  %x = i64.xor %h1, %h2
  %out = i64.add %x, %h1
  ret %out
}}
"#
        );
        let parsed = parse_nssa_call_fn(&src, &reg).expect("parse");
        let art = compile_and_link_scalar_call(&parsed).expect("compile");

        // Prologue is exact 40B, epilogue is exact 17B, ELF starts with 0x7f ELF
        assert!(art.caller_len > PROLOGUE_LEN + 17);
        assert_eq!(&art.elf_bytes[..4], &[0x7f, b'E', b'L', b'F']);
        assert_eq!(art.call_site_count, 2);
        assert_eq!(art.link_table.len(), 1);
        assert_eq!(art.link_table[0].target_offset % 16, 0);
        assert_eq!(art.static_stack_bound_bytes, 8 + art.frame_bytes + 8);
        assert!(art.lean_stub.contains("validateScalarCallProg_sound"));

        // Interpreter agrees with exact FNV-1a of b"hello"
        let mut mem = b"hello".to_vec();
        let res = eval_scalar_call_fn(&parsed, [0, 5, 0, 0], &mut mem).expect("eval");
        assert_eq!(res, 0xa430_d846_80aa_bd0b);

        // Negative control 1: tampered call rel32 byte -> E_CALL_REL32_MISMATCH
        let mut bad_caller = art.caller_bytes.clone();
        let mut bad_linked = art.linked_text_bytes.clone();
        let pc = art.call_sites[0].call_site_pc;
        bad_caller[pc + 1] ^= 0x04;
        bad_linked[pc + 1] ^= 0x04;
        let err =
            verify_linked_image(&bad_caller, &bad_linked, &art.link_table, &art.call_sites)
                .unwrap_err();
        assert_eq!(err.code, "E_CALL_REL32_MISMATCH");

        // Negative control 2: tampered callee .text byte -> E_CALL_CALLEE_TEXT_TAMPERED
        let mut bad_linked2 = art.linked_text_bytes.clone();
        let callee_off = art.link_table[0].target_offset;
        bad_linked2[callee_off] ^= 0x01;
        let err = verify_linked_image(
            &art.caller_bytes,
            &bad_linked2,
            &art.link_table,
            &art.call_sites,
        )
        .unwrap_err();
        assert_eq!(err.code, "E_CALL_CALLEE_TEXT_TAMPERED");

        // Negative control 3: mismatched callee BLAKE3 hash -> E_CALL_CALLEE_HASH_MISMATCH
        let mut bad_sites = art.call_sites.clone();
        bad_sites[0].callee_hash =
            "0000000000000000000000000000000000000000000000000000000000000000".to_string();
        let err = verify_linked_image(
            &art.caller_bytes,
            &art.linked_text_bytes,
            &art.link_table,
            &bad_sites,
        )
        .unwrap_err();
        assert_eq!(err.code, "E_CALL_CALLEE_HASH_MISMATCH");
    }

    fn fnv1a_ref(bytes: &[u8]) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        for &b in bytes {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
        h
    }

    fn rfc1071_ref(bytes: &[u8], init_sum: u64) -> u16 {
        let mut sum: u128 = u128::from(init_sum);
        for (i, &b) in bytes.iter().enumerate() {
            if i % 2 == 0 {
                sum += u128::from(b) << 8;
            } else {
                sum += u128::from(b);
            }
        }
        for _ in 0..3 {
            sum = (sum & 0xFFFF) + (sum >> 16);
        }
        (((sum as u64) & 0xFFFF) ^ 0xFFFF) as u16
    }

    fn build_valid_eth_ipv4_tcp_packet(
        dst_port: u16,
        tcp_flags: u8,
        payload: &[u8],
    ) -> Vec<u8> {
        let ip_hdr_len = 20usize;
        let tcp_hdr_len = 20usize;
        let tcp_seg_len = tcp_hdr_len + payload.len();
        let ip_total_len = ip_hdr_len + tcp_seg_len;
        let mut pkt = vec![0u8; 14 + ip_total_len];

        // Ethernet II header [0..14)
        pkt[0..6].copy_from_slice(&[0x02, 0x11, 0x22, 0x33, 0x44, 0x55]); // dst MAC
        pkt[6..12].copy_from_slice(&[0x02, 0xaa, 0xbb, 0xcc, 0xdd, 0xee]); // src MAC
        pkt[12..14].copy_from_slice(&0x0800u16.to_be_bytes()); // IPv4

        // IPv4 header [14..34)
        pkt[14] = 0x45; // ver=4, ihl=5
        pkt[15] = 0x00;
        pkt[16..18].copy_from_slice(&(ip_total_len as u16).to_be_bytes());
        pkt[18..20].copy_from_slice(&0x1234u16.to_be_bytes());
        pkt[20..22].copy_from_slice(&0x4000u16.to_be_bytes()); // DF=1, offset=0
        pkt[22] = 64; // TTL
        pkt[23] = 6; // TCP
        pkt[24..26].copy_from_slice(&[0, 0]); // checksum placeholder
        pkt[26..30].copy_from_slice(&[10, 0, 0, 1]); // src IP
        pkt[30..34].copy_from_slice(&[10, 0, 0, 2]); // dst IP
        let ip_ck = rfc1071_ref(&pkt[14..34], 0);
        pkt[24..26].copy_from_slice(&ip_ck.to_be_bytes());

        // TCP header [34..54) + payload
        pkt[34..36].copy_from_slice(&44321u16.to_be_bytes()); // src port
        pkt[36..38].copy_from_slice(&dst_port.to_be_bytes()); // dst port
        pkt[38..42].copy_from_slice(&0x1122_3344u32.to_be_bytes()); // seq
        pkt[42..46].copy_from_slice(&0x5566_7788u32.to_be_bytes()); // ack
        pkt[46] = 0x50; // data offset = 5 (20 bytes)
        pkt[47] = tcp_flags;
        pkt[48..50].copy_from_slice(&65535u16.to_be_bytes()); // window
        pkt[50..52].copy_from_slice(&[0, 0]); // checksum placeholder
        pkt[52..54].copy_from_slice(&[0, 0]); // urgent ptr
        pkt[54..].copy_from_slice(payload);

        let src_ip = u32::from_be_bytes([10, 0, 0, 1]) as u64;
        let dst_ip = u32::from_be_bytes([10, 0, 0, 2]) as u64;
        let pseudo_sum =
            (src_ip >> 16) + (src_ip & 0xFFFF) + (dst_ip >> 16) + (dst_ip & 0xFFFF) + 6 + (tcp_seg_len as u64);
        let tcp_ck = rfc1071_ref(&pkt[34..], pseudo_sum);
        pkt[50..52].copy_from_slice(&tcp_ck.to_be_bytes());
        pkt
    }

    #[test]
    fn examples_all_five_compile_link_and_satisfy_size_gates() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let cases: [(&str, usize, usize); 5] = [
            ("examples/kv_lookup_caller.nssa", 512, 2),
            ("examples/net_hdr_validate_2kb.nssa", 2048, 2),
            ("examples/scale_512b.nssa", 512, 2),
            ("examples/scale_2kb.nssa", 2048, 5),
            ("examples/scale_4kb.nssa", 4096, 7),
        ];

        for (rel_path, min_caller_bytes, expected_calls) in cases {
            let src = std::fs::read_to_string(rel_path)
                .unwrap_or_else(|e| panic!("failed reading {rel_path}: {e}"));
            let parsed = parse_nssa_call_fn(&src, &reg)
                .unwrap_or_else(|e| panic!("failed parsing {rel_path}: {e}"));
            let art = compile_and_link_scalar_call(&parsed)
                .unwrap_or_else(|e| panic!("failed compiling {rel_path}: {e}"));
            assert!(
                art.caller_len >= min_caller_bytes,
                "{rel_path}: caller_len {} < {min_caller_bytes}",
                art.caller_len
            );
            assert_eq!(art.call_site_count, expected_calls, "{rel_path} call sites");
            assert!(art.linked_text_len > art.caller_len);
            assert_eq!(&art.elf_bytes[..4], &[0x7f, b'E', b'L', b'F']);
            assert!(art.lean_stub.contains("validateScalarCallProg_sound"));
        }
    }

    #[test]
    fn kv_lookup_caller_interpreter_hits_misses_collisions_and_oversize() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = std::fs::read_to_string("examples/kv_lookup_caller.nssa").expect("read kv");
        let parsed = parse_nssa_call_fn(&src, &reg).expect("parse kv");

        // 16 buckets * 64 bytes = 1024 bytes at offset 0; query key placed at offset 1024.
        let table_mask = 15u64;
        let mut mem = vec![0u8; 2048];
        let insert = |m: &mut [u8], key: &[u8], val: u64, probe_offset: usize| {
            let h = fnv1a_ref(key);
            let bucket = ((h.wrapping_add(probe_offset as u64)) & table_mask) as usize;
            let base = bucket * 64;
            m[base..base + 8].copy_from_slice(&1u64.to_le_bytes()); // occupied
            m[base + 8..base + 16].copy_from_slice(&h.to_le_bytes());
            m[base + 16..base + 24].copy_from_slice(&(key.len() as u64).to_le_bytes());
            m[base + 24..base + 32].copy_from_slice(&val.to_le_bytes());
            m[base + 32..base + 32 + key.len()].copy_from_slice(key);
        };

        // Insert direct hit and a linear-probed collision at probe_offset = 2!
        insert(&mut mem, b"btc-usd", 0x1111_2222_3333_4444, 0);
        insert(&mut mem, b"eth-usd", 0x9999_8888_7777_6666, 2);

        // Hit 1 (probe 0)
        mem[1024..1024 + 7].copy_from_slice(b"btc-usd");
        let r1 = eval_scalar_call_fn(&parsed, [0, 1024, 7, table_mask], &mut mem).unwrap();
        assert_eq!(r1, 0x1111_2222_3333_4444);

        // Hit 2 (probe 2 after linear probing)
        mem[1024..1024 + 7].copy_from_slice(b"eth-usd");
        let r2 = eval_scalar_call_fn(&parsed, [0, 1024, 7, table_mask], &mut mem).unwrap();
        assert_eq!(r2, 0x9999_8888_7777_6666);

        // Miss
        mem[1024..1024 + 7].copy_from_slice(b"sol-usd");
        let r3 = eval_scalar_call_fn(&parsed, [0, 1024, 7, table_mask], &mut mem).unwrap();
        assert_eq!(r3, u64::MAX);

        // Oversize key (> 32B) rejected cleanly with -1
        let r4 = eval_scalar_call_fn(&parsed, [0, 1024, 33, table_mask], &mut mem).unwrap();
        assert_eq!(r4, u64::MAX);
    }

    #[test]
    fn net_hdr_validate_2kb_interpreter_valid_and_all_rejection_classes() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = std::fs::read_to_string("examples/net_hdr_validate_2kb.nssa").expect("read net");
        let parsed = parse_nssa_call_fn(&src, &reg).expect("parse net");

        // Valid Ethernet/IPv4/TCP packet with 14-byte payload ("*1\r\n$4\r\nPING\r\n")
        let payload = b"*1\r\n$4\r\nPING\r\n";
        let mut valid_pkt = build_valid_eth_ipv4_tcp_packet(6379, 0x18, payload);
        let len = valid_pkt.len() as u64;
        let ret = eval_scalar_call_fn(&parsed, [0, len, 6379, 0x10], &mut valid_pkt).unwrap();
        assert_eq!(ret, payload.len() as u64);

        // -1: truncated frame
        let ret_trunc = eval_scalar_call_fn(&parsed, [0, 40, 6379, 0x10], &mut valid_pkt).unwrap();
        assert_eq!(ret_trunc, (-1i64) as u64);

        // -2: bad EtherType (ARP 0x0806)
        let mut bad_et = valid_pkt.clone();
        bad_et[13] = 0x06;
        let ret_et = eval_scalar_call_fn(&parsed, [0, len, 6379, 0x10], &mut bad_et).unwrap();
        assert_eq!(ret_et, (-2i64) as u64);

        // -3: bad IPv4 version (IPv6=6)
        let mut bad_ver = valid_pkt.clone();
        bad_ver[14] = 0x65;
        let ret_ver = eval_scalar_call_fn(&parsed, [0, len, 6379, 0x10], &mut bad_ver).unwrap();
        assert_eq!(ret_ver, (-3i64) as u64);

        // -4: TTL == 0
        let mut bad_ttl = valid_pkt.clone();
        bad_ttl[22] = 0;
        let ret_ttl = eval_scalar_call_fn(&parsed, [0, len, 6379, 0x10], &mut bad_ttl).unwrap();
        assert_eq!(ret_ttl, (-4i64) as u64);

        // -5: 1-bit flip in IPv4 header -> rfc1071_cksum_u8 != 0!
        let mut bad_ipck = valid_pkt.clone();
        bad_ipck[19] ^= 0x01;
        let ret_ipck = eval_scalar_call_fn(&parsed, [0, len, 6379, 0x10], &mut bad_ipck).unwrap();
        assert_eq!(ret_ipck, (-5i64) as u64);

        // -6: wrong expected destination port
        let ret_port = eval_scalar_call_fn(&parsed, [0, len, 8080, 0x10], &mut valid_pkt).unwrap();
        assert_eq!(ret_port, (-6i64) as u64);

        // -7: 1-bit flip in TCP payload -> rfc1071_cksum_u8 TCP checksum != 0!
        let mut bad_tcpck = valid_pkt.clone();
        bad_tcpck[54] ^= 0x01;
        let ret_tcpck = eval_scalar_call_fn(&parsed, [0, len, 6379, 0x10], &mut bad_tcpck).unwrap();
        assert_eq!(ret_tcpck, (-7i64) as u64);
    }

    #[test]
    fn iterate_and_if_yield_and_resp_index_callee_compile_and_eval_cleanly() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let resp_hash = &reg
            .get_builtin(BuiltinCalleeKind::RespIndexLfAvx512)
            .raw_text_blake3[..16];

        let src = format!(
            r#"
fn resp_line_sum(buf.u8 %input, buf %out_offsets, %n: i64, %max_off: i64) -> i64 {{
  %cnt = call @resp_index_lf_avx512#{resp_hash}(%input, %out_offsets, %n, %max_off)
  %total = iterate %cnt (%i, %acc = 0) {{
    %byte_off = i64.shl %i, 3
    %pos = buf.load.u64 %out_offsets, %byte_off
    %is_even = i64.and %pos, 1
    %bonus = if %is_even {{
      yield 1
    }} else {{
      yield 2
    }}
    %s1 = i64.add %acc, %pos
    %s2 = i64.add %s1, %bonus
    yield %s2
  }}
  ret %total
}}
"#
        );

        let parsed = parse_nssa_call_fn(&src, &reg).expect("parse resp_line_sum");
        let art = compile_and_link_scalar_call(&parsed).expect("compile resp_line_sum");
        assert_eq!(art.call_site_count, 1);
        assert_eq!(art.link_table[0].canonical_name, "resp_index_lf_avx512");
        assert_eq!(art.link_table[0].byte_len, 191);

        // Input at [0..16): "a\nbc\ndef\n" -> '\n' at offsets 1 (odd->+1), 4 (even->+2), 8 (even->+2)
        // Expected total = (1+1) + (4+2) + (8+2) = 2 + 6 + 10 = 18
        let mut mem = vec![0u8; 128];
        let inp = b"a\nbc\ndef\n";
        mem[..inp.len()].copy_from_slice(inp);
        let res = eval_scalar_call_fn(&parsed, [0, 64, inp.len() as u64, 8], &mut mem).unwrap();
        assert_eq!(res, 18);
    }

    #[test]
    fn elf64_over_4kb_linked_image_has_valid_page_aligned_wx_segments() {
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let src = std::fs::read_to_string("examples/scale_4kb.nssa").expect("read scale_4kb");
        let parsed = parse_nssa_call_fn(&src, &reg).expect("parse scale_4kb");
        let art = compile_and_link_scalar_call(&parsed).expect("compile scale_4kb");

        assert!(art.linked_text_len > 4096);
        let elf = &art.elf_bytes;
        assert_eq!(&elf[0..4], &[0x7f, b'E', b'L', b'F']);
        // Program headers start at offset 64, 5 entries of 56 bytes each:
        // phdr[1] = PT_LOAD RX (p_flags == 5), phdr[2] = PT_LOAD RW (p_flags == 6, p_offset >= 0x3000)
        let rx_flags = u32::from_le_bytes([elf[64 + 56 + 4], elf[64 + 56 + 5], elf[64 + 56 + 6], elf[64 + 56 + 7]]);
        let rw_flags = u32::from_le_bytes([elf[64 + 112 + 4], elf[64 + 112 + 5], elf[64 + 112 + 6], elf[64 + 112 + 7]]);
        let rw_off = u64::from_le_bytes(elf[64 + 112 + 8..64 + 112 + 16].try_into().unwrap());
        assert_eq!(rx_flags, 0x5); // PF_R | PF_X (NO PF_W!)
        assert_eq!(rw_flags, 0x6); // PF_R | PF_W (NO PF_X!)
        assert_eq!(rw_off % 0x1000, 0);
        assert!(rw_off >= 0x3000); // .text at 0x1000..0x21d7 -> .dynamic aligned to 0x3000
    }
}
