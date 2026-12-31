#![forbid(unsafe_code)]

use noble_ssa::flat_eval::{
    eval_store_world_ast_flat_regions, parse_store_world_ast, FlatMemRegion,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::parse_store_world_ssa;
use noble_ssa::structured_frontend::{
    lower_structured_to_nssa, SplitAnnotationKind, WireFieldType, E_STRUCTURED_BOUNDS_OOB,
    E_STRUCTURED_BREAK_OUTSIDE_LOOP, E_STRUCTURED_IMMUTABLE_ASSIGN, E_STRUCTURED_INVALID_EFFECT,
    E_STRUCTURED_LOOP_MUTATION, E_STRUCTURED_NESTING_TOO_DEEP, E_STRUCTURED_NONTERMINAL_RETURN,
    E_STRUCTURED_PARENT_FROZEN, E_STRUCTURED_RAW_POINTER_FORBIDDEN, E_STRUCTURED_RO_WRITE,
    E_STRUCTURED_SHADOWING, E_STRUCTURED_TRAILING_SOURCE, E_STRUCTURED_UNBOUNDED_LOOP_FORBIDDEN,
    E_STRUCTURED_UNINIT_VAR, E_STRUCTURED_UNREACHABLE_AFTER_RETURN, E_STRUCTURED_UNSAFE_FORBIDDEN,
};
use noble_ssa::sw_merkle_bridge::hash_store_world_as_merkle_v2;

fn eval_nssa(nssa_src: &str, args: &[u64], regions: &mut [FlatMemRegion]) -> u64 {
    let prog = parse_store_world_ast(nssa_src).expect("flat_eval AST parse");
    eval_store_world_ast_flat_regions(&prog, args, regions, 1 << 16).expect("flat_eval run")
}

#[test]
fn rfc8439_ct_tag_verify_roundtrip_and_exact_merkle_parity() {
    let structured_src = r#"
@pre readable_const(expected, 16)
@pre readable_const(actual, 16)
fn rfc8439_ct_tag_verify(expected: &[u8], actual: &[u8]) -> i64 {
    let mut diff = 0;
    @invariant(i <= 16)
    for i in 0..16 {
        let a = expected[i];
        let b = actual[i];
        let x = a ^ b;
        diff = diff | x;
    }
    let ok = diff == 0;
    return ok;
}
"#;

    let hand_nssa = r#"
@pre readable_const 0 16
@pre readable_const 1 16
fn hand_ct_verify(buf.u8 %expected, buf.u8 %actual) -> i64 {
  %acc = const 0
  for %idx in 0..16 {
    %ea = buf.load.u8 %expected, %idx
    %eb = buf.load.u8 %actual, %idx
    %dx = i64.xor %ea, %eb
    %acc = i64.or %acc, %dx
  }
  %res = i64.eq %acc, 0
  ret %res
}
"#;

    let lowered = lower_structured_to_nssa(structured_src).expect("lower CT verify");
    assert_eq!(lowered.fn_name(), "rfc8439_ct_tag_verify");
    assert!(!lowered.execution_admitted());
    assert!(!lowered.admitted());
    assert_eq!(lowered.loop_invariants().len(), 1);
    assert_eq!(lowered.loop_invariants()[0].clause, "i <= 16");
    assert!(!lowered.source_spans().is_empty());

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed_lowered = parse_store_world_ssa(lowered.nssa_source(), &reg).expect("parse lowered");
    let parsed_hand = parse_store_world_ssa(hand_nssa, &reg).expect("parse hand .nssa");
    let merkle_hand = hash_store_world_as_merkle_v2(&parsed_hand).expect("hand merkle");

    // Exact alpha-normalized SSA BLAKE3 and unified Merkle BLAKE3 parity!
    assert_eq!(lowered.ssa_blake3().as_str(), parsed_lowered.ssa_blake3());
    assert_eq!(lowered.ssa_blake3().as_str(), parsed_hand.ssa_blake3());
    assert_eq!(lowered.merkle_blake3(), &merkle_hand.merkle_blake3);

    // Evaluate across matching tag + every single 1-bit flip across 16 bytes.
    let tag: Vec<u8> = (0u8..16u8)
        .map(|i| i.wrapping_mul(17).wrapping_add(3))
        .collect();
    let mut reg_l = [
        FlatMemRegion::read_only(0x1000, tag.clone()),
        FlatMemRegion::read_only(0x2000, tag.clone()),
    ];
    let mut reg_h = reg_l.clone();
    assert_eq!(
        eval_nssa(lowered.nssa_source(), &[0x1000, 0x2000], &mut reg_l),
        1
    );
    assert_eq!(eval_nssa(hand_nssa, &[0x1000, 0x2000], &mut reg_h), 1);

    for byte_idx in 0..16 {
        for bit in 0..8 {
            let mut tampered = tag.clone();
            tampered[byte_idx] ^= 1u8 << bit;
            let mut rl = [
                FlatMemRegion::read_only(0x1000, tag.clone()),
                FlatMemRegion::read_only(0x2000, tampered.clone()),
            ];
            let mut rh = rl.clone();
            let got_l = eval_nssa(lowered.nssa_source(), &[0x1000, 0x2000], &mut rl);
            let got_h = eval_nssa(hand_nssa, &[0x1000, 0x2000], &mut rh);
            assert_eq!(got_l, 0);
            assert_eq!(got_l, got_h);
        }
    }
}

#[test]
fn packed_be_wire_struct_view_lowers_and_matches_hand_nssa() {
    let structured_src = r#"
#[repr(packed)]
struct Frame {
    magic: u32be,
    len: u16be,
    flags: u16be,
}

@pre readable_const(rx, 16)
@pre writable_const(tx, 16)
fn parse_and_reply_frame(rx: &[u8], tx: &mut [u8]) -> i64 {
    let hdr = Frame::view(rx, 0);
    let mut out = Frame::view_mut(tx, 0);
    let magic = hdr.magic;
    let len = hdr.len;
    let flags = hdr.flags;
    let mut status = 0;
    if magic == 0x4E4F424C {
        let new_flags = flags | 1;
        out.magic = magic;
        out.len = len;
        out.flags = new_flags;
        status = len;
    } else {
        out.magic = 0;
        out.len = 0;
        out.flags = 0xFFFF;
        status = 0;
    }
    return status;
}
"#;

    let hand_nssa = r#"
@pre readable_const 0 16
@pre writable_const 1 16
fn hand_frame_parser(buf.u8 %rx, buf.u8 %tx) -> i64 {
  %m = buf.load_be.u32 %rx, 0
  %l = buf.load_be.u16 %rx, 4
  %f = buf.load_be.u16 %rx, 6
  %st = const 0
  %is_magic = i64.eq %m, 1313817164
  if %is_magic {
    %nf = i64.or %f, 1
    buf.store_be.u32 %tx, 0, %m
    buf.store_be.u16 %tx, 4, %l
    buf.store_be.u16 %tx, 6, %nf
    %st = copy %l
  } else {
    buf.store_be.u32 %tx, 0, 0
    buf.store_be.u16 %tx, 4, 0
    buf.store_be.u16 %tx, 6, 65535
    %st = const 0
  }
  ret %st
}
"#;

    let lowered = lower_structured_to_nssa(structured_src).expect("lower packed BE struct");
    assert_eq!(lowered.packed_structs().len(), 1);
    let fdef = &lowered.packed_structs()[0];
    assert_eq!(fdef.name, "Frame");
    assert_eq!(fdef.total_bytes, 8);
    assert_eq!(fdef.fields[0].ty, WireFieldType::U32Be);
    assert_eq!(fdef.fields[1].offset, 4);
    assert_eq!(fdef.fields[2].offset, 6);
    assert!(lowered.nssa_source().contains("buf.load_be.u32"));
    assert!(lowered.nssa_source().contains("buf.store_be.u16"));

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed_hand = parse_store_world_ssa(hand_nssa, &reg).expect("parse hand");
    let merkle_hand = hash_store_world_as_merkle_v2(&parsed_hand).expect("hand merkle");
    assert_eq!(lowered.ssa_blake3().as_str(), parsed_hand.ssa_blake3());
    assert_eq!(lowered.merkle_blake3(), &merkle_hand.merkle_blake3);

    // Valid frame: magic = "NOBL" (0x4E4F424C), len = 0x0123 (291), flags = 0x0040.
    let mut rx_valid = vec![0u8; 16];
    rx_valid[0..4].copy_from_slice(&0x4E4F_424Cu32.to_be_bytes());
    rx_valid[4..6].copy_from_slice(&291u16.to_be_bytes());
    rx_valid[6..8].copy_from_slice(&0x0040u16.to_be_bytes());

    let mut rl = [
        FlatMemRegion::read_only(0x1000, rx_valid.clone()),
        FlatMemRegion::writable(0x2000, vec![0u8; 16]),
    ];
    let mut rh = rl.clone();
    let ret_l = eval_nssa(lowered.nssa_source(), &[0x1000, 0x2000], &mut rl);
    let ret_h = eval_nssa(hand_nssa, &[0x1000, 0x2000], &mut rh);
    assert_eq!(ret_l, 291);
    assert_eq!(ret_l, ret_h);
    assert_eq!(rl[1].bytes, rh[1].bytes);
    assert_eq!(&rl[1].bytes[0..4], &0x4E4F_424Cu32.to_be_bytes());
    assert_eq!(&rl[1].bytes[4..6], &291u16.to_be_bytes());
    assert_eq!(&rl[1].bytes[6..8], &0x0041u16.to_be_bytes());

    // Invalid magic frame.
    let mut rx_bad = rx_valid;
    rx_bad[0] ^= 0x01;
    let mut rl2 = [
        FlatMemRegion::read_only(0x1000, rx_bad),
        FlatMemRegion::writable(0x2000, vec![0u8; 16]),
    ];
    let mut rh2 = rl2.clone();
    assert_eq!(
        eval_nssa(lowered.nssa_source(), &[0x1000, 0x2000], &mut rl2),
        0
    );
    assert_eq!(eval_nssa(hand_nssa, &[0x1000, 0x2000], &mut rh2), 0);
    assert_eq!(rl2[1].bytes, rh2[1].bytes);
    assert_eq!(&rl2[1].bytes[6..8], &[0xFF, 0xFF]);
}

#[test]
fn bounded_loop_checksum_and_effects_and_split_mut_parity() {
    let structured_src = r#"
@pre readable_slice(data, n, 256)
@pre writable_const(out, 32)
@pre arg_bounds(n, 0, 256)
fn checksum_and_split(data: &[u8], out: &mut [u8], n: u64) uses { Clock, Crypto } -> i64 {
    let mut acc = 0x1234;
    for i in 0..n @invariant(i <= n) {
        let byte = data[i];
        let is_zero = byte == 0;
        break_if(is_zero);
        acc = ((acc << 5) + acc) ^ byte;
    }
    split_mut(out, 16) { |hdr, tail|
        hdr.store_be_u64(0, acc);
        hdr.store_be_u64(8, n);
        tail.store_le_u64(0, acc ^ 0x55AA);
    }
    par_split_mut(out, 16) { |p0, p1|
        let v0 = p0.load_be_u64(0);
        p1.store_be_u64(8, v0);
    }
    return acc;
}
"#;

    let lowered = lower_structured_to_nssa(structured_src).expect("lower checksum+split");
    assert_eq!(lowered.declared_effects(), &["Clock", "Crypto"]);
    assert_eq!(lowered.loop_invariants().len(), 1);
    assert_eq!(lowered.split_annotations().len(), 2);
    assert_eq!(
        lowered.split_annotations()[0].kind,
        SplitAnnotationKind::SplitMut
    );
    assert_eq!(lowered.split_annotations()[0].left_len, 16);
    assert_eq!(lowered.split_annotations()[0].right_offset, 16);
    assert_eq!(lowered.split_annotations()[0].right_len, 16);
    assert_eq!(
        lowered.split_annotations()[1].kind,
        SplitAnnotationKind::ParSplitMut
    );

    let input = b"NOBLE\x00IGNORED".to_vec();
    let mut expected_acc: u64 = 0x1234;
    for &b in b"NOBLE" {
        expected_acc = expected_acc.wrapping_shl(5).wrapping_add(expected_acc) ^ u64::from(b);
    }

    let mut regions = [
        FlatMemRegion::read_only(0x1000, input.clone()),
        FlatMemRegion::writable(0x2000, vec![0u8; 32]),
    ];
    let got = eval_nssa(
        lowered.nssa_source(),
        &[0x1000, 0x2000, input.len() as u64],
        &mut regions,
    );
    assert_eq!(got, expected_acc);
    assert_eq!(&regions[1].bytes[0..8], &expected_acc.to_be_bytes());
    assert_eq!(
        &regions[1].bytes[8..16],
        &(input.len() as u64).to_be_bytes()
    );
    assert_eq!(
        &regions[1].bytes[16..24],
        &(expected_acc ^ 0x55AA).to_le_bytes()
    );
    assert_eq!(&regions[1].bytes[24..32], &expected_acc.to_be_bytes());
}

#[test]
fn alpha_invariance_across_renamed_structured_programs() {
    let a = r#"
fn mix_a(x: u64, y: u64) -> u64 {
    let t = (x ^ y) + (x & 0xFF);
    return t;
}
"#;
    let b = r#"
fn completely_different_name(alpha: u64, beta: u64) -> i64 {
    let renamed = (alpha ^ beta) + (alpha & 255);
    return renamed;
}
"#;
    let la = lower_structured_to_nssa(a).expect("lower a");
    let lb = lower_structured_to_nssa(b).expect("lower b");
    assert_eq!(la.ssa_blake3(), lb.ssa_blake3());
    assert_eq!(la.merkle_blake3(), lb.merkle_blake3());
    assert_ne!(la.structured_source_blake3(), lb.structured_source_blake3());
}

#[test]
fn negative_controls_fail_closed_with_exact_error_codes() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "unsafe_keyword",
            "fn bad(x: u64) -> i64 { unsafe { let y = x; } return x; }",
            E_STRUCTURED_UNSAFE_FORBIDDEN,
        ),
        (
            "raw_const_ptr",
            "fn bad(p: *const u8) -> i64 { return 0; }",
            E_STRUCTURED_RAW_POINTER_FORBIDDEN,
        ),
        (
            "raw_mut_ptr",
            "fn bad(p: *mut u8) -> i64 { return 0; }",
            E_STRUCTURED_RAW_POINTER_FORBIDDEN,
        ),
        (
            "while_loop",
            "fn bad(x: u64) -> i64 { while x > 0 { break; } return x; }",
            E_STRUCTURED_UNBOUNDED_LOOP_FORBIDDEN,
        ),
        (
            "infinite_loop",
            "fn bad(x: u64) -> i64 { loop { break; } return x; }",
            E_STRUCTURED_UNBOUNDED_LOOP_FORBIDDEN,
        ),
        (
            "uninit_var",
            "fn bad(x: u64) -> i64 { let y = x + ghost; return y; }",
            E_STRUCTURED_UNINIT_VAR,
        ),
        (
            "shadowing_local",
            "fn bad(x: u64) -> i64 { let a = x; let a = 1; return a; }",
            E_STRUCTURED_SHADOWING,
        ),
        (
            "shadowing_param",
            "fn bad(x: u64) -> i64 { let x = 1; return x; }",
            E_STRUCTURED_SHADOWING,
        ),
        (
            "trailing_garbage",
            "fn ok(x: u64) -> i64 { return x; } garbage",
            E_STRUCTURED_TRAILING_SOURCE,
        ),
        (
            "immutable_reassign",
            "fn bad(x: u64) -> i64 { let a = x; a = 2; return a; }",
            E_STRUCTURED_IMMUTABLE_ASSIGN,
        ),
        (
            "ro_buf_write",
            "@pre readable_const(buf, 8) fn bad(buf: &[u8]) -> i64 { buf[0] = 1; return 0; }",
            E_STRUCTURED_RO_WRITE,
        ),
        (
            "packed_struct_oob",
            "#[repr(packed)] struct H { a: u64be, b: u64be } @pre readable_const(buf, 8) fn bad(buf: &[u8]) -> i64 { let h = H::view(buf, 0); return h.a; }",
            E_STRUCTURED_BOUNDS_OOB,
        ),
        (
            "parent_frozen_in_split",
            "@pre writable_const(buf, 16) fn bad(buf: &mut [u8]) -> i64 { split_mut(buf, 8) { |l, r| buf[0] = 1; } return 0; }",
            E_STRUCTURED_PARENT_FROZEN,
        ),
        (
            "mutate_loop_bound",
            "fn bad(x: u64) -> i64 { let mut n = x; for i in 0..n { n = 0; } return n; }",
            E_STRUCTURED_LOOP_MUTATION,
        ),
        (
            "break_outside_loop",
            "fn bad(x: u64) -> i64 { break; return x; }",
            E_STRUCTURED_BREAK_OUTSIDE_LOOP,
        ),
        (
            "nonterminal_return",
            "fn bad(x: u64) -> i64 { if x > 0 { return 1; } return 0; }",
            E_STRUCTURED_NONTERMINAL_RETURN,
        ),
        (
            "unreachable_after_return",
            "fn bad(x: u64) -> i64 { return x; let y = 1; }",
            E_STRUCTURED_UNREACHABLE_AFTER_RETURN,
        ),
        (
            "invalid_effect",
            "fn bad(x: u64) uses { RootShell } -> i64 { return x; }",
            E_STRUCTURED_INVALID_EFFECT,
        ),
        (
            "struct_view_read_in_split_mut",
            "#[repr(packed)] struct H { a: u64be } @pre writable_const(buf, 16) fn bad(buf: &mut [u8]) -> i64 { let v = H::view(buf, 0); let mut out = 0; split_mut(buf, 8) { |l, r| out = v.a; } return out; }",
            E_STRUCTURED_PARENT_FROZEN,
        ),
        (
            "struct_view_write_in_split_mut",
            "#[repr(packed)] struct H { a: u64be } @pre writable_const(buf, 16) fn bad(buf: &mut [u8]) -> i64 { let mut v = H::view_mut(buf, 0); split_mut(buf, 8) { |l, r| v.a = 1; } return 0; }",
            E_STRUCTURED_PARENT_FROZEN,
        ),
        (
            "struct_view_read_in_par_split_mut",
            "#[repr(packed)] struct H { a: u64be } @pre writable_const(buf, 16) fn bad(buf: &mut [u8]) -> i64 { let v = H::view(buf, 0); let mut out = 0; par_split_mut(buf, 8) { |l, r| out = v.a; } return out; }",
            E_STRUCTURED_PARENT_FROZEN,
        ),
        (
            "struct_view_write_in_par_split_mut",
            "#[repr(packed)] struct H { a: u64be } @pre writable_const(buf, 16) fn bad(buf: &mut [u8]) -> i64 { let mut v = H::view_mut(buf, 0); par_split_mut(buf, 8) { |l, r| v.a = 2; } return 0; }",
            E_STRUCTURED_PARENT_FROZEN,
        ),
        (
            "struct_view_nested_split_ancestor_frozen",
            "#[repr(packed)] struct H { a: u64be } @pre writable_const(buf, 32) fn bad(buf: &mut [u8]) -> i64 { split_mut(buf, 16) { |l, r| let mut v = H::view_mut(l, 0); split_mut(l, 8) { |ll, lr| v.a = 3; } } return 0; }",
            E_STRUCTURED_PARENT_FROZEN,
        ),
        (
            "buf_mut_only_readable_const_pre",
            "@pre readable_const(out, 16) fn bad(out: &mut [u8]) -> i64 { out[0] = 1; return 0; }",
            E_STRUCTURED_RO_WRITE,
        ),
        (
            "buf_mut_missing_writable_pre",
            "fn bad(out: &mut [u8]) -> i64 { return 0; }",
            E_STRUCTURED_RO_WRITE,
        ),
    ];

    for (label, src, expected_code) in cases {
        let err =
            lower_structured_to_nssa(src).expect_err(&format!("case `{label}` must fail closed"));
        assert_eq!(
            err.code(),
            *expected_code,
            "case `{label}` expected `{expected_code}`, got `{}` ({})",
            err.code(),
            err.message()
        );
    }
}

#[test]
fn deeply_nested_primary_expressions_fail_closed_with_depth_limit() {
    let mut slt_expr = String::from("x");
    for _ in 0..70 {
        slt_expr = format!("slt({slt_expr}, 1)");
    }
    let slt_src = format!("fn deep_slt(x: u64) -> i64 {{ return {slt_expr}; }}");
    let err_slt = lower_structured_to_nssa(&slt_src).expect_err("deep slt must fail closed");
    assert_eq!(err_slt.code(), E_STRUCTURED_NESTING_TOO_DEEP);

    let mut sle_expr = String::from("x");
    for _ in 0..70 {
        sle_expr = format!("sle({sle_expr}, 1)");
    }
    let sle_src = format!("fn deep_sle(x: u64) -> i64 {{ return {sle_expr}; }}");
    let err_sle = lower_structured_to_nssa(&sle_src).expect_err("deep sle must fail closed");
    assert_eq!(err_sle.code(), E_STRUCTURED_NESTING_TOO_DEEP);

    let mut idx_expr = String::from("0");
    for _ in 0..70 {
        idx_expr = format!("buf[{idx_expr}]");
    }
    let idx_src = format!(
        "@pre readable_const(buf, 256) fn deep_idx(buf: &[u8]) -> i64 {{ return {idx_expr}; }}"
    );
    let err_idx = lower_structured_to_nssa(&idx_src).expect_err("deep buf[] must fail closed");
    assert_eq!(err_idx.code(), E_STRUCTURED_NESTING_TOO_DEEP);

    let mut load_expr = String::from("0");
    for _ in 0..70 {
        load_expr = format!("buf.load_u8({load_expr})");
    }
    let load_src = format!(
        "@pre readable_const(buf, 256) fn deep_load(buf: &[u8]) -> i64 {{ return {load_expr}; }}"
    );
    let err_load =
        lower_structured_to_nssa(&load_src).expect_err("deep buf.load_u8 must fail closed");
    assert_eq!(err_load.code(), E_STRUCTURED_NESTING_TOO_DEEP);
}

#[test]
fn inv15_structured_frontend_contains_zero_command_new_or_unsafe() {
    let src = include_str!("../src/structured_frontend.rs");
    assert!(!src.contains("std::process"));
    assert!(!src.contains("Command::new"));
    assert!(src.starts_with("#![forbid(unsafe_code)]"));
}
