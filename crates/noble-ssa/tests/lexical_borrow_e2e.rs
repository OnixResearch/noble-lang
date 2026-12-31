#![forbid(unsafe_code)]

use noble_ssa::lexical_borrow::{
    check_and_lower_program, check_and_lower_source, parse_lexical_borrow_program, record_universe,
    AccessWidth, BorrowType, DisjointReason, LexicalBorrowErrorCode, LexicalBorrowParam,
    LexicalBorrowProgram, LexicalBorrowStmt, RecordField, ScalarOperand, Universe,
    LEXICAL_BORROW_DOMAIN,
};

#[test]
fn austral_universe_and_viral_record_linearity() {
    assert_eq!(BorrowType::ScalarU64.universe(), Universe::Free);
    assert_eq!(
        BorrowType::LinearRegion { cap_len: 64 }.universe(),
        Universe::Linear
    );
    assert_eq!(
        BorrowType::SharedSlice { parent_root: 0 }.universe(),
        Universe::Linear
    );
    assert_eq!(
        BorrowType::MutSlice { parent_root: 0 }.universe(),
        Universe::Linear
    );

    let free_record = vec![
        RecordField {
            name: "len".to_string(),
            ty: BorrowType::ScalarU64,
        },
        RecordField {
            name: "crc".to_string(),
            ty: BorrowType::ScalarU64,
        },
    ];
    assert_eq!(record_universe(&free_record), Universe::Free);

    let linear_record = vec![
        RecordField {
            name: "len".to_string(),
            ty: BorrowType::ScalarU64,
        },
        RecordField {
            name: "pkt".to_string(),
            ty: BorrowType::LinearRegion { cap_len: 64 },
        },
    ];
    assert_eq!(record_universe(&linear_record), Universe::Linear);

    let borrowed_record = vec![
        RecordField {
            name: "tag".to_string(),
            ty: BorrowType::ScalarU64,
        },
        RecordField {
            name: "slice".to_string(),
            ty: BorrowType::MutSlice { parent_root: 0 },
        },
    ];
    assert_eq!(record_universe(&borrowed_record), Universe::Linear);
}

#[test]
fn positive_two_way_split_mut_discharges_disjointness() {
    let src = r#"
fn two_way_split(buf: linear_region(64), tag: u64) -> u64 {
  split_mut(buf, 16) { |left, right|
    store.u64 left[0] = tag;
    let v = load.u64 left[0];
    store.u64 right[0] = v;
    store.u8 right[47] = 255;
  }
  consume(buf);
  ret tag;
}
"#;
    let checked = check_and_lower_source(src).expect("2-way split_mut must verify");
    assert_eq!(checked.fn_name(), "two_way_split");
    assert!(!checked.execution_admitted());
    assert!(!checked.admitted());
    assert_eq!(checked.obligations().len(), 1);
    assert_eq!(checked.disjoint_witnesses().len(), 1);

    let ob = &checked.obligations()[0];
    assert_eq!(ob.left_name(), "left");
    assert_eq!(ob.right_name(), "right");
    assert_eq!(ob.left_root_id(), 0);
    assert_eq!(ob.right_root_id(), 0);
    assert_eq!((ob.left_offset(), ob.left_len()), (0, 16));
    assert_eq!((ob.right_offset(), ob.right_len()), (16, 48));
    assert_eq!(ob.reason(), DisjointReason::LeftBeforeRight);
    assert!(ob.is_discharged());

    let w = &checked.disjoint_witnesses()[0];
    assert_eq!(w.left_name(), "left");
    assert_eq!(w.right_name(), "right");
    assert_eq!(w.reason(), DisjointReason::LeftBeforeRight);

    assert_eq!(checked.lowered_accesses().len(), 4);
    assert_eq!(checked.lowered_accesses()[2].root_offset(), 16);
    assert_eq!(checked.lowered_accesses()[2].width(), AccessWidth::U64);
    assert!(checked.lowered_accesses()[2].is_write());
    assert_eq!(checked.lowered_accesses()[3].root_offset(), 63);
    assert_eq!(checked.lowered_accesses()[3].width(), AccessWidth::U8);
    assert!(checked
        .lowered_nssa()
        .contains("pre.disjoint: left[root#0 0..16] || right[root#0 16..64]"));
}

#[test]
fn positive_nested_three_way_split_mut_header_payload_mac() {
    let src = r#"
fn packet_three_way(pkt: linear_region(64), key: u64) -> u64 {
  split_mut(pkt, 16) { |hdr, rest|
    store.u64 hdr[0] = key;
    split_mut(rest, 32) { |payload, mac|
      let h = load.u64 hdr[0];
      let x = xor(h, key);
      store.u64 payload[0] = x;
      store.u64 mac[0] = h;
      store.u64 mac[8] = x;
    }
  }
  consume(pkt);
  ret key;
}
"#;
    let checked = check_and_lower_source(src).expect("3-way nested split_mut must verify");
    assert!(!checked.execution_admitted());
    assert!(!checked.admitted());

    let pairs: Vec<(&str, &str, u64, u64, u64, u64)> = checked
        .obligations()
        .iter()
        .map(|o| {
            assert!(o.is_discharged());
            (
                o.left_name(),
                o.right_name(),
                o.left_offset(),
                o.left_len(),
                o.right_offset(),
                o.right_len(),
            )
        })
        .collect();

    assert!(pairs.contains(&("hdr", "rest", 0, 16, 16, 48)));
    assert!(pairs.contains(&("payload", "mac", 16, 32, 48, 16)));
    assert!(pairs.contains(&("hdr", "payload", 0, 16, 16, 32)));
    assert!(pairs.contains(&("hdr", "mac", 0, 16, 48, 16)));
    assert_eq!(checked.disjoint_witnesses().len(), 4);
    assert_eq!(checked.lowered_accesses().len(), 5);
    assert_eq!(checked.lowered_accesses()[4].root_offset(), 56);
}

#[test]
fn positive_borrow_ro_shared_reads_and_borrow_mut_restoration() {
    let src = r#"
fn ro_then_mut_restore(buf: linear_region(32), seed: u64) -> u64 {
  borrow_ro(buf) { |r1|
    let a = load.u64 r1[0];
    borrow_ro(buf) { |r2|
      let b = load.u64 r2[8];
      let c = add(a, b);
      let d = add(c, seed);
    }
  }
  borrow_mut(buf) { |m|
    store.u64 m[0] = seed;
    store.u64 m[24] = 99;
  }
  let final_v = load.u64 buf[0];
  store.u64 buf[8] = final_v;
  consume(buf);
  ret final_v;
}
"#;
    let checked = check_and_lower_source(src).expect("borrow_ro + borrow_mut restore must verify");
    assert_eq!(checked.lowered_accesses().len(), 6);
    assert!(!checked.lowered_accesses()[0].is_write());
    assert!(!checked.lowered_accesses()[1].is_write());
    assert!(checked.lowered_accesses()[2].is_write());
    assert!(checked.lowered_accesses()[3].is_write());
    assert!(!checked.lowered_accesses()[4].is_write());
    assert!(checked.lowered_accesses()[5].is_write());
}

#[test]
fn positive_linear_move_and_distinct_root_witness() {
    let src = r#"
fn two_roots(a: linear_region(16), b: linear_region(16)) -> u64 {
  borrow_mut(a) { |ma|
    borrow_mut(b) { |mb|
      let x = load.u64 ma[0];
      store.u64 mb[0] = x;
    }
  }
  let a2 = move(a);
  consume(a2);
  consume(b);
  ret 0;
}
"#;
    let checked = check_and_lower_source(src).expect("two distinct roots + move must verify");
    assert_eq!(checked.disjoint_witnesses().len(), 2);
    for w in checked.disjoint_witnesses() {
        assert_eq!(w.reason(), DisjointReason::DistinctRoots);
        assert_ne!(w.left_root_id(), w.right_root_id());
    }
    assert!(checked
        .disjoint_witnesses()
        .iter()
        .any(|w| w.left_name() == "ma" && w.right_name() == "mb"));
}

#[test]
fn deterministic_blake3_witness_digest_and_sensitivity() {
    assert_eq!(LEXICAL_BORROW_DOMAIN, "noble-lexical-borrow/v1");
    let src_a = r#"
fn det(buf: linear_region(32)) -> u64 {
  split_mut(buf, 16) { |l, r|
    store.u64 l[0] = 7;
    store.u64 r[0] = 9;
  }
  consume(buf);
  ret 1;
}
"#;
    let src_b = r#"
fn det(buf: linear_region(32)) -> u64 {
  split_mut(buf, 8) { |l, r|
    store.u64 l[0] = 7;
    store.u64 r[0] = 9;
  }
  consume(buf);
  ret 1;
}
"#;
    let c1 = check_and_lower_source(src_a).expect("src_a must verify");
    let c2 = check_and_lower_source(src_a).expect("src_a repeat must verify");
    let c3 = check_and_lower_source(src_b).expect("src_b must verify");
    assert_eq!(c1.digest_blake3().len(), 64);
    assert_eq!(c1.digest_blake3(), c2.digest_blake3());
    assert_ne!(c1.digest_blake3(), c3.digest_blake3());
}

#[test]
fn neg_mut_alias_rejected() {
    let double_mut = r#"
fn bad_double_mut(buf: linear_region(32)) -> u64 {
  borrow_mut(buf) { |m1|
    borrow_mut(buf) { |m2|
      store.u64 m1[0] = 1;
      store.u64 m2[0] = 2;
    }
  }
  consume(buf);
  ret 0;
}
"#;
    let err1 = check_and_lower_source(double_mut).expect_err("double mut borrow must fail");
    assert_eq!(err1.code, LexicalBorrowErrorCode::MutAlias);
    assert_eq!(err1.code_str(), "E_LB_MUT_ALIAS");

    let mut_while_ro = r#"
fn bad_mut_while_ro(buf: linear_region(32)) -> u64 {
  borrow_ro(buf) { |ro|
    borrow_mut(buf) { |m|
      store.u64 m[0] = 1;
    }
  }
  consume(buf);
  ret 0;
}
"#;
    let err2 = check_and_lower_source(mut_while_ro).expect_err("mut while ro must fail");
    assert_eq!(err2.code, LexicalBorrowErrorCode::MutAlias);
    assert_eq!(err2.code_str(), "E_LB_MUT_ALIAS");

    let overlapping_split = r#"
fn bad_overlap_split(buf: linear_region(64)) -> u64 {
  split_subranges_mut(buf, 0, 32, 16, 32) { |l, r|
    store.u64 l[16] = 1;
    store.u64 r[0] = 2;
  }
  consume(buf);
  ret 0;
}
"#;
    let err3 = check_and_lower_source(overlapping_split).expect_err("overlapping split must fail");
    assert_eq!(err3.code, LexicalBorrowErrorCode::MutAlias);
    assert_eq!(err3.code_str(), "E_LB_MUT_ALIAS");
}

#[test]
fn neg_write_through_ro_rejected() {
    let write_ro = r#"
fn bad_write_ro(buf: linear_region(32)) -> u64 {
  borrow_ro(buf) { |ro|
    store.u64 ro[0] = 42;
  }
  consume(buf);
  ret 0;
}
"#;
    let err1 = check_and_lower_source(write_ro).expect_err("write through SharedSlice must fail");
    assert_eq!(err1.code, LexicalBorrowErrorCode::WriteThroughRo);
    assert_eq!(err1.code_str(), "E_LB_WRITE_THROUGH_RO");

    let upgrade_ro = r#"
fn bad_upgrade_ro(buf: linear_region(32)) -> u64 {
  borrow_ro(buf) { |ro|
    borrow_mut(ro) { |m|
      store.u64 m[0] = 1;
    }
  }
  consume(buf);
  ret 0;
}
"#;
    let err2 = check_and_lower_source(upgrade_ro).expect_err("borrow_mut on SharedSlice must fail");
    assert_eq!(err2.code, LexicalBorrowErrorCode::WriteThroughRo);
    assert_eq!(err2.code_str(), "E_LB_WRITE_THROUGH_RO");
}

#[test]
fn neg_parent_frozen_rejected() {
    let read_parent_in_mut = r#"
fn bad_parent_read(buf: linear_region(32)) -> u64 {
  borrow_mut(buf) { |m|
    let x = load.u64 buf[0];
    store.u64 m[0] = x;
  }
  consume(buf);
  ret 0;
}
"#;
    let err1 = check_and_lower_source(read_parent_in_mut)
        .expect_err("reading frozen parent inside borrow_mut must fail");
    assert_eq!(err1.code, LexicalBorrowErrorCode::ParentFrozen);
    assert_eq!(err1.code_str(), "E_LB_PARENT_FROZEN");

    let write_parent_in_split = r#"
fn bad_parent_write_split(buf: linear_region(32)) -> u64 {
  split_mut(buf, 16) { |l, r|
    store.u64 buf[0] = 9;
  }
  consume(buf);
  ret 0;
}
"#;
    let err2 = check_and_lower_source(write_parent_in_split)
        .expect_err("writing frozen parent inside split_mut must fail");
    assert_eq!(err2.code, LexicalBorrowErrorCode::ParentFrozen);
    assert_eq!(err2.code_str(), "E_LB_PARENT_FROZEN");
}

#[test]
fn neg_linear_leak_rejected() {
    let leaked_param = r#"
fn bad_leak(buf: linear_region(32)) -> u64 {
  borrow_mut(buf) { |m|
    store.u64 m[0] = 5;
  }
  ret 0;
}
"#;
    let err1 =
        check_and_lower_source(leaked_param).expect_err("unconsumed linear region must fail");
    assert_eq!(err1.code, LexicalBorrowErrorCode::LinearLeak);
    assert_eq!(err1.code_str(), "E_LB_LINEAR_LEAK");

    let leaked_moved = r#"
fn bad_leak_moved(buf: linear_region(32)) -> u64 {
  let buf2 = move(buf);
  ret 0;
}
"#;
    let err2 = check_and_lower_source(leaked_moved).expect_err("unconsumed moved region must fail");
    assert_eq!(err2.code, LexicalBorrowErrorCode::LinearLeak);
    assert_eq!(err2.code_str(), "E_LB_LINEAR_LEAK");
}

#[test]
fn neg_linear_use_after_move_rejected() {
    let double_consume = r#"
fn bad_double_consume(buf: linear_region(32)) -> u64 {
  consume(buf);
  consume(buf);
  ret 0;
}
"#;
    let err1 = check_and_lower_source(double_consume).expect_err("double consume must fail");
    assert_eq!(err1.code, LexicalBorrowErrorCode::LinearUseAfterMove);
    assert_eq!(err1.code_str(), "E_LB_LINEAR_USE_AFTER_MOVE");

    let borrow_after_move = r#"
fn bad_borrow_after_move(buf: linear_region(32)) -> u64 {
  let buf2 = move(buf);
  borrow_ro(buf) { |ro|
    let x = load.u64 ro[0];
  }
  consume(buf2);
  ret 0;
}
"#;
    let err2 = check_and_lower_source(borrow_after_move).expect_err("borrow after move must fail");
    assert_eq!(err2.code, LexicalBorrowErrorCode::LinearUseAfterMove);
    assert_eq!(err2.code_str(), "E_LB_LINEAR_USE_AFTER_MOVE");
}

#[test]
fn neg_split_oob_and_access_oob_rejected() {
    let oob_split = r#"
fn bad_split_oob(buf: linear_region(32)) -> u64 {
  split_mut(buf, 33) { |l, r|
    store.u8 l[0] = 1;
  }
  consume(buf);
  ret 0;
}
"#;
    let err1 = check_and_lower_source(oob_split).expect_err("split_mut mid > len must fail");
    assert_eq!(err1.code, LexicalBorrowErrorCode::SplitOob);
    assert_eq!(err1.code_str(), "E_LB_SPLIT_OOB");

    let oob_access = r#"
fn bad_access_oob(buf: linear_region(32)) -> u64 {
  split_mut(buf, 16) { |hdr, rest|
    let bad = load.u64 hdr[12];
  }
  consume(buf);
  ret 0;
}
"#;
    let err2 = check_and_lower_source(oob_access).expect_err("pre-wrap OOB load must fail");
    assert_eq!(err2.code, LexicalBorrowErrorCode::AccessOob);
    assert_eq!(err2.code_str(), "E_LB_ACCESS_OOB");
}

#[test]
fn neg_borrow_escape_rejected() {
    let use_after_scope = r#"
fn bad_use_after_scope(buf: linear_region(32)) -> u64 {
  split_mut(buf, 16) { |l, r|
    store.u64 l[0] = 1;
  }
  store.u64 l[0] = 2;
  consume(buf);
  ret 0;
}
"#;
    let err1 = check_and_lower_source(use_after_scope)
        .expect_err("using borrowed slice after scope exit must fail");
    assert_eq!(err1.code, LexicalBorrowErrorCode::BorrowEscape);
    assert_eq!(err1.code_str(), "E_LB_BORROW_ESCAPE");

    let move_borrow = r#"
fn bad_move_borrow(buf: linear_region(32)) -> u64 {
  borrow_mut(buf) { |m|
    let escaped = move(m);
  }
  consume(buf);
  ret 0;
}
"#;
    let err2 = check_and_lower_source(move_borrow).expect_err("moving a MutSlice must fail");
    assert_eq!(err2.code, LexicalBorrowErrorCode::BorrowEscape);
    assert_eq!(err2.code_str(), "E_LB_BORROW_ESCAPE");

    let return_borrow = r#"
fn bad_ret_in_borrow(buf: linear_region(32)) -> u64 {
  borrow_ro(buf) { |ro|
    ret ro;
  }
  consume(buf);
  ret 0;
}
"#;
    let err3 = check_and_lower_source(return_borrow).expect_err("returning from borrow must fail");
    assert_eq!(err3.code, LexicalBorrowErrorCode::BorrowEscape);
    assert_eq!(err3.code_str(), "E_LB_BORROW_ESCAPE");
}

#[test]
fn neg_trailing_source_rejected() {
    let trailing = r#"
fn ok_fn(buf: linear_region(16)) -> u64 {
  consume(buf);
  ret 0;
}
extra_garbage
"#;
    let err = parse_lexical_borrow_program(trailing).expect_err("trailing source must fail");
    assert_eq!(err.code, LexicalBorrowErrorCode::TrailingSource);
    assert_eq!(err.code_str(), "E_LB_TRAILING_SOURCE");
}

#[test]
fn empty_slice_disjointness_labeled_empty_slice() {
    // split_mut at mid = 0 produces left=[0..0), right=[0..32) -> EmptySlice (not LeftBeforeRight).
    let left_empty_src = r#"
fn split_zero(buf: linear_region(32)) -> u64 {
  split_mut(buf, 0) { |left, right|
    store.u64 right[0] = 7;
  }
  consume(buf);
  ret 0;
}
"#;
    let checked_left = check_and_lower_source(left_empty_src).expect("mid=0 split must verify");
    assert_eq!(checked_left.obligations().len(), 1);
    assert_eq!(
        checked_left.obligations()[0].reason(),
        DisjointReason::EmptySlice
    );
    assert_eq!(
        checked_left.disjoint_witnesses()[0].reason(),
        DisjointReason::EmptySlice
    );

    // split_mut at mid = 32 produces left=[0..32), right=[32..32) -> EmptySlice.
    let right_empty_src = r#"
fn split_end(buf: linear_region(32)) -> u64 {
  split_mut(buf, 32) { |left, right|
    store.u64 left[0] = 9;
  }
  consume(buf);
  ret 0;
}
"#;
    let checked_right = check_and_lower_source(right_empty_src).expect("mid=32 split must verify");
    assert_eq!(
        checked_right.obligations()[0].reason(),
        DisjointReason::EmptySlice
    );

    // Empty subrange sitting strictly inside a non-empty subrange: [16..16) vs [0..32) -> EmptySlice.
    let interior_empty_src = r#"
fn split_interior_empty(buf: linear_region(32)) -> u64 {
  split_subranges_mut(buf, 16, 0, 0, 32) { |empty, full|
    store.u64 full[0] = 11;
  }
  consume(buf);
  ret 0;
}
"#;
    let checked_interior =
        check_and_lower_source(interior_empty_src).expect("interior empty subrange must verify");
    assert_eq!(
        checked_interior.obligations()[0].reason(),
        DisjointReason::EmptySlice
    );
}

#[test]
fn direct_ast_enforces_saw_return_and_valid_identifiers() {
    // Missing top-level return rejected on direct AST input.
    let missing_ret_ast = LexicalBorrowProgram {
        fn_name: "no_return".to_string(),
        params: vec![LexicalBorrowParam {
            name: "buf".to_string(),
            ty: BorrowType::LinearRegion { cap_len: 16 },
        }],
        body: vec![LexicalBorrowStmt::Consume {
            region: "buf".to_string(),
        }],
    };
    let err_no_ret = check_and_lower_program(&missing_ret_ast)
        .expect_err("direct AST missing Return must fail");
    assert_eq!(err_no_ret.code, LexicalBorrowErrorCode::Syntax);

    // Missing top-level return rejected via source text too.
    let missing_ret_src = r#"
fn no_ret_src(buf: linear_region(16)) -> u64 {
  consume(buf);
}
"#;
    let err_no_ret_src =
        check_and_lower_source(missing_ret_src).expect_err("source missing ret must fail");
    assert_eq!(err_no_ret_src.code, LexicalBorrowErrorCode::Syntax);

    // Invalid binding identifier in direct AST LetConst.
    let bad_let_ident = LexicalBorrowProgram {
        fn_name: "bad_let".to_string(),
        params: Vec::new(),
        body: vec![
            LexicalBorrowStmt::LetConst {
                dst: "bad\nret 0".to_string(),
                value: 1,
            },
            LexicalBorrowStmt::Return {
                value: ScalarOperand::Const(0),
            },
        ],
    };
    let err_bad_let = check_and_lower_program(&bad_let_ident)
        .expect_err("invalid LetConst identifier must fail");
    assert_eq!(err_bad_let.code, LexicalBorrowErrorCode::Syntax);

    // Invalid borrow_mut alias identifier in direct AST.
    let bad_alias = LexicalBorrowProgram {
        fn_name: "bad_alias".to_string(),
        params: vec![LexicalBorrowParam {
            name: "buf".to_string(),
            ty: BorrowType::LinearRegion { cap_len: 16 },
        }],
        body: vec![
            LexicalBorrowStmt::BorrowMut {
                parent: "buf".to_string(),
                alias: "bad-alias".to_string(),
                body: Vec::new(),
            },
            LexicalBorrowStmt::Consume {
                region: "buf".to_string(),
            },
            LexicalBorrowStmt::Return {
                value: ScalarOperand::Const(0),
            },
        ],
    };
    let err_bad_alias =
        check_and_lower_program(&bad_alias).expect_err("invalid BorrowMut alias must fail");
    assert_eq!(err_bad_alias.code, LexicalBorrowErrorCode::Syntax);

    // Invalid split_mut alias identifier in direct AST.
    let bad_split = LexicalBorrowProgram {
        fn_name: "bad_split".to_string(),
        params: vec![LexicalBorrowParam {
            name: "buf".to_string(),
            ty: BorrowType::LinearRegion { cap_len: 16 },
        }],
        body: vec![
            LexicalBorrowStmt::SplitMut {
                parent: "buf".to_string(),
                mid: 8,
                left: "1invalid".to_string(),
                right: "right".to_string(),
                body: Vec::new(),
            },
            LexicalBorrowStmt::Consume {
                region: "buf".to_string(),
            },
            LexicalBorrowStmt::Return {
                value: ScalarOperand::Const(0),
            },
        ],
    };
    let err_bad_split =
        check_and_lower_program(&bad_split).expect_err("invalid SplitMut alias must fail");
    assert_eq!(err_bad_split.code, LexicalBorrowErrorCode::Syntax);
}
