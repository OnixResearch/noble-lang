#![forbid(unsafe_code)]

use noble_research::rewrite_trace::{
    byte_offset, canonical_theorem_export_digest, exec_logged, pinned_theorem_export_digest,
    program_byte_len, replay_and_validate_trace, validate_optimized_ct,
    verify_rule_against_lean_export, verify_theorem_against_lean_export, CondCode, CoreInsn, Gpr,
    RewriteError, RewriteRuleEntry, RewriteRuleStore, RewriteSideCond, RewriteStep, RtLeakEvent,
    RtState, RuleId, SecrecyLabel, PINNED_RULE_ADD_ZERO_ELIM_DIGEST,
    PINNED_RULE_SHIFT_BY_ONE_COMPACT_DIGEST, PINNED_RULE_SHIFT_OR_TO_ROL_DIGEST,
    PINNED_VALIDATE_OPTIMIZED_CT_DIGEST, THM_RULE_ADD_ZERO_ELIM, THM_RULE_SHIFT_BY_ONE_COMPACT,
    THM_RULE_SHIFT_OR_TO_ROL, THM_VALIDATE_OPTIMIZED_CT,
};

fn secret_rdi_labels() -> [SecrecyLabel; 16] {
    let mut labels = [SecrecyLabel::Pub; 16];
    labels[Gpr::Rdi.enc() as usize] = SecrecyLabel::Sec;
    labels
}

fn state_with_args(rdi: u64, rsi: u64) -> RtState {
    let mut regs = [0u64; 16];
    regs[Gpr::Rdi.enc() as usize] = rdi;
    regs[Gpr::Rsi.enc() as usize] = rsi;
    regs[Gpr::Rsp.enc() as usize] = 0x10000;
    regs[Gpr::Rbx.enc() as usize] = 0xDEAD_BEEF_CAFE_0001;
    regs[Gpr::Rbp.enc() as usize] = 0xDEAD_BEEF_CAFE_0002;
    regs[Gpr::R12.enc() as usize] = 0xDEAD_BEEF_CAFE_0003;
    regs[Gpr::R13.enc() as usize] = 0xDEAD_BEEF_CAFE_0004;
    regs[Gpr::R14.enc() as usize] = 0xDEAD_BEEF_CAFE_0005;
    regs[Gpr::R15.enc() as usize] = 0xDEAD_BEEF_CAFE_0006;
    RtState::new(regs)
}

fn assert_functional_equiv(a: &RtState, b: &RtState) {
    assert!(a.halted && !a.fault);
    assert!(b.halted && !b.fault);
    assert_eq!(a.reg(Gpr::Rax), b.reg(Gpr::Rax), "return value rax mismatch");
    assert_eq!(a.mem, b.mem, "caller-visible memory mismatch");
    for r in Gpr::ALL {
        if r.is_sysv_preserved() {
            assert_eq!(a.reg(r), b.reg(r), "SysV preserved register {r:?} mismatch");
        }
    }
}

#[test]
fn gate_length_changing_shift_or_to_rol_accepted() {
    let mut store = RewriteRuleStore::new();
    let rol_rule = RewriteRuleEntry::pinned_shift_or_to_rol(Gpr::Rax, Gpr::R10, 7);
    let rol_id = store.insert(rol_rule).expect("insert ruleShiftOrToRol");

    // Matches NobleRewriteTrace.sampleOrigProg structure with forward branch across window.
    let orig = vec![
        CoreInsn::MovRR { dst: Gpr::Rax, src: Gpr::Rdi },
        CoreInsn::TestSelf { reg: Gpr::Rsi },
        CoreInsn::Jcc { cc: CondCode::Eq, target_idx: 7 },
        CoreInsn::MovRR { dst: Gpr::R10, src: Gpr::Rax },
        CoreInsn::ShlImm { dst: Gpr::Rax, shamt: 7 },
        CoreInsn::ShrImm { dst: Gpr::R10, shamt: 57 },
        CoreInsn::OrRR { dst: Gpr::Rax, src: Gpr::R10 },
        CoreInsn::Ret,
    ];

    let trace = vec![RewriteStep {
        offset: 3,
        rule_id: rol_id,
    }];

    let labels = secret_rdi_labels();
    let outcome = replay_and_validate_trace(&orig, &trace, &store, &labels)
        .expect("length-changing ruleShiftOrToRol must be ACCEPTED");

    assert_eq!(outcome.orig_insns(), 8);
    assert_eq!(outcome.opt_insns(), 5);
    assert!(outcome.opt_insns() < outcome.orig_insns());
    assert!(outcome.opt_bytes() < outcome.orig_bytes());
    // Forward jump target 7 must relocate to 7 - 4 + 1 = 4 (ret).
    assert_eq!(
        outcome.opt_prog()[2],
        CoreInsn::Jcc {
            cc: CondCode::Eq,
            target_idx: 4
        }
    );
    assert_eq!(outcome.opt_prog()[3], CoreInsn::RolImm { dst: Gpr::Rax, shamt: 7 });
    assert_eq!(outcome.opt_prog()[4], CoreInsn::Ret);

    // Functional equivalence across diverse secrets and public paths.
    let secrets = [0u64, 1, 0x1234_5678_9abc_def0, u64::MAX, 0x8000_0000_0000_0001];
    for &pub_flag in &[0u64, 1] {
        let mut prev_opt_trace: Option<Vec<RtLeakEvent>> = None;
        for &sec in &secrets {
            let init = state_with_args(sec, pub_flag);
            let (sf_orig, tr_orig) = exec_logged(&orig, 64, init.clone()).expect("orig halts");
            let (sf_opt, tr_opt) =
                exec_logged(outcome.opt_prog(), 64, init).expect("opt halts");
            assert_functional_equiv(&sf_orig, &sf_opt);

            if pub_flag == 1 {
                // Length-changing rewrite MUST alter fetch PCs between orig and opt!
                assert_ne!(
                    tr_orig, tr_opt,
                    "fetch trace should differ after length-changing rewrite"
                );
            }
            // Two runs of final optimized program with equal public inputs emit IDENTICAL traces!
            if let Some(ref expected_tr) = prev_opt_trace {
                assert_eq!(
                    expected_tr, &tr_opt,
                    "optimized program must emit identical leakage trace across differing secrets"
                );
            } else {
                prev_opt_trace = Some(tr_opt);
            }
        }
    }
}

#[test]
fn gate_length_changing_shift_by_one_compact_accepted() {
    let mut store = RewriteRuleStore::new();
    let compact_rule = RewriteRuleEntry::pinned_shift_by_one_compact(Gpr::Rax);
    let compact_id = store
        .insert(compact_rule)
        .expect("insert ruleShiftByOneCompact");

    let orig = vec![
        CoreInsn::MovRR { dst: Gpr::Rax, src: Gpr::Rdi },
        CoreInsn::ShlImm { dst: Gpr::Rax, shamt: 1 }, // 4-byte REX.W C1 /4 01
        CoreInsn::Ret,
    ];
    let trace = vec![RewriteStep {
        offset: 1,
        rule_id: compact_id,
    }];

    let labels = secret_rdi_labels();
    let outcome = replay_and_validate_trace(&orig, &trace, &store, &labels)
        .expect("length-changing byte rewrite ruleShiftByOneCompact must be ACCEPTED");

    assert_eq!(outcome.orig_insns(), 3);
    assert_eq!(outcome.opt_insns(), 3);
    assert_eq!(outcome.orig_bytes(), 8); // 3 + 4 + 1
    assert_eq!(outcome.opt_bytes(), 7); // 3 + 3 + 1
    assert!(outcome.opt_bytes() < outcome.orig_bytes());
    assert_eq!(
        outcome.opt_prog()[1],
        CoreInsn::ShlOneCompact { dst: Gpr::Rax }
    );

    // Fetch PC of `ret` shifts from byte 7 to byte 6!
    assert_eq!(byte_offset(&orig, 2), 7);
    assert_eq!(byte_offset(outcome.opt_prog(), 2), 6);

    let (sf1, tr1) = exec_logged(outcome.opt_prog(), 16, state_with_args(0x42, 0)).unwrap();
    let (sf2, tr2) = exec_logged(outcome.opt_prog(), 16, state_with_args(0x9999, 0)).unwrap();
    assert_eq!(sf1.reg(Gpr::Rax), 0x84);
    assert_eq!(sf2.reg(Gpr::Rax), 0x9999u64 << 1);
    assert_eq!(tr1, tr2, "2-run CT trace on optimized program must match");
}

#[test]
fn gate_length_changing_add_zero_elim_accepted() {
    let mut store = RewriteRuleStore::new();
    let add0_rule = RewriteRuleEntry::pinned_add_zero_elim(Gpr::Rax);
    let add0_id = store.insert(add0_rule).expect("insert ruleAddZeroElim");

    let orig = vec![
        CoreInsn::MovRR { dst: Gpr::Rax, src: Gpr::Rdi },
        CoreInsn::AddImm { dst: Gpr::Rax, imm: 0 }, // 4-byte dead-flag identity
        CoreInsn::Ret,
    ];
    let trace = vec![RewriteStep {
        offset: 1,
        rule_id: add0_id,
    }];

    let labels = secret_rdi_labels();
    let outcome = replay_and_validate_trace(&orig, &trace, &store, &labels)
        .expect("length-changing ruleAddZeroElim with dead flags must be ACCEPTED");

    assert_eq!(outcome.orig_insns(), 3);
    assert_eq!(outcome.opt_insns(), 2);
    assert_eq!(outcome.orig_bytes(), 8);
    assert_eq!(outcome.opt_bytes(), 4);
    assert_eq!(outcome.opt_prog(), &[CoreInsn::MovRR { dst: Gpr::Rax, src: Gpr::Rdi }, CoreInsn::Ret]);

    let (sf_orig, tr_orig) = exec_logged(&orig, 16, state_with_args(0xBEEF, 0)).unwrap();
    let (sf_opt, tr_opt) = exec_logged(outcome.opt_prog(), 16, state_with_args(0xBEEF, 0)).unwrap();
    assert_functional_equiv(&sf_orig, &sf_opt);
    assert_ne!(tr_orig, tr_opt, "fetch trace differs after length-changing deletion");
}

#[test]
fn gate_combined_multi_step_trace_with_loop_relocation_accepted() {
    let mut store = RewriteRuleStore::new();
    let rol_id = store
        .insert(RewriteRuleEntry::pinned_shift_or_to_rol(Gpr::Rax, Gpr::R10, 7))
        .unwrap();
    let shl1_id = store
        .insert(RewriteRuleEntry::pinned_shift_by_one_compact(Gpr::Rax))
        .unwrap();
    let add0_id = store
        .insert(RewriteRuleEntry::pinned_add_zero_elim(Gpr::Rax))
        .unwrap();

    // Public-trip-count loop (rsi = trip count, rdi = secret state) containing all 3 patterns!
    let orig = vec![
        CoreInsn::MovRR { dst: Gpr::Rax, src: Gpr::Rdi },   // 0
        CoreInsn::TestSelf { reg: Gpr::Rsi },               // 1: loop header
        CoreInsn::Jcc { cc: CondCode::Eq, target_idx: 11 }, // 2: exit if rsi == 0
        CoreInsn::MovRR { dst: Gpr::R10, src: Gpr::Rax },   // 3 \
        CoreInsn::ShlImm { dst: Gpr::Rax, shamt: 7 },       // 4  | shift-or -> rol
        CoreInsn::ShrImm { dst: Gpr::R10, shamt: 57 },      // 5  |
        CoreInsn::OrRR { dst: Gpr::Rax, src: Gpr::R10 },    // 6 /
        CoreInsn::ShlImm { dst: Gpr::Rax, shamt: 1 },       // 7 -> shlOneCompact
        CoreInsn::AddImm { dst: Gpr::Rax, imm: 0 },         // 8 -> [] (flags clobbered by next add)
        CoreInsn::AddImm { dst: Gpr::Rsi, imm: u64::MAX },  // 9: rsi := rsi - 1
        CoreInsn::Jmp { target_idx: 1 },                    // 10: backedge to loop header
        CoreInsn::Ret,                                      // 11
    ];

    let trace = vec![
        RewriteStep { offset: 3, rule_id: rol_id },
        RewriteStep { offset: 4, rule_id: shl1_id },
        RewriteStep { offset: 5, rule_id: add0_id },
    ];

    let labels = secret_rdi_labels();
    let outcome = replay_and_validate_trace(&orig, &trace, &store, &labels)
        .expect("combined multi-step loop trace must be ACCEPTED");

    assert_eq!(outcome.orig_insns(), 12);
    assert_eq!(outcome.opt_insns(), 8);
    assert!(outcome.opt_bytes() < outcome.orig_bytes());
    assert_eq!(
        outcome.opt_prog()[2],
        CoreInsn::Jcc {
            cc: CondCode::Eq,
            target_idx: 7
        }
    );
    assert_eq!(outcome.opt_prog()[6], CoreInsn::Jmp { target_idx: 1 });

    // Run 5 loop iterations on two distinct secrets and verify functional parity + identical CT trace.
    let (sf_orig_a, _) = exec_logged(&orig, 256, state_with_args(0x1111_2222, 5)).unwrap();
    let (sf_opt_a, tr_opt_a) =
        exec_logged(outcome.opt_prog(), 256, state_with_args(0x1111_2222, 5)).unwrap();
    let (sf_orig_b, _) = exec_logged(&orig, 256, state_with_args(0xDEAD_BEEF, 5)).unwrap();
    let (sf_opt_b, tr_opt_b) =
        exec_logged(outcome.opt_prog(), 256, state_with_args(0xDEAD_BEEF, 5)).unwrap();

    assert_functional_equiv(&sf_orig_a, &sf_opt_a);
    assert_functional_equiv(&sf_orig_b, &sf_opt_b);
    assert_ne!(sf_opt_a.reg(Gpr::Rax), sf_opt_b.reg(Gpr::Rax));
    assert_eq!(tr_opt_a, tr_opt_b, "looping optimized program must be CT");
}

#[test]
fn gate_secret_branch_rewrite_rejected() {
    let orig = vec![
        CoreInsn::MovRR { dst: Gpr::Rax, src: Gpr::Rdi },
        CoreInsn::Ret,
    ];
    // Functionally equivalent rewrite introducing `if secret == 0 then 0 else secret`.
    let secret_branch_opt = vec![
        CoreInsn::TestSelf { reg: Gpr::Rdi },
        CoreInsn::Jcc { cc: CondCode::Eq, target_idx: 4 },
        CoreInsn::MovRR { dst: Gpr::Rax, src: Gpr::Rdi },
        CoreInsn::Ret,
        CoreInsn::MovImm { dst: Gpr::Rax, imm: 0 },
        CoreInsn::Ret,
    ];

    // Confirm 100% functional equivalence AND concrete leakage divergence!
    for &sec in &[0u64, 1, 42, u64::MAX] {
        let (sf1, _) = exec_logged(&orig, 16, state_with_args(sec, 0)).unwrap();
        let (sf2, _) = exec_logged(&secret_branch_opt, 16, state_with_args(sec, 0)).unwrap();
        assert_functional_equiv(&sf1, &sf2);
    }
    let (_, tr0) = exec_logged(&secret_branch_opt, 16, state_with_args(0, 0)).unwrap();
    let (_, tr1) = exec_logged(&secret_branch_opt, 16, state_with_args(1, 0)).unwrap();
    assert_ne!(tr0, tr1, "secret branch must leak via branch/fetch trace");

    let labels = secret_rdi_labels();
    assert!(validate_optimized_ct(&orig, &labels).is_ok());

    let err = validate_optimized_ct(&secret_branch_opt, &labels)
        .expect_err("secret-dependent branch must be REJECTED");
    assert_eq!(err.code(), "E_REWRITE_CT_SECRET_BRANCH");
    assert!(matches!(err, RewriteError::CtSecretBranch { pc: 1, .. }));

    // Also verify the full replay gate rejects when final program contains a secret branch.
    let store = RewriteRuleStore::new();
    let err_replay = replay_and_validate_trace(&secret_branch_opt, &[], &store, &labels)
        .expect_err("replay gate must reject secret branch");
    assert_eq!(err_replay.code(), "E_REWRITE_CT_SECRET_BRANCH");
}

#[test]
fn gate_secret_mem_addr_rewrite_rejected() {
    let orig = vec![
        CoreInsn::MovImm { dst: Gpr::Rax, imm: 1 },
        CoreInsn::AndRR { dst: Gpr::Rax, src: Gpr::Rdi },
        CoreInsn::Ret,
    ];
    // Functionally equivalent rewrite under 8-byte-aligned table invariant
    // mem[0..8]=0, mem[8..16]=1, introducing a secret-indexed memory load.
    let secret_addr_opt = vec![
        CoreInsn::MovImm { dst: Gpr::Rax, imm: 1 },
        CoreInsn::AndRR { dst: Gpr::Rax, src: Gpr::Rdi },
        CoreInsn::ShlImm { dst: Gpr::Rax, shamt: 3 },
        CoreInsn::Load64 { dst: Gpr::Rax, addr_reg: Gpr::Rax },
        CoreInsn::Ret,
    ];

    // Confirm functional equivalence under identity table AND concrete memRead address leak!
    let mut s0 = state_with_args(0, 0);
    s0.write_mem_u64(0, 0);
    s0.write_mem_u64(8, 1);
    let mut s1 = state_with_args(1, 0);
    s1.write_mem_u64(0, 0);
    s1.write_mem_u64(8, 1);

    let (sf_orig_0, _) = exec_logged(&orig, 16, s0.clone()).unwrap();
    let (sf_opt_0, tr0) = exec_logged(&secret_addr_opt, 16, s0).unwrap();
    assert_functional_equiv(&sf_orig_0, &sf_opt_0);

    let (sf_orig_1, _) = exec_logged(&orig, 16, s1.clone()).unwrap();
    let (sf_opt_1, tr1) = exec_logged(&secret_addr_opt, 16, s1).unwrap();
    assert_functional_equiv(&sf_orig_1, &sf_opt_1);

    assert_ne!(tr0, tr1, "secret table lookup must leak via memory address");
    assert!(tr0.contains(&RtLeakEvent::MemRead {
        byte_pc: byte_offset(&secret_addr_opt, 3),
        addr: 0
    }));
    assert!(tr1.contains(&RtLeakEvent::MemRead {
        byte_pc: byte_offset(&secret_addr_opt, 3),
        addr: 8
    }));

    let labels = secret_rdi_labels();
    assert!(validate_optimized_ct(&orig, &labels).is_ok());

    let err = validate_optimized_ct(&secret_addr_opt, &labels)
        .expect_err("secret-dependent memory address must be REJECTED");
    assert_eq!(err.code(), "E_REWRITE_CT_SECRET_MEM_ADDR");
    assert!(matches!(
        err,
        RewriteError::CtSecretMemAddr {
            pc: 3,
            reg: Gpr::Rax,
            ..
        }
    ));

    // Also test secret-dependent Store64 address.
    let secret_store_opt = vec![
        CoreInsn::Store64 {
            addr_reg: Gpr::Rdi,
            val_reg: Gpr::Rsi,
        },
        CoreInsn::Ret,
    ];
    let err_store = validate_optimized_ct(&secret_store_opt, &labels)
        .expect_err("secret-dependent store address must be REJECTED");
    assert_eq!(err_store.code(), "E_REWRITE_CT_SECRET_MEM_ADDR");
}

#[test]
fn gate_interior_jump_target_rejected() {
    let mut store = RewriteRuleStore::new();
    let rol_id = store
        .insert(RewriteRuleEntry::pinned_shift_or_to_rol(Gpr::Rax, Gpr::R10, 7))
        .unwrap();

    // Jump lands at index 2, strictly inside window [1, 5).
    let prog = vec![
        CoreInsn::Jmp { target_idx: 2 },
        CoreInsn::MovRR { dst: Gpr::R10, src: Gpr::Rax },
        CoreInsn::ShlImm { dst: Gpr::Rax, shamt: 7 },
        CoreInsn::ShrImm { dst: Gpr::R10, shamt: 57 },
        CoreInsn::OrRR { dst: Gpr::Rax, src: Gpr::R10 },
        CoreInsn::Ret,
    ];

    let trace = vec![RewriteStep {
        offset: 1,
        rule_id: rol_id,
    }];
    let err = replay_and_validate_trace(&prog, &trace, &store, &secret_rdi_labels())
        .expect_err("jump landing inside rewrite window must be REJECTED");
    assert_eq!(err.code(), "E_REWRITE_INTERIOR_JUMP_TARGET");
    assert!(matches!(
        err,
        RewriteError::InteriorJumpTarget {
            jump_pc: 0,
            target: 2,
            window_start: 1,
            window_end: 5
        }
    ));
}

#[test]
fn gate_live_flags_violation_rejected() {
    let mut store = RewriteRuleStore::new();
    let add0_id = store
        .insert(RewriteRuleEntry::pinned_add_zero_elim(Gpr::Rax))
        .unwrap();

    // `add rax, 0` immediately before `jcc` (flags are LIVE after offset 1!).
    let prog = vec![
        CoreInsn::TestSelf { reg: Gpr::Rsi },
        CoreInsn::AddImm { dst: Gpr::Rax, imm: 0 },
        CoreInsn::Jcc { cc: CondCode::Eq, target_idx: 3 },
        CoreInsn::Ret,
    ];

    let trace = vec![RewriteStep {
        offset: 1,
        rule_id: add0_id,
    }];
    let err = replay_and_validate_trace(&prog, &trace, &store, &secret_rdi_labels())
        .expect_err("deleting add r, 0 with live flags must be REJECTED");
    assert_eq!(err.code(), "E_REWRITE_FLAGS_LIVE");

    // Also test indirect liveness through a `mov` and `jmp` into `cmov`.
    let prog_indirect = vec![
        CoreInsn::TestSelf { reg: Gpr::Rsi },
        CoreInsn::AddImm { dst: Gpr::Rax, imm: 0 },
        CoreInsn::MovRR { dst: Gpr::Rcx, src: Gpr::Rdx },
        CoreInsn::Jmp { target_idx: 4 },
        CoreInsn::Cmov {
            cc: CondCode::Eq,
            dst: Gpr::Rax,
            src: Gpr::Rcx,
        },
        CoreInsn::Ret,
    ];
    let err_ind = replay_and_validate_trace(&prog_indirect, &trace, &store, &secret_rdi_labels())
        .expect_err("deleting add r, 0 with flags live across mov+jmp must be REJECTED");
    assert_eq!(err_ind.code(), "E_REWRITE_FLAGS_LIVE");
}

#[test]
fn gate_live_scratch_reg_violation_rejected() {
    let mut store = RewriteRuleStore::new();
    let rol_r10_id = store
        .insert(RewriteRuleEntry::pinned_shift_or_to_rol(Gpr::Rax, Gpr::R10, 7))
        .unwrap();

    // `r10` is read by `add rax, r10` after the rotate window!
    let prog = vec![
        CoreInsn::MovRR { dst: Gpr::R10, src: Gpr::Rax },
        CoreInsn::ShlImm { dst: Gpr::Rax, shamt: 7 },
        CoreInsn::ShrImm { dst: Gpr::R10, shamt: 57 },
        CoreInsn::OrRR { dst: Gpr::Rax, src: Gpr::R10 },
        CoreInsn::AddRR { dst: Gpr::Rax, src: Gpr::R10 },
        CoreInsn::Ret,
    ];
    let err = replay_and_validate_trace(
        &prog,
        &[RewriteStep {
            offset: 0,
            rule_id: rol_r10_id,
        }],
        &store,
        &secret_rdi_labels(),
    )
    .expect_err("live scratch reg r10 must be REJECTED");
    assert_eq!(err.code(), "E_REWRITE_SCRATCH_REG_LIVE");

    // Callee-saved register `rbx` can NEVER be treated as dead scratch before `ret`.
    let rol_rbx_id = store
        .insert(RewriteRuleEntry::pinned_shift_or_to_rol(Gpr::Rax, Gpr::Rbx, 7))
        .unwrap();
    let prog_rbx = vec![
        CoreInsn::MovRR { dst: Gpr::Rbx, src: Gpr::Rax },
        CoreInsn::ShlImm { dst: Gpr::Rax, shamt: 7 },
        CoreInsn::ShrImm { dst: Gpr::Rbx, shamt: 57 },
        CoreInsn::OrRR { dst: Gpr::Rax, src: Gpr::Rbx },
        CoreInsn::Ret,
    ];
    let err_rbx = replay_and_validate_trace(
        &prog_rbx,
        &[RewriteStep {
            offset: 0,
            rule_id: rol_rbx_id,
        }],
        &store,
        &secret_rdi_labels(),
    )
    .expect_err("SysV callee-saved rbx cannot be dead scratch");
    assert_eq!(err_rbx.code(), "E_REWRITE_SCRATCH_REG_LIVE");
}

#[test]
fn gate_unknown_and_tampered_rule_id_rejected() {
    let mut store = RewriteRuleStore::new();
    let valid_rule = RewriteRuleEntry::pinned_shift_by_one_compact(Gpr::Rax);
    let valid_id = store.insert(valid_rule.clone()).unwrap();

    // 1. Tampered rule_id (1-bit flip) rejected on insert (E_REWRITE_RULE_DIGEST_MISMATCH).
    let mut tampered_bytes = *valid_id.as_bytes();
    tampered_bytes[0] ^= 0x01;
    let tampered_id = RuleId::from_bytes(tampered_bytes);
    let mut tampered_entry = valid_rule.clone();
    tampered_entry.rule_id = tampered_id;
    let err_insert = store
        .insert(tampered_entry)
        .expect_err("tampered rule_id must fail content-addressed digest check");
    assert_eq!(err_insert.code(), "E_REWRITE_RULE_DIGEST_MISMATCH");

    // 2. Tampered pattern with stale rule_id rejected on insert.
    let mut mutated_pattern_entry = valid_rule;
    mutated_pattern_entry.replacement = vec![CoreInsn::MovImm {
        dst: Gpr::Rax,
        imm: 0,
    }];
    let err_mut = store
        .insert(mutated_pattern_entry)
        .expect_err("mutated replacement with stale rule_id must be rejected");
    assert_eq!(err_mut.code(), "E_REWRITE_RULE_DIGEST_MISMATCH");

    // 3. Unknown / tampered rule_id referenced in a trace is rejected (E_REWRITE_UNKNOWN_RULE_ID).
    let orig = vec![
        CoreInsn::MovRR { dst: Gpr::Rax, src: Gpr::Rdi },
        CoreInsn::ShlImm { dst: Gpr::Rax, shamt: 1 },
        CoreInsn::Ret,
    ];
    let err_unknown = replay_and_validate_trace(
        &orig,
        &[RewriteStep {
            offset: 1,
            rule_id: tampered_id,
        }],
        &store,
        &secret_rdi_labels(),
    )
    .expect_err("unknown/tampered rule_id in trace must be REJECTED");
    assert_eq!(err_unknown.code(), "E_REWRITE_UNKNOWN_RULE_ID");
}

#[test]
fn gate_resource_regression_rejected() {
    let mut store = RewriteRuleStore::new();
    // Reverse rule that expands 1 instruction into 2 instructions (resource regression!).
    let bloat_rule = RewriteRuleEntry::new(
        "ruleBloatAddZero",
        vec![CoreInsn::ShlOneCompact { dst: Gpr::Rax }],
        vec![
            CoreInsn::ShlImm { dst: Gpr::Rax, shamt: 1 },
            CoreInsn::AddImm { dst: Gpr::Rax, imm: 0 },
        ],
        RewriteSideCond {
            no_internal_jump_target: true,
            flags_dead_after: false,
            scratch_reg_dead: None,
        },
        "NobleRewriteTrace",
        "synthetic_bloat",
        "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    );
    let bloat_id = store.insert(bloat_rule).unwrap();

    let orig = vec![
        CoreInsn::MovRR { dst: Gpr::Rax, src: Gpr::Rdi },
        CoreInsn::ShlOneCompact { dst: Gpr::Rax },
        CoreInsn::Ret,
    ];
    assert_eq!(program_byte_len(&orig), 7);

    let err = replay_and_validate_trace(
        &orig,
        &[RewriteStep {
            offset: 1,
            rule_id: bloat_id,
        }],
        &store,
        &secret_rdi_labels(),
    )
    .expect_err("expanding instruction/byte count must be REJECTED");
    assert_eq!(err.code(), "E_REWRITE_RESOURCE_REGRESSION");
}

#[test]
fn gate_lean_export_digest_determinism_and_synthetic_tamper_controls() {
    let ndjson_a = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"NobleRewriteTrace"}}
{"in":2,"str":{"pre":1,"str":"ruleShiftByOneCompact_sound"}}
{"in":3,"str":{"pre":0,"str":"propext"}}
{"il":1,"succ":0}
{"ie":0,"sort":0}
{"ie":1,"sort":1}
{"ie":2,"const":{"name":3,"us":[]}}
{"axiom":{"levelParams":[],"name":3,"type":0}}
{"thm":{"all":[2],"levelParams":[],"name":2,"type":0,"value":2}}
"#;
    // Same theorem with renumbered `in`/`ie` table IDs -> MUST yield identical canonical digest!
    let ndjson_renumbered = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":10,"str":{"pre":0,"str":"NobleRewriteTrace"}}
{"in":20,"str":{"pre":10,"str":"ruleShiftByOneCompact_sound"}}
{"in":30,"str":{"pre":0,"str":"propext"}}
{"ie":100,"sort":0}
{"ie":200,"const":{"name":30,"us":[]}}
{"axiom":{"levelParams":[],"name":30,"type":100}}
{"thm":{"all":[20],"levelParams":[],"name":20,"type":100,"value":200}}
"#;

    let d1 = canonical_theorem_export_digest(ndjson_a, THM_RULE_SHIFT_BY_ONE_COMPACT)
        .expect("compute canonical digest A");
    let d2 = canonical_theorem_export_digest(ndjson_renumbered, THM_RULE_SHIFT_BY_ONE_COMPACT)
        .expect("compute canonical digest renumbered");
    assert_eq!(d1, d2, "canonical digest must be table-index-independent");
    assert_eq!(d1.len(), 64);

    // 1. Missing theorem -> E_REWRITE_THEOREM_NOT_IN_EXPORT.
    let err_missing = canonical_theorem_export_digest(ndjson_a, THM_RULE_ADD_ZERO_ELIM)
        .expect_err("absent theorem must fail closed");
    assert_eq!(err_missing.code(), "E_REWRITE_THEOREM_NOT_IN_EXPORT");

    // 2. Synthetic NDJSON theorem does NOT match real pinned Lean 4.35 digest -> E_REWRITE_EXPORT_DIGEST_MISMATCH!
    let forged_rule = RewriteRuleEntry::rule_shift_by_one_compact(Gpr::Rax, &d1);
    let err_forged = verify_rule_against_lean_export(&forged_rule, ndjson_a)
        .expect_err("synthetic export must fail against pinned real Lean 4.35 digest");
    assert_eq!(err_forged.code(), "E_REWRITE_EXPORT_DIGEST_MISMATCH");

    // 3. Forbidden `sorryAx` axiom in export -> E_REWRITE_INVALID_LEAN_EXPORT.
    let ndjson_sorry = r#"{"meta":{"format":{"version":"3.1.0"}}}
{"in":1,"str":{"pre":0,"str":"sorryAx"}}
{"in":2,"str":{"pre":0,"str":"NobleRewriteTrace"}}
{"in":3,"str":{"pre":2,"str":"ruleAddZeroElim_sound"}}
{"ie":0,"sort":0}
{"ie":1,"const":{"name":1,"us":[]}}
{"axiom":{"levelParams":[],"name":1,"type":0}}
{"thm":{"all":[3],"levelParams":[],"name":3,"type":0,"value":1}}
"#;
    let err_sorry = canonical_theorem_export_digest(ndjson_sorry, THM_RULE_ADD_ZERO_ELIM)
        .expect_err("sorryAx in export must fail closed");
    assert_eq!(err_sorry.code(), "E_REWRITE_INVALID_LEAN_EXPORT");
}

#[test]
fn gate_live_lean_435_export_verifies_all_four_pinned_theorems_and_rejects_tamper() {
    use std::path::{Path, PathBuf};
    use std::process::Command;

    const PINNED_LEAN_BIN_DIR: &str =
        "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";

    struct TempGuard(PathBuf);
    impl Drop for TempGuard {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    let ndjson = if let Ok(pre_exported) = std::env::var("NOBLE_REWRITE_EXPORT_NDJSON") {
        std::fs::read_to_string(&pre_exported).expect("read pre-exported NDJSON")
    } else {
        let workspace_root = Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .and_then(Path::parent)
            .expect("workspace root");
        let proofs_dir = workspace_root.join("verification/gpu-lower/proofs");
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-rewrite-trace-live-export-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&tmp_dir);
        std::fs::create_dir_all(&tmp_dir).expect("create temp dir");
        let _guard = TempGuard(tmp_dir.clone());

        let lean_bin = Path::new(PINNED_LEAN_BIN_DIR).join("lean");
        let leanexport_bin = Path::new(PINNED_LEAN_BIN_DIR).join("leanexport");
        let path_env = format!(
            "{PINNED_LEAN_BIN_DIR}:{}",
            std::env::var("PATH").unwrap_or_default()
        );

        let st1 = Command::new(&lean_bin)
            .env("PATH", &path_env)
            .args(["-j", "1", "-R"])
            .arg(&proofs_dir)
            .arg("-o")
            .arg(tmp_dir.join("X86_64RegAllocSem.olean"))
            .arg(proofs_dir.join("X86_64RegAllocSem.lean"))
            .status()
            .expect("run pinned lean on X86_64RegAllocSem.lean");
        assert!(st1.success(), "X86_64RegAllocSem.lean compilation failed");

        let st2 = Command::new(&lean_bin)
            .env("PATH", &path_env)
            .env("LEAN_PATH", &tmp_dir)
            .args(["-j", "1", "-R"])
            .arg(&proofs_dir)
            .arg("-o")
            .arg(tmp_dir.join("NobleRewriteTrace.olean"))
            .arg(proofs_dir.join("NobleRewriteTrace.lean"))
            .status()
            .expect("run pinned lean on NobleRewriteTrace.lean");
        assert!(st2.success(), "NobleRewriteTrace.lean compilation failed");

        let out = Command::new(&leanexport_bin)
            .env("PATH", &path_env)
            .env("LEAN_PATH", &tmp_dir)
            .args([
                "NobleRewriteTrace",
                "--",
                THM_RULE_SHIFT_OR_TO_ROL,
                THM_RULE_SHIFT_BY_ONE_COMPACT,
                THM_RULE_ADD_ZERO_ELIM,
                THM_VALIDATE_OPTIMIZED_CT,
            ])
            .output()
            .expect("run pinned leanexport on NobleRewriteTrace");
        assert!(
            out.status.success(),
            "leanexport failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        String::from_utf8(out.stdout).expect("leanexport UTF-8 NDJSON")
    };

    // 1. Positive controls: all 3 rewrite rules + CT soundness theorem verify against live Lean 4.35 export!
    let rol_rule = RewriteRuleEntry::pinned_shift_or_to_rol(Gpr::Rax, Gpr::R10, 7);
    let compact_rule = RewriteRuleEntry::pinned_shift_by_one_compact(Gpr::Rax);
    let add0_rule = RewriteRuleEntry::pinned_add_zero_elim(Gpr::Rax);

    assert_eq!(
        verify_rule_against_lean_export(&rol_rule, &ndjson)
            .expect("ruleShiftOrToRol_sound must match live Lean 4.35 export"),
        PINNED_RULE_SHIFT_OR_TO_ROL_DIGEST
    );
    assert_eq!(
        verify_rule_against_lean_export(&compact_rule, &ndjson)
            .expect("ruleShiftByOneCompact_sound must match live Lean 4.35 export"),
        PINNED_RULE_SHIFT_BY_ONE_COMPACT_DIGEST
    );
    assert_eq!(
        verify_rule_against_lean_export(&add0_rule, &ndjson)
            .expect("ruleAddZeroElim_sound must match live Lean 4.35 export"),
        PINNED_RULE_ADD_ZERO_ELIM_DIGEST
    );
    assert_eq!(
        verify_theorem_against_lean_export(
            THM_VALIDATE_OPTIMIZED_CT,
            PINNED_VALIDATE_OPTIMIZED_CT_DIGEST,
            &ndjson
        )
        .expect("validateOptimizedCt_sound must match live Lean 4.35 export"),
        PINNED_VALIDATE_OPTIMIZED_CT_DIGEST
    );
    assert_eq!(
        pinned_theorem_export_digest(THM_VALIDATE_OPTIMIZED_CT),
        Some(PINNED_VALIDATE_OPTIMIZED_CT_DIGEST)
    );

    // 2. Negative control: forged / arbitrary digest in rule -> E_REWRITE_EXPORT_DIGEST_MISMATCH!
    let forged_digest_rule = RewriteRuleEntry::rule_shift_or_to_rol(
        Gpr::Rax,
        Gpr::R10,
        7,
        "deadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeefdeadbeef",
    );
    let err_forged = verify_rule_against_lean_export(&forged_digest_rule, &ndjson)
        .expect_err("forged digest must be rejected fail-closed");
    assert_eq!(err_forged.code(), "E_REWRITE_EXPORT_DIGEST_MISMATCH");

    // 3. Negative control: missing theorem in export -> E_REWRITE_THEOREM_NOT_IN_EXPORT!
    let missing_rule = RewriteRuleEntry::new(
        "ruleMissing",
        vec![CoreInsn::ShlImm { dst: Gpr::Rax, shamt: 1 }],
        vec![CoreInsn::ShlOneCompact { dst: Gpr::Rax }],
        RewriteSideCond {
            no_internal_jump_target: true,
            flags_dead_after: false,
            scratch_reg_dead: None,
        },
        "NobleRewriteTrace",
        "NobleRewriteTrace.nonexistent_theorem_sound",
        PINNED_RULE_SHIFT_BY_ONE_COMPACT_DIGEST,
    );
    let err_missing = verify_rule_against_lean_export(&missing_rule, &ndjson)
        .expect_err("theorem absent from export must be rejected fail-closed");
    assert_eq!(err_missing.code(), "E_REWRITE_THEOREM_NOT_IN_EXPORT");

    // 4. Negative control: tampered live NDJSON (swap theorem's `value` to its `type`) -> E_REWRITE_EXPORT_DIGEST_MISMATCH!
    let mut tampered_lines = Vec::new();
    let mut tampered_any = false;
    for line in ndjson.lines() {
        if !tampered_any && line.starts_with("{\"thm\":") && line.contains("\"value\":") {
            let mut val: serde_json::Value = serde_json::from_str(line).expect("thm json");
            if let Some(thm) = val.get_mut("thm").and_then(serde_json::Value::as_object_mut) {
                if let Some(ty_id) = thm.get("type").cloned() {
                    // Point proof value to type expr (different AST!) to tamper theorem proof term
                    thm.insert("value".to_string(), ty_id);
                    tampered_any = true;
                }
            }
            tampered_lines.push(serde_json::to_string(&val).expect("serialize tampered"));
        } else {
            tampered_lines.push(line.to_string());
        }
    }
    assert!(tampered_any, "must locate at least one theorem line to tamper");
    let tampered_ndjson = tampered_lines.join("\n");
    let any_tampered_rejected = [
        verify_rule_against_lean_export(&rol_rule, &tampered_ndjson),
        verify_rule_against_lean_export(&compact_rule, &tampered_ndjson),
        verify_rule_against_lean_export(&add0_rule, &tampered_ndjson),
        verify_theorem_against_lean_export(
            THM_VALIDATE_OPTIMIZED_CT,
            PINNED_VALIDATE_OPTIMIZED_CT_DIGEST,
            &tampered_ndjson,
        ),
    ]
    .iter()
    .any(|res| matches!(res, Err(e) if e.code() == "E_REWRITE_EXPORT_DIGEST_MISMATCH"));
    // Even if the first tampered theorem was a helper lemma, explicitly tamper the final root theorem too:
    let mut tampered_root_lines = Vec::new();
    let total_thm_lines: Vec<usize> = ndjson
        .lines()
        .enumerate()
        .filter(|(_, l)| l.starts_with("{\"thm\":"))
        .map(|(i, _)| i)
        .collect();
    let last_thm_idx = *total_thm_lines.last().expect("at least one thm line");
    for (i, line) in ndjson.lines().enumerate() {
        if i == last_thm_idx {
            let mut val: serde_json::Value = serde_json::from_str(line).expect("last thm json");
            if let Some(thm) = val.get_mut("thm").and_then(serde_json::Value::as_object_mut) {
                let ty_id = thm.get("type").cloned().expect("thm type");
                thm.insert("value".to_string(), ty_id);
            }
            tampered_root_lines.push(serde_json::to_string(&val).expect("serialize tampered root"));
        } else {
            tampered_root_lines.push(line.to_string());
        }
    }
    let tampered_root_ndjson = tampered_root_lines.join("\n");
    let root_rejected = [
        verify_rule_against_lean_export(&rol_rule, &tampered_root_ndjson),
        verify_rule_against_lean_export(&compact_rule, &tampered_root_ndjson),
        verify_rule_against_lean_export(&add0_rule, &tampered_root_ndjson),
        verify_theorem_against_lean_export(
            THM_VALIDATE_OPTIMIZED_CT,
            PINNED_VALIDATE_OPTIMIZED_CT_DIGEST,
            &tampered_root_ndjson,
        ),
    ]
    .iter()
    .any(|res| matches!(res, Err(e) if e.code() == "E_REWRITE_EXPORT_DIGEST_MISMATCH"));
    assert!(
        any_tampered_rejected || root_rejected,
        "tampering exported theorem record MUST trigger E_REWRITE_EXPORT_DIGEST_MISMATCH"
    );
}
