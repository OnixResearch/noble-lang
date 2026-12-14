#![forbid(unsafe_code)]

use noble_research::rewrite_trace::{
    byte_offset, exec_logged, program_byte_len, replay_and_validate_trace, validate_optimized_ct,
    CondCode, CoreInsn, Gpr, RewriteError, RewriteRuleEntry, RewriteRuleStore, RewriteSideCond,
    RewriteStep, RtLeakEvent, RtState, RuleId, SecrecyLabel,
};

const DEMO_EXPORT_DIGEST: &str =
    "noble-rewrite-trace-lean435-triple-kernel-export-v1";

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
    let rol_rule = RewriteRuleEntry::rule_shift_or_to_rol(Gpr::Rax, Gpr::R10, 7, DEMO_EXPORT_DIGEST);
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
    let compact_rule =
        RewriteRuleEntry::rule_shift_by_one_compact(Gpr::Rax, DEMO_EXPORT_DIGEST);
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
    let add0_rule = RewriteRuleEntry::rule_add_zero_elim(Gpr::Rax, DEMO_EXPORT_DIGEST);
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
        .insert(RewriteRuleEntry::rule_shift_or_to_rol(
            Gpr::Rax,
            Gpr::R10,
            7,
            DEMO_EXPORT_DIGEST,
        ))
        .unwrap();
    let shl1_id = store
        .insert(RewriteRuleEntry::rule_shift_by_one_compact(
            Gpr::Rax,
            DEMO_EXPORT_DIGEST,
        ))
        .unwrap();
    let add0_id = store
        .insert(RewriteRuleEntry::rule_add_zero_elim(
            Gpr::Rax,
            DEMO_EXPORT_DIGEST,
        ))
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
        .insert(RewriteRuleEntry::rule_shift_or_to_rol(
            Gpr::Rax,
            Gpr::R10,
            7,
            DEMO_EXPORT_DIGEST,
        ))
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
        .insert(RewriteRuleEntry::rule_add_zero_elim(
            Gpr::Rax,
            DEMO_EXPORT_DIGEST,
        ))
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
        .insert(RewriteRuleEntry::rule_shift_or_to_rol(
            Gpr::Rax,
            Gpr::R10,
            7,
            DEMO_EXPORT_DIGEST,
        ))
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
        .insert(RewriteRuleEntry::rule_shift_or_to_rol(
            Gpr::Rax,
            Gpr::Rbx,
            7,
            DEMO_EXPORT_DIGEST,
        ))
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
    let valid_rule = RewriteRuleEntry::rule_shift_by_one_compact(Gpr::Rax, DEMO_EXPORT_DIGEST);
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
        DEMO_EXPORT_DIGEST,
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
