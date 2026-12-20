#![forbid(unsafe_code)]

use noble_pcc_elf_core::lean_kernel_arena_core::{ClosedTermCacheKey, MemoCacheKind};
use noble_pcc_elf_core::lean_kernel_ind_core::driver::{
    check_decl_driver, check_decl_fuel_driver, check_def_eq_fuel_driver, check_driver_depth_and_step,
    check_env_fuel_driver, check_theorem_fuel_driver, decide_memo_insert, decide_memo_lookup,
    infer_type_closed_fuel_driver, infer_type_driver_step, is_def_eq_driver_step,
    validate_driver_limits, verify_export_delta_driver, whnf_driver_step, CicDeclEntry,
    CicEnvConfig, CicExprKind, CicExprNode, DeclCheckInput, DeclCheckPayload, DefEqStepAction,
    DefEqStepInput, DriverBudgetState, DriverCoreError, DriverDeclKind, DriverLimits,
    DriverMemoInsertDecision, DriverMemoVerdict, InferStepAction, InferStepInput, TargetRootPolicy,
    VerifiedDeclSummary, VerifiedDeltaReceipt, WhnfStepAction, WhnfStepInput,
    AXIOM_BIT_CLASSICAL_CHOICE, AXIOM_BIT_PROPEXT, AXIOM_BIT_QUOT_SOUND,
};
use noble_pcc_elf_core::lean_kernel_ind_core::PINNED_AXIOM_PROPEXT_DIGEST;
use noble_pcc_elf_core::lean_kernel_level_core::{
    level_node_param, level_node_succ, level_node_zero, LevelNode,
};
use noble_pcc_elf_core::lean_kernel_whnf_core::{
    verify_def_eq_trace_fuel_bounded, CoreReducibilityHint, DefEqStepEvidence, WhnfCoreError,
    WhnfRuleKind,
};

fn base_levels() -> [LevelNode; 4] {
    [
        level_node_zero(),   // 0 = Zero (Prop)
        level_node_succ(0),  // 1 = Succ(Zero) (Type 0)
        level_node_succ(1),  // 2 = Succ(Succ(Zero)) (Type 1)
        level_node_param(7), // 3 = Param(7)
    ]
}

fn default_cfg() -> CicEnvConfig {
    CicEnvConfig {
        nat_name: 100,
        nat_const_expr: 0,
        nat_pinned: false,
        string_name: 101,
        string_const_expr: 0,
        string_pinned: false,
    }
}

#[test]
fn closed_loop_theorem_driver_accepts_valid_prop_and_rejects_forgeries() {
    let levels = base_levels();
    let delta_levels: [LevelNode; 0] = [];
    let cfg = default_cfg();

    // Arena:
    // 0: Sort 0 (Prop), succ -> 1
    // 1: Sort 1 (Type 0), succ -> 2
    // 2: Sort 2 (Type 1), succ -> 2 (unused top)
    // 3: Sort (Param 7), succ -> 4
    // 4: Sort (Succ (Param 7)) — wait: add Succ(Param 7) if needed; use levels[3] directly for Sort(Param 7)
    // 4: Const(1 = P) -> type is Sort 0 (Prop)
    // 5: Const(2 = hP) -> type is Const(1 = P)
    // 6: Const(3 = T) -> type is Sort 1 (Type 0)
    // 7: Const(4 = vT) -> type is Const(3 = T)
    let exprs = [
        CicExprNode { kind: CicExprKind::Sort, a: 0, b: 1, c: 0 }, // 0: Prop
        CicExprNode { kind: CicExprKind::Sort, a: 1, b: 2, c: 0 }, // 1: Type 0
        CicExprNode { kind: CicExprKind::Sort, a: 2, b: 2, c: 0 }, // 2: Type 1
        CicExprNode { kind: CicExprKind::Sort, a: 3, b: 1, c: 0 }, // 3: Sort(Param 7)
        CicExprNode { kind: CicExprKind::Const, a: 1, b: 0, c: 0 }, // 4: P
        CicExprNode { kind: CicExprKind::Const, a: 2, b: 0, c: 0 }, // 5: hP
        CicExprNode { kind: CicExprKind::Const, a: 3, b: 0, c: 0 }, // 6: T
        CicExprNode { kind: CicExprKind::Const, a: 4, b: 0, c: 0 }, // 7: vT
    ];

    let mk_decl = |name: u32,
                   kind: DriverDeclKind,
                   type_expr: u32,
                   value_expr: Option<u32>,
                   axiom_permitted: bool| CicDeclEntry {
        name,
        kind,
        level_params_len: 0,
        type_expr,
        value_expr,
        axiom_permitted,
        quot_eq_single_ctor: false,
        ind_mutual_scc_valid: true,
        ind_ctors_strictly_positive: true,
        ctor_parent_ind: 0,
        is_struct_proj_target: false,
        rec_rules_valid: false,
    };

    // Valid chronological environment (newest first):
    // thm_ok (id 10) : P := hP
    // hP (id 2, permitted axiom) : P
    // P  (id 1, permitted axiom) : Prop
    let valid_env = [
        mk_decl(10, DriverDeclKind::Thm, 4, Some(5), false),
        mk_decl(2, DriverDeclKind::Axiom, 4, None, true),
        mk_decl(1, DriverDeclKind::Axiom, 0, None, true),
    ];

    // 1. Zero fuel MUST fail closed with FuelExhausted.
    assert_eq!(
        check_theorem_fuel_driver(&levels, &delta_levels, &exprs, &valid_env, cfg, 10, 0),
        Err(DriverCoreError::FuelExhausted)
    );
    assert_eq!(
        check_env_fuel_driver(&levels, &delta_levels, &exprs, &valid_env, cfg, 0),
        Err(DriverCoreError::FuelExhausted)
    );
    assert_eq!(
        check_decl_fuel_driver(&levels, &delta_levels, &exprs, &valid_env[1..], cfg, valid_env[0], 0),
        Err(DriverCoreError::FuelExhausted)
    );
    assert_eq!(
        infer_type_closed_fuel_driver(&levels, &delta_levels, &exprs, &valid_env, cfg, 4, 0),
        Err(DriverCoreError::FuelExhausted)
    );
    assert_eq!(
        check_def_eq_fuel_driver(&levels, &delta_levels, &exprs, 0, 1, 0),
        Err(DriverCoreError::FuelExhausted)
    );

    // 2. Valid Prop theorem passes at fuel=8 and remains accepted at higher fuel=32 (monotonicity).
    let ty8 = check_theorem_fuel_driver(&levels, &delta_levels, &exprs, &valid_env, cfg, 10, 8)
        .expect("valid Prop theorem must succeed at fuel=8");
    let ty32 = check_theorem_fuel_driver(&levels, &delta_levels, &exprs, &valid_env, cfg, 10, 32)
        .expect("valid Prop theorem must succeed at fuel=32 (fuel monotonicity)");
    assert_eq!(ty8, 4);
    assert_eq!(ty32, 4);

    // 3. Forbidden axiom anywhere in env is rejected fail-closed.
    let bad_axiom_env = [
        mk_decl(10, DriverDeclKind::Thm, 4, Some(5), false),
        mk_decl(2, DriverDeclKind::Axiom, 4, None, false),
        mk_decl(1, DriverDeclKind::Axiom, 0, None, true),
    ];
    assert_eq!(
        check_theorem_fuel_driver(&levels, &delta_levels, &exprs, &bad_axiom_env, cfg, 10, 16),
        Err(DriverCoreError::ForbiddenAxiom)
    );

    // 4. Non-Prop theorem (T : Sort 1 = Type 0) MUST be rejected with TheoremNotProp.
    let non_prop_env = [
        mk_decl(11, DriverDeclKind::Thm, 6, Some(7), false),
        mk_decl(4, DriverDeclKind::Axiom, 6, None, true),
        mk_decl(3, DriverDeclKind::Axiom, 1, None, true),
    ];
    assert_eq!(
        check_theorem_fuel_driver(&levels, &delta_levels, &exprs, &non_prop_env, cfg, 11, 16),
        Err(DriverCoreError::TheoremNotProp)
    );

    // 5. Duplicate declaration name (shadowing) MUST be rejected with InvalidDecl.
    let shadow_env = [
        mk_decl(1, DriverDeclKind::Axiom, 0, None, true),
        mk_decl(1, DriverDeclKind::Axiom, 0, None, true),
    ];
    assert_eq!(
        check_env_fuel_driver(&levels, &delta_levels, &exprs, &shadow_env, cfg, 16),
        Err(DriverCoreError::InvalidDecl)
    );

    // 6. Type mismatch in theorem proof (proving P using vT : T) MUST be rejected.
    let wrong_proof_env = [
        mk_decl(12, DriverDeclKind::Thm, 4, Some(7), false),
        mk_decl(4, DriverDeclKind::Axiom, 6, None, true),
        mk_decl(3, DriverDeclKind::Axiom, 1, None, true),
        mk_decl(1, DriverDeclKind::Axiom, 0, None, true),
    ];
    assert_eq!(
        check_theorem_fuel_driver(&levels, &delta_levels, &exprs, &wrong_proof_env, cfg, 12, 16),
        Err(DriverCoreError::TypeMismatch)
    );
}

#[test]
fn verify_export_delta_driver_enforces_overlay_axioms_and_statement_binding() {
    let base_hash = [0xA5u8; 32];
    let bad_hash = [0x5Au8; 32];
    let base_ids = [1u32, 2, 10];
    let delta_ids = [100u32, 101];
    let limits = DriverLimits {
        max_steps: 10_000,
        max_depth: 256,
        max_expr_nodes: 4_096,
        max_decls: 64,
    };

    let summaries = [
        VerifiedDeclSummary {
            name: 100,
            kind: DriverDeclKind::Axiom,
            permitted_axiom_bit: AXIOM_BIT_QUOT_SOUND,
            is_monomorphic: false,
            type_is_strict_prop: false,
            value_matches_type: false,
            kind_obligations_verified: true,
        },
        VerifiedDeclSummary {
            name: 101,
            kind: DriverDeclKind::Thm,
            permitted_axiom_bit: 0,
            is_monomorphic: true,
            type_is_strict_prop: true,
            value_matches_type: true,
            kind_obligations_verified: true,
        },
    ];

    let target_ok = TargetRootPolicy::TargetWithStmt {
        present_in_env: true,
        is_thm: true,
        level_params_empty: true,
        exact_ast_matched: true,
    };

    let receipt = verify_export_delta_driver(
        &base_hash,
        &base_hash,
        3,
        3,
        &base_ids,
        &delta_ids,
        AXIOM_BIT_PROPEXT | AXIOM_BIT_CLASSICAL_CHOICE,
        &summaries,
        target_ok,
        limits,
        128,
        500,
        42,
    )
    .expect("valid delta overlay must certify");

    let VerifiedDeltaReceipt {
        base_decl_count,
        delta_checked_decls,
        delta_checked_theorems,
        delta_checked_defs,
        permitted_axiom_mask,
        steps_used,
        delta_expr_nodes,
        total_expr_nodes,
    } = receipt;
    assert_eq!(base_decl_count, 3);
    assert_eq!(delta_checked_decls, 2);
    assert_eq!(delta_checked_theorems, 1);
    assert_eq!(delta_checked_defs, 0);
    assert_eq!(
        permitted_axiom_mask,
        AXIOM_BIT_PROPEXT | AXIOM_BIT_CLASSICAL_CHOICE | AXIOM_BIT_QUOT_SOUND
    );
    assert_eq!(steps_used, 128);
    assert_eq!(delta_expr_nodes, 42);
    assert_eq!(total_expr_nodes, 542);

    // Negative 1: base hash mismatch
    assert_eq!(
        verify_export_delta_driver(
            &base_hash,
            &bad_hash,
            3,
            3,
            &base_ids,
            &delta_ids,
            0,
            &summaries,
            target_ok,
            limits,
            128,
            500,
            42,
        ),
        Err(DriverCoreError::DeltaBaseHashMismatch)
    );

    // Negative 2: delta shadows base declaration id 10
    assert_eq!(
        verify_export_delta_driver(
            &base_hash,
            &base_hash,
            3,
            3,
            &base_ids,
            &[10u32, 101],
            0,
            &summaries,
            target_ok,
            limits,
            128,
            500,
            42,
        ),
        Err(DriverCoreError::DeltaShadowsBaseDecl)
    );

    // Negative 3: forbidden axiom bit outside 0b111
    assert_eq!(
        verify_export_delta_driver(
            &base_hash,
            &base_hash,
            3,
            3,
            &base_ids,
            &delta_ids,
            0b1000,
            &summaries,
            target_ok,
            limits,
            128,
            500,
            42,
        ),
        Err(DriverCoreError::ForbiddenAxiom)
    );

    // Negative 4: unverified/forged Thm summary (type_is_strict_prop == false)
    let bad_thm = [VerifiedDeclSummary {
        name: 101,
        kind: DriverDeclKind::Thm,
        permitted_axiom_bit: 0,
        is_monomorphic: true,
        type_is_strict_prop: false,
        value_matches_type: true,
        kind_obligations_verified: true,
    }];
    assert_eq!(
        verify_export_delta_driver(
            &base_hash,
            &base_hash,
            3,
            3,
            &base_ids,
            &[101u32],
            0,
            &bad_thm,
            target_ok,
            limits,
            128,
            500,
            42,
        ),
        Err(DriverCoreError::InvalidDecl)
    );

    // Negative 5: statement binding requested without target root
    assert_eq!(
        verify_export_delta_driver(
            &base_hash,
            &base_hash,
            3,
            3,
            &base_ids,
            &delta_ids,
            0,
            &summaries,
            TargetRootPolicy::NoTargetWithStmt,
            limits,
            128,
            500,
            42,
        ),
        Err(DriverCoreError::StatementBindingInvalid)
    );

    // Negative 6: statement AST mismatch
    assert_eq!(
        verify_export_delta_driver(
            &base_hash,
            &base_hash,
            3,
            3,
            &base_ids,
            &delta_ids,
            0,
            &summaries,
            TargetRootPolicy::TargetWithStmt {
                present_in_env: true,
                is_thm: true,
                level_params_empty: true,
                exact_ast_matched: false,
            },
            limits,
            128,
            500,
            42,
        ),
        Err(DriverCoreError::StatementBindingInvalid)
    );

    // Negative 7: step fuel exceeded
    assert_eq!(
        verify_export_delta_driver(
            &base_hash,
            &base_hash,
            3,
            3,
            &base_ids,
            &delta_ids,
            0,
            &summaries,
            target_ok,
            limits,
            10_001,
            500,
            42,
        ),
        Err(DriverCoreError::FuelExhausted)
    );
}

#[test]
fn step_drivers_memo_transparency_and_whnf_fuel_monotonicity() {
    let levels = base_levels();
    let delta_levels: [LevelNode; 0] = [];
    let budget = DriverBudgetState {
        steps: 0,
        max_steps: 100,
        max_depth: 16,
    };

    // Limits validation rejects zero budgets.
    assert_eq!(
        validate_driver_limits(DriverLimits {
            max_steps: 0,
            max_depth: 1,
            max_expr_nodes: 1,
            max_decls: 1,
        }),
        Err(DriverCoreError::InvalidLimits)
    );

    // Depth & fuel budget fail-closed checks.
    assert_eq!(
        check_driver_depth_and_step(budget, 17),
        Err(DriverCoreError::DepthExceeded)
    );
    assert_eq!(
        check_driver_depth_and_step(
            DriverBudgetState {
                steps: 100,
                max_steps: 100,
                max_depth: 16,
            },
            0
        ),
        Err(DriverCoreError::FuelExhausted)
    );

    // Memoization MUST NEVER cache OutOfFuel, DeterministicError, or open terms.
    assert_eq!(
        decide_memo_insert(0, false, DriverMemoVerdict::OutOfFuel),
        DriverMemoInsertDecision::DoNotCache
    );
    assert_eq!(
        decide_memo_insert(0, false, DriverMemoVerdict::DeterministicError),
        DriverMemoInsertDecision::DoNotCache
    );
    assert_eq!(
        decide_memo_insert(1, false, DriverMemoVerdict::VerifiedExpr(7)),
        DriverMemoInsertDecision::DoNotCache
    );
    assert_eq!(
        decide_memo_insert(0, true, DriverMemoVerdict::VerifiedBool(true)),
        DriverMemoInsertDecision::DoNotCache
    );
    assert_eq!(
        decide_memo_insert(0, false, DriverMemoVerdict::VerifiedExpr(7)),
        DriverMemoInsertDecision::CacheExpr(7)
    );

    let key = ClosedTermCacheKey {
        expr_id: 42,
        env_epoch: 1,
        univ_context_hash: 0,
        kind: MemoCacheKind::ClosedWhnf,
    };
    assert!(decide_memo_lookup(key, key, 0, false, false, 1));
    assert!(!decide_memo_lookup(key, key, 1, false, false, 1));
    assert!(!decide_memo_lookup(key, key, 0, true, false, 1));

    // WHNF step driver dispatches beta-batch and rejects delta universe arity mismatch.
    let (_, act) = whnf_driver_step(
        budget,
        0,
        WhnfStepInput::App {
            head_is_lam: true,
            lam_chain_len: 5,
            args_len: 3,
            head_is_rec: false,
            head_is_quot: false,
            head_is_def_no_us: false,
            head_changed: false,
        },
    )
    .expect("beta-batch step succeeds");
    assert_eq!(act, WhnfStepAction::ReduceBetaBatch { applied: 3 });
    assert_eq!(
        whnf_driver_step(
            budget,
            0,
            WhnfStepInput::DeltaUnfold {
                is_def_kind: true,
                has_value: true,
                expected_lps: 2,
                actual_us: 1,
            }
        ),
        Err(DriverCoreError::UniverseArityMismatch)
    );

    // Proof irrelevance in `is_def_eq_driver_step` accepts Sort 0 (`levels[0]`) and rejects
    // `Sort (Param 7)` (`levels[3]`).
    let (_, pi_prop) = is_def_eq_driver_step(
        budget,
        0,
        &levels,
        &delta_levels,
        DefEqStepInput::FastCheck {
            lhs_id: 10,
            rhs_id: 11,
            lhs_is_sort_or_pi: false,
            rhs_is_sort_or_pi: false,
            has_inferred_sort: true,
            sort_level: 0,
            level_fuel: 32,
        },
    )
    .expect("strict Prop proof-irrel check succeeds");
    assert_eq!(pi_prop, DefEqStepAction::ApplyProofIrrelCheckTypes);

    let (_, pi_param) = is_def_eq_driver_step(
        budget,
        0,
        &levels,
        &delta_levels,
        DefEqStepInput::FastCheck {
            lhs_id: 10,
            rhs_id: 11,
            lhs_is_sort_or_pi: false,
            rhs_is_sort_or_pi: false,
            has_inferred_sort: true,
            sort_level: 3, // Param(7)
            level_fuel: 32,
        },
    )
    .expect("parametric sort falls through to structural check");
    assert_eq!(pi_param, DefEqStepAction::ContinueStructural);

    // LazyDelta prefers higher reducibility hint.
    let (_, delta_act) = is_def_eq_driver_step(
        budget,
        0,
        &levels,
        &delta_levels,
        DefEqStepInput::LazyDelta {
            same_const_head_and_arity: false,
            levels_and_args_eq: false,
            left_hint: Some(CoreReducibilityHint::Regular(10)),
            right_hint: Some(CoreReducibilityHint::Regular(20)),
        },
    )
    .expect("lazy delta dispatch succeeds");
    assert_eq!(delta_act, DefEqStepAction::UnfoldRightDelta);

    // `infer_type_driver_step` enforces unbound BVar and LetE typing.
    assert_eq!(
        infer_type_driver_step(budget, 0, InferStepInput::UnboundBVar),
        Err(DriverCoreError::UnboundBVar)
    );
    let (_, let_ok) = infer_type_driver_step(
        budget,
        0,
        InferStepInput::LetE {
            check_mode: true,
            ty_is_sort: true,
            val_ty_def_eq_ty: true,
        },
    )
    .expect("valid LetE step succeeds");
    assert_eq!(let_ok, InferStepAction::RuleVerified);

    // `check_decl_driver` enforces pinned Lean 4.35 axiom digest + strict Prop theorem check.
    let (_, ax_sum) = check_decl_driver(
        budget,
        &levels,
        &delta_levels,
        DeclCheckInput {
            decl_name: 1,
            level_params_unique: true,
            level_params_len: 0,
            expr_level_params_valid: true,
            payload: DeclCheckPayload::Axiom {
                ax_name_bytes: b"propext",
                actual_digest: &PINNED_AXIOM_PROPEXT_DIGEST,
                ty_is_sort: true,
            },
        },
    )
    .expect("pinned propext admitted");
    assert_eq!(ax_sum.permitted_axiom_bit, AXIOM_BIT_PROPEXT);

    let forged_digest = [0xFFu8; 32];
    assert_eq!(
        check_decl_driver(
            budget,
            &levels,
            &delta_levels,
            DeclCheckInput {
                decl_name: 1,
                level_params_unique: true,
                level_params_len: 0,
                expr_level_params_valid: true,
                payload: DeclCheckPayload::Axiom {
                    ax_name_bytes: b"propext",
                    actual_digest: &forged_digest,
                    ty_is_sort: true,
                },
            },
        ),
        Err(DriverCoreError::ForgedAxiomDigest)
    );
    assert_eq!(
        check_decl_driver(
            budget,
            &levels,
            &delta_levels,
            DeclCheckInput {
                decl_name: 2,
                level_params_unique: true,
                level_params_len: 0,
                expr_level_params_valid: true,
                payload: DeclCheckPayload::Thm {
                    ty_is_sort: true,
                    ty_sort_level: 3, // Param(7) — NOT strict Prop!
                    level_fuel: 32,
                    has_value_expr: true,
                    val_ty_def_eq_ty: true,
                },
            },
        ),
        Err(DriverCoreError::TheoremNotProp)
    );

    // `verify_def_eq_trace_fuel_bounded` fuel-monotonicity check (`r[MONOKERN-FUEL-01]`).
    let trace = [
        DefEqStepEvidence::WhnfLeft {
            next_lhs: 11,
            rule: WhnfRuleKind::Beta,
        },
        DefEqStepEvidence::Refl,
    ];
    assert_eq!(
        verify_def_eq_trace_fuel_bounded(&levels, &delta_levels, 10, 11, &trace, 0, 1),
        Err(WhnfCoreError::FuelExhausted)
    );
    assert_eq!(
        verify_def_eq_trace_fuel_bounded(&levels, &delta_levels, 10, 11, &trace, 0, 2),
        Ok(true)
    );
    assert_eq!(
        verify_def_eq_trace_fuel_bounded(&levels, &delta_levels, 10, 11, &trace, 0, 100),
        Ok(true)
    );
}
