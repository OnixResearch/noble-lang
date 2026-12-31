#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use noble_ssa::effect_handlers::{
    check_effectful_fn, compare_handler_swap, compute_effectful_fn_ast_blake3,
    eval_with_handler_table, monomorphize_effectful_fn, monomorphize_with_handlers,
    parse_effect_decls, parse_effect_module, parse_effectful_fn, parse_handler_set,
    verify_lowered_eval_parity, CallSwArgs, CalleeEffectPurity, CalleeHash, CalleeTarget,
    EffectCapKind, EffectDecl, EffectIdent, EffectOpSig, EffectOperand, EffectRegistry, EffectStmt,
    EffectfulFn, HandlerBinding, HandlerSet, InlineMockExpr, LoweredStmt, MockHandlerTable,
    MockOpBehavior, MockWorldState, E_EFF_ARITY_MISMATCH, E_EFF_DEAD_AFTER_RET, E_EFF_EVAL_FAULT,
    E_EFF_HANDLER_CYCLE, E_EFF_HANDLER_DUPLICATE, E_EFF_HANDLER_EXTRA_OP, E_EFF_HANDLER_INCOMPLETE,
    E_EFF_INVALID_HASH, E_EFF_INVALID_IDENT, E_EFF_MONOMORPH_OVERFLOW, E_EFF_PARSE,
    E_EFF_PURE_BY_DEFAULT, E_EFF_TRAILING_SOURCE, E_EFF_UNDECLARED_EFFECT, E_EFF_UNHANDLED_EFFECT,
    E_EFF_UNINIT_VAR, E_EFF_UNKNOWN_EFFECT, E_EFF_UNKNOWN_OP, MAX_EFFECT_OP_ARITY,
    MAX_EFFECT_STMTS,
};
use noble_ssa::nssa_call_ir::{Blake3Hex, CalleeRegistry};
use noble_ssa::nssa_store_world_ir::{
    eval_store_world_ssa, parse_store_world_ssa, parse_store_world_ssa_with_exact_imports,
    StoreWorldEntryPre,
};
use noble_ssa::os_roles::{
    ExactImportCatalog, OwnedEffectSet, ParamContractKind, PermitProductionSpec, PortableSwContract,
};

fn hash_for(label: &str) -> CalleeHash {
    let digest = blake3::hash(label.as_bytes());
    CalleeHash::from_bytes(*digest.as_bytes())
}

fn scalar_contract(name: &str, arity: usize) -> PortableSwContract {
    PortableSwContract {
        spec_id: Blake3Hex::parse(&hash_for(name).to_hex()).expect("valid spec_id"),
        contract_name: name.to_string(),
        arity,
        param_kinds: vec![ParamContractKind::Scalar; arity],
        entry_pre: StoreWorldEntryPre::default(),
        produces_permit: PermitProductionSpec::None,
        consumes_permit: None,
    }
}

fn clock_kv_module_source() -> &'static str {
    r#"
effect Clock {
  now() -> i64
}
effect Kv {
  get(%key: i64) -> i64
  put(%key: i64, %val: i64) -> i64
}
fn check_lease(%key: i64, %ttl: i64) uses { Clock, Kv } -> i64 {
  %now = eff Clock.now()
  %issued = eff Kv.get(%key)
  %elapsed = sub %now, %issued
  %not_before = cmp_ule %issued, %now
  %within_ttl = cmp_ule %elapsed, %ttl
  %valid = and %not_before, %within_ttl
  %out = const 0
  if_nz %valid {
    %out = const 1
  } else {
    %out = const 0
  }
  ret %out
}
"#
}

fn real_clock_kv_handlers() -> HandlerSet {
    let src = format!(
        r#"
with {{
  Clock {{
    now = @real_clock_now#{}
  }}
  Kv {{
    get = @real_kv_get#{}
    put = @real_kv_put#{}
  }}
}}
"#,
        hash_for("real-clock-now").to_hex(),
        hash_for("real-kv-get").to_hex(),
        hash_for("real-kv-put").to_hex(),
    );
    parse_handler_set(&src).expect("valid real handler set")
}

fn mock_clock_kv_handlers() -> HandlerSet {
    let src = format!(
        r#"
with {{
  Clock {{
    now = @mock_clock_now#{}
  }}
  Kv {{
    get = @mock_kv_get#{}
    put = @mock_kv_put#{}
  }}
}}
"#,
        hash_for("mock-clock-now").to_hex(),
        hash_for("mock-kv-get").to_hex(),
        hash_for("mock-kv-put").to_hex(),
    );
    parse_handler_set(&src).expect("valid mock handler set")
}

#[test]
fn capability_kinds_and_identifier_validation() {
    assert_eq!(EffectCapKind::parse("Clock").unwrap(), EffectCapKind::Clock);
    assert_eq!(EffectCapKind::parse("Kv").unwrap(), EffectCapKind::Kv);
    assert_eq!(EffectCapKind::parse("Net").unwrap(), EffectCapKind::Net);
    assert_eq!(EffectCapKind::parse("Blk").unwrap(), EffectCapKind::Blk);
    assert_eq!(
        EffectCapKind::parse("Crypto").unwrap(),
        EffectCapKind::Crypto
    );
    assert_eq!(EffectCapKind::parse("Sip").unwrap(), EffectCapKind::Sip);
    let custom = EffectCapKind::parse("LeaseAudit").unwrap();
    assert_eq!(
        custom,
        EffectCapKind::Custom(EffectIdent::parse("LeaseAudit").unwrap())
    );
    assert_eq!(custom.as_str(), "LeaseAudit");

    assert_eq!(
        EffectIdent::parse("").unwrap_err().code(),
        E_EFF_INVALID_IDENT
    );
    assert_eq!(
        EffectIdent::parse("1BadStart").unwrap_err().code(),
        E_EFF_INVALID_IDENT
    );
    assert_eq!(
        EffectIdent::parse("Bad-Dash").unwrap_err().code(),
        E_EFF_INVALID_IDENT
    );
    let too_long = "A".repeat(65);
    assert_eq!(
        EffectIdent::parse(&too_long).unwrap_err().code(),
        E_EFF_INVALID_IDENT
    );

    assert_eq!(
        CalleeHash::parse_hex("abcd").unwrap_err().code(),
        E_EFF_INVALID_HASH
    );
    let upper = "A".repeat(64);
    assert_eq!(
        CalleeHash::parse_hex(&upper).unwrap_err().code(),
        E_EFF_INVALID_HASH
    );
    assert_eq!(
        EffectOpSig::new("too_many", 7).unwrap_err().code(),
        E_EFF_ARITY_MISMATCH
    );
}

#[test]
fn pure_by_default_and_undeclared_effect_fail_closed() {
    let decls = parse_effect_decls(
        r#"
effect Clock {
  now() -> i64
}
effect Kv {
  get(%k: i64) -> i64
}
"#,
    )
    .expect("valid effect decls");

    let pure_calling_eff = parse_effectful_fn(
        r#"
fn sneaky_pure(%x: i64) -> i64 {
  %t = eff Clock.now()
  %r = add %x, %t
  ret %r
}
"#,
    )
    .expect("parses syntactically");
    let err = check_effectful_fn(&decls, &pure_calling_eff).unwrap_err();
    assert_eq!(err.code(), E_EFF_PURE_BY_DEFAULT);

    let empty_uses = parse_effectful_fn(
        r#"
fn sneaky_empty(%x: i64) uses {} -> i64 {
  %t = eff Clock.now()
  ret %t
}
"#,
    )
    .expect("parses syntactically");
    assert_eq!(
        check_effectful_fn(&decls, &empty_uses).unwrap_err().code(),
        E_EFF_PURE_BY_DEFAULT
    );

    let undeclared_kv = parse_effectful_fn(
        r#"
fn only_clock(%k: i64) uses { Clock } -> i64 {
  %t = eff Clock.now()
  %v = eff Kv.get(%k)
  %r = add %t, %v
  ret %r
}
"#,
    )
    .expect("parses syntactically");
    assert_eq!(
        check_effectful_fn(&decls, &undeclared_kv)
            .unwrap_err()
            .code(),
        E_EFF_UNDECLARED_EFFECT
    );

    let unknown_eff = parse_effectful_fn(
        r#"
fn ghost(%x: i64) uses { Ghost } -> i64 {
  ret %x
}
"#,
    )
    .expect("parses syntactically");
    assert_eq!(
        check_effectful_fn(&decls, &unknown_eff).unwrap_err().code(),
        E_EFF_UNKNOWN_EFFECT
    );
}

#[test]
fn unknown_op_and_arity_mismatch_fail_closed() {
    let decls = parse_effect_decls(
        r#"
effect Kv {
  get(%k: i64) -> i64
  put(%k: i64, %v: i64) -> i64
}
"#,
    )
    .expect("valid decls");

    let bad_op = parse_effectful_fn(
        r#"
fn call_missing_op(%k: i64) uses { Kv } -> i64 {
  %v = eff Kv.delete(%k)
  ret %v
}
"#,
    )
    .expect("parses");
    assert_eq!(
        check_effectful_fn(&decls, &bad_op).unwrap_err().code(),
        E_EFF_UNKNOWN_OP
    );

    let bad_arity = parse_effectful_fn(
        r#"
fn call_wrong_arity(%k: i64, %v: i64) uses { Kv } -> i64 {
  %r = eff Kv.get(%k, %v)
  ret %r
}
"#,
    )
    .expect("parses");
    assert_eq!(
        check_effectful_fn(&decls, &bad_arity).unwrap_err().code(),
        E_EFF_ARITY_MISMATCH
    );
}

#[test]
fn handler_missing_incomplete_extra_and_duplicate_fail_closed() {
    let (reg, fn_def) = parse_effect_module(clock_kv_module_source()).expect("valid module");

    // Missing Kv handler entirely.
    let only_clock = parse_handler_set(&format!(
        r#"
with {{
  Clock {{
    now = @clock_now#{}
  }}
}}
"#,
        hash_for("clock-now").to_hex()
    ))
    .expect("parses");
    assert_eq!(
        monomorphize_with_handlers(&reg, &fn_def, &only_clock)
            .unwrap_err()
            .code(),
        E_EFF_UNHANDLED_EFFECT
    );

    // Incomplete Kv handler (missing `put`).
    let incomplete_kv = parse_handler_set(&format!(
        r#"
with {{
  Clock {{
    now = @clock_now#{}
  }}
  Kv {{
    get = @kv_get#{}
  }}
}}
"#,
        hash_for("clock-now").to_hex(),
        hash_for("kv-get").to_hex()
    ))
    .expect("parses");
    assert_eq!(
        monomorphize_with_handlers(&reg, &fn_def, &incomplete_kv)
            .unwrap_err()
            .code(),
        E_EFF_HANDLER_INCOMPLETE
    );

    // Extra undeclared op in Kv handler.
    let extra_op_kv = parse_handler_set(&format!(
        r#"
with {{
  Clock {{
    now = @clock_now#{}
  }}
  Kv {{
    get = @kv_get#{}
    put = @kv_put#{}
    scan = @kv_scan#{}
  }}
}}
"#,
        hash_for("clock-now").to_hex(),
        hash_for("kv-get").to_hex(),
        hash_for("kv-put").to_hex(),
        hash_for("kv-scan").to_hex(),
    ))
    .expect("parses");
    assert_eq!(
        monomorphize_with_handlers(&reg, &fn_def, &extra_op_kv)
            .unwrap_err()
            .code(),
        E_EFF_HANDLER_EXTRA_OP
    );

    // Duplicate effect handler in `with { ... }`.
    let dup_eff_err = parse_handler_set(&format!(
        r#"
with {{
  Clock {{
    now = @c1#{}
  }}
  Clock {{
    now = @c2#{}
  }}
}}
"#,
        hash_for("c1").to_hex(),
        hash_for("c2").to_hex(),
    ))
    .unwrap_err();
    assert_eq!(dup_eff_err.code(), E_EFF_HANDLER_DUPLICATE);

    // Duplicate op inside one handler binding.
    let dup_op_err = parse_handler_set(&format!(
        r#"
with {{
  Clock {{
    now = @c1#{}
    now = @c2#{}
  }}
}}
"#,
        hash_for("c1").to_hex(),
        hash_for("c2").to_hex(),
    ))
    .unwrap_err();
    assert_eq!(dup_op_err.code(), E_EFF_HANDLER_DUPLICATE);
}

#[test]
fn parser_exhaustion_and_dead_code_after_ret_fail_closed() {
    let trailing_fn = r#"
fn ok(%x: i64) -> i64 {
  ret %x
}
garbage trailing tokens
"#;
    assert_eq!(
        parse_effectful_fn(trailing_fn).unwrap_err().code(),
        E_EFF_TRAILING_SOURCE
    );

    let trailing_with = format!(
        r#"
with {{
  Clock {{
    now = @c#{}
  }}
}}
extra_token
"#,
        hash_for("c").to_hex()
    );
    assert_eq!(
        parse_handler_set(&trailing_with).unwrap_err().code(),
        E_EFF_TRAILING_SOURCE
    );

    let dead_after_ret = r#"
fn dead(%x: i64) -> i64 {
  ret %x
  %y = add %x, 1
}
"#;
    assert_eq!(
        parse_effectful_fn(dead_after_ret).unwrap_err().code(),
        E_EFF_DEAD_AFTER_RET
    );

    let uninit_var = r#"
fn bad_var(%x: i64) -> i64 {
  %y = add %x, %missing
  ret %y
}
"#;
    let parsed = parse_effectful_fn(uninit_var).expect("parses");
    assert_eq!(
        check_effectful_fn(&EffectRegistry::new(), &parsed)
            .unwrap_err()
            .code(),
        E_EFF_UNINIT_VAR
    );
}

#[test]
fn handler_cycles_fail_closed_while_acyclic_layered_dag_succeeds() {
    let (reg, fn_def) = parse_effect_module(
        r#"
effect Clock {
  now() -> i64
}
effect Kv {
  get(%k: i64) -> i64
}
effect Lease {
  check(%k: i64) -> i64
}
fn gate(%k: i64) uses { Lease } -> i64 {
  %ok = eff Lease.check(%k)
  ret %ok
}
"#,
    )
    .expect("valid layered module");

    // Direct self-cycle: Lease -> Lease.
    let self_cycle = parse_handler_set(&format!(
        r#"
with {{
  Lease {{
    check = @self_lease#{} uses {{ Lease }}
  }}
}}
"#,
        hash_for("self-lease").to_hex()
    ))
    .expect("parses");
    assert_eq!(
        monomorphize_effectful_fn(&reg, &fn_def, &self_cycle)
            .unwrap_err()
            .code(),
        E_EFF_HANDLER_CYCLE
    );

    // Mutual cycle: Lease -> Kv -> Lease.
    let mutual_cycle = parse_handler_set(&format!(
        r#"
with {{
  Lease {{
    check = @lease_impl#{} uses {{ Kv }}
  }}
  Kv {{
    get = @kv_impl#{} uses {{ Lease }}
  }}
}}
"#,
        hash_for("lease-impl").to_hex(),
        hash_for("kv-impl").to_hex(),
    ))
    .expect("parses");
    assert_eq!(
        monomorphize_effectful_fn(&reg, &fn_def, &mutual_cycle)
            .unwrap_err()
            .code(),
        E_EFF_HANDLER_CYCLE
    );

    // Transitive unhandled effect: Lease uses Clock + Kv, but Clock is omitted.
    let missing_transitive = parse_handler_set(&format!(
        r#"
with {{
  Lease {{
    check = @lease_impl#{} uses {{ Clock, Kv }}
  }}
  Kv {{
    get = @kv_impl#{}
  }}
}}
"#,
        hash_for("lease-impl").to_hex(),
        hash_for("kv-impl").to_hex(),
    ))
    .expect("parses");
    assert_eq!(
        monomorphize_effectful_fn(&reg, &fn_def, &missing_transitive)
            .unwrap_err()
            .code(),
        E_EFF_UNHANDLED_EFFECT
    );

    // Valid acyclic layered DAG: Lease -> { Clock, Kv } -> Pure.
    let acyclic = parse_handler_set(&format!(
        r#"
with {{
  Lease {{
    check = @lease_impl#{} uses {{ Clock, Kv }}
  }}
  Clock {{
    now = @clock_impl#{}
  }}
  Kv {{
    get = @kv_impl#{}
  }}
}}
"#,
        hash_for("lease-impl").to_hex(),
        hash_for("clock-impl").to_hex(),
        hash_for("kv-impl").to_hex(),
    ))
    .expect("parses");
    let prog = monomorphize_effectful_fn(&reg, &fn_def, &acyclic).expect("acyclic DAG succeeds");
    assert_eq!(prog.handled_effects().len(), 3);
    assert_eq!(prog.static_call_sw_count(), 1);
    assert!(!prog.execution_admitted());
}

#[test]
fn monomorph_overflow_limit_enforced() {
    let mut body = Vec::with_capacity(MAX_EFFECT_STMTS + 1);
    for i in 0..=MAX_EFFECT_STMTS {
        body.push(EffectStmt::Const {
            dst: format!("%v{i}"),
            imm: i as u64,
        });
    }
    let huge_fn = EffectfulFn {
        name: "huge".to_string(),
        params: vec!["%p0".to_string()],
        uses: BTreeSet::new(),
        body,
        ret_var: "%p0".to_string(),
    };
    assert_eq!(
        check_effectful_fn(&EffectRegistry::new(), &huge_fn)
            .unwrap_err()
            .code(),
        E_EFF_MONOMORPH_OVERFLOW
    );
}

#[test]
fn ttl_lease_gate_handler_swap_dst_and_store_world_interoperability() {
    let (reg, fn_def) = parse_effect_module(clock_kv_module_source()).expect("valid lease module");
    let real_handlers = real_clock_kv_handlers();
    let mock_handlers = mock_clock_kv_handlers();

    let real_prog =
        monomorphize_effectful_fn(&reg, &fn_def, &real_handlers).expect("real monomorph");
    let mock_prog =
        monomorphize_effectful_fn(&reg, &fn_def, &mock_handlers).expect("mock monomorph");

    // Identical alpha-normalized source AST digest; distinct handler-bound monomorph digest!
    assert_eq!(real_prog.source_ast_blake3(), mock_prog.source_ast_blake3());
    assert_ne!(real_prog.monomorph_blake3(), mock_prog.monomorph_blake3());
    assert_ne!(
        real_prog.lowered_nssa_blake3(),
        mock_prog.lowered_nssa_blake3()
    );
    assert!(!real_prog.execution_admitted());
    assert!(!mock_prog.execution_admitted());

    // Zero runtime handler indirection: strictly static `call_sw @callee#<hex>(...)`.
    assert_eq!(real_prog.static_call_sw_count(), 2);
    assert_eq!(real_prog.inlined_mock_count(), 0);
    assert!(!real_prog.rendered_nssa().contains("eff "));
    assert!(real_prog.rendered_nssa().contains(&format!(
        "call_sw @real_clock_now#{}",
        hash_for("real-clock-now").to_hex()
    )));
    assert!(mock_prog.rendered_nssa().contains(&format!(
        "call_sw @mock_clock_now#{}",
        hash_for("mock-clock-now").to_hex()
    )));

    // HandlerSwapReport proves source AST invariance & exact swapped ops.
    let swap = compare_handler_swap(&real_prog, &mock_prog).expect("valid swap report");
    assert!(swap.source_ast_identical());
    assert!(swap.monomorph_changed());
    assert!(!swap.execution_admitted());
    assert_eq!(swap.swapped_ops().len(), 3);

    // Alpha-renaming variables + fn name preserves `source_ast_blake3` bit-for-bit!
    let renamed_fn = parse_effectful_fn(
        r#"
fn verify_token(%k: i64, %window: i64) uses { Clock, Kv } -> i64 {
  %t = eff Clock.now()
  %ts = eff Kv.get(%k)
  %dt = sub %t, %ts
  %ok1 = cmp_ule %ts, %t
  %ok2 = cmp_ule %dt, %window
  %both = and %ok1, %ok2
  %ans = const 0
  if_nz %both {
    %ans = const 1
  } else {
    %ans = const 0
  }
  ret %ans
}
"#,
    )
    .expect("renamed parses");
    assert_eq!(
        compute_effectful_fn_ast_blake3(&renamed_fn).unwrap(),
        real_prog.source_ast_blake3()
    );

    // Deterministic Simulation Testing (DST): MockClock(t=100) accepts, MockClock(t=500) expires!
    let mut mock_table = MockHandlerTable::new();
    let clock_id = EffectIdent::parse("Clock").unwrap();
    let kv_id = EffectIdent::parse("Kv").unwrap();
    mock_table.bind_effect_op(clock_id, "now", MockOpBehavior::ClockNow);
    mock_table.bind_effect_op(kv_id.clone(), "get", MockOpBehavior::KvGet);
    mock_table.bind_effect_op(kv_id, "put", MockOpBehavior::KvPut);
    mock_table.bind_hashes_from_handlers(&mock_handlers);

    // Lease for key=42 issued at t=50 with ttl=100: valid until t=150.
    let world_t100 = MockWorldState::new(100).with_kv_entry(42, 50);
    let (res_t100, final_t100) = verify_lowered_eval_parity(
        &reg,
        &fn_def,
        &mock_prog,
        &[42, 100],
        &mock_table,
        &world_t100,
    )
    .expect("parity at t=100");
    assert_eq!(res_t100, 1, "MockClock(t=100) must accept active lease");
    assert_eq!(final_t100.call_log.len(), 2);

    let world_t500 = MockWorldState::new(500).with_kv_entry(42, 50);
    let (res_t500, final_t500) = verify_lowered_eval_parity(
        &reg,
        &fn_def,
        &mock_prog,
        &[42, 100],
        &mock_table,
        &world_t500,
    )
    .expect("parity at t=500");
    assert_eq!(res_t500, 0, "MockClock(t=500) must reject expired lease");
    assert_eq!(final_t500.call_log.len(), 2);

    // Prove emitted StoreWorld `.nssa` parses cleanly through Noble's canonical StoreWorld parser!
    let builtin_reg = CalleeRegistry::with_builtin_proved_kernels();
    let clock_stub = parse_store_world_ssa(
        "fn stub_clock(%u: i64) -> i64 {\n  %t = const 100\n  ret %t\n}\n",
        &builtin_reg,
    )
    .expect("valid clock stub");
    let kv_get_stub = parse_store_world_ssa(
        "fn stub_kv_get(%k: i64) -> i64 {\n  %v = const 50\n  ret %v\n}\n",
        &builtin_reg,
    )
    .expect("valid kv_get stub");
    let kv_put_stub = parse_store_world_ssa(
        "fn stub_kv_put(%k: i64, %v: i64) -> i64 {\n  ret %v\n}\n",
        &builtin_reg,
    )
    .expect("valid kv_put stub");

    let mut exact_catalog = ExactImportCatalog::new();
    let clock_import = exact_catalog
        .register(
            "sw_clock_now",
            &clock_stub,
            scalar_contract("sw_clock_now", 1),
            OwnedEffectSet::default(),
        )
        .expect("register clock");
    let kv_get_import = exact_catalog
        .register(
            "sw_kv_get",
            &kv_get_stub,
            scalar_contract("sw_kv_get", 1),
            OwnedEffectSet::default(),
        )
        .expect("register kv_get");
    let kv_put_import = exact_catalog
        .register(
            "sw_kv_put",
            &kv_put_stub,
            scalar_contract("sw_kv_put", 2),
            OwnedEffectSet::default(),
        )
        .expect("register kv_put");

    let exact_handlers = parse_handler_set(&format!(
        r#"
with {{
  Clock {{
    now = @sw_clock_now#{}
  }}
  Kv {{
    get = @sw_kv_get#{}
    put = @sw_kv_put#{}
  }}
}}
"#,
        clock_import.to_hex(),
        kv_get_import.to_hex(),
        kv_put_import.to_hex(),
    ))
    .expect("valid exact import handlers");

    let exact_prog =
        monomorphize_effectful_fn(&reg, &fn_def, &exact_handlers).expect("exact monomorph");
    let parsed_sw = parse_store_world_ssa_with_exact_imports(
        exact_prog.rendered_nssa(),
        &builtin_reg,
        &exact_catalog,
    )
    .expect("monomorphized .nssa MUST parse cleanly as StoreWorld SSA");
    assert_eq!(parsed_sw.fn_name(), "check_lease");
    assert_eq!(parsed_sw.arity(), 2);
}

#[test]
fn inline_pure_mock_lowering_eliminates_all_calls_and_parses_as_pure_store_world() {
    let (reg, fn_def) = parse_effect_module(clock_kv_module_source()).expect("valid module");
    let clock_id = EffectIdent::parse("Clock").unwrap();
    let kv_id = EffectIdent::parse("Kv").unwrap();

    let build_inline_handlers = |clock_val: u64| -> HandlerSet {
        let mut clock_ops = BTreeMap::new();
        let _ = clock_ops.insert(
            "now".to_string(),
            CalleeTarget::with_inline_mock(
                "inline_clock_now",
                hash_for(&format!("inline-clock-{clock_val}")),
                InlineMockExpr::Const(clock_val),
            )
            .unwrap(),
        );
        let mut kv_ops = BTreeMap::new();
        let _ = kv_ops.insert(
            "get".to_string(),
            CalleeTarget::with_inline_mock(
                "inline_kv_get",
                hash_for("inline-kv-get-50"),
                InlineMockExpr::Const(50),
            )
            .unwrap(),
        );
        let _ = kv_ops.insert(
            "put".to_string(),
            CalleeTarget::with_inline_mock(
                "inline_kv_put",
                hash_for("inline-kv-put"),
                InlineMockExpr::Arg(1),
            )
            .unwrap(),
        );
        let mut hs = HandlerSet::new();
        hs.insert(HandlerBinding::new(clock_id.clone(), clock_ops).unwrap())
            .unwrap();
        hs.insert(HandlerBinding::new(kv_id.clone(), kv_ops).unwrap())
            .unwrap();
        hs
    };

    let inlined_100 =
        monomorphize_effectful_fn(&reg, &fn_def, &build_inline_handlers(100)).expect("inline 100");
    let inlined_500 =
        monomorphize_effectful_fn(&reg, &fn_def, &build_inline_handlers(500)).expect("inline 500");

    assert_eq!(inlined_100.static_call_sw_count(), 0);
    assert_eq!(inlined_100.inlined_mock_count(), 2);
    assert!(!inlined_100.rendered_nssa().contains("call_sw"));

    // Parses as pure standalone StoreWorld SSA with ZERO external imports!
    let builtin_reg = CalleeRegistry::with_builtin_proved_kernels();
    let sw_100 = parse_store_world_ssa(inlined_100.rendered_nssa(), &builtin_reg)
        .expect("inlined 100 parses as pure StoreWorld");
    let sw_500 = parse_store_world_ssa(inlined_500.rendered_nssa(), &builtin_reg)
        .expect("inlined 500 parses as pure StoreWorld");
    assert_eq!(sw_100.fn_name(), "check_lease");
    assert_eq!(sw_500.fn_name(), "check_lease");

    // Verify DST parity against source AST evaluator.
    let mut table = MockHandlerTable::new();
    table.bind_effect_op(clock_id, "now", MockOpBehavior::ClockNow);
    table.bind_effect_op(kv_id.clone(), "get", MockOpBehavior::KvGet);
    table.bind_effect_op(kv_id, "put", MockOpBehavior::KvPut);

    let (r100, _) = verify_lowered_eval_parity(
        &reg,
        &fn_def,
        &inlined_100,
        &[42, 100],
        &table,
        &MockWorldState::new(100).with_kv_entry(42, 50),
    )
    .expect("inlined 100 parity");
    assert_eq!(r100, 1);

    let (r500, _) = verify_lowered_eval_parity(
        &reg,
        &fn_def,
        &inlined_500,
        &[42, 100],
        &table,
        &MockWorldState::new(500).with_kv_entry(42, 50),
    )
    .expect("inlined 500 parity");
    assert_eq!(r500, 0);
}

#[test]
fn stateful_for_loop_and_kv_mutation_eval_parity() {
    let (reg, fn_def) = parse_effect_module(
        r#"
effect Clock {
  advance(%delta: i64) -> i64
}
effect Kv {
  get(%key: i64) -> i64
  put(%key: i64, %val: i64) -> i64
}
fn tick_and_checkpoint(%key: i64, %steps: i64) uses { Clock, Kv } -> i64 {
  %acc = const 0
  for %i in 0..%steps {
    %t = eff Clock.advance(10)
    %acc = add %acc, %t
  }
  %saved = eff Kv.put(%key, %acc)
  %readback = eff Kv.get(%key)
  ret %readback
}
"#,
    )
    .expect("valid loop module");

    let handlers = parse_handler_set(&format!(
        r#"
with {{
  Clock {{
    advance = @mock_advance#{}
  }}
  Kv {{
    get = @mock_kv_get#{}
    put = @mock_kv_put#{}
  }}
}}
"#,
        hash_for("mock-advance").to_hex(),
        hash_for("mock-kv-get-2").to_hex(),
        hash_for("mock-kv-put-2").to_hex(),
    ))
    .expect("valid handlers");

    let prog = monomorphize_effectful_fn(&reg, &fn_def, &handlers).expect("monomorphize loop");
    let mut table = MockHandlerTable::new();
    table.bind_effect_op(
        EffectIdent::parse("Clock").unwrap(),
        "advance",
        MockOpBehavior::ClockAdvance,
    );
    table.bind_effect_op(
        EffectIdent::parse("Kv").unwrap(),
        "get",
        MockOpBehavior::KvGet,
    );
    table.bind_effect_op(
        EffectIdent::parse("Kv").unwrap(),
        "put",
        MockOpBehavior::KvPut,
    );
    table.bind_hashes_from_handlers(&handlers);

    // Start at t=100, 3 ticks of +10 -> 110 + 120 + 130 = 360, stored at key 7.
    let initial = MockWorldState::new(100);
    let (ret, final_world) =
        verify_lowered_eval_parity(&reg, &fn_def, &prog, &[7, 3], &table, &initial)
            .expect("loop parity");
    assert_eq!(ret, 360);
    assert_eq!(final_world.clock_now, 130);
    assert_eq!(final_world.kv.get(&7).copied(), Some(360));

    // Direct eval_with_handler_table matches identically.
    let mut direct_world = MockWorldState::new(100);
    let direct_ret =
        eval_with_handler_table(&reg, &fn_def, &[7, 3], &table, &mut direct_world).unwrap();
    assert_eq!(direct_ret, 360);
    assert_eq!(direct_world.clock_now, 130);
    assert_eq!(direct_world.kv.get(&7).copied(), Some(360));

    // Verify EffectDecl constructor directly as well.
    let custom_decl = EffectDecl::new(
        EffectIdent::parse("Telemetry").unwrap(),
        vec![EffectOpSig::new("emit", 2).unwrap()],
    )
    .expect("valid custom decl");
    assert_eq!(custom_decl.ops().len(), 1);
    let pure_target = CalleeTarget::new(
        "telemetry_emit",
        hash_for("telemetry-emit"),
        CalleeEffectPurity::Pure,
    )
    .expect("valid callee target");
    assert_eq!(pure_target.callee_name(), "telemetry_emit");
    assert_eq!(EffectOperand::Imm(7), EffectOperand::Imm(7));
}

#[test]
fn max_effect_op_arity_aligned_with_store_world_4() {
    assert_eq!(MAX_EFFECT_OP_ARITY, 4);
    assert!(EffectOpSig::new("four_args", 4).is_ok());
    assert_eq!(
        EffectOpSig::new("five_args", 5).unwrap_err().code(),
        E_EFF_ARITY_MISMATCH
    );

    let five_arg_decl = r#"
effect Wide {
  op5(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64) -> i64
}
"#;
    assert_eq!(
        parse_effect_decls(five_arg_decl).unwrap_err().code(),
        E_EFF_ARITY_MISMATCH
    );

    let five_param_fn = r#"
fn too_wide(%a: i64, %b: i64, %c: i64, %d: i64, %e: i64) -> i64 {
  ret %a
}
"#;
    assert_eq!(
        parse_effectful_fn(five_param_fn).unwrap_err().code(),
        E_EFF_ARITY_MISMATCH
    );
}

#[test]
fn callee_names_containing_uses_substring_parse_cleanly() {
    let h1 = hash_for("compute-uses-count");
    let h2 = hash_for("abuses-nothing");
    let h3 = hash_for("uses-with-deps");
    let src = format!(
        r#"
with {{
  Clock {{
    now = @compute_uses_count#{}
  }}
  Kv {{
    get = @abuses_nothing#{}
    put = @compute_uses_with_clock#{} uses {{ Clock }}
  }}
}}
"#,
        h1.to_hex(),
        h2.to_hex(),
        h3.to_hex(),
    );
    let hs = parse_handler_set(&src).expect("callee names containing `uses` must parse cleanly");
    let clock = hs
        .get(&EffectIdent::parse("Clock").unwrap())
        .expect("Clock binding");
    let now_target = clock.op_impls().get("now").expect("now op");
    assert_eq!(now_target.callee_name(), "compute_uses_count");
    assert_eq!(now_target.purity(), &CalleeEffectPurity::Pure);

    let kv = hs
        .get(&EffectIdent::parse("Kv").unwrap())
        .expect("Kv binding");
    let get_target = kv.op_impls().get("get").expect("get op");
    assert_eq!(get_target.callee_name(), "abuses_nothing");
    assert_eq!(get_target.purity(), &CalleeEffectPurity::Pure);

    let put_target = kv.op_impls().get("put").expect("put op");
    assert_eq!(put_target.callee_name(), "compute_uses_with_clock");
    let mut expected_deps = BTreeSet::new();
    let _ = expected_deps.insert(EffectIdent::parse("Clock").unwrap());
    assert_eq!(
        put_target.purity(),
        &CalleeEffectPurity::UsesEffects(expected_deps)
    );
}

#[test]
fn reserved_eff_prefix_rejected_and_zero_arg_call_sw_explicit_unit_abi() {
    // Reserved `%__eff_` prefix rejected in params and locals (parser + direct AST).
    let bad_param = r#"
fn bad_p(%__eff_unit: i64) -> i64 {
  ret %__eff_unit
}
"#;
    assert_eq!(
        parse_effectful_fn(bad_param).unwrap_err().code(),
        E_EFF_INVALID_IDENT
    );

    let bad_local = r#"
fn bad_l() -> i64 {
  %__eff_unit = const 7
  ret %__eff_unit
}
"#;
    assert_eq!(
        parse_effectful_fn(bad_local).unwrap_err().code(),
        E_EFF_INVALID_IDENT
    );

    let direct_ast = EffectfulFn {
        name: "bad_direct".to_string(),
        params: Vec::new(),
        uses: BTreeSet::new(),
        body: vec![EffectStmt::Const {
            dst: "%__eff_tmp".to_string(),
            imm: 1,
        }],
        ret_var: "%__eff_tmp".to_string(),
    };
    assert_eq!(
        check_effectful_fn(&EffectRegistry::new(), &direct_ast)
            .unwrap_err()
            .code(),
        E_EFF_INVALID_IDENT
    );

    // 0-param fn calling 0-arg effect op explicitly records synthetic unit param & UnitAbiZeroArg.
    let (reg, fn_def) = parse_effect_module(
        r#"
effect Clock {
  now() -> i64
}
fn read_clock() uses { Clock } -> i64 {
  %t = eff Clock.now()
  ret %t
}
"#,
    )
    .expect("valid 0-param module");

    let builtin_reg = CalleeRegistry::with_builtin_proved_kernels();
    let clock_stub = parse_store_world_ssa(
        "fn stub_clock(%u: i64) -> i64 {\n  %t = const 123\n  ret %t\n}\n",
        &builtin_reg,
    )
    .expect("valid clock stub");
    let mut exact_catalog = ExactImportCatalog::new();
    let clock_import = exact_catalog
        .register(
            "sw_clock_now",
            &clock_stub,
            scalar_contract("sw_clock_now", 1),
            OwnedEffectSet::default(),
        )
        .expect("register clock");

    let handlers = parse_handler_set(&format!(
        "with {{\n  Clock {{\n    now = @sw_clock_now#{}\n  }}\n}}\n",
        clock_import.to_hex()
    ))
    .expect("valid handlers");

    let prog = monomorphize_effectful_fn(&reg, &fn_def, &handlers).expect("monomorphize");
    assert!(prog.has_synthetic_unit_param());
    assert!(prog
        .unit_abi_adapted_ops()
        .contains(&(EffectIdent::parse("Clock").unwrap(), "now".to_string())));
    assert!(matches!(
        prog.lowered_body().first(),
        Some(LoweredStmt::CallSw {
            args: CallSwArgs::UnitAbiZeroArg,
            ..
        })
    ));
    if let Some(LoweredStmt::CallSw { args, .. }) = prog.lowered_body().first() {
        assert_eq!(args.source_arity(), 0);
        assert_eq!(args.store_world_abi_arity(), 1);
    }
    let parsed_sw = parse_store_world_ssa_with_exact_imports(
        prog.rendered_nssa(),
        &builtin_reg,
        &exact_catalog,
    )
    .expect("0-param + 0-arg unit-ABI lowered .nssa must parse cleanly as StoreWorld SSA");
    assert_eq!(parsed_sw.fn_name(), "read_clock");
    assert_eq!(parsed_sw.arity(), 1);
}

#[test]
fn for_loop_iter_shadowing_rejected_and_zero_trip_parity_matches_store_world() {
    // Shadowing a parameter as a `for` iterator must be rejected.
    let shadow_param = parse_effectful_fn(
        r#"
fn bad_shadow_param(%i: i64, %n: i64) -> i64 {
  for %i in 0..%n {
    %x = add %i, 1
  }
  ret %i
}
"#,
    )
    .expect("parses syntactically");
    assert_eq!(
        check_effectful_fn(&EffectRegistry::new(), &shadow_param)
            .unwrap_err()
            .code(),
        E_EFF_PARSE
    );

    // Shadowing an outer local as a `for` iterator must be rejected.
    let shadow_local = parse_effectful_fn(
        r#"
fn bad_shadow_local(%n: i64) -> i64 {
  %i = const 99
  for %i in 0..%n {
    %x = add %i, 1
  }
  ret %i
}
"#,
    )
    .expect("parses syntactically");
    assert_eq!(
        check_effectful_fn(&EffectRegistry::new(), &shadow_local)
            .unwrap_err()
            .code(),
        E_EFF_PARSE
    );

    // Valid 0-trip and N-trip loops match across surface, lowered, and StoreWorld evaluators.
    let pure_loop = parse_effectful_fn(
        r#"
fn sum_loop(%init: i64, %steps: i64) -> i64 {
  %acc = copy %init
  for %i in 0..%steps {
    %acc = add %acc, %i
  }
  ret %acc
}
"#,
    )
    .expect("valid pure loop");
    let reg = EffectRegistry::new();
    let hs = HandlerSet::new();
    let prog = monomorphize_effectful_fn(&reg, &pure_loop, &hs).expect("monomorphize pure loop");
    let table = MockHandlerTable::new();
    let world0 = MockWorldState::new(0);

    let builtin_reg = CalleeRegistry::with_builtin_proved_kernels();
    let sw_prog =
        parse_store_world_ssa(prog.rendered_nssa(), &builtin_reg).expect("valid StoreWorld loop");

    for (init, steps, expected) in [(42u64, 0u64, 42u64), (42, 4, 48)] {
        let (eff_ret, _) = verify_lowered_eval_parity(
            &reg,
            &pure_loop,
            &prog,
            &[init, steps],
            &table,
            &world0,
        )
        .expect("surface vs lowered loop parity");
        assert_eq!(eff_ret, expected);

        let mut mem = BTreeMap::new();
        let sw_ret = eval_store_world_ssa(&sw_prog, [init, steps, 0, 0], &mut mem)
            .expect("StoreWorld loop eval");
        assert_eq!(sw_ret, expected);
    }
}

#[test]
fn verify_lowered_eval_parity_catches_dropped_and_reordered_effect_calls() {
    let reg = parse_effect_decls(
        r#"
effect Clock {
  now() -> i64
}
effect Kv {
  get(%key: i64) -> i64
  put(%key: i64, %val: i64) -> i64
}
"#,
    )
    .expect("valid decls");

    let fn_ab = parse_effectful_fn(
        r#"
fn order_ab(%k: i64) uses { Clock, Kv } -> i64 {
  %t = eff Clock.now()
  %v = eff Kv.get(%k)
  %s = add %t, %v
  ret %s
}
"#,
    )
    .expect("fn_ab");

    // Reorders Clock.now() and Kv.get(%k) while computing the identical return value & final world!
    let fn_ba = parse_effectful_fn(
        r#"
fn order_ba(%k: i64) uses { Clock, Kv } -> i64 {
  %v = eff Kv.get(%k)
  %t = eff Clock.now()
  %s = add %t, %v
  ret %s
}
"#,
    )
    .expect("fn_ba");

    // Drops Clock.now() completely and hardcodes 100 while returning the identical value!
    let fn_dropped = parse_effectful_fn(
        r#"
fn dropped_clock(%k: i64) uses { Clock, Kv } -> i64 {
  %t = const 100
  %v = eff Kv.get(%k)
  %s = add %t, %v
  ret %s
}
"#,
    )
    .expect("fn_dropped");

    let handlers = mock_clock_kv_handlers();
    let prog_ab = monomorphize_effectful_fn(&reg, &fn_ab, &handlers).expect("prog_ab");
    let prog_ba = monomorphize_effectful_fn(&reg, &fn_ba, &handlers).expect("prog_ba");
    let prog_dropped =
        monomorphize_effectful_fn(&reg, &fn_dropped, &handlers).expect("prog_dropped");

    let mut table = MockHandlerTable::new();
    table.bind_effect_op(EffectIdent::parse("Clock").unwrap(), "now", MockOpBehavior::ClockNow);
    table.bind_effect_op(EffectIdent::parse("Kv").unwrap(), "get", MockOpBehavior::KvGet);
    table.bind_effect_op(EffectIdent::parse("Kv").unwrap(), "put", MockOpBehavior::KvPut);
    table.bind_hashes_from_handlers(&handlers);

    let world = MockWorldState::new(100).with_kv_entry(7, 50);

    let (ok_ret, ok_world) =
        verify_lowered_eval_parity(&reg, &fn_ab, &prog_ab, &[7], &table, &world)
            .expect("matching order must pass parity");
    assert_eq!(ok_ret, 150);
    assert_eq!(ok_world.call_log.len(), 2);

    let err_reordered = verify_lowered_eval_parity(&reg, &fn_ab, &prog_ba, &[7], &table, &world)
        .expect_err("reordered effect calls must fail call_log parity");
    assert_eq!(err_reordered.code(), E_EFF_EVAL_FAULT);

    let err_dropped =
        verify_lowered_eval_parity(&reg, &fn_ab, &prog_dropped, &[7], &table, &world)
            .expect_err("dropped effect call must fail call_log parity");
    assert_eq!(err_dropped.code(), E_EFF_EVAL_FAULT);
}
