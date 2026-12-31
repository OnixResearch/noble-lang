#![forbid(unsafe_code)]
//! Noble v1.3.0 Track D End-to-End Tests:
//! - First-class tagged wire `enum` + exhaustive `match` lowering & `eval_store_world_ssa` execution
//! - Multi-function `.nsrc` acyclic compilation units (`lower_structured_unit_to_nssa`) with `call_sw`
//! - Native `par_split_mut` two-worker `.nssa` lowering + 4-schedule deterministic dispatch

use std::collections::BTreeMap;

use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_ssa::nssa_store_world_ir::{
    eval_store_world_ssa, parse_store_world_ssa, parse_store_world_ssa_with_exact_imports,
};
use noble_ssa::par_split_mut::{
    execute_native_worker_dispatch, ParSplitErrorCode, ParSplitSchedule, VerifiedNativeDispatchPlan,
};
use noble_ssa::structured_frontend::{
    eval_structured_unit_entrypoint, lower_par_split_mut_native_plan, lower_structured_to_nssa,
    lower_structured_unit_to_nssa, StructuredContractKind, E_STRUCTURED_ARITY_MISMATCH,
    E_STRUCTURED_BOUNDS_OOB, E_STRUCTURED_DUPLICATE_ENUM_DISCRIMINANT,
    E_STRUCTURED_DUPLICATE_MATCH_ARM, E_STRUCTURED_NONEXHAUSTIVE_MATCH, E_STRUCTURED_PARENT_FROZEN,
    E_STRUCTURED_PAR_BRANCH_ESCAPE, E_STRUCTURED_RECURSION_FORBIDDEN, E_STRUCTURED_UNKNOWN_ENUM,
    E_STRUCTURED_UNKNOWN_FUNCTION, E_STRUCTURED_UNKNOWN_VARIANT,
};

#[test]
fn tagged_wire_enum_and_exhaustive_match_lowers_and_executes_via_eval_store_world_ssa() {
    let src = r#"
#[repr(packed)]
struct WireMsg {
    tag: u8,
    arg: u16be,
}

enum Tag {
    Ping = 1,
    Get = 2,
    Set = 3,
}

@pre readable_const(rx, 8)
@pre writable_const(tx, 8)
fn dispatch_wire_msg(rx: &[u8], tx: &mut [u8]) -> i64 {
    let hdr = WireMsg::view(rx, 0);
    let mut reply = WireMsg::view_mut(tx, 0);
    let tag = hdr.tag;
    let arg = hdr.arg;
    let mut code = 999;
    match tag {
        Tag::Ping => {
            reply.tag = Tag::Ping;
            reply.arg = arg + 1;
            code = 100;
        },
        Tag::Get => {
            reply.tag = Tag::Get;
            reply.arg = arg ^ 0x00FF;
            code = 200;
        },
        Tag::Set => {
            reply.tag = Tag::Set;
            reply.arg = arg << 1;
            code = 300;
        },
        _ => {
            code = 999;
        },
    }
    return code;
}
"#;

    let lowered = lower_structured_to_nssa(src).expect("tagged enum + exhaustive match must lower");
    assert!(!lowered.execution_admitted());
    assert!(!lowered.admitted());
    assert_eq!(lowered.wire_enums().len(), 1);
    assert_eq!(lowered.wire_enums()[0].name, "Tag");
    assert_eq!(lowered.wire_enums()[0].variants.len(), 3);
    assert!(lowered.nssa_source().contains("if "));
    assert!(lowered.nssa_source().contains("else {"));

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(lowered.nssa_source(), &reg).expect("parse lowered .nssa");
    assert_eq!(prog.ssa_blake3(), lowered.ssa_blake3().as_str());

    let cases: &[(u8, u16, u64, u8, u16)] = &[
        (1, 41, 100, 1, 42),
        (2, 0x1234, 200, 2, 0x12CB),
        (3, 0x0105, 300, 3, 0x020A),
        (9, 0x00AA, 999, 0, 0), // Unknown wire tag never silently falls into Tag::Set!
    ];
    for &(in_tag, in_arg, exp_ret, exp_out_tag, exp_out_arg) in cases {
        let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
        let rx_base: u64 = 0x1000;
        let tx_base: u64 = 0x2000;
        mem.insert(rx_base, in_tag);
        let arg_be = in_arg.to_be_bytes();
        mem.insert(rx_base + 1, arg_be[0]);
        mem.insert(rx_base + 2, arg_be[1]);
        for off in 0..8u64 {
            mem.insert(tx_base + off, 0);
        }

        let got = eval_store_world_ssa(&prog, [rx_base, tx_base, 0, 0], &mut mem)
            .expect("eval_store_world_ssa must succeed");
        assert_eq!(got, exp_ret, "return code mismatch for tag={in_tag}");
        let out_tag = mem.get(&tx_base).copied().unwrap_or(0);
        let out_arg = u16::from_be_bytes([
            mem.get(&(tx_base + 1)).copied().unwrap_or(0),
            mem.get(&(tx_base + 2)).copied().unwrap_or(0),
        ]);
        assert_eq!(out_tag, exp_out_tag, "reply.tag mismatch for tag={in_tag}");
        assert_eq!(out_arg, exp_out_arg, "reply.arg mismatch for tag={in_tag}");
    }
}

#[test]
fn i64_scrutinee_match_with_explicit_wildcard_and_signed_enum_discriminants() {
    let src = r#"
enum Status {
    Err = -1,
    Ok = 0,
}

fn classify(x: i64) -> i64 {
    let mut out = 0;
    match x {
        -1 => { out = Status::Err; },
        0 => { out = Status::Ok; },
        _ => { out = 42; },
    }
    return out;
}
"#;
    let lowered = lower_structured_to_nssa(src).expect("i64 match with explicit `_` must lower");
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let prog = parse_store_world_ssa(lowered.nssa_source(), &reg).expect("parse lowered");

    let mut mem = BTreeMap::new();
    assert_eq!(
        eval_store_world_ssa(&prog, [u64::MAX, 0, 0, 0], &mut mem).expect("eval -1"),
        u64::MAX
    );
    assert_eq!(
        eval_store_world_ssa(&prog, [0, 0, 0, 0], &mut mem).expect("eval 0"),
        0
    );
    assert_eq!(
        eval_store_world_ssa(&prog, [7, 0, 0, 0], &mut mem).expect("eval 7"),
        42
    );
}

#[test]
fn enum_and_match_negative_controls_fail_closed() {
    let cases: &[(&str, &str, &str)] = &[
        (
            "duplicate_enum_discriminant",
            r#"
enum BadTag {
    Ping = 1,
    Get = 2,
    Dup = 1,
}
fn f(x: u64) -> i64 { return x; }
"#,
            E_STRUCTURED_DUPLICATE_ENUM_DISCRIMINANT,
        ),
        (
            "enum_match_on_raw_wire_without_wildcard",
            r#"
enum Tag {
    Ping = 1,
    Get = 2,
    Set = 3,
}
fn f(x: u64) -> i64 {
    let mut r = 0;
    match x {
        Tag::Ping => { r = 1; },
        Tag::Get => { r = 2; },
        Tag::Set => { r = 3; },
    }
    return r;
}
"#,
            E_STRUCTURED_NONEXHAUSTIVE_MATCH,
        ),
        (
            "nonexhaustive_enum_match",
            r#"
enum Tag {
    Ping = 1,
    Get = 2,
    Set = 3,
}
fn f(x: u64) -> i64 {
    let mut r = 0;
    match x {
        Tag::Ping => { r = 1; },
        Tag::Get => { r = 2; },
    }
    return r;
}
"#,
            E_STRUCTURED_NONEXHAUSTIVE_MATCH,
        ),
        (
            "nonexhaustive_enum_match_even_with_wildcard",
            r#"
enum Tag {
    Ping = 1,
    Get = 2,
    Set = 3,
}
fn f(x: u64) -> i64 {
    let mut r = 0;
    match x {
        Tag::Ping => { r = 1; },
        _ => { r = 9; },
    }
    return r;
}
"#,
            E_STRUCTURED_NONEXHAUSTIVE_MATCH,
        ),
        (
            "nonexhaustive_i64_match_without_wildcard",
            r#"
fn f(x: u64) -> i64 {
    let mut r = 0;
    match x {
        1 => { r = 10; },
        2 => { r = 20; },
    }
    return r;
}
"#,
            E_STRUCTURED_NONEXHAUSTIVE_MATCH,
        ),
        (
            "duplicate_match_arm",
            r#"
enum Tag {
    Ping = 1,
    Get = 2,
}
fn f(x: u64) -> i64 {
    let mut r = 0;
    match x {
        Tag::Ping => { r = 1; },
        Tag::Ping => { r = 2; },
        Tag::Get => { r = 3; },
    }
    return r;
}
"#,
            E_STRUCTURED_DUPLICATE_MATCH_ARM,
        ),
        (
            "unknown_enum",
            r#"
fn f(x: u64) -> i64 {
    let mut r = 0;
    match x {
        Ghost::A => { r = 1; },
    }
    return r;
}
"#,
            E_STRUCTURED_UNKNOWN_ENUM,
        ),
        (
            "unknown_variant",
            r#"
enum Tag {
    Ping = 1,
}
fn f(x: u64) -> i64 {
    let mut r = 0;
    match x {
        Tag::Missing => { r = 1; },
    }
    return r;
}
"#,
            E_STRUCTURED_UNKNOWN_VARIANT,
        ),
    ];

    for (label, src, expected) in cases {
        let err =
            lower_structured_to_nssa(src).expect_err(&format!("case `{label}` must fail closed"));
        assert_eq!(
            err.code(),
            *expected,
            "case `{label}` got `{}` ({})",
            err.code(),
            err.message()
        );
    }
}

#[test]
fn multi_function_unit_lowers_to_call_sw_in_topological_order_and_executes() {
    // Caller declared BEFORE helpers to prove automatic topological ordering!
    let src = r#"
@pre writable_const(buf, 16)
fn pipeline_entry(buf: &mut [u8], seed: u64) -> i64 {
    let h = call mix_seed(seed);
    let written = call stamp_header(buf, h);
    return written + h;
}

@pre writable_const(dst, 16)
fn stamp_header(dst: &mut [u8], val: u64) -> i64 {
    dst.store_be_u64(0, val);
    let tag = call finalize_tag(val);
    dst.store_be_u64(8, tag);
    return tag;
}

fn mix_seed(s: u64) -> i64 {
    let t = (s ^ 0x5A5A) + 7;
    return t;
}

fn finalize_tag(v: u64) -> i64 {
    return (v << 1) ^ 0xFF;
}
"#;

    let unit = lower_structured_unit_to_nssa(src).expect("multi-function unit must lower");
    assert!(!unit.execution_admitted());
    assert!(!unit.admitted());
    assert_eq!(unit.entrypoint(), "pipeline_entry");
    assert_eq!(unit.functions().len(), 4);

    // Topological invariant: every callee precedes its caller.
    let pos = |name: &str| {
        unit.topological_order()
            .iter()
            .position(|n| n == name)
            .expect("fn in topological_order")
    };
    assert!(pos("finalize_tag") < pos("stamp_header"));
    assert!(pos("mix_seed") < pos("pipeline_entry"));
    assert!(pos("stamp_header") < pos("pipeline_entry"));

    let entry = unit.entrypoint_program().expect("entrypoint program");
    assert!(entry.nssa_source().contains("call_sw @mix_seed#"));
    assert!(entry.nssa_source().contains("call_sw @stamp_header#"));

    // Verify canonical StoreWorld parsing via ExactImportCatalog on the entrypoint.
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let parsed_entry =
        parse_store_world_ssa_with_exact_imports(entry.nssa_source(), &reg, unit.import_catalog())
            .expect("entrypoint parses strictly against ExactImportCatalog");
    assert_eq!(parsed_entry.sw_imports().len(), 2);

    // Execute end-to-end and verify exact arithmetic + memory mutations!
    let seed: u64 = 0x1234;
    let exp_h = (seed ^ 0x5A5A).wrapping_add(7);
    let exp_tag = (exp_h << 1) ^ 0xFF;
    let exp_ret = exp_tag.wrapping_add(exp_h);

    let mut mem = BTreeMap::new();
    let buf_base: u64 = 0x4000;
    for off in 0..16u64 {
        mem.insert(buf_base + off, 0);
    }
    let got = eval_structured_unit_entrypoint(&unit, &[buf_base, seed], &mut mem)
        .expect("multi-function unit evaluation must succeed");
    assert_eq!(got, exp_ret);

    let mut word0 = [0u8; 8];
    let mut word1 = [0u8; 8];
    for i in 0..8 {
        word0[i] = mem.get(&(buf_base + i as u64)).copied().unwrap_or(0);
        word1[i] = mem.get(&(buf_base + 8 + i as u64)).copied().unwrap_or(0);
    }
    assert_eq!(u64::from_be_bytes(word0), exp_h);
    assert_eq!(u64::from_be_bytes(word1), exp_tag);
}

#[test]
fn multi_function_unit_rejects_direct_and_mutual_recursion_and_bad_calls() {
    let direct_rec = r#"
fn self_rec(n: u64) -> i64 {
    let r = call self_rec(n - 1);
    return r;
}
"#;
    let err_direct =
        lower_structured_unit_to_nssa(direct_rec).expect_err("direct recursion must fail closed");
    assert_eq!(err_direct.code(), E_STRUCTURED_RECURSION_FORBIDDEN);

    let mutual_rec = r#"
fn ping(x: u64) -> i64 {
    return call pong(x);
}
fn pong(y: u64) -> i64 {
    return call ping(y);
}
"#;
    let err_mutual =
        lower_structured_unit_to_nssa(mutual_rec).expect_err("mutual recursion must fail closed");
    assert_eq!(err_mutual.code(), E_STRUCTURED_RECURSION_FORBIDDEN);

    let unknown_fn = r#"
fn caller(x: u64) -> i64 {
    return call nonexistent(x);
}
"#;
    let err_unknown =
        lower_structured_unit_to_nssa(unknown_fn).expect_err("unknown helper must fail closed");
    assert_eq!(err_unknown.code(), E_STRUCTURED_UNKNOWN_FUNCTION);

    let arity_bad = r#"
fn leaf(a: u64, b: u64) -> i64 {
    return a + b;
}
fn caller(x: u64) -> i64 {
    return call leaf(x);
}
"#;
    let err_arity =
        lower_structured_unit_to_nssa(arity_bad).expect_err("arity mismatch must fail closed");
    assert_eq!(err_arity.code(), E_STRUCTURED_ARITY_MISMATCH);

    // Audit1-L4: non-entry helper declaring >4 parameters must fail closed with E_STRUCTURED_ARITY_MISMATCH.
    let helper_too_many_params = r#"
fn five_args(a: u64, b: u64, c: u64, d: u64, e: u64) -> i64 {
    return a + b + c + d + e;
}
fn entry(x: u64) -> i64 {
    return x;
}
"#;
    let err_five = lower_structured_unit_to_nssa(helper_too_many_params)
        .expect_err("helper with >4 params must fail closed");
    assert_eq!(err_five.code(), E_STRUCTURED_ARITY_MISMATCH);
}

#[test]
fn audit1_h3_dynamic_offsets_subslice_escape_and_callee_extents_fail_closed() {
    // 1. Dynamic non-induction local offset escaping split_mut left sub-slice: `let off = 64; left[off] = 1;`
    let dyn_left_escape = r#"
@pre writable_const(buf, 64)
fn bad_left_dyn(buf: &mut [u8]) -> i64 {
    split_mut(buf, 32) { |left, right|
        let off = 64;
        left[off] = 1;
        right[0] = 2;
    }
    return 0;
}
"#;
    let err = lower_structured_to_nssa(dyn_left_escape)
        .expect_err("dynamic offset on split_mut left sub-slice must fail closed");
    assert_eq!(err.code(), E_STRUCTURED_BOUNDS_OOB);

    // 2. Wraparound dynamic offset on `right` attempting to overwrite `left` (`32 + (-32) == 0`).
    let wrap_right_param = r#"
@pre writable_const(buf, 64)
fn bad_right_wrap(buf: &mut [u8], dyn_off: u64) -> i64 {
    split_mut(buf, 32) { |left, right|
        left[0] = 1;
        right[dyn_off] = 9;
    }
    return 0;
}
"#;
    let err_wrap_param = lower_structured_to_nssa(wrap_right_param)
        .expect_err("dynamic param offset on right sub-slice must fail closed");
    assert_eq!(err_wrap_param.code(), E_STRUCTURED_BOUNDS_OOB);

    let wrap_right_expr = r#"
@pre writable_const(buf, 64)
fn bad_right_wrap_expr(buf: &mut [u8]) -> i64 {
    split_mut(buf, 32) { |left, right|
        let dyn_off = 0 - 32;
        left[0] = 1;
        right[dyn_off] = 9;
    }
    return 0;
}
"#;
    let err_wrap_expr = lower_structured_to_nssa(wrap_right_expr)
        .expect_err("wraparound local offset on right sub-slice must fail closed");
    assert_eq!(err_wrap_expr.code(), E_STRUCTURED_BOUNDS_OOB);

    // 3. Dynamic offset in packed StructView on bounded sub-slice.
    let dyn_view = r#"
#[repr(packed)]
struct Hdr {
    tag: u16be,
}
@pre writable_const(buf, 64)
fn bad_dyn_view(buf: &mut [u8], dyn_off: u64) -> i64 {
    split_mut(buf, 32) { |left, right|
        let mut v = Hdr::view_mut(right, dyn_off);
        v.tag = 1;
    }
    return 0;
}
"#;
    let err_view = lower_structured_to_nssa(dyn_view)
        .expect_err("dynamic view offset on split sub-slice must fail closed");
    assert_eq!(err_view.code(), E_STRUCTURED_BOUNDS_OOB);

    // 4. Loop induction variable exceeding slice_len - access_width.
    let loop_oob_u8 = r#"
@pre writable_const(buf, 64)
fn bad_loop_u8(buf: &mut [u8]) -> i64 {
    split_mut(buf, 32) { |left, right|
        for i in 0..33 {
            left[i] = 1;
        }
    }
    return 0;
}
"#;
    let err_loop_u8 = lower_structured_to_nssa(loop_oob_u8)
        .expect_err("loop bound 33 on 32-byte slice must fail closed");
    assert_eq!(err_loop_u8.code(), E_STRUCTURED_BOUNDS_OOB);

    let loop_oob_u16 = r#"
@pre writable_const(buf, 64)
fn bad_loop_u16(buf: &mut [u8]) -> i64 {
    split_mut(buf, 32) { |left, right|
        for i in 0..32 {
            left.store_be_u16(i, 7);
        }
    }
    return 0;
}
"#;
    let err_loop_u16 = lower_structured_to_nssa(loop_oob_u16)
        .expect_err("loop bound 32 with u16 store on 32-byte slice must fail closed");
    assert_eq!(err_loop_u16.code(), E_STRUCTURED_BOUNDS_OOB);

    // 5. Passing a 4-byte `split_mut` sub-slice to a helper requiring 64 bytes must fail closed!
    let small_subslice_call = r#"
@pre writable_const(dst, 64)
fn write_big(dst: &mut [u8]) -> i64 {
    dst.store_be_u64(56, 0xCAFE);
    return 1;
}

@pre writable_const(buf, 64)
fn caller_oob(buf: &mut [u8]) -> i64 {
    let mut r = 0;
    split_mut(buf, 4) { |tiny, rest|
        r = call write_big(tiny);
        rest[0] = 1;
    }
    return r;
}
"#;
    let err_callee_oob = lower_structured_unit_to_nssa(small_subslice_call)
        .expect_err("passing 4-byte split_mut sub-slice to 64-byte helper must fail closed");
    assert_eq!(err_callee_oob.code(), E_STRUCTURED_BOUNDS_OOB);
}

#[test]
fn par_split_mut_native_worker_lowering_and_4_schedule_deterministic_dispatch() {
    let src = r#"
@pre writable_const(buf, 64)
fn xor_two_halves(buf: &mut [u8], key: u64) -> i64 {
    par_split_mut(buf, 32) { |left, right|
        for i in 0..32 {
            let b = left[i];
            left[i] = b ^ key;
        }
        for j in 0..32 {
            let b2 = right[j];
            right[j] = (b2 + 7) ^ key;
        }
    }
    return 0;
}
"#;

    let plan = lower_par_split_mut_native_plan(src)
        .expect("valid disjoint par_split_mut must lower to two workers");
    assert!(!plan.execution_admitted());
    assert!(!plan.admitted());
    assert_eq!(plan.total_len(), 64);
    assert_eq!(plan.split_offset(), 32);
    assert_eq!(plan.left_offset(), 0);
    assert_eq!(plan.left_len(), 32);
    assert_eq!(plan.right_offset(), 32);
    assert_eq!(plan.right_len(), 32);
    assert_eq!(plan.captured_scalar_params(), &["key"]);
    assert!(plan.left_worker_nssa().contains("@pre writable_const 0 32"));
    assert!(plan
        .right_worker_nssa()
        .contains("@pre writable_const 0 32"));
    assert_ne!(plan.left_ssa_blake3(), plan.right_ssa_blake3());

    let verified = VerifiedNativeDispatchPlan::from_structured_plan(&plan)
        .expect("VerifiedNativeDispatchPlan must accept lowered plan");
    assert!(!verified.execution_admitted());
    assert!(!verified.admitted());
    assert_eq!(verified.workers().len(), 2);
    assert_eq!(verified.workers()[0].offset(), 0);
    assert_eq!(verified.workers()[0].len(), 32);
    assert_eq!(verified.workers()[1].offset(), 32);
    assert_eq!(verified.workers()[1].len(), 32);

    let initial: Vec<u8> = (0u8..64u8)
        .map(|i| i.wrapping_mul(3).wrapping_add(1))
        .collect();
    let key: u64 = 0x5A;
    let schedules = [
        ParSplitSchedule::Sequential,
        ParSplitSchedule::ChaosReverse,
        ParSplitSchedule::ChaosDeterministicShuffle { seed: 2026 },
        ParSplitSchedule::ScopedThreads { max_workers: 4 },
    ];

    let mut outputs = Vec::new();
    let mut receipts = Vec::new();
    for schedule in schedules {
        let mut buf = initial.clone();
        let receipt = execute_native_worker_dispatch(&mut buf, &verified, &[key], schedule)
            .expect("native worker dispatch must succeed");
        assert!(!receipt.execution_admitted());
        assert!(!receipt.admitted());
        assert_eq!(receipt.chunk_count(), 2);
        assert_eq!(receipt.total_bytes(), 64);
        outputs.push(buf);
        receipts.push(receipt);
    }

    // Exact 4-schedule bit-for-bit determinism!
    for i in 1..schedules.len() {
        assert_eq!(
            outputs[0], outputs[i],
            "bytes diverged on {:?}",
            schedules[i]
        );
        assert_eq!(
            receipts[0], receipts[i],
            "receipt diverged on {:?}",
            schedules[i]
        );
    }

    // Verify exact bytewise transformation on both disjoint halves.
    for i in 0..32 {
        assert_eq!(outputs[0][i], initial[i] ^ (key as u8));
    }
    for i in 32..64 {
        assert_eq!(outputs[0][i], initial[i].wrapping_add(7) ^ (key as u8));
    }
}

#[test]
fn par_split_mut_native_plan_and_dispatch_negative_controls_fail_closed() {
    // 1. Frozen parent access inside par_split_mut
    let frozen_parent = r#"
@pre writable_const(buf, 64)
fn bad_parent(buf: &mut [u8]) -> i64 {
    par_split_mut(buf, 32) { |left, right|
        buf[0] = 1;
        left[0] = 2;
        right[0] = 3;
    }
    return 0;
}
"#;
    let err_parent = lower_par_split_mut_native_plan(frozen_parent)
        .expect_err("frozen parent access must fail closed");
    assert_eq!(err_parent.code(), E_STRUCTURED_PARENT_FROZEN);

    // 2. Cross-branch dataflow coupling left -> right
    let cross_branch = r#"
@pre writable_const(buf, 64)
fn bad_couple(buf: &mut [u8]) -> i64 {
    par_split_mut(buf, 32) { |left, right|
        let v = left[0];
        right[0] = v;
    }
    return 0;
}
"#;
    let err_escape = lower_par_split_mut_native_plan(cross_branch)
        .expect_err("cross-branch dataflow must fail closed");
    assert_eq!(err_escape.code(), E_STRUCTURED_PAR_BRANCH_ESCAPE);

    // 3. Static OOB on right worker
    let oob_worker = r#"
@pre writable_const(buf, 64)
fn bad_oob(buf: &mut [u8]) -> i64 {
    par_split_mut(buf, 32) { |left, right|
        left[0] = 1;
        right[32] = 2;
    }
    return 0;
}
"#;
    let err_oob =
        lower_par_split_mut_native_plan(oob_worker).expect_err("worker OOB must fail closed");
    assert_eq!(err_oob.code(), E_STRUCTURED_BOUNDS_OOB);

    // 4. Overlapping or over-claiming workers in VerifiedNativeDispatchPlan
    let w0 = "@pre writable_const 0 40\nfn w0(buf.u8 %a) -> i64 {\n  ret 0\n}\n";
    let w1 = "@pre writable_const 0 32\nfn w1(buf.u8 %b) -> i64 {\n  ret 0\n}\n";
    let err_overclaim = VerifiedNativeDispatchPlan::from_native_workers(
        64,
        &[("w0", 0, 32, w0), ("w1", 32, 32, w1)],
    )
    .expect_err("worker declaring writable_const 40 on 32-byte chunk must fail closed");
    assert_eq!(err_overclaim.code, ParSplitErrorCode::AccessOob);

    let w0_ok = "@pre writable_const 0 32\nfn w0(buf.u8 %a) -> i64 {\n  ret 0\n}\n";
    let err_overlap = VerifiedNativeDispatchPlan::from_native_workers(
        64,
        &[("w0", 0, 32, w0_ok), ("w1", 16, 48, w1)],
    )
    .expect_err("overlapping worker offsets must fail closed");
    assert_eq!(err_overlap.code, ParSplitErrorCode::LenMismatch);

    // 5. Audit1-M3: second `@pre writable_const 0 65536` or widening `@pre readable_const` must fail closed!
    let w0_dup_writable =
        "@pre writable_const 0 32\n@pre writable_const 0 65536\nfn w0(buf.u8 %a) -> i64 {\n  ret 0\n}\n";
    let err_dup_wc = VerifiedNativeDispatchPlan::from_native_workers(
        64,
        &[("w0", 0, 32, w0_dup_writable), ("w1", 32, 32, w1)],
    )
    .expect_err("duplicate @pre writable_const 0 65536 must fail closed");
    assert_eq!(err_dup_wc.code, ParSplitErrorCode::AccessOob);

    let w0_wide_readable =
        "@pre writable_const 0 32\n@pre readable_const 0 65536\nfn w0(buf.u8 %a) -> i64 {\n  ret 0\n}\n";
    let err_wide_rc = VerifiedNativeDispatchPlan::from_native_workers(
        64,
        &[("w0", 0, 32, w0_wide_readable), ("w1", 32, 32, w1)],
    )
    .expect_err("widening @pre readable_const 0 65536 must fail closed");
    assert_eq!(err_wide_rc.code, ParSplitErrorCode::AccessOob);

    let w0_short_writable = "@pre writable_const 0 16\nfn w0(buf.u8 %a) -> i64 {\n  ret 0\n}\n";
    let err_short_wc = VerifiedNativeDispatchPlan::from_native_workers(
        64,
        &[("w0", 0, 32, w0_short_writable), ("w1", 32, 32, w1)],
    )
    .expect_err("non-exact @pre writable_const 0 16 on 32-byte chunk must fail closed");
    assert_eq!(err_short_wc.code, ParSplitErrorCode::AccessOob);

    // 6. Audit1-H3: executable statements before/after par_split_mut or multiple/nested par_split_mut
    //    must be rejected instead of silently dropped!
    let pre_stmt = r#"
@pre writable_const(buf, 64)
fn bad_pre_stmt(buf: &mut [u8]) -> i64 {
    buf[0] = 99;
    par_split_mut(buf, 32) { |left, right|
        left[0] = 1;
        right[0] = 2;
    }
    return 0;
}
"#;
    let err_pre = lower_par_split_mut_native_plan(pre_stmt)
        .expect_err("executable statement before par_split_mut must fail closed");
    assert_eq!(err_pre.code(), E_STRUCTURED_PAR_BRANCH_ESCAPE);

    let post_stmt = r#"
@pre writable_const(buf, 64)
fn bad_post_stmt(buf: &mut [u8]) -> i64 {
    par_split_mut(buf, 32) { |left, right|
        left[0] = 1;
        right[0] = 2;
    }
    buf[0] = 77;
    return 0;
}
"#;
    let err_post = lower_par_split_mut_native_plan(post_stmt)
        .expect_err("executable statement after par_split_mut must fail closed");
    assert_eq!(err_post.code(), E_STRUCTURED_PAR_BRANCH_ESCAPE);

    let nonzero_ret = r#"
@pre writable_const(buf, 64)
fn bad_ret(buf: &mut [u8]) -> i64 {
    par_split_mut(buf, 32) { |left, right|
        left[0] = 1;
        right[0] = 2;
    }
    return 42;
}
"#;
    let err_ret = lower_par_split_mut_native_plan(nonzero_ret)
        .expect_err("non-zero return after par_split_mut must fail closed");
    assert_eq!(err_ret.code(), E_STRUCTURED_PAR_BRANCH_ESCAPE);

    let multi_par = r#"
@pre writable_const(buf, 64)
fn bad_multi_par(buf: &mut [u8]) -> i64 {
    par_split_mut(buf, 32) { |l1, r1|
        l1[0] = 1;
        r1[0] = 2;
    }
    par_split_mut(buf, 32) { |l2, r2|
        l2[1] = 3;
        r2[1] = 4;
    }
    return 0;
}
"#;
    let err_multi = lower_par_split_mut_native_plan(multi_par)
        .expect_err("multiple par_split_mut blocks must fail closed");
    assert_eq!(err_multi.code(), E_STRUCTURED_PAR_BRANCH_ESCAPE);

    let nested_par = r#"
@pre writable_const(buf, 64)
fn bad_nested_par(buf: &mut [u8]) -> i64 {
    par_split_mut(buf, 32) { |left, right|
        par_split_mut(left, 16) { |ll, lr|
            ll[0] = 1;
            lr[0] = 2;
        }
        right[0] = 3;
    }
    return 0;
}
"#;
    let err_nested = lower_par_split_mut_native_plan(nested_par)
        .expect_err("nested par_split_mut must fail closed");
    assert_eq!(err_nested.code(), E_STRUCTURED_PAR_BRANCH_ESCAPE);

    // 7. Audit1-H3: worker loop OOB strictly checked against left_len/right_len.
    let worker_loop_oob = r#"
@pre writable_const(buf, 64)
fn bad_worker_loop(buf: &mut [u8]) -> i64 {
    par_split_mut(buf, 32) { |left, right|
        for i in 0..32 {
            left[i] = 1;
        }
        for j in 0..33 {
            right[j] = 2;
        }
    }
    return 0;
}
"#;
    let err_wloop = lower_par_split_mut_native_plan(worker_loop_oob)
        .expect_err("worker loop exceeding right_len must fail closed");
    assert_eq!(err_wloop.code(), E_STRUCTURED_BOUNDS_OOB);

    // 8. Positive control: block-scoped locals (`i`, `tmp`) do NOT leak across sibling loops/ifs!
    let scoped_reuse = r#"
@pre writable_const(buf, 64)
fn scoped_sibling_loops(buf: &mut [u8], key: u64) -> i64 {
    par_split_mut(buf, 32) { |left, right|
        for i in 0..32 {
            let tmp = left[i];
            left[i] = tmp ^ key;
        }
        for i in 0..32 {
            let tmp = right[i];
            right[i] = tmp + key;
        }
    }
    return 0;
}
"#;
    let scoped_plan = lower_par_split_mut_native_plan(scoped_reuse)
        .expect("block-scoped sibling loop locals must not leak across left/right workers");
    let _scoped_verified = VerifiedNativeDispatchPlan::from_structured_plan(&scoped_plan)
        .expect("scoped plan must verify");
}

#[test]
fn behavioral_contract_annotations_captured_cleanly_in_structured_frontend() {
    let src = r#"
@pre(x < 100 && y < 100)
@post(ret >= x)
fn checked_add(x: u64, y: u64) -> u64 {
    return x + y;
}
"#;
    let lowered = lower_structured_to_nssa(src).expect("behavioral @pre/@post must lower");
    assert_eq!(lowered.param_names(), &["x", "y"]);
    assert_eq!(lowered.contract_clauses().len(), 2);
    assert_eq!(
        lowered.contract_clauses()[0].kind,
        StructuredContractKind::Pre
    );
    assert_eq!(lowered.contract_clauses()[0].clause, "x < 100 && y < 100");
    assert_eq!(
        lowered.contract_clauses()[1].kind,
        StructuredContractKind::Post
    );
    assert_eq!(lowered.contract_clauses()[1].clause, "ret >= x");
}

#[test]
fn tcb_hygiene_zero_command_new_or_unsafe_in_ssa_modules() {
    for src in [
        include_str!("../src/structured_frontend.rs"),
        include_str!("../src/par_split_mut.rs"),
    ] {
        assert!(src.starts_with("#![forbid(unsafe_code)]"));
        assert!(!src.contains("Command::new"));
        assert!(!src.contains("std::process"));
        for line in src.lines() {
            let trimmed = line.trim_start();
            if trimmed.starts_with("//") {
                continue;
            }
            assert!(
                !trimmed.contains("#[allow("),
                "unexpected #[allow(...)] attribute in code line: {trimmed}"
            );
        }
    }
}
