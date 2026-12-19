#![forbid(unsafe_code)]
//! End-to-end integration tests for:
//! 1. Richer Rust-subset lowering & differential evaluation parity (`struct`, `#[requires]`,
//!    `#[ensures]`, `#[invariant]`, `// @cut`, `for 0..len` pre-wrap bounds hoisting, `match`,
//!    definite assignment).
//! 2. Fail-closed AST-mutation & structural-fidelity negative controls.
//! 3. Real JSON-RPC 2.0 LSP server (both pure FCIS `LspEngine` and live `noble-rust-to-nssa lsp`
//!    stdio pipe subprocess).

use std::io::{BufReader, Cursor};
use std::process::{Command, Stdio};

use noble_rust_to_nssa::{
    eval_nssa_program, read_lsp_message, run_lsp_loop, transpile_rust_to_nssa,
    transpile_rust_to_nssa_with_dialect, write_lsp_message, DeterministicRng, LoweringDialect,
    LspEngine, NssaArg, CHECKED_ERR_INDEX_OOB,
};
use noble_ssa_ast::parse_store_world_ssa;
use serde_json::{json, Value};

const FULL_FEATURE_KERNEL: &str = r#"
pub struct Accum {
    pub sum: u64,
    pub xor_mix: u64,
    pub tag: u8,
}

/// @pre readable_const 0 32
#[requires(len <= 32)]
#[ensures(ret >= 0)]
pub fn fold_tagged(buf: &[u8], len: u64, mode: u64) -> i64 {
    let mut st: Accum = Accum {
        sum: 0u64,
        xor_mix: 0u64,
        tag: (mode & 0xffu64) as u8,
    };
    #[invariant(i <= len)]
    for i in 0..len {
        // @cut i < len && len <= 32
        let b: u64 = buf[i] as u64;
        st.sum = st.sum.wrapping_add(b);
        st.xor_mix ^= b;
    }
    let st_copy = st;
    let out: u64 = match mode {
        0 => st_copy.sum,
        1 | 2 => st_copy.xor_mix,
        3 => st_copy.sum.wrapping_add(st_copy.tag as u64),
        _ => st_copy.sum ^ st_copy.xor_mix,
    };
    return (out & 0x7fff_ffffu64) as i64;
}
"#;

fn reference_fold_tagged(buf: &[u8], len: u64, mode: u64) -> i64 {
    let mut sum: u64 = 0;
    let mut xor_mix: u64 = 0;
    let tag: u8 = (mode & 0xff) as u8;
    for i in 0..len {
        let b = u64::from(buf[i as usize]);
        sum = sum.wrapping_add(b);
        xor_mix ^= b;
    }
    let out = match mode {
        0 => sum,
        1 | 2 => xor_mix,
        3 => sum.wrapping_add(u64::from(tag)),
        _ => sum ^ xor_mix,
    };
    (out & 0x7fff_ffff) as i64
}

#[test]
fn pod_struct_contracts_match_and_differential_eval_parity() {
    for dialect in [LoweringDialect::Strict, LoweringDialect::CheckedScaffolding] {
        let out = transpile_rust_to_nssa_with_dialect(FULL_FEATURE_KERNEL, dialect)
            .expect("full-feature kernel must transpile cleanly");
        assert_eq!(out.fn_name, "fold_tagged");
        assert_eq!(out.ssa_blake3.as_str().len(), 64);
        assert!(!out.metadata.execution_admitted());
        assert!(out.nssa_source.contains("// @requires len <= 32"));
        assert!(out.nssa_source.contains("// @ensures ret >= 0"));
        assert!(out.nssa_source.contains("// @invariant i <= len"));
        assert!(!out.nssa_source.contains("@cut"));
        assert_eq!(out.proof_hints.len(), 1);

        if dialect == LoweringDialect::CheckedScaffolding {
            assert!(
                out.hoisted_bounds_count >= 1,
                "expected pre-wrap bounds hoisting on `for i in 0..len {{ buf[i] }}`"
            );
        }

        let prog = parse_store_world_ssa(&out.nssa_source)
            .expect("emitted .nssa must pass noble-ssa-ast definite-assignment & hash");
        assert_eq!(prog.ssa_blake3(), out.ssa_blake3.as_str());

        let mut rng = DeterministicRng::new(0x5eed_cafe_1234_5678);
        for case in 0..250 {
            let buf = rng.next_bytes(32);
            let len = match case {
                0 => 0,
                1 => 1,
                2 => 32,
                _ => rng.next_range(33),
            };
            let mode = match case % 6 {
                0 => 0,
                1 => 1,
                2 => 2,
                3 => 3,
                4 => 4,
                _ => rng.next_u64(),
            };
            let (got, _) = eval_nssa_program(
                &prog,
                &[
                    NssaArg::Buf(buf.clone()),
                    NssaArg::Scalar(len),
                    NssaArg::Scalar(mode),
                ],
                50_000,
            )
            .expect("eval_nssa_program");
            let expected = reference_fold_tagged(&buf, len, mode);
            assert_eq!(
                got, expected,
                "parity mismatch dialect={dialect:?} case={case} len={len} mode={mode}"
            );
        }
    }
}

#[test]
fn for_loop_pre_wrap_bounds_hoisting_eliminates_per_iter_oob_and_traps_oob() {
    let src = r#"
/// @pre readable_const 0 16
#[requires(len <= 16)]
#[ensures(ret >= 0)]
pub fn hoisted_sum(buf: &[u8], len: u64) -> i64 {
    let mut acc: u64 = 0u64;
    #[invariant(i <= len)]
    for i in 0..len {
        // @cut i < len && len <= 16
        acc = acc.wrapping_add(buf[i] as u64);
    }
    return (acc & 0xffffu64) as i64;
}
"#;
    let out = transpile_rust_to_nssa_with_dialect(src, LoweringDialect::CheckedScaffolding)
        .expect("hoisted_sum must lower in CheckedScaffolding");
    assert_eq!(out.hoisted_bounds_count, 1);

    // Inspect the emitted `.nssa`: there must be a single `for %i in 0..%len {`
    // (because the loop is pure-unconditional, `!hoisted_ok` traps directly in O(1))
    // and ZERO `i64.ult` / `i64.ule` bounds checks inside the loop body!
    let for_pos = out
        .nssa_source
        .find("for %i in 0..%len {")
        .expect("for loop present");
    let before_for = &out.nssa_source[..for_pos];
    let after_for = &out.nssa_source[for_pos..];
    let loop_end = after_for.find('}').expect("loop closes");
    let loop_body = &after_for[..loop_end];

    assert!(
        before_for.contains("i64.ule %len,"),
        "expected hoisted pre-wrap `i64.ule %len, <extent>` before `for` loop:\n{}",
        out.nssa_source
    );
    assert!(
        !loop_body.contains("i64.ult") && !loop_body.contains("i64.ule"),
        "expected ZERO per-iteration bounds checks inside hoisted loop body:\n{loop_body}"
    );
    assert!(
        loop_body.contains("buf.load.u8 %buf, %i"),
        "expected direct buf.load.u8 inside hoisted loop:\n{loop_body}"
    );

    let prog = parse_store_world_ssa(&out.nssa_source).expect("valid .nssa");
    let data: Vec<u8> = (1..=16).collect();
    for len in 0u64..=16 {
        let expected: i64 = data[..len as usize].iter().map(|&b| i64::from(b)).sum();
        let (got, _) = eval_nssa_program(
            &prog,
            &[NssaArg::Buf(data.clone()), NssaArg::Scalar(len)],
            10_000,
        )
        .expect("in-bounds eval");
        assert_eq!(got, expected, "mismatch at len={len}");
    }
    // Calling the lowered .nssa directly with len = 17 (> 16) traps fail-closed with CHECKED_ERR_INDEX_OOB
    let (oob_rc, _) = eval_nssa_program(
        &prog,
        &[NssaArg::Buf(data), NssaArg::Scalar(17)],
        10_000,
    )
    .expect("oob trap eval");
    assert_eq!(oob_rc, CHECKED_ERR_INDEX_OOB);
}

#[test]
fn cut_hint_erasure_and_match_statement_with_negative_patterns_and_def_init() {
    let base_src = r#"
struct Pair {
    lo: u64,
    hi: u64,
}

#[requires(n <= 8)]
#[ensures(ret >= -10)]
pub fn classify(tag: i64, n: u64) -> i64 {
    let mut p = Pair { lo: 1u64, hi: 2u64 };
    let mut bonus: i64;
    match tag {
        -1 => {
            bonus = -5i64;
        }
        0 | 1 => {
            p.lo += n;
            bonus = 10i64;
        }
        2 => {
            return 99i64;
        }
        _ => {
            p.hi ^= 3u64;
            bonus = 0i64;
        }
    }
    let mut total: u64 = p.lo.wrapping_add(p.hi);
    #[invariant(i <= n)]
    for i in 0..n {
        total = total.wrapping_add(i);
    }
    return (total as i64).wrapping_add(bonus);
}
"#;
    let hinted_src = base_src.replace(
        "for i in 0..n {",
        "for i in 0..n {\n        // @cut i < n && n <= 8",
    );

    let out_plain = transpile_rust_to_nssa(base_src).expect("plain classify");
    let out_hinted = transpile_rust_to_nssa(&hinted_src).expect("hinted classify");
    assert_eq!(out_plain.nssa_source, out_hinted.nssa_source);
    assert_eq!(out_plain.ssa_blake3, out_hinted.ssa_blake3);
    assert_eq!(out_hinted.proof_hints.len(), 1);

    let prog = parse_store_world_ssa(&out_plain.nssa_source).expect("parse classify");
    for (tag, n, expected) in [
        (-1i64, 0u64, 3 - 5),
        (0, 4, (1 + 4 + 2 + 6) + 10),
        (1, 3, (1 + 3 + 2 + 3) + 10),
        (2, 8, 99),
        (42, 2, (1 + (2 ^ 3) + 1)),
    ] {
        let (got, _) = eval_nssa_program(
            &prog,
            &[NssaArg::Scalar(tag as u64), NssaArg::Scalar(n)],
            10_000,
        )
        .expect("eval classify");
        assert_eq!(got, expected, "tag={tag} n={n}");
    }
}

#[test]
fn ast_mutation_and_structural_fidelity_negative_controls() {
    let base_out = transpile_rust_to_nssa(FULL_FEATURE_KERNEL).expect("base kernel");

    // 1. Mutating an operator, bound, match arm constant, or struct field MUST change ssa_blake3 or reject fail-closed
    let mutations: [(&str, &str, &str); 5] = [
        ("operator_mutation", "st.xor_mix ^= b;", "st.xor_mix |= b;"),
        ("match_const_mutation", "3 => st_copy.sum", "4 => st_copy.sum"),
        (
            "struct_field_mutation",
            "0 => st_copy.sum,",
            "0 => st_copy.xor_mix,",
        ),
        (
            "bound_mutation_fails_oob",
            "#[requires(len <= 32)]",
            "#[requires(len <= 33)]",
        ),
        (
            "condition_mutation_fails_inv",
            "#[invariant(i <= len)]",
            "#[invariant(i > len)]",
        ),
    ];

    for (label, from, to) in mutations {
        let mutated = FULL_FEATURE_KERNEL.replace(from, to);
        assert_ne!(mutated, FULL_FEATURE_KERNEL, "mutation {label} did not apply");
        match transpile_rust_to_nssa(&mutated) {
            Ok(mut_out) => {
                assert_ne!(
                    mut_out.ssa_blake3, base_out.ssa_blake3,
                    "mutation `{label}` MUST change canonical ssa_blake3"
                );
                assert_ne!(
                    mut_out.nssa_source, base_out.nssa_source,
                    "mutation `{label}` MUST change emitted .nssa"
                );
            }
            Err(err) => {
                assert!(
                    !err.code.is_empty(),
                    "mutation `{label}` rejected fail-closed with empty code"
                );
            }
        }
    }

    // 2. Fail-closed rejections for unsupported attributes, raw pointers, non-exhaustive match,
    //    duplicate/unreachable match arms, uninit vars, struct errors, unsat requires, trailing code
    let bad_cases: [(&str, &str, &str); 12] = [
        (
            "unknown_attr",
            "#[inline]\npub fn f(x: u64) -> i64 { return x as i64; }",
            "E_R2N_UNSUPPORTED_ATTR",
        ),
        (
            "raw_ptr_struct_field",
            "struct Bad { p: *const u8 }\npub fn f(x: u64) -> i64 { return x as i64; }",
            "E_R2N_RAW_POINTER_FORBIDDEN",
        ),
        (
            "non_exhaustive_match",
            "pub fn f(x: u64) -> i64 { let y = match x { 0 => 1u64, 1 => 2u64 }; return y as i64; }",
            "E_R2N_MATCH_NON_EXHAUSTIVE",
        ),
        (
            "duplicate_match_arm",
            "pub fn f(x: u64) -> i64 { let y = match x { 1 => 10u64, 1 => 20u64, _ => 0u64 }; return y as i64; }",
            "E_R2N_MATCH_DUPLICATE_ARM",
        ),
        (
            "unreachable_match_arm",
            "pub fn f(x: u64) -> i64 { let y = match x { _ => 0u64, 1 => 2u64 }; return y as i64; }",
            "E_R2N_MATCH_UNREACHABLE_ARM",
        ),
        (
            "uninit_var_single_branch",
            "pub fn f(c: u64) -> i64 { let mut x: u64; if c != 0u64 { x = 1u64; } return x as i64; }",
            "E_R2N_UNINIT_VAR",
        ),
        (
            "missing_struct_field",
            "struct S { a: u64, b: u64 }\npub fn f(x: u64) -> i64 { let s = S { a: x }; return s.a as i64; }",
            "E_R2N_STRUCT_LIT",
        ),
        (
            "unknown_struct_field",
            "struct S { a: u64 }\npub fn f(x: u64) -> i64 { let s = S { a: x }; return s.z as i64; }",
            "E_R2N_UNKNOWN_FIELD",
        ),
        (
            "immutable_field_write",
            "struct S { a: u64 }\npub fn f(x: u64) -> i64 { let s = S { a: x }; s.a = 1u64; return s.a as i64; }",
            "E_R2N_IMMUTABLE",
        ),
        (
            "unsat_requires",
            "#[requires(x >= 10 && x <= 5)]\npub fn f(x: u64) -> i64 { return x as i64; }",
            "E_R2N_CONTRACT_UNSAT",
        ),
        (
            "ct_secret_match",
            "/// @ct secret(k)\npub fn f(k: u64) -> i64 { let y = match k { 0 => 1u64, _ => 2u64 }; return y as i64; }",
            "E_R2N_CT_SECRET_BRANCH",
        ),
        (
            "trailing_tokens",
            "pub fn f(x: u64) -> i64 { return x as i64; } extra_garbage",
            "E_R2N_TRAILING_SOURCE",
        ),
    ];

    for (label, src, expected_code) in bad_cases {
        let err = transpile_rust_to_nssa(src)
            .expect_err(&format!("case `{label}` MUST fail closed"));
        assert_eq!(
            err.code, expected_code,
            "case `{label}` produced unexpected code `{}`: {}",
            err.code, err.message
        );
    }
}

fn apply_lsp_edits_to_text(text: &str, edits: &[Value]) -> String {
    let mut cur = text.to_string();
    // Apply edits from last to first line/col to preserve offsets
    for edit in edits.iter().rev() {
        let s_line = edit["range"]["start"]["line"].as_u64().unwrap() as usize;
        let s_col = edit["range"]["start"]["character"].as_u64().unwrap() as usize;
        let e_line = edit["range"]["end"]["line"].as_u64().unwrap() as usize;
        let e_col = edit["range"]["end"]["character"].as_u64().unwrap() as usize;
        let new_text = edit["newText"].as_str().unwrap();

        let offset_of = |s: &str, tl: usize, tc: usize| -> usize {
            let mut l = 0usize;
            let mut ls = 0usize;
            for (idx, b) in s.bytes().enumerate() {
                if l == tl {
                    let le = s[ls..].find('\n').map(|r| ls + r).unwrap_or(s.len());
                    return (ls + tc).min(le);
                }
                if b == b'\n' {
                    l += 1;
                    ls = idx + 1;
                }
            }
            if l == tl {
                (ls + tc).min(s.len())
            } else {
                s.len()
            }
        };
        let so = offset_of(&cur, s_line, s_col);
        let eo = offset_of(&cur, e_line, e_col);
        cur.replace_range(so..eo, new_text);
    }
    cur
}

#[test]
fn live_stdio_lsp_session_valid_broken_quickfix_hover_and_completion() {
    let bin = env!("CARGO_BIN_EXE_noble-rust-to-nssa");
    let mut child = Command::new(bin)
        .arg("lsp")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn `noble-rust-to-nssa lsp`");

    let mut stdin = child.stdin.take().expect("child stdin");
    let stdout = child.stdout.take().expect("child stdout");
    let mut reader = BufReader::new(stdout);

    // 1. initialize + initialized
    write_lsp_message(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": { "processId": null, "rootUri": null, "capabilities": {} }
        }),
    )
    .expect("send initialize");
    let init_resp = read_lsp_message(&mut reader)
        .expect("read init resp")
        .expect("non-eof init resp");
    assert_eq!(init_resp["id"], json!(1));
    assert_eq!(init_resp["result"]["capabilities"]["hoverProvider"], json!(true));
    assert_eq!(
        init_resp["result"]["capabilities"]["codeActionProvider"],
        json!(true)
    );
    assert_eq!(
        init_resp["result"]["serverInfo"]["execution_admitted"],
        json!(false)
    );
    assert_eq!(
        init_resp["result"]["serverInfo"]["authority_target"],
        json!("emitted_nssa_only")
    );

    write_lsp_message(
        &mut stdin,
        &json!({ "jsonrpc": "2.0", "method": "initialized", "params": {} }),
    )
    .expect("send initialized");

    let uri = "file:///workspace/fold_tagged.rs";

    // 2. didOpen valid full-feature kernel -> 0 error diagnostics + NSSA_READY info with ssa_blake3
    write_lsp_message(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "rust",
                    "version": 1,
                    "text": FULL_FEATURE_KERNEL
                }
            }
        }),
    )
    .expect("send didOpen valid");
    let diag_ok = read_lsp_message(&mut reader)
        .expect("read valid diag")
        .expect("diag notif");
    assert_eq!(diag_ok["method"], json!("textDocument/publishDiagnostics"));
    assert_eq!(diag_ok["params"]["uri"], json!(uri));
    let diags = diag_ok["params"]["diagnostics"].as_array().expect("diag array");
    let errors: Vec<&Value> = diags.iter().filter(|d| d["severity"] == json!(1)).collect();
    assert!(errors.is_empty(), "valid kernel must have 0 errors: {diags:?}");
    let ready = diags
        .iter()
        .find(|d| d["code"] == json!("NSSA_READY"))
        .expect("NSSA_READY info diagnostic");
    assert_eq!(ready["severity"], json!(3));
    let expected_hash = transpile_rust_to_nssa(FULL_FEATURE_KERNEL)
        .expect("expected hash")
        .ssa_blake3;
    assert_eq!(
        ready["data"]["ssa_blake3"],
        json!(expected_hash.as_str())
    );
    assert_eq!(ready["data"]["execution_admitted"], json!(false));

    // 3. hover on valid kernel -> .nssa excerpt + ssa_blake3 + contract summary
    write_lsp_message(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/hover",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 10, "character": 4 }
            }
        }),
    )
    .expect("send hover");
    let hover_resp = read_lsp_message(&mut reader)
        .expect("read hover")
        .expect("hover msg");
    assert_eq!(hover_resp["id"], json!(2));
    let hover_md = hover_resp["result"]["contents"]["value"]
        .as_str()
        .expect("hover markdown");
    assert!(hover_md.contains(expected_hash.as_str()));
    assert!(hover_md.contains("```nssa"));
    assert!(hover_md.contains("fn fold_tagged("));
    assert!(hover_md.contains("#[requires]"));
    assert!(hover_md.contains("#[ensures]"));
    assert!(hover_md.contains("Accum"));
    assert!(hover_md.contains("execution_admitted: false"));

    // 4. completion -> general items + struct-field/method items after `.`
    write_lsp_message(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "textDocument/completion",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 10, "character": 0 }
            }
        }),
    )
    .expect("send completion");
    let comp_resp = read_lsp_message(&mut reader)
        .expect("read completion")
        .expect("comp msg");
    let comp_items = comp_resp["result"]["items"].as_array().expect("items");
    assert!(comp_items.iter().any(|it| it["label"] == json!("#[requires(...)]")));
    assert!(comp_items.iter().any(|it| it["label"] == json!("// @cut")));
    assert!(comp_items.iter().any(|it| it["label"] == json!("Accum")));

    // 5. didChange to broken OOB bounds kernel -> E_R2N_OOB_BOUNDARY + counterexample + codeAction quickfix
    let broken_oob = r#"/// @pre readable_const 0 4
/// @pre arg_bounds 1 0 8
pub fn oob_kernel(buf: &[u8], idx: u64) -> i64 {
    let b: u64 = buf[idx] as u64;
    return b as i64;
}
"#;
    write_lsp_message(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 2 },
                "contentChanges": [{ "text": broken_oob }]
            }
        }),
    )
    .expect("send didChange broken_oob");
    let diag_oob = read_lsp_message(&mut reader)
        .expect("read oob diag")
        .expect("oob notif");
    let oob_diags = diag_oob["params"]["diagnostics"].as_array().expect("oob array");
    assert_eq!(oob_diags.len(), 1);
    assert_eq!(oob_diags[0]["severity"], json!(1));
    assert_eq!(oob_diags[0]["code"], json!("E_R2N_OOB_BOUNDARY"));
    assert_eq!(oob_diags[0]["range"]["start"]["line"], json!(3));
    assert!(oob_diags[0]["message"]
        .as_str()
        .unwrap()
        .contains("counterexample:"));

    write_lsp_message(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "id": 4,
            "method": "textDocument/codeAction",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": 3, "character": 0 },
                    "end": { "line": 3, "character": 20 }
                },
                "context": { "diagnostics": oob_diags }
            }
        }),
    )
    .expect("send codeAction for OOB");
    let ca_oob = read_lsp_message(&mut reader)
        .expect("read ca_oob")
        .expect("ca_oob msg");
    let actions = ca_oob["result"].as_array().expect("code actions array");
    assert!(!actions.is_empty(), "expected OOB bounds-guard quickfix");
    let guard_action = actions
        .iter()
        .find(|a| a["title"].as_str().unwrap().contains("pre-wrap bounds guard"))
        .expect("pre-wrap bounds guard action");
    let edits = guard_action["edit"]["changes"][uri]
        .as_array()
        .expect("text edits");
    let fixed_oob = apply_lsp_edits_to_text(broken_oob, edits);

    // Applying the proposed quick-fix MUST make the document compile with 0 errors!
    write_lsp_message(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 3 },
                "contentChanges": [{ "text": fixed_oob }]
            }
        }),
    )
    .expect("send didChange fixed_oob");
    let diag_fixed = read_lsp_message(&mut reader)
        .expect("read fixed diag")
        .expect("fixed notif");
    let fixed_diags = diag_fixed["params"]["diagnostics"].as_array().unwrap();
    assert!(
        fixed_diags.iter().all(|d| d["severity"] != json!(1)),
        "applying OOB quickfix must eliminate error: {fixed_diags:?}\nfixed source:\n{fixed_oob}"
    );
    assert!(fixed_diags.iter().any(|d| d["code"] == json!("NSSA_READY")));

    // 6. didChange to uninit variable -> E_R2N_UNINIT_VAR + quickfix
    let broken_uninit = r#"pub fn uninit_kernel(c: u64) -> i64 {
    let mut x: u64;
    if c != 0u64 {
        x = 7u64;
    }
    return x as i64;
}
"#;
    write_lsp_message(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 4 },
                "contentChanges": [{ "text": broken_uninit }]
            }
        }),
    )
    .expect("send didChange uninit");
    let diag_uninit = read_lsp_message(&mut reader)
        .expect("read uninit diag")
        .expect("uninit notif");
    assert_eq!(
        diag_uninit["params"]["diagnostics"][0]["code"],
        json!("E_R2N_UNINIT_VAR")
    );
    assert_eq!(
        diag_uninit["params"]["diagnostics"][0]["range"]["start"]["line"],
        json!(5)
    );

    // 7. didChange to loop missing `// @cut` -> codeAction proposes concrete `// @cut` insertion
    let no_cut_loop = r#"/// @pre readable_const 0 8
#[requires(len <= 8)]
pub fn loop_no_cut(buf: &[u8], len: u64) -> i64 {
    let mut acc: u64 = 0u64;
    for i in 0..len {
        acc = acc.wrapping_add(buf[i] as u64);
    }
    return acc as i64;
}
"#;
    write_lsp_message(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 5 },
                "contentChanges": [{ "text": no_cut_loop }]
            }
        }),
    )
    .expect("send didChange no_cut_loop");
    let diag_nocut = read_lsp_message(&mut reader)
        .expect("read nocut diag")
        .expect("nocut notif");
    let nocut_diags = diag_nocut["params"]["diagnostics"].as_array().unwrap();
    let hash_before_cut = nocut_diags
        .iter()
        .find(|d| d["code"] == json!("NSSA_READY"))
        .expect("NSSA_READY")["data"]["ssa_blake3"]
        .as_str()
        .unwrap()
        .to_string();

    write_lsp_message(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "id": 5,
            "method": "textDocument/codeAction",
            "params": {
                "textDocument": { "uri": uri },
                "range": {
                    "start": { "line": 4, "character": 0 },
                    "end": { "line": 6, "character": 0 }
                },
                "context": { "diagnostics": [] }
            }
        }),
    )
    .expect("send codeAction for missing @cut");
    let ca_cut = read_lsp_message(&mut reader)
        .expect("read ca_cut")
        .expect("ca_cut msg");
    let cut_action = ca_cut["result"]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["title"].as_str().unwrap().contains("// @cut i < len"))
        .expect("expected `// @cut i < len` codeAction");
    let with_cut = apply_lsp_edits_to_text(
        no_cut_loop,
        cut_action["edit"]["changes"][uri].as_array().unwrap(),
    );
    assert!(with_cut.contains("// @cut i < len"));
    // Verify `// @cut` insertion preserves bit-for-bit identical canonical ssa_blake3!
    let out_with_cut = transpile_rust_to_nssa(&with_cut).expect("with_cut transpiles");
    assert_eq!(out_with_cut.ssa_blake3.as_str(), hash_before_cut);

    // 8. didClose -> clears diagnostics
    write_lsp_message(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didClose",
            "params": { "textDocument": { "uri": uri } }
        }),
    )
    .expect("send didClose");
    let diag_closed = read_lsp_message(&mut reader)
        .expect("read close diag")
        .expect("close notif");
    assert_eq!(diag_closed["params"]["diagnostics"], json!([]));

    // 9. shutdown + exit -> clean exit code 0
    write_lsp_message(
        &mut stdin,
        &json!({ "jsonrpc": "2.0", "id": 6, "method": "shutdown", "params": null }),
    )
    .expect("send shutdown");
    let shut_resp = read_lsp_message(&mut reader)
        .expect("read shutdown")
        .expect("shutdown resp");
    assert_eq!(shut_resp["id"], json!(6));
    assert_eq!(shut_resp["result"], Value::Null);

    write_lsp_message(
        &mut stdin,
        &json!({ "jsonrpc": "2.0", "method": "exit", "params": null }),
    )
    .expect("send exit");
    drop(stdin);

    let status = child.wait().expect("wait lsp child");
    assert!(
        status.success(),
        "LSP server must exit 0 after shutdown+exit, got {status:?}"
    );
}

#[test]
fn lsp_pure_core_handles_incremental_edits_dot_completion_and_lifecycle_errors() {
    let mut engine = LspEngine::new(LoweringDialect::CheckedScaffolding);
    let mut wire_in = Vec::new();
    let uri = "file:///mem/test.rs";

    // Test `--lsp` / pure framing loop with dot-triggered completion, contract failure,
    // incremental edit, and exit-without-shutdown (exit_code = 1)
    let broken_contract = "struct Pt { x: u64, y: u64 }\n#[requires(a <= 10)]\n#[ensures(ret <= 5)]\npub fn f(a: u64) -> i64 {\n    let p = Pt { x: a, y: 1u64 };\n    return p.x as i64;\n}\n";

    for msg in [
        json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {}
        }),
        json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": uri,
                    "languageId": "rust",
                    "version": 1,
                    "text": broken_contract
                }
            }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 2,
            "method": "textDocument/completion",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 5, "character": 13 }
            }
        }),
        // Incremental edit: change `#[ensures(ret <= 5)]` -> `#[ensures(ret <= 10)]`
        json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": uri, "version": 2 },
                "contentChanges": [{
                    "range": {
                        "start": { "line": 2, "character": 17 },
                        "end": { "line": 2, "character": 18 }
                    },
                    "text": "10"
                }]
            }
        }),
        json!({
            "jsonrpc": "2.0",
            "id": 3,
            "method": "unknown/method",
            "params": {}
        }),
        json!({
            "jsonrpc": "2.0",
            "method": "exit",
            "params": null
        }),
    ] {
        write_lsp_message(&mut wire_in, &msg).expect("encode frame");
    }

    let mut reader = Cursor::new(wire_in);
    let mut wire_out = Vec::new();
    let exit_code = run_lsp_loop(&mut reader, &mut wire_out, &mut engine).expect("run_lsp_loop");
    assert_eq!(exit_code, 1, "exit without shutdown must return 1 per LSP spec");

    let mut out_reader = Cursor::new(wire_out);
    let m1 = read_lsp_message(&mut out_reader).unwrap().unwrap();
    assert_eq!(m1["id"], json!(1));

    let m2 = read_lsp_message(&mut out_reader).unwrap().unwrap();
    assert_eq!(
        m2["params"]["diagnostics"][0]["code"],
        json!("E_R2N_CONTRACT_COUNTEREXAMPLE")
    );

    let m3 = read_lsp_message(&mut out_reader).unwrap().unwrap();
    let dot_items = m3["result"]["items"].as_array().unwrap();
    assert!(dot_items.iter().any(|it| it["label"] == json!("x")));
    assert!(dot_items.iter().any(|it| it["label"] == json!("y")));
    assert!(dot_items.iter().any(|it| it["label"] == json!("wrapping_add")));

    let m4 = read_lsp_message(&mut out_reader).unwrap().unwrap();
    let fixed_diags = m4["params"]["diagnostics"].as_array().unwrap();
    assert!(fixed_diags.iter().any(|d| d["code"] == json!("NSSA_READY")));
    assert!(fixed_diags.iter().all(|d| d["severity"] != json!(1)));

    let m5 = read_lsp_message(&mut out_reader).unwrap().unwrap();
    assert_eq!(m5["error"]["code"], json!(-32601));
    assert!(read_lsp_message(&mut out_reader).unwrap().is_none());
}

#[test]
fn strict_def_init_without_early_return_and_readable_slice_hoisting() {
    let def_init_src = r#"
pub fn branch_init(flag: u64) -> i64 {
    let mut out: u64;
    if flag != 0u64 {
        out = 42u64;
    } else {
        out = 7u64;
    }
    return out as i64;
}
"#;
    let out = transpile_rust_to_nssa(def_init_src).expect("strict def-init must pass");
    assert!(!out.nssa_source.contains("__r2n_ret_zero"));
    let prog = parse_store_world_ssa(&out.nssa_source).expect("noble-ssa-ast def-init");
    assert_eq!(
        eval_nssa_program(&prog, &[NssaArg::Scalar(1)], 1_000)
            .unwrap()
            .0,
        42
    );
    assert_eq!(
        eval_nssa_program(&prog, &[NssaArg::Scalar(0)], 1_000)
            .unwrap()
            .0,
        7
    );

    let slice_src = r#"
/// @pre readable_slice 0 1 64
#[requires(len <= 64)]
#[ensures(ret >= 0)]
pub fn slice_xor(buf: &[u8], len: u64) -> i64 {
    let mut acc: u64 = 0u64;
    #[invariant(i <= len)]
    for i in 0..len {
        // @cut i < len && len <= 64
        acc ^= buf[i] as u64;
    }
    return acc as i64;
}
"#;
    let slice_out =
        transpile_rust_to_nssa_with_dialect(slice_src, LoweringDialect::CheckedScaffolding)
            .expect("readable_slice hoisting");
    assert_eq!(slice_out.hoisted_bounds_count, 1);
    let slice_prog = parse_store_world_ssa(&slice_out.nssa_source).expect("valid slice .nssa");
    let data = vec![0x11u8, 0x22, 0x44, 0x80];
    assert_eq!(
        eval_nssa_program(&slice_prog, &[NssaArg::Buf(data.clone()), NssaArg::Scalar(4)], 5_000)
            .unwrap()
            .0,
        (0x11 ^ 0x22 ^ 0x44 ^ 0x80) as i64
    );
    // len = 65 exceeds max_len=64 in @pre readable_slice -> traps CHECKED_ERR_INDEX_OOB
    assert_eq!(
        eval_nssa_program(&slice_prog, &[NssaArg::Buf(data), NssaArg::Scalar(65)], 5_000)
            .unwrap()
            .0,
        CHECKED_ERR_INDEX_OOB
    );
}

#[test]
fn lsp_dash_dash_flag_with_checked_dialect_stdio_session() {
    let bin = env!("CARGO_BIN_EXE_noble-rust-to-nssa");
    let mut child = Command::new(bin)
        .args(["--lsp", "--dialect=checked"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn `noble-rust-to-nssa --lsp --dialect=checked`");

    let mut stdin = child.stdin.take().expect("stdin");
    let stdout = child.stdout.take().expect("stdout");
    let mut reader = BufReader::new(stdout);

    write_lsp_message(
        &mut stdin,
        &json!({
            "jsonrpc": "2.0",
            "id": 10,
            "method": "initialize",
            "params": {}
        }),
    )
    .expect("send init");
    let init = read_lsp_message(&mut reader).unwrap().unwrap();
    assert_eq!(
        init["result"]["serverInfo"]["dialect"],
        json!("checked_scaffolding")
    );
    assert_eq!(
        init["result"]["serverInfo"]["execution_admitted"],
        json!(false)
    );

    write_lsp_message(
        &mut stdin,
        &json!({ "jsonrpc": "2.0", "id": 11, "method": "shutdown", "params": null }),
    )
    .expect("send shutdown");
    let shut = read_lsp_message(&mut reader).unwrap().unwrap();
    assert_eq!(shut["id"], json!(11));

    write_lsp_message(
        &mut stdin,
        &json!({ "jsonrpc": "2.0", "method": "exit", "params": null }),
    )
    .expect("send exit");
    drop(stdin);
    assert!(child.wait().unwrap().success());
}

#[test]
fn p1_1_mixed_unconditional_and_conditional_hoisting_no_false_trap() {
    // Subcase A: unconditional `a[i]` (extent 8) + conditional `b[i]` (extent 2)
    let src_two_bufs = r#"
/// @pre readable_const 0 8
/// @pre readable_const 1 2
pub fn mixed_two_bufs(a: &[u8], b: &[u8], len: u64, flag: u64) -> i64 {
    let mut acc: u64 = 0u64;
    for i in 0..len {
        acc = acc.wrapping_add(a[i] as u64);
        if flag == 1u64 {
            acc = acc.wrapping_add(b[i] as u64);
        }
    }
    return acc as i64;
}
"#;
    let out_a =
        transpile_rust_to_nssa_with_dialect(src_two_bufs, LoweringDialect::CheckedScaffolding)
            .expect("mixed_two_bufs transpiles");
    let prog_a = parse_store_world_ssa(&out_a.nssa_source).expect("parse mixed_two_bufs");
    let buf_a = vec![1u8, 2, 3, 4, 5, 6, 7, 8];
    let buf_b = vec![10u8, 20];
    // len=5 > extent(b)=2, but flag=0 so b[i] NEVER executes -> MUST NOT false-trap!
    let (got_no_flag, _) = eval_nssa_program(
        &prog_a,
        &[
            NssaArg::Buf(buf_a.clone()),
            NssaArg::Buf(buf_b.clone()),
            NssaArg::Scalar(5),
            NssaArg::Scalar(0),
        ],
        10_000,
    )
    .expect("eval flag=0");
    assert_eq!(got_no_flag, 1 + 2 + 3 + 4 + 5);
    // len=2, flag=1 -> both in bounds (fast hoisted path!)
    let (got_both_ok, _) = eval_nssa_program(
        &prog_a,
        &[
            NssaArg::Buf(buf_a.clone()),
            NssaArg::Buf(buf_b.clone()),
            NssaArg::Scalar(2),
            NssaArg::Scalar(1),
        ],
        10_000,
    )
    .expect("eval flag=1 ok");
    assert_eq!(got_both_ok, (1 + 2) + (10 + 20));
    // len=5, flag=1 -> b[2] executes OOB -> MUST trap CHECKED_ERR_INDEX_OOB
    let (got_flag_oob, _) = eval_nssa_program(
        &prog_a,
        &[
            NssaArg::Buf(buf_a),
            NssaArg::Buf(buf_b),
            NssaArg::Scalar(5),
            NssaArg::Scalar(1),
        ],
        10_000,
    )
    .expect("eval flag=1 oob");
    assert_eq!(got_flag_oob, CHECKED_ERR_INDEX_OOB);

    // Subcase B: unconditional narrow `a[i]` (width 1) + conditional wide `read_u32_le(a, i)` (width 4)
    let src_mixed_width = r#"
/// @pre readable_const 0 4
pub fn mixed_width(a: &[u8], len: u64) -> i64 {
    let mut acc: u64 = 0u64;
    for i in 0..len {
        acc = acc.wrapping_add(a[i] as u64);
        if i == 0u64 {
            let w: u64 = read_u32_le(a, i) as u64;
            acc = acc.wrapping_add(w & 0xffu64);
        }
    }
    return acc as i64;
}
"#;
    let out_b =
        transpile_rust_to_nssa_with_dialect(src_mixed_width, LoweringDialect::CheckedScaffolding)
            .expect("mixed_width transpiles");
    let prog_b = parse_store_world_ssa(&out_b.nssa_source).expect("parse mixed_width");
    // len=4: i=0 reads u32 [0..4) (in bounds), i=1..4 reads u8 (in bounds) -> MUST NOT false-trap!
    let (got_w, _) = eval_nssa_program(
        &prog_b,
        &[NssaArg::Buf(vec![10, 20, 30, 40]), NssaArg::Scalar(4)],
        10_000,
    )
    .expect("eval mixed_width len=4");
    assert_eq!(got_w, 10 + 20 + 30 + 40 + 10);
}

#[test]
fn p1_2_zero_iter_loop_with_slice_param_above_max_len_no_false_trap() {
    let src_slice = r#"
/// @pre readable_slice 0 1 8
pub fn slice_zero_iter(buf: &[u8], len: u64, n: u64) -> i64 {
    let mut acc: u64 = 7u64;
    for i in 0..n {
        acc = acc.wrapping_add(buf[i] as u64);
    }
    return acc as i64;
}
"#;
    let out =
        transpile_rust_to_nssa_with_dialect(src_slice, LoweringDialect::CheckedScaffolding)
            .expect("slice_zero_iter transpiles");
    let prog = parse_store_world_ssa(&out.nssa_source).expect("parse slice_zero_iter");
    // n = 0 (0 iterations!) with len = 100 (> max_len=8): loop never runs -> MUST return 7, NOT trap!
    let (got_zero, _) = eval_nssa_program(
        &prog,
        &[
            NssaArg::Buf(vec![1, 2, 3, 4]),
            NssaArg::Scalar(100),
            NssaArg::Scalar(0),
        ],
        10_000,
    )
    .expect("eval n=0 len=100");
    assert_eq!(got_zero, 7);
    // n = 1 with len = 100 (> max_len=8): loop accesses memory -> MUST trap CHECKED_ERR_INDEX_OOB!
    let (got_oob, _) = eval_nssa_program(
        &prog,
        &[
            NssaArg::Buf(vec![1, 2, 3, 4]),
            NssaArg::Scalar(100),
            NssaArg::Scalar(1),
        ],
        10_000,
    )
    .expect("eval n=1 len=100");
    assert_eq!(got_oob, CHECKED_ERR_INDEX_OOB);

    // Also verify writable_table with cap > max_cap and n = 0 does not false-trap
    let src_table = r#"
/// @pre writable_table 0 1 4 8
pub fn table_zero_iter(buf: &mut [u8], cap: u64, n: u64) -> i64 {
    for i in 0..n {
        buf[i] = 1u8;
    }
    return 11i64;
}
"#;
    let out_t =
        transpile_rust_to_nssa_with_dialect(src_table, LoweringDialect::CheckedScaffolding)
            .expect("table_zero_iter transpiles");
    let prog_t = parse_store_world_ssa(&out_t.nssa_source).expect("parse table_zero_iter");
    let (got_t0, _) = eval_nssa_program(
        &prog_t,
        &[
            NssaArg::Buf(vec![0; 16]),
            NssaArg::Scalar(100),
            NssaArg::Scalar(0),
        ],
        10_000,
    )
    .expect("eval table n=0 cap=100");
    assert_eq!(got_t0, 11);
}

#[test]
fn p1_3_lsp_utf8_multibyte_incremental_edit_completion_and_doc_cap() {
    let mut engine = LspEngine::new(LoweringDialect::Strict);
    let uri = "file:///utf8/kernel.rs";
    // Contains 2-byte (`é`), 3-byte (`日`, `∀`), and 4-byte surrogate-pair (`🚀`) UTF-8 chars!
    let utf8_doc = "// café 日本語 🚀 ∀i\npub fn utf8_ok(x: u64) -> i64 {\n    // 🚀 note\n    return x as i64;\n}\n";

    let open_res = engine.handle_message(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didOpen",
        "params": {
            "textDocument": {
                "uri": uri,
                "languageId": "rust",
                "version": 1,
                "text": utf8_doc
            }
        }
    }));
    assert!(open_res.outgoing[0]["params"]["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .any(|d| d["code"] == json!("NSSA_READY")));

    // Exercise completion at every UTF-16 offset on line 0 (including mid-surrogate pair of 🚀!)
    for col in 0..=25u64 {
        let comp = engine.handle_message(&json!({
            "jsonrpc": "2.0",
            "id": col + 1,
            "method": "textDocument/completion",
            "params": {
                "textDocument": { "uri": uri },
                "position": { "line": 0, "character": col }
            }
        }));
        assert!(comp.outgoing[0]["result"]["items"].is_array());
    }

    // Incremental edit on line 0 replacing `∀i` after multi-byte UTF-8 chars (UTF-16 col 15..17)
    // Line 0 UTF-16 units: "// café 日本語 🚀 " -> 2+1+4+1+3+1+2+1 = 15 UTF-16 units!
    let edit_res = engine.handle_message(&json!({
        "jsonrpc": "2.0",
        "method": "textDocument/didChange",
        "params": {
            "textDocument": { "uri": uri, "version": 2 },
            "contentChanges": [{
                "range": {
                    "start": { "line": 0, "character": 14 },
                    "end": { "line": 0, "character": 17 }
                },
                "text": " ok"
            }]
        }
    }));
    assert!(edit_res.outgoing[0]["params"]["diagnostics"]
        .as_array()
        .unwrap()
        .iter()
        .any(|d| d["code"] == json!("NSSA_READY")));

    // Enforce MAX_OPEN_DOCUMENTS cap on unseen URIs via didChange
    for idx in 0..(noble_rust_to_nssa::MAX_OPEN_DOCUMENTS + 10) {
        let u = format!("file:///cap/doc_{idx}.rs");
        let _ = engine.handle_message(&json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": { "uri": u, "version": 1 },
                "contentChanges": [{ "text": "pub fn f(x: u64) -> i64 { return x as i64; }\n" }]
            }
        }));
    }
    assert!(
        engine.open_document_count() <= noble_rust_to_nssa::MAX_OPEN_DOCUMENTS,
        "didChange must enforce MAX_OPEN_DOCUMENTS cap"
    );
}
