#![forbid(unsafe_code)]
//! Structured JSON request/response verification harness (`eval-json`) for `noble-rust-to-nssa`.
//!
//! Strictly outside the Noble PCC TCB (`trust_role = "untrusted_authoring_preflight"`,
//! `execution_admitted = false`). Transpiles Rust-subset or C-subset source to canonical `.nssa`,
//! enforces inline `@pre`/`@post`/`@inv`/`@ct` contracts and optional SSA budgets, parses the
//! emitted `.nssa` back through `noble-ssa-ast::parse_store_world_ssa`, and executes concrete
//! differential test vectors via `eval_nssa_program`.

use noble_ssa_ast::{parse_store_world_ssa, StoreWorldStmt};
use serde::{Deserialize, Serialize};

use crate::ast::AUTHORITY_TARGET_EMITTED_NSSA_ONLY;
use crate::c_subset::lift_source_to_nssa;
use crate::diff_fuzz::{eval_nssa_program, NssaArg, DEFAULT_NSSA_MAX_STEPS};

/// Hard upper bound on test cases accepted in a single JSON request.
pub const MAX_EVAL_JSON_CASES: usize = 512;

/// Hard upper bound on items accepted in a single `eval-batch` invocation.
pub const MAX_EVAL_BATCH_ITEMS: usize = 4_096;

/// Hard upper bound on worker threads spawned by `eval-batch`.
pub const MAX_EVAL_BATCH_WORKERS: usize = 32;

/// Hard upper bound on interpreter steps per case.
pub const MAX_EVAL_JSON_STEPS: usize = 500_000;

/// Trust-role marker matching `check` CLI honesty disclosures.
pub const EVAL_JSON_TRUST_ROLE: &str = "untrusted_authoring_preflight";

/// Single concrete argument in an `eval-json` test case.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(untagged)]
pub enum EvalJsonArg {
    Scalar { scalar: i64 },
    U64 { u64: u64 },
    Buf { buf: Vec<u8> },
}

impl EvalJsonArg {
    fn to_nssa_arg(&self) -> NssaArg {
        match self {
            Self::Scalar { scalar } => NssaArg::Scalar(*scalar as u64),
            Self::U64 { u64: v } => NssaArg::Scalar(*v),
            Self::Buf { buf } => NssaArg::Buf(buf.clone()),
        }
    }
}

/// Expected post-call contents of a mutable buffer argument (`&mut [u8]`).
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct ExpectedBuf {
    pub arg_idx: usize,
    pub bytes: Vec<u8>,
}

/// One concrete differential test vector.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct EvalJsonCase {
    pub args: Vec<EvalJsonArg>,
    pub expected_ret: i64,
    #[serde(default)]
    pub expected_bufs: Vec<ExpectedBuf>,
}

/// JSON input accepted by `noble-rust-to-nssa eval-json`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct EvalJsonRequest {
    pub source: String,
    #[serde(default)]
    pub expected_fn: Option<String>,
    #[serde(default)]
    pub require_ct: bool,
    #[serde(default)]
    pub require_pre_count: usize,
    #[serde(default)]
    pub require_post_count: usize,
    #[serde(default)]
    pub max_nssa_stmts: Option<usize>,
    #[serde(default)]
    pub max_nssa_branches: Option<usize>,
    #[serde(default)]
    pub max_eval_steps: Option<usize>,
    #[serde(default)]
    pub cases: Vec<EvalJsonCase>,
}

/// Deterministic structured JSON output emitted by `noble-rust-to-nssa eval-json`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EvalJsonResponse {
    pub ok: bool,
    pub error_code: Option<String>,
    pub error_message: Option<String>,
    pub line: usize,
    pub column: usize,
    pub counterexample: Option<String>,
    pub hint: Option<String>,
    pub lang: Option<String>,
    pub fn_name: Option<String>,
    pub ssa_blake3: Option<String>,
    pub num_slots: usize,
    pub frame_bytes: usize,
    pub nssa_stmt_count: usize,
    pub nssa_branch_count: usize,
    pub ct_checked: bool,
    pub pre_count: usize,
    pub post_count: usize,
    pub inv_count: usize,
    pub proof_hint_count: usize,
    pub cases_passed: usize,
    pub cases_total: usize,
    pub first_failure: Option<String>,
    pub trust_role: &'static str,
    pub scaffolding_only: bool,
    pub authority_target: &'static str,
    pub execution_admitted: bool,
}

impl EvalJsonResponse {
    fn base_error(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self {
            ok: false,
            error_code: Some(code.into()),
            error_message: Some(message.into()),
            line: 0,
            column: 0,
            counterexample: None,
            hint: None,
            lang: None,
            fn_name: None,
            ssa_blake3: None,
            num_slots: 0,
            frame_bytes: 0,
            nssa_stmt_count: 0,
            nssa_branch_count: 0,
            ct_checked: false,
            pre_count: 0,
            post_count: 0,
            inv_count: 0,
            proof_hint_count: 0,
            cases_passed: 0,
            cases_total: 0,
            first_failure: None,
            trust_role: EVAL_JSON_TRUST_ROLE,
            scaffolding_only: true,
            authority_target: AUTHORITY_TARGET_EMITTED_NSSA_ONLY,
            execution_admitted: false,
        }
    }
}

fn count_ssa_metrics(stmt: &StoreWorldStmt) -> (usize, usize) {
    match stmt {
        StoreWorldStmt::Nop => (0, 0),
        StoreWorldStmt::SetConst { .. }
        | StoreWorldStmt::Copy { .. }
        | StoreWorldStmt::BinOp { .. }
        | StoreWorldStmt::Load { .. }
        | StoreWorldStmt::LoadBE { .. }
        | StoreWorldStmt::Store { .. }
        | StoreWorldStmt::StoreBE { .. }
        | StoreWorldStmt::BreakIf { .. }
        | StoreWorldStmt::Call { .. }
        | StoreWorldStmt::CallSW { .. } => (1, 0),
        StoreWorldStmt::IfNz {
            cond: _,
            then_body,
            else_body,
        } => {
            let (ts, tb) = count_ssa_metrics(then_body);
            let (es, eb) = count_ssa_metrics(else_body);
            (
                1usize.saturating_add(ts).saturating_add(es),
                1usize.saturating_add(tb).saturating_add(eb),
            )
        }
        StoreWorldStmt::ForLoop {
            count_slot: _,
            iter_slot: _,
            body,
        } => {
            let (bs, bb) = count_ssa_metrics(body);
            (1usize.saturating_add(bs), bb)
        }
        StoreWorldStmt::Pair(a, b) => {
            let (as_, ab) = count_ssa_metrics(a);
            let (bs, bb) = count_ssa_metrics(b);
            (as_.saturating_add(bs), ab.saturating_add(bb))
        }
    }
}

/// Evaluates an [`EvalJsonRequest`] through the full Rust/C -> `.nssa` -> `noble-ssa-ast` ->
/// `eval_nssa_program` pipeline and returns a deterministic structured receipt.
#[must_use]
pub fn evaluate_json_request(req: &EvalJsonRequest) -> EvalJsonResponse {
    if req.cases.len() > MAX_EVAL_JSON_CASES {
        return EvalJsonResponse::base_error(
            "E_EVAL_TOO_MANY_CASES",
            format!(
                "request supplies {} cases, exceeding cap {}",
                req.cases.len(),
                MAX_EVAL_JSON_CASES
            ),
        );
    }

    let max_steps = req
        .max_eval_steps
        .unwrap_or(DEFAULT_NSSA_MAX_STEPS)
        .clamp(1, MAX_EVAL_JSON_STEPS);

    let (out, lang) = match lift_source_to_nssa(&req.source) {
        Ok(pair) => pair,
        Err(err) => {
            let mut resp = EvalJsonResponse::base_error(err.code, err.message);
            resp.line = err.line;
            resp.column = err.column;
            resp.counterexample = err.counterexample;
            resp.hint = err.hint;
            resp.cases_total = req.cases.len();
            return resp;
        }
    };

    let prog = match parse_store_world_ssa(&out.nssa_source) {
        Ok(p) => p,
        Err(e) => {
            let mut resp = EvalJsonResponse::base_error(
                "E_EVAL_NSSA_PARSE",
                format!("noble-ssa-ast rejected emitted .nssa: {e}"),
            );
            resp.lang = Some(lang.to_string());
            resp.fn_name = Some(out.fn_name);
            resp.cases_total = req.cases.len();
            return resp;
        }
    };

    let (stmt_count, branch_count) = count_ssa_metrics(prog.body());
    let mut resp = EvalJsonResponse {
        ok: false,
        error_code: None,
        error_message: None,
        line: 0,
        column: 0,
        counterexample: None,
        hint: None,
        lang: Some(lang.to_string()),
        fn_name: Some(out.fn_name.clone()),
        ssa_blake3: Some(out.ssa_blake3.as_str().to_string()),
        num_slots: out.num_slots,
        frame_bytes: out.frame_bytes,
        nssa_stmt_count: stmt_count,
        nssa_branch_count: branch_count,
        ct_checked: out.contracts.ct.is_some(),
        pre_count: out.contracts.pre.len(),
        post_count: out.contracts.post.len(),
        inv_count: out.contracts.inv.len(),
        proof_hint_count: out.proof_hints.len(),
        cases_passed: 0,
        cases_total: req.cases.len(),
        first_failure: None,
        trust_role: EVAL_JSON_TRUST_ROLE,
        scaffolding_only: out.metadata.scaffolding_only(),
        authority_target: out.metadata.authority_target(),
        execution_admitted: out.metadata.execution_admitted(),
    };

    if let Some(expected_fn) = &req.expected_fn {
        if out.fn_name != *expected_fn {
            resp.error_code = Some("E_EVAL_FN_NAME_MISMATCH".to_string());
            resp.error_message = Some(format!(
                "expected function `{expected_fn}`, got `{}`",
                out.fn_name
            ));
            return resp;
        }
    }
    if req.require_ct && out.contracts.ct.is_none() {
        resp.error_code = Some("E_EVAL_CT_REQUIRED".to_string());
        resp.error_message = Some("missing required `/// @ct public(...) secret(...)` annotation".to_string());
        resp.hint = Some("add `/// @ct public(...) secret(...)` doc comment on the function".to_string());
        return resp;
    }
    if out.contracts.pre.len() < req.require_pre_count {
        resp.error_code = Some("E_EVAL_PRE_REQUIRED".to_string());
        resp.error_message = Some(format!(
            "expected >= {} `@pre` directives, got {}",
            req.require_pre_count,
            out.contracts.pre.len()
        ));
        return resp;
    }
    if out.contracts.post.len() < req.require_post_count {
        resp.error_code = Some("E_EVAL_POST_REQUIRED".to_string());
        resp.error_message = Some(format!(
            "expected >= {} `@post` directives, got {}",
            req.require_post_count,
            out.contracts.post.len()
        ));
        return resp;
    }
    if let Some(cap) = req.max_nssa_stmts {
        if stmt_count > cap {
            resp.error_code = Some("E_EVAL_STMT_BUDGET_EXCEEDED".to_string());
            resp.error_message = Some(format!(
                "emitted .nssa has {stmt_count} statements, exceeding budget {cap}"
            ));
            return resp;
        }
    }
    if let Some(cap) = req.max_nssa_branches {
        if branch_count > cap {
            resp.error_code = Some("E_EVAL_BRANCH_BUDGET_EXCEEDED".to_string());
            resp.error_message = Some(format!(
                "emitted .nssa has {branch_count} conditional branches, exceeding budget {cap}"
            ));
            return resp;
        }
    }

    for (idx, case) in req.cases.iter().enumerate() {
        let nssa_args: Vec<NssaArg> = case.args.iter().map(EvalJsonArg::to_nssa_arg).collect();
        match eval_nssa_program(&prog, &nssa_args, max_steps) {
            Err(e) => {
                if resp.first_failure.is_none() {
                    resp.error_code = Some("E_EVAL_RUNTIME".to_string());
                    resp.error_message = Some(format!("case {idx} runtime error: {e}"));
                    resp.first_failure = Some(format!("case {idx}: runtime error: {e}"));
                }
            }
            Ok((got_ret, out_bufs)) => {
                if got_ret != case.expected_ret {
                    if resp.first_failure.is_none() {
                        resp.error_code = Some("E_EVAL_WRONG_RETURN".to_string());
                        let msg = format!(
                            "case {idx}: expected ret {}, got {got_ret}",
                            case.expected_ret
                        );
                        resp.error_message = Some(msg.clone());
                        resp.first_failure = Some(msg);
                    }
                    continue;
                }
                let mut bufs_ok = true;
                for eb in &case.expected_bufs {
                    match out_bufs.get(eb.arg_idx).and_then(|b| b.as_ref()) {
                        Some(actual) if actual == &eb.bytes => {}
                        Some(actual) => {
                            bufs_ok = false;
                            if resp.first_failure.is_none() {
                                resp.error_code = Some("E_EVAL_WRONG_BUFFER".to_string());
                                let msg = format_buffer_mismatch(idx, eb.arg_idx, &eb.bytes, actual);
                                resp.error_message = Some(msg.clone());
                                resp.first_failure = Some(msg);
                            }
                            break;
                        }
                        None => {
                            bufs_ok = false;
                            if resp.first_failure.is_none() {
                                resp.error_code = Some("E_EVAL_MISSING_BUFFER".to_string());
                                let msg = format!(
                                    "case {idx}: arg {} is not a buffer",
                                    eb.arg_idx
                                );
                                resp.error_message = Some(msg.clone());
                                resp.first_failure = Some(msg);
                            }
                            break;
                        }
                    }
                }
                if bufs_ok {
                    resp.cases_passed = resp.cases_passed.saturating_add(1);
                }
            }
        }
    }

    if resp.cases_passed == resp.cases_total && resp.error_code.is_none() {
        resp.ok = true;
    }
    resp
}

fn format_buffer_mismatch(idx: usize, arg_idx: usize, expected: &[u8], actual: &[u8]) -> String {
    let min_len = expected.len().min(actual.len());
    let diff_idx = expected
        .iter()
        .zip(actual.iter())
        .position(|(a, b)| a != b)
        .unwrap_or(min_len);
    let win_start = (diff_idx / 8) * 8;
    let exp_end = (win_start + 16).min(expected.len());
    let act_end = (win_start + 16).min(actual.len());
    let exp_slice = if win_start <= expected.len() {
        &expected[win_start..exp_end]
    } else {
        &[]
    };
    let act_slice = if win_start <= actual.len() {
        &actual[win_start..act_end]
    } else {
        &[]
    };
    if win_start + 8 <= expected.len() && win_start + 8 <= actual.len() {
        let mut exp_word = [0u8; 8];
        let mut act_word = [0u8; 8];
        exp_word.copy_from_slice(&expected[win_start..win_start + 8]);
        act_word.copy_from_slice(&actual[win_start..win_start + 8]);
        format!(
            "case {idx}: buf arg {arg_idx} mismatch at byte offset {diff_idx} \
             (bytes {win_start}..{exp_end}: expected {exp_slice:?}, got {act_slice:?}; \
             u64_le@{win_start} expected={}, got={})",
            u64::from_le_bytes(exp_word),
            u64::from_le_bytes(act_word),
        )
    } else {
        format!(
            "case {idx}: buf arg {arg_idx} mismatch at byte offset {diff_idx} \
             (len expected={}, got={}; bytes {win_start}..{exp_end}: expected {exp_slice:?}, got {act_slice:?})",
            expected.len(),
            actual.len(),
        )
    }
}

/// One NDJSON line accepted by `noble-rust-to-nssa eval-batch`.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
pub struct EvalBatchRequest {
    #[serde(default)]
    pub id: Option<String>,
    #[serde(flatten)]
    pub request: EvalJsonRequest,
}

/// One NDJSON response line emitted by `noble-rust-to-nssa eval-batch`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct EvalBatchResponse {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub id: Option<String>,
    #[serde(flatten)]
    pub response: EvalJsonResponse,
}

/// Evaluate one raw NDJSON line into a deterministic [`EvalBatchResponse`].
/// Malformed JSON fails closed with `E_EVAL_BATCH_PARSE` while preserving 1-to-1 line alignment.
#[must_use]
pub fn evaluate_batch_line(line: &str) -> EvalBatchResponse {
    match serde_json::from_str::<EvalBatchRequest>(line) {
        Ok(item) => EvalBatchResponse {
            id: item.id,
            response: evaluate_json_request(&item.request),
        },
        Err(err) => EvalBatchResponse {
            id: None,
            response: EvalJsonResponse::base_error(
                "E_EVAL_BATCH_PARSE",
                format!("parse eval-batch NDJSON line: {err}"),
            ),
        },
    }
}

/// Evaluate a bounded batch of NDJSON request lines in parallel while preserving exact input order.
pub fn evaluate_batch_lines_parallel(
    lines: &[String],
    jobs: usize,
) -> Result<Vec<EvalBatchResponse>, String> {
    if lines.len() > MAX_EVAL_BATCH_ITEMS {
        return Err(format!(
            "E_EVAL_BATCH_LIMIT: batch size {} exceeds max {}",
            lines.len(),
            MAX_EVAL_BATCH_ITEMS
        ));
    }
    if lines.is_empty() {
        return Ok(Vec::new());
    }
    let worker_count = jobs.clamp(1, MAX_EVAL_BATCH_WORKERS).min(lines.len());
    if worker_count <= 1 {
        return Ok(lines.iter().map(|line| evaluate_batch_line(line)).collect());
    }
    let chunk_size = lines.len().div_ceil(worker_count);
    let mut chunk_results: Vec<Vec<EvalBatchResponse>> = Vec::with_capacity(worker_count);
    std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(worker_count);
        for chunk in lines.chunks(chunk_size) {
            handles.push(scope.spawn(move || {
                chunk
                    .iter()
                    .map(|line| evaluate_batch_line(line))
                    .collect::<Vec<_>>()
            }));
        }
        for handle in handles {
            match handle.join() {
                Ok(res) => chunk_results.push(res),
                Err(_) => chunk_results.push(vec![EvalBatchResponse {
                    id: None,
                    response: EvalJsonResponse::base_error(
                        "E_EVAL_BATCH_WORKER_PANIC",
                        "eval-batch worker thread panicked",
                    ),
                }]),
            }
        }
    });
    let mut out = Vec::with_capacity(lines.len());
    for part in chunk_results {
        out.extend(part);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn eval_json_accepts_valid_ct_kernel_and_checks_vectors() {
        let src = r#"
/// @pre readable_const 0 16
/// @pre arg_bounds 1 0 16
/// @post ret >= 0
/// @ct public(len) secret(key)
pub fn ct_xor_fold(key: &[u8], len: u64) -> i64 {
    let mut acc: u64 = 0u64;
    for i in 0..len {
        let b: u64 = key[i & 15u64] as u64;
        acc = acc ^ b;
    }
    return (acc & 255u64) as i64;
}
"#;
        let req = EvalJsonRequest {
            source: src.to_string(),
            expected_fn: Some("ct_xor_fold".to_string()),
            require_ct: true,
            require_pre_count: 2,
            require_post_count: 1,
            max_nssa_stmts: Some(128),
            max_nssa_branches: Some(0),
            max_eval_steps: None,
            cases: vec![
                EvalJsonCase {
                    args: vec![
                        EvalJsonArg::Buf { buf: vec![0x12, 0x34, 0x56, 0x00, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
                        EvalJsonArg::U64 { u64: 3 },
                    ],
                    expected_ret: (0x12 ^ 0x34 ^ 0x56) as i64,
                    expected_bufs: vec![],
                },
                EvalJsonCase {
                    args: vec![
                        EvalJsonArg::Buf { buf: vec![0xff; 16] },
                        EvalJsonArg::U64 { u64: 4 },
                    ],
                    expected_ret: 0,
                    expected_bufs: vec![],
                },
            ],
        };
        let resp = evaluate_json_request(&req);
        assert!(resp.ok, "unexpected failure: {resp:?}");
        assert_eq!(resp.cases_passed, 2);
        assert_eq!(resp.nssa_branch_count, 0);
        assert!(resp.ct_checked);
        assert!(!resp.execution_admitted);
        assert_eq!(resp.trust_role, EVAL_JSON_TRUST_ROLE);
    }

    #[test]
    fn eval_json_rejects_secret_branch_and_wrong_return_and_branch_budget() {
        let leaky = r#"
/// @ct public(pub_x) secret(sec_k)
pub fn leaky(pub_x: u64, sec_k: u64) -> i64 {
    let mut out: u64 = pub_x;
    if sec_k != 0u64 {
        out = out ^ 1u64;
    }
    return out as i64;
}
"#;
        let req_leaky = EvalJsonRequest {
            source: leaky.to_string(),
            expected_fn: Some("leaky".to_string()),
            require_ct: true,
            require_pre_count: 0,
            require_post_count: 0,
            max_nssa_stmts: None,
            max_nssa_branches: None,
            max_eval_steps: None,
            cases: vec![],
        };
        let r_leaky = evaluate_json_request(&req_leaky);
        assert!(!r_leaky.ok);
        assert!(r_leaky.error_code.as_deref().unwrap_or("").contains("CT"));

        let ok_src = r#"
pub fn add_one(x: u64) -> i64 {
    return x.wrapping_add(1u64) as i64;
}
"#;
        let req_wrong = EvalJsonRequest {
            source: ok_src.to_string(),
            expected_fn: Some("add_one".to_string()),
            require_ct: false,
            require_pre_count: 0,
            require_post_count: 0,
            max_nssa_stmts: None,
            max_nssa_branches: None,
            max_eval_steps: None,
            cases: vec![EvalJsonCase {
                args: vec![EvalJsonArg::U64 { u64: 5 }],
                expected_ret: 7,
                expected_bufs: vec![],
            }],
        };
        let r_wrong = evaluate_json_request(&req_wrong);
        assert!(!r_wrong.ok);
        assert_eq!(r_wrong.error_code.as_deref(), Some("E_EVAL_WRONG_RETURN"));
        assert_eq!(r_wrong.cases_passed, 0);

        let branched = r#"
pub fn clamp(x: u64) -> i64 {
    let mut r: u64 = x;
    if r > 10u64 {
        r = 10u64;
    }
    return r as i64;
}
"#;
        let req_branch = EvalJsonRequest {
            source: branched.to_string(),
            expected_fn: Some("clamp".to_string()),
            require_ct: false,
            require_pre_count: 0,
            require_post_count: 0,
            max_nssa_stmts: None,
            max_nssa_branches: Some(0),
            max_eval_steps: None,
            cases: vec![],
        };
        let r_branch = evaluate_json_request(&req_branch);
        assert!(!r_branch.ok);
        assert_eq!(
            r_branch.error_code.as_deref(),
            Some("E_EVAL_BRANCH_BUDGET_EXCEEDED")
        );
    }

    #[test]
    fn eval_json_verifies_mutable_output_buffers() {
        let src = r#"
/// @pre writable_const 0 8
/// @pre arg_bounds 1 0 8
pub fn write_xor(out: &mut [u8], n: u64, mask: u64) -> i64 {
    for i in 0..n {
        let v: u64 = (out[i & 7u64] as u64) ^ (mask & 255u64);
        out[i & 7u64] = v as u8;
    }
    return n as i64;
}
"#;
        let req = EvalJsonRequest {
            source: src.to_string(),
            expected_fn: Some("write_xor".to_string()),
            require_ct: false,
            require_pre_count: 2,
            require_post_count: 0,
            max_nssa_stmts: None,
            max_nssa_branches: None,
            max_eval_steps: None,
            cases: vec![EvalJsonCase {
                args: vec![
                    EvalJsonArg::Buf { buf: vec![1, 2, 3, 4, 0, 0, 0, 0] },
                    EvalJsonArg::U64 { u64: 4 },
                    EvalJsonArg::U64 { u64: 0x0f },
                ],
                expected_ret: 4,
                expected_bufs: vec![ExpectedBuf {
                    arg_idx: 0,
                    bytes: vec![1 ^ 0x0f, 2 ^ 0x0f, 3 ^ 0x0f, 4 ^ 0x0f, 0, 0, 0, 0],
                }],
            }],
        };
        let resp = evaluate_json_request(&req);
        assert!(resp.ok, "unexpected failure: {resp:?}");
        assert_eq!(resp.cases_passed, 1);
    }

    #[test]
    fn eval_json_supports_structured_early_return_in_guards_and_loops_with_rollback() {
        let src = r#"
/// @pre writable_const 0 16
/// @pre readable_const 1 16
/// @pre arg_bounds 2 0 16
pub fn guarded_commit(state: &mut [u8], io: &[u8], n: u64) -> i64 {
    if n < 2u64 {
        return -1i64;
    }
    let mut sum: u64 = 0u64;
    for i in 0..n {
        let b: u64 = io[i & 15u64] as u64;
        if b == 255u64 {
            return -2i64;
        }
        sum = sum.wrapping_add(b);
    }
    write_u64_le(state, 0u64, sum);
    return sum as i64;
}
"#;
        let req = EvalJsonRequest {
            source: src.to_string(),
            expected_fn: Some("guarded_commit".to_string()),
            require_ct: false,
            require_pre_count: 3,
            require_post_count: 0,
            max_nssa_stmts: None,
            max_nssa_branches: None,
            max_eval_steps: None,
            cases: vec![
                // Guard early return: state untouched
                EvalJsonCase {
                    args: vec![
                        EvalJsonArg::Buf { buf: vec![9; 16] },
                        EvalJsonArg::Buf { buf: vec![1; 16] },
                        EvalJsonArg::U64 { u64: 1 },
                    ],
                    expected_ret: -1,
                    expected_bufs: vec![ExpectedBuf {
                        arg_idx: 0,
                        bytes: vec![9; 16],
                    }],
                },
                // Loop early return: state untouched (atomic rollback!)
                EvalJsonCase {
                    args: vec![
                        EvalJsonArg::Buf { buf: vec![7; 16] },
                        EvalJsonArg::Buf { buf: vec![10, 255, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
                        EvalJsonArg::U64 { u64: 3 },
                    ],
                    expected_ret: -2,
                    expected_bufs: vec![ExpectedBuf {
                        arg_idx: 0,
                        bytes: vec![7; 16],
                    }],
                },
                // Valid commit: writes sum = 15 LE to state[0..8]
                EvalJsonCase {
                    args: vec![
                        EvalJsonArg::Buf { buf: vec![0; 16] },
                        EvalJsonArg::Buf { buf: vec![4, 5, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
                        EvalJsonArg::U64 { u64: 3 },
                    ],
                    expected_ret: 15,
                    expected_bufs: vec![ExpectedBuf {
                        arg_idx: 0,
                        bytes: vec![15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                    }],
                },
            ],
        };
        let resp = evaluate_json_request(&req);
        assert!(resp.ok, "early-return kernel failed: {resp:?}");
        assert_eq!(resp.cases_passed, 3);
    }

    #[test]
    fn eval_json_supports_if_else_expressions_and_enforces_ct_policy() {
        let ok_src = r#"
pub fn select_slot(idx: u64, b0: u64, b1: u64, b2: u64) -> i64 {
    let val: u64 = if idx == 0u64 { b0 } else if idx == 1u64 { b1 } else { b2 };
    return val as i64;
}
"#;
        let req_ok = EvalJsonRequest {
            source: ok_src.to_string(),
            expected_fn: Some("select_slot".to_string()),
            require_ct: false,
            require_pre_count: 0,
            require_post_count: 0,
            max_nssa_stmts: None,
            max_nssa_branches: None,
            max_eval_steps: None,
            cases: vec![
                EvalJsonCase {
                    args: vec![
                        EvalJsonArg::U64 { u64: 1 },
                        EvalJsonArg::U64 { u64: 10 },
                        EvalJsonArg::U64 { u64: 20 },
                        EvalJsonArg::U64 { u64: 30 },
                    ],
                    expected_ret: 20,
                    expected_bufs: vec![],
                },
                EvalJsonCase {
                    args: vec![
                        EvalJsonArg::U64 { u64: 9 },
                        EvalJsonArg::U64 { u64: 10 },
                        EvalJsonArg::U64 { u64: 20 },
                        EvalJsonArg::U64 { u64: 30 },
                    ],
                    expected_ret: 30,
                    expected_bufs: vec![],
                },
            ],
        };
        let r_ok = evaluate_json_request(&req_ok);
        assert!(r_ok.ok, "if-expression failed: {r_ok:?}");
        assert_eq!(r_ok.cases_passed, 2);

        let leaky_if_expr = r#"
/// @ct public(a) secret(sec)
pub fn leaky_expr(a: u64, sec: u64) -> i64 {
    let out: u64 = if sec != 0u64 { a } else { 0u64 };
    return out as i64;
}
"#;
        let req_leaky = EvalJsonRequest {
            source: leaky_if_expr.to_string(),
            expected_fn: Some("leaky_expr".to_string()),
            require_ct: true,
            require_pre_count: 0,
            require_post_count: 0,
            max_nssa_stmts: None,
            max_nssa_branches: None,
            max_eval_steps: None,
            cases: vec![],
        };
        let r_leaky = evaluate_json_request(&req_leaky);
        assert!(!r_leaky.ok);
        assert_eq!(r_leaky.error_code.as_deref(), Some("E_R2N_CT_SECRET_BRANCH"));
    }

    #[test]
    fn eval_json_supports_lexical_shadowing_in_blocks_and_loops() {
        let src = r#"
/// @pre arg_bounds 0 0 8
pub fn shadow_kernel(n: u64) -> i64 {
    if n > 8u64 {
        return -1i64;
    }
    let x: u64 = 100u64;
    let mut sum: u64 = 0u64;
    let mut j: u64 = 7u64;
    for j in 0..n {
        let x: u64 = j.wrapping_add(1u64);
        let x: u64 = x.wrapping_mul(2u64);
        sum = sum.wrapping_add(x);
    }
    if n > 0u64 {
        let x: u64 = 500u64;
        sum = sum.wrapping_add(x);
    }
    // Outer `x` (100) and outer `j` (7) must remain intact after shadowed scopes exit!
    let total: u64 = sum.wrapping_add(x).wrapping_add(j);
    return total as i64;
}
"#;
        let req = EvalJsonRequest {
            source: src.to_string(),
            expected_fn: Some("shadow_kernel".to_string()),
            require_ct: false,
            require_pre_count: 1,
            require_post_count: 0,
            max_nssa_stmts: None,
            max_nssa_branches: None,
            max_eval_steps: None,
            cases: vec![
                // n=0 -> sum=0, total = 0 + 100 + 7 = 107
                EvalJsonCase {
                    args: vec![EvalJsonArg::U64 { u64: 0 }],
                    expected_ret: 107,
                    expected_bufs: vec![],
                },
                // n=3 -> loop adds 2+4+6=12, if adds 500, total = 512 + 100 + 7 = 619
                EvalJsonCase {
                    args: vec![EvalJsonArg::U64 { u64: 3 }],
                    expected_ret: 619,
                    expected_bufs: vec![],
                },
            ],
        };
        let resp = evaluate_json_request(&req);
        assert!(resp.ok, "lexical shadowing kernel failed: {resp:?}");
        assert_eq!(resp.cases_passed, 2);
    }

    #[test]
    fn eval_json_rust_bang_is_bitwise_not_on_ints_and_logical_not_on_bool() {
        let src = r#"
/// @post ret >= 0
/// @ct public(a, b) secret(flag)
pub fn ct_select_bang(a: u64, b: u64, flag: u64) -> i64 {
    let eq: u64 = (flag == 1u64) as u64;
    let m: u64 = 0u64.wrapping_sub(eq);
    let sel: u64 = (a & m) | (b & !m);
    let inv_b: bool = !(a == b);
    let _flag_u: u64 = inv_b as u64;
    return sel as i64;
}
"#;
        let req = EvalJsonRequest {
            source: src.to_string(),
            expected_fn: Some("ct_select_bang".to_string()),
            require_ct: true,
            require_pre_count: 0,
            require_post_count: 1,
            max_nssa_stmts: None,
            max_nssa_branches: Some(0),
            max_eval_steps: None,
            cases: vec![
                // flag == 1 -> m = u64::MAX, !m = 0 -> selects a = 1234
                EvalJsonCase {
                    args: vec![
                        EvalJsonArg::U64 { u64: 1234 },
                        EvalJsonArg::U64 { u64: 5678 },
                        EvalJsonArg::U64 { u64: 1 },
                    ],
                    expected_ret: 1234,
                    expected_bufs: vec![],
                },
                // flag == 0 -> m = 0, !m = u64::MAX -> selects b = 5678 (NOT 0!)
                EvalJsonCase {
                    args: vec![
                        EvalJsonArg::U64 { u64: 1234 },
                        EvalJsonArg::U64 { u64: 5678 },
                        EvalJsonArg::U64 { u64: 0 },
                    ],
                    expected_ret: 5678,
                    expected_bufs: vec![],
                },
            ],
        };
        let resp = evaluate_json_request(&req);
        assert!(resp.ok, "Rust `!` bitwise-NOT @ct select failed: {resp:?}");
        assert_eq!(resp.cases_passed, 2);
        assert_eq!(resp.nssa_branch_count, 0);
    }

    #[test]
    fn eval_json_supports_wrapping_neg_in_ct_masking() {
        let src = r#"
/// @post ret >= 0
/// @ct public(a, b) secret(flag)
pub fn ct_select_wneg(a: u64, b: u64, flag: u64) -> i64 {
    let eq: u64 = (flag == 1u64) as u64;
    let m: u64 = eq.wrapping_neg();
    let sel: u64 = (a & m) | (b & !m);
    return sel as i64;
}
"#;
        let req = EvalJsonRequest {
            source: src.to_string(),
            expected_fn: Some("ct_select_wneg".to_string()),
            require_ct: true,
            require_pre_count: 0,
            require_post_count: 1,
            max_nssa_stmts: None,
            max_nssa_branches: Some(0),
            max_eval_steps: None,
            cases: vec![
                EvalJsonCase {
                    args: vec![
                        EvalJsonArg::U64 { u64: 111 },
                        EvalJsonArg::U64 { u64: 222 },
                        EvalJsonArg::U64 { u64: 1 },
                    ],
                    expected_ret: 111,
                    expected_bufs: vec![],
                },
                EvalJsonCase {
                    args: vec![
                        EvalJsonArg::U64 { u64: 111 },
                        EvalJsonArg::U64 { u64: 222 },
                        EvalJsonArg::U64 { u64: 0 },
                    ],
                    expected_ret: 222,
                    expected_bufs: vec![],
                },
            ],
        };
        let resp = evaluate_json_request(&req);
        assert!(resp.ok, "wrapping_neg @ct select failed: {resp:?}");
        assert_eq!(resp.cases_passed, 2);
        assert_eq!(resp.nssa_branch_count, 0);
    }

    #[test]
    fn eval_json_reports_exact_offset_for_buffer_mismatch_past_16_bytes() {
        let src = r#"
/// @pre writable_const 0 48
pub fn write_tail(state: &mut [u8]) -> i64 {
    write_u64_le(state, 40u64, 12345u64);
    return 0i64;
}
"#;
        let mut expected_buf = vec![0u8; 48];
        expected_buf[40..48].copy_from_slice(&99999u64.to_le_bytes());
        let req = EvalJsonRequest {
            source: src.to_string(),
            expected_fn: Some("write_tail".to_string()),
            require_ct: false,
            require_pre_count: 1,
            require_post_count: 0,
            max_nssa_stmts: None,
            max_nssa_branches: None,
            max_eval_steps: None,
            cases: vec![EvalJsonCase {
                args: vec![EvalJsonArg::Buf { buf: vec![0u8; 48] }],
                expected_ret: 0,
                expected_bufs: vec![ExpectedBuf {
                    arg_idx: 0,
                    bytes: expected_buf,
                }],
            }],
        };
        let resp = evaluate_json_request(&req);
        assert!(!resp.ok);
        assert_eq!(resp.error_code.as_deref(), Some("E_EVAL_WRONG_BUFFER"));
        let msg = resp.first_failure.as_deref().unwrap_or("");
        assert!(msg.contains("byte offset 40"), "expected offset 40 in msg: {msg}");
        assert!(msg.contains("u64_le@40 expected=99999, got=12345"), "expected u64_le diff in msg: {msg}");
    }

    #[test]
    fn eval_batch_parallel_preserves_order_ids_and_fails_closed_on_malformed_line() {
        let valid_src = r#"
/// @post ret >= 0
/// @ct public(a, b) secret(flag)
pub fn ct_select_wneg(a: u64, b: u64, flag: u64) -> i64 {
    let eq: u64 = (flag == 1u64) as u64;
    let m: u64 = eq.wrapping_neg();
    let sel: u64 = (a & m) | (b & !m);
    return sel as i64;
}
"#;
        let ok_req = EvalBatchRequest {
            id: Some("task-ok".to_string()),
            request: EvalJsonRequest {
                source: valid_src.to_string(),
                expected_fn: Some("ct_select_wneg".to_string()),
                require_ct: true,
                require_pre_count: 0,
                require_post_count: 1,
                max_nssa_stmts: None,
                max_nssa_branches: Some(0),
                max_eval_steps: None,
                cases: vec![EvalJsonCase {
                    args: vec![
                        EvalJsonArg::U64 { u64: 7 },
                        EvalJsonArg::U64 { u64: 9 },
                        EvalJsonArg::U64 { u64: 1 },
                    ],
                    expected_ret: 7,
                    expected_bufs: vec![],
                }],
            },
        };
        let bad_req = EvalBatchRequest {
            id: Some("task-bad".to_string()),
            request: EvalJsonRequest {
                source: "pub fn broken(a: u64) -> i64 { while a > 0u64 {} return 0i64; }".to_string(),
                expected_fn: Some("broken".to_string()),
                require_ct: false,
                require_pre_count: 0,
                require_post_count: 0,
                max_nssa_stmts: None,
                max_nssa_branches: None,
                max_eval_steps: None,
                cases: vec![],
            },
        };
        let lines = vec![
            serde_json::to_string(&ok_req).expect("serialize ok"),
            "{not-valid-json".to_string(),
            serde_json::to_string(&bad_req).expect("serialize bad"),
        ];
        let results = evaluate_batch_lines_parallel(&lines, 4).expect("batch eval");
        assert_eq!(results.len(), 3);
        assert_eq!(results[0].id.as_deref(), Some("task-ok"));
        assert!(results[0].response.ok);
        assert_eq!(results[1].id, None);
        assert!(!results[1].response.ok);
        assert_eq!(results[1].response.error_code.as_deref(), Some("E_EVAL_BATCH_PARSE"));
        assert_eq!(results[2].id.as_deref(), Some("task-bad"));
        assert!(!results[2].response.ok);
    }
}
