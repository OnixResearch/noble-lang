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
    let excess_cases = req.cases.len().saturating_sub(MAX_EVAL_JSON_CASES) as u64;
    if noble_verified_cores::tools_dev_core::check_rust_to_nssa_lowering_gate(
        true,
        true,
        excess_cases,
    )
    .is_err()
    {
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

