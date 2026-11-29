//! Opt-in `noble ngraph optimize`: sandboxed `egglog` optimization independently
//! verified by `cert_algebra` (`ngraph-cert/3`), `cert_scoped`, and `belt::check`.

use noble_ngraph::cert_bridge::{self, AlgebraStepWire, ScopedStepWire};

use super::arguments::{self, Spec};
use super::report::{self, Line};
use super::{publish, read, text, Stop, IDS};
use crate::workflow::encoding::{string, Json};

fn parse_u64_flag(
    parsed: &arguments::Parsed,
    flag: &'static str,
    default: u64,
    min: u64,
    max: u64,
) -> Result<u64, Stop> {
    let Some(val_text) = parsed.text(flag).map_err(Stop::Usage)? else {
        return Ok(default);
    };
    let val = val_text
        .parse::<u64>()
        .map_err(|_| Stop::Usage("flag takes an unsigned integer".into()))?;
    if val < min || val > max {
        return Err(Stop::Usage("flag value out of allowed range".into()));
    }
    Ok(val)
}

fn j_u64(obj: &serde_json::Value, key: &str) -> Result<u64, Line> {
    obj.get(key)
        .and_then(serde_json::Value::as_u64)
        .ok_or_else(|| invalid_trace("invalid u64 field"))
}

fn j_u32(obj: &serde_json::Value, key: &str) -> Result<u32, Line> {
    u32::try_from(j_u64(obj, key)?).map_err(|_| invalid_trace("u32 field overflow"))
}

fn j_ops(obj: &serde_json::Value) -> Result<[u32; 2], Line> {
    let arr = obj
        .get("operands")
        .and_then(serde_json::Value::as_array)
        .filter(|a| a.len() == 2)
        .ok_or_else(|| invalid_trace("invalid operands"))?;
    let a = arr[0]
        .as_u64()
        .and_then(|v| u32::try_from(v).ok())
        .ok_or_else(|| invalid_trace("invalid op0"))?;
    let b = arr[1]
        .as_u64()
        .and_then(|v| u32::try_from(v).ok())
        .ok_or_else(|| invalid_trace("invalid op1"))?;
    Ok([a, b])
}

fn j_scope(
    raw: &serde_json::Value,
    scope_key: &str,
    guard_key: &str,
) -> Result<noble_ngraph::cert_scoped::Scope, Line> {
    match raw.get(scope_key).and_then(serde_json::Value::as_str) {
        Some("constant") => Ok(noble_ngraph::cert_scoped::Scope::Constant),
        Some("input-fact") => Ok(noble_ngraph::cert_scoped::Scope::InputFact),
        Some("guard") => Ok(noble_ngraph::cert_scoped::Scope::Guard(
            noble_ngraph::NodeId(j_u32(raw, guard_key)?),
        )),
        _ => Err(invalid_trace("unknown scoped operand scope")),
    }
}

fn decode_algebra(raw_steps: &[serde_json::Value]) -> Result<std::vec::Vec<AlgebraStepWire>, Line> {
    let mut out = std::vec::Vec::with_capacity(raw_steps.len());
    for raw in raw_steps {
        out.push(AlgebraStepWire {
            rule_token: j_u64(raw, "rule_token")?,
            node: j_u32(raw, "node")?,
            operands: j_ops(raw)?,
            aux: j_u32(raw, "aux")?,
            first_bits: j_u64(raw, "first_bits")?,
            second_bits: j_u64(raw, "second_bits")?,
            claimed: j_u64(raw, "claimed")?,
        });
    }
    Ok(out)
}

fn decode_scoped(raw_steps: &[serde_json::Value]) -> Result<std::vec::Vec<ScopedStepWire>, Line> {
    let mut out = std::vec::Vec::with_capacity(raw_steps.len());
    for raw in raw_steps {
        let is_scoped = match raw.get("kind").and_then(serde_json::Value::as_str) {
            Some("fold-scoped") => true,
            Some("fold-preflight") => false,
            _ => return Err(invalid_trace("unknown scoped rule")),
        };
        out.push(ScopedStepWire {
            is_scoped,
            node: j_u32(raw, "node")?,
            operands: j_ops(raw)?,
            scopes: [
                j_scope(raw, "first_scope", "first_guard")?,
                j_scope(raw, "second_scope", "second_guard")?,
            ],
            first_bits: j_u64(raw, "first_bits")?,
            second_bits: j_u64(raw, "second_bits")?,
            claimed: j_u64(raw, "claimed")?,
        });
    }
    Ok(out)
}

pub(super) fn run(arguments: &[std::ffi::OsString]) -> Result<std::vec::Vec<Line>, Stop> {
    const SPEC: Spec<'static> = Spec {
        positional: &["GRAPH"],
        values: &[
            "--out",
            "--cert-out",
            "--cost",
            "--max-iterations",
            "--max-enodes",
            "--timeout-ms",
        ],
        repeated: &[],
        switches: &["--belt-check"],
        budgets: &arguments::CHECKER,
    };
    let parsed = arguments::parse(&SPEC, arguments).map_err(Stop::Usage)?;
    super::policy("optimize", &parsed.budgets)?;
    let out_path = parsed
        .path_value("--out")
        .ok_or_else(|| Stop::Usage("--out is required".into()))?;
    let cert_out = parsed.path_value("--cert-out");
    let cost_arg = parsed.text("--cost").map_err(Stop::Usage)?;
    let cost_model = match cost_arg.as_deref() {
        None | Some("nodes") => "nodes",
        Some("belt") => "belt",
        Some("u32-pair") => "u32-pair",
        Some(_) => {
            return Err(Stop::Usage(
                "--cost must be nodes, belt, or u32-pair".into(),
            ))
        }
    };
    let max_iterations = usize::try_from(parse_u64_flag(&parsed, "--max-iterations", 16, 0, 256)?)
        .map_err(|_| Stop::Usage("--max-iterations out of range".into()))?;
    let max_enodes = usize::try_from(parse_u64_flag(&parsed, "--max-enodes", 50_000, 1, 500_000)?)
        .map_err(|_| Stop::Usage("--max-enodes out of range".into()))?;
    let timeout_ms = parse_u64_flag(&parsed, "--timeout-ms", 10_000, 100, 60_000)?;
    let is_belt_check = parsed.switch("--belt-check");

    let source_bytes = read(
        "optimize",
        &parsed.path(0),
        parsed.budgets.graph_bytes,
        "graph file",
    )?;
    let source = text(
        "optimize",
        source_bytes,
        "graph file",
        noble_ngraph::Code::GraphMalformed(noble_ngraph::Malformed::Syntax),
    )?;
    let graph = noble_ngraph::format::graph::parse(&IDS, &source)
        .map_err(|d| Line::diagnostic("optimize", "input", &d))?;
    let checked_orig = noble_ngraph::check::check_with(&IDS, graph, &parsed.budgets)
        .map_err(|d| Line::diagnostic("optimize", "check", &d))?;
    let original = checked_orig.graph();

    let request_json =
        cert_bridge::encode_opt_request(original, cost_model, max_iterations, max_enodes)
            .map_err(outside_profile)?;
    let budget = crate::sandbox::worker::ProducerBudget { timeout_ms };
    let transcript =
        crate::sandbox::worker::run_egglog_worker(&request_json, &budget).map_err(|f| {
            Line::backend_failure(
                "optimize",
                "producer",
                noble_ngraph::Outcome::Unsupported,
                f.code,
                f.message,
            )
        })?;
    if !transcript.status.success() {
        return Err(Line::backend_failure(
            "optimize",
            "producer",
            noble_ngraph::Outcome::Reject,
            "producer-internal",
            transcript.stderr.trim(),
        )
        .into());
    }
    let worker_val: serde_json::Value = serde_json::from_str(transcript.stdout.trim())
        .map_err(|_| invalid_trace("malformed worker JSON"))?;
    let status = worker_val
        .get("status")
        .and_then(serde_json::Value::as_str)
        .unwrap_or("unknown");
    let category = worker_val
        .get("category")
        .and_then(serde_json::Value::as_str)
        .unwrap_or("producer-internal");
    if status != "ok" {
        let outcome = if category == "producer-exhausted" {
            noble_ngraph::Outcome::Exhausted
        } else if status == "unsupported" {
            noble_ngraph::Outcome::Unsupported
        } else {
            noble_ngraph::Outcome::Reject
        };
        let detail = worker_val
            .get("message")
            .and_then(serde_json::Value::as_str)
            .unwrap_or("egglog producer returned non-ok status");
        return Err(
            Line::backend_failure("optimize", "producer", outcome, category, detail).into(),
        );
    }

    let (work, wire, cert_revision) = if let Some(raw_steps) = worker_val
        .get("ngraph_cert_steps")
        .and_then(serde_json::Value::as_array)
    {
        let is_prune = worker_val
            .get("prune_unreachable")
            .and_then(serde_json::Value::as_bool)
            .unwrap_or(false);
        let decoded = decode_algebra(raw_steps)?;
        let (w, cert) = cert_bridge::replay_algebra(&IDS, original, &decoded, is_prune)
            .map_err(invalid_trace)?;
        (w, cert, noble_ngraph::cert_algebra::ALGEBRA_REVISION)
    } else if let Some(scoped_steps) = worker_val
        .get("scoped_cert_steps")
        .and_then(serde_json::Value::as_array)
    {
        let decoded = decode_scoped(scoped_steps)?;
        let (w, cert) =
            cert_bridge::replay_scoped(&IDS, original, &decoded).map_err(invalid_trace)?;
        (w, cert, noble_ngraph::cert_scoped::SCOPED_REVISION)
    } else {
        return Err(invalid_trace("worker response contained no certificate steps").into());
    };

    let checked_opt = noble_ngraph::check::check_with(&IDS, work.clone(), &parsed.budgets)
        .map_err(|d| Line::diagnostic("optimize", "recheck", &d))?;
    let mut belt_instructions = 0usize;
    if is_belt_check {
        belt_instructions = cert_bridge::verify_belt(&IDS, &checked_opt).map_err(|msg| {
            Line::backend_failure(
                "optimize",
                "belt",
                noble_ngraph::Outcome::Reject,
                "belt-check-refused",
                msg,
            )
        })?;
    }

    if let Some(cert_path) = &cert_out {
        publish("optimize", cert_path, wire.as_bytes())?;
    }
    publish(
        "optimize",
        &out_path,
        noble_ngraph::format::graph::print(&work).as_bytes(),
    )?;

    let mut line = Line::normal("optimize", "publication")
        .with("cert_revision", string(cert_revision))
        .with("cost_model", string(cost_model))
        .with("original_id", report::digest(&original.logical_id(&IDS)))
        .with("optimized_id", report::digest(&work.logical_id(&IDS)))
        .with("original_nodes", report::count(original.nodes.len()))
        .with("optimized_nodes", report::count(work.nodes.len()))
        .with("belt_checked", Json::Bool(is_belt_check));
    if is_belt_check {
        line = line.with("belt_instructions", report::count(belt_instructions));
    }
    Ok(std::vec![line])
}

fn outside_profile(detail: &str) -> Line {
    Line::backend_failure(
        "optimize",
        "profile",
        noble_ngraph::Outcome::Unsupported,
        "outside-profile",
        detail,
    )
}

fn invalid_trace(detail: &str) -> Line {
    Line::backend_failure(
        "optimize",
        "certificate",
        noble_ngraph::Outcome::Reject,
        "producer-trace-invalid",
        detail,
    )
}
