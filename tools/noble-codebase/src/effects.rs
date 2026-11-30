use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use serde::{Deserialize, Serialize};

use crate::identity::{parse_module_file, tokenize};

/// Explicit one-shot effect-row test specification (`UCB-FLOW-01`).
#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct EffectTestSpec {
    pub declared_effects: Vec<String>,
    pub handlers: Vec<HandlerSpec>,
    pub operations: Vec<EffectOp>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct HandlerSpec {
    pub effect: String,
    /// Must be `1` (one-shot); `> 1` (multi-shot) is refused fail-closed to protect linear resources!
    pub resume_multiplicity: u32,
    #[serde(default)]
    pub fixed_clock: Option<i64>,
    #[serde(default)]
    pub initial_store: BTreeMap<String, i64>,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(tag = "op", rename_all = "kebab-case")]
pub enum EffectOp {
    ClockNow {
        bind: String,
    },
    StoreGet {
        key: String,
        bind: String,
    },
    StorePut {
        key: String,
        value: i64,
    },
    LogEmit {
        message: String,
    },
    AddVars {
        left: String,
        right: String,
        bind: String,
    },
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct EffectRunOutcome {
    pub status: String,
    pub bindings: BTreeMap<String, i64>,
    pub final_store: BTreeMap<String, i64>,
    pub logs: Vec<String>,
}

/// Validates explicit one-shot effect rows and runs deterministic pure handler substitution.
/// Refuses multi-shot handlers (`resume_multiplicity > 1`) and undeclared effects fail-closed.
pub fn run_effect_test(spec: &EffectTestSpec) -> Result<EffectRunOutcome, String> {
    let declared: BTreeSet<&str> = spec.declared_effects.iter().map(String::as_str).collect();
    let mut clock_val: Option<i64> = None;
    let mut store_map: BTreeMap<String, i64> = BTreeMap::new();
    let mut handled: BTreeSet<String> = BTreeSet::new();

    for h in &spec.handlers {
        if h.resume_multiplicity != 1 {
            return Err(format!(
                "multi-shot-forbidden: handler for `{}` declares resume_multiplicity={} (linear resource safety requires strictly one-shot handlers)",
                h.effect, h.resume_multiplicity
            ));
        }
        if !declared.contains(h.effect.as_str()) {
            return Err(format!(
                "undeclared-effect: handler supplies `{}` not present in declared effect row {:?}",
                h.effect, spec.declared_effects
            ));
        }
        handled.insert(h.effect.clone());
        if h.effect == "Clock" {
            clock_val = h.fixed_clock;
        }
        if h.effect == "Store" {
            store_map.extend(h.initial_store.clone());
        }
    }

    let mut bindings: BTreeMap<String, i64> = BTreeMap::new();
    let mut logs: Vec<String> = Vec::new();

    for op in &spec.operations {
        match op {
            EffectOp::ClockNow { bind } => {
                if !declared.contains("Clock") || !handled.contains("Clock") {
                    return Err("undeclared-effect: `Clock` not declared/handled".to_string());
                }
                let t = clock_val.ok_or_else(|| "Clock handler missing fixed_clock".to_string())?;
                bindings.insert(bind.clone(), t);
            }
            EffectOp::StoreGet { key, bind } => {
                if !declared.contains("Store") || !handled.contains("Store") {
                    return Err("undeclared-effect: `Store` not declared/handled".to_string());
                }
                let v = *store_map.get(key).unwrap_or(&0);
                bindings.insert(bind.clone(), v);
            }
            EffectOp::StorePut { key, value } => {
                if !declared.contains("Store") || !handled.contains("Store") {
                    return Err("undeclared-effect: `Store` not declared/handled".to_string());
                }
                store_map.insert(key.clone(), *value);
            }
            EffectOp::LogEmit { message } => {
                if !declared.contains("Log") || !handled.contains("Log") {
                    return Err("undeclared-effect: `Log` not declared/handled".to_string());
                }
                logs.push(message.clone());
            }
            EffectOp::AddVars { left, right, bind } => {
                let a = *bindings
                    .get(left)
                    .ok_or_else(|| format!("unbound variable `{left}`"))?;
                let b = *bindings
                    .get(right)
                    .ok_or_else(|| format!("unbound variable `{right}`"))?;
                bindings.insert(bind.clone(), a.wrapping_add(b));
            }
        }
    }

    Ok(EffectRunOutcome {
        status: "ok".to_string(),
        bindings,
        final_store: store_map,
        logs,
    })
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct WatchResult {
    pub line: usize,
    pub expression: String,
    pub expected: i64,
    pub actual: i64,
    pub passed: bool,
    pub bound_definitions: BTreeMap<String, String>,
}

/// Evaluates non-executable `> watch <expr> == <expected>` documentation lines against
/// pure `I64` definitions in a `.noble` file, binding each result to exact `closure_hash`es.
pub fn run_watches(path: &Path) -> Result<Vec<WatchResult>, String> {
    let src = std::fs::read_to_string(path)
        .map_err(|e| format!("failed reading {}: {e}", path.display()))?;
    let decls = parse_module_file(path, &src);
    let mut def_bodies: BTreeMap<String, (Vec<String>, String)> = BTreeMap::new();
    for d in &decls {
        if d.kind == crate::identity::DeclKind::Def {
            let toks = tokenize(&d.raw_source);
            if let Some(pos) = toks.iter().position(|t| t == "[") {
                if toks.last().map(String::as_str) == Some("]") {
                    def_bodies.insert(
                        d.name.clone(),
                        (
                            toks[pos + 1..toks.len() - 1].to_vec(),
                            d.closure_hash.clone(),
                        ),
                    );
                }
            }
        }
    }

    let mut results = Vec::new();
    for (idx, line) in src.lines().enumerate() {
        let trimmed = line.trim();
        let Some(rest) = trimmed.strip_prefix("> watch ") else {
            continue;
        };
        let (expr_str, exp_str) = rest
            .split_once("==")
            .ok_or_else(|| format!("line {}: watch requires `== <expected>`", idx + 1))?;
        let expected: i64 = exp_str
            .trim()
            .parse()
            .map_err(|_| format!("line {}: invalid watch expected i64 `{exp_str}`", idx + 1))?;
        let mut stack: Vec<i64> = Vec::new();
        let mut bound_defs = BTreeMap::new();
        let expr_tokens = tokenize(expr_str);
        eval_stack(&expr_tokens, &def_bodies, &mut stack, &mut bound_defs, 0)?;
        let actual = *stack
            .last()
            .ok_or_else(|| format!("line {}: watch produced empty stack", idx + 1))?;
        results.push(WatchResult {
            line: idx + 1,
            expression: expr_str.trim().to_string(),
            expected,
            actual,
            passed: actual == expected,
            bound_definitions: bound_defs,
        });
    }
    Ok(results)
}

fn eval_stack(
    tokens: &[String],
    defs: &BTreeMap<String, (Vec<String>, String)>,
    stack: &mut Vec<i64>,
    bound: &mut BTreeMap<String, String>,
    depth: usize,
) -> Result<(), String> {
    if depth > 64 {
        return Err("watch recursion depth exceeded".to_string());
    }
    for tok in tokens {
        if let Ok(n) = tok.parse::<i64>() {
            stack.push(n);
            continue;
        }
        match tok.as_str() {
            "+" => {
                let b = stack
                    .pop()
                    .ok_or_else(|| "stack underflow on +".to_string())?;
                let a = stack
                    .pop()
                    .ok_or_else(|| "stack underflow on +".to_string())?;
                stack.push(a.wrapping_add(b));
            }
            "-" => {
                let b = stack
                    .pop()
                    .ok_or_else(|| "stack underflow on -".to_string())?;
                let a = stack
                    .pop()
                    .ok_or_else(|| "stack underflow on -".to_string())?;
                stack.push(a.wrapping_sub(b));
            }
            "*" => {
                let b = stack
                    .pop()
                    .ok_or_else(|| "stack underflow on *".to_string())?;
                let a = stack
                    .pop()
                    .ok_or_else(|| "stack underflow on *".to_string())?;
                stack.push(a.wrapping_mul(b));
            }
            "dup" => {
                let a = *stack
                    .last()
                    .ok_or_else(|| "stack underflow on dup".to_string())?;
                stack.push(a);
            }
            "drop" => {
                stack
                    .pop()
                    .ok_or_else(|| "stack underflow on drop".to_string())?;
            }
            "swap" => {
                let n = stack.len();
                if n < 2 {
                    return Err("stack underflow on swap".to_string());
                }
                stack.swap(n - 1, n - 2);
            }
            other => {
                let (body, hash) = defs
                    .get(other)
                    .ok_or_else(|| format!("unknown watch word `{other}`"))?;
                bound.insert(other.to_string(), hash.clone());
                eval_stack(body, defs, stack, bound, depth + 1)?;
            }
        }
    }
    Ok(())
}
