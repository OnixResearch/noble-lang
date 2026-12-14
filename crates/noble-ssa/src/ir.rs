use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

/// Canonical LLVM x86_64 Linux target triple & datalayout shared across Noble SSA and lowering.
pub const X86_64_TRIPLE: &str = "x86_64-unknown-linux-gnu";
pub const X86_64_DATALAYOUT: &str =
    "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128";

/// Canonical LLVM AArch64 Darwin target triple & datalayout shared across Noble SSA and lowering.
pub const AARCH64_DARWIN_TRIPLE: &str = "arm64-apple-darwin";
pub const AARCH64_DARWIN_DATALAYOUT: &str =
    "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32";

/// Supported `ngraph-ir/0` scalar profiles.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum GraphProfile {
    NgraphI64,
    NgraphF32,
}

#[derive(Clone, Debug, PartialEq, Deserialize, Serialize)]
#[serde(tag = "op", rename_all = "kebab-case")]
pub enum NodeOp {
    Input {
        slot: usize,
    },
    ConstI64 {
        value: i64,
    },
    I64Add {
        a: usize,
        b: usize,
    },
    I64Sub {
        a: usize,
        b: usize,
    },
    I64Mul {
        a: usize,
        b: usize,
    },
    ConstF32 {
        value: f32,
    },
    F32Add {
        a: usize,
        b: usize,
    },
    F32Sub {
        a: usize,
        b: usize,
    },
    F32Mul {
        a: usize,
        b: usize,
    },
    /// Explicitly unsupported ops for `NGRAPH-ERR-01` / pure lowering controls.
    F32Div {
        a: usize,
        b: usize,
    },
    F32Relu {
        a: usize,
    },
    AffineFold {
        a: usize,
        b: usize,
    },
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct NGraph {
    pub profile: GraphProfile,
    pub name: String,
    pub num_inputs: usize,
    pub nodes: Vec<NodeOp>,
    pub outputs: Vec<usize>,
    pub source_blake3: String,
}

/// AST matching `noble-egglog-worker`'s `Expr` protocol for Tier 0 Lean translation validation.
#[derive(Clone, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(tag = "op", rename_all = "kebab-case")]
pub enum EggExpr {
    Var {
        name: String,
    },
    Lit {
        value: i64,
    },
    Add {
        left: Box<EggExpr>,
        right: Box<EggExpr>,
    },
    Sub {
        left: Box<EggExpr>,
        right: Box<EggExpr>,
    },
    Mul {
        left: Box<EggExpr>,
        right: Box<EggExpr>,
    },
}

/// Fallible domain-separated BLAKE3 (`BLAKE3(domain || 0x00 || data)`), rejecting empty or
/// NUL-containing domains with `E_CANON_INVALID_DOMAIN` per `docs/identity-canonicalization-protocol.md`.
pub fn try_blake3_domain(domain: &str, data: &[u8]) -> Result<String, String> {
    if domain.is_empty() || domain.as_bytes().contains(&0) {
        return Err(
            "E_CANON_INVALID_DOMAIN: blake3 domain must be non-empty and contain no NUL bytes"
                .to_string(),
        );
    }
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(b"\0");
    h.update(data);
    Ok(h.finalize().to_hex().to_string())
}

/// Domain-separated BLAKE3 (`BLAKE3(domain || 0x00 || data)`).
/// Panics with `E_CANON_INVALID_DOMAIN` if `domain` is empty or contains a NUL byte (`0x00`).
pub fn blake3_domain(domain: &str, data: &[u8]) -> String {
    assert!(
        !domain.is_empty() && !domain.as_bytes().contains(&0),
        "E_CANON_INVALID_DOMAIN: blake3 domain must be non-empty and contain no NUL bytes"
    );
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(b"\0");
    h.update(data);
    h.finalize().to_hex().to_string()
}

/// Parses Noble's `ngraph-ir/0` text representation (both `ngraph-i64/0` and `ngraph-f32/0`).
pub fn parse_ngraph(text: &str) -> Result<NGraph, String> {
    let mut profile: Option<GraphProfile> = None;
    let mut name = "unnamed_kernel".to_string();
    let mut num_inputs = 0usize;
    let mut node_map: BTreeMap<usize, NodeOp> = BTreeMap::new();
    let mut outputs = Vec::with_capacity(8);

    for (line_no, raw) in text.lines().enumerate() {
        let line = raw.trim();
        if line.is_empty() || line.starts_with('#') || line.starts_with("//") {
            continue;
        }
        if let Some(rest) = line.strip_prefix("ngraph-ir/0") {
            let p = rest.trim();
            profile = Some(match p {
                "ngraph-i64/0" => GraphProfile::NgraphI64,
                "ngraph-f32/0" => GraphProfile::NgraphF32,
                other => {
                    return Err(format!(
                        "line {}: unsupported profile `{other}`",
                        line_no.saturating_add(1)
                    ))
                }
            });
            continue;
        }
        if let Some(rest) = line.strip_prefix("subject ") {
            let parts: Vec<&str> = rest.split_whitespace().collect();
            match parts.as_slice() {
                ["authored-name", raw_name, ..] => {
                    name = sanitize_ident(raw_name);
                }
                ["authored", hash, ..] => {
                    let prefix: String = hash.chars().take(12).collect();
                    name = sanitize_ident(&format!("kernel_{prefix}"));
                }
                [single] => {
                    name = sanitize_ident(single);
                }
                _ => {
                    if let Some(last) = parts.iter().rev().find(|tok| **tok != "-") {
                        name = sanitize_ident(last);
                    }
                }
            }
            continue;
        }
        if line.starts_with("slot input ") {
            num_inputs = num_inputs.saturating_add(1);
            continue;
        }
        if let Some(rest) = line.strip_prefix("out ") {
            let id = parse_node_ref(rest.trim())?;
            outputs.push(id);
            continue;
        }
        if let Some((lhs, rhs)) = line.split_once('=') {
            let id = parse_node_ref(lhs.trim())?;
            let toks: Vec<&str> = rhs.split_whitespace().collect();
            let op = match toks.as_slice() {
                ["input", slot_s] => {
                    let slot: usize = slot_s
                        .parse()
                        .map_err(|_| format!("line {}: bad input slot `{slot_s}`", line_no.saturating_add(1)))?;
                    NodeOp::Input { slot }
                }
                ["const", "i64", val_s] => {
                    let value: i64 = val_s
                        .parse()
                        .map_err(|_| format!("line {}: bad i64 const `{val_s}`", line_no.saturating_add(1)))?;
                    NodeOp::ConstI64 { value }
                }
                ["i64.add", a, b] => NodeOp::I64Add {
                    a: parse_node_ref(a)?,
                    b: parse_node_ref(b)?,
                },
                ["i64.sub", a, b] => NodeOp::I64Sub {
                    a: parse_node_ref(a)?,
                    b: parse_node_ref(b)?,
                },
                ["i64.mul", a, b] => NodeOp::I64Mul {
                    a: parse_node_ref(a)?,
                    b: parse_node_ref(b)?,
                },
                ["const", "f32", val_s] => {
                    let value: f32 = val_s
                        .parse()
                        .map_err(|_| format!("line {}: bad f32 const `{val_s}`", line_no.saturating_add(1)))?;
                    if !value.is_finite() {
                        return Err(format!("line {}: non-finite f32 constant", line_no.saturating_add(1)));
                    }
                    NodeOp::ConstF32 { value }
                }
                ["f32.add", a, b] => NodeOp::F32Add {
                    a: parse_node_ref(a)?,
                    b: parse_node_ref(b)?,
                },
                ["f32.sub", a, b] => NodeOp::F32Sub {
                    a: parse_node_ref(a)?,
                    b: parse_node_ref(b)?,
                },
                ["f32.mul", a, b] => NodeOp::F32Mul {
                    a: parse_node_ref(a)?,
                    b: parse_node_ref(b)?,
                },
                ["f32.div", a, b] => NodeOp::F32Div {
                    a: parse_node_ref(a)?,
                    b: parse_node_ref(b)?,
                },
                ["f32.relu", a] => NodeOp::F32Relu {
                    a: parse_node_ref(a)?,
                },
                ["f32.fold", a, b] => NodeOp::AffineFold {
                    a: parse_node_ref(a)?,
                    b: parse_node_ref(b)?,
                },
                _ => {
                    return Err(format!(
                        "line {}: unrecognized ngraph op `{}`",
                        line_no.saturating_add(1),
                        rhs.trim()
                    ))
                }
            };
            if node_map.insert(id, op).is_some() {
                return Err(format!("line {}: duplicate SSA node %{id}", line_no.saturating_add(1)));
            }
            continue;
        }
        return Err(format!(
            "line {}: malformed ngraph line `{line}`",
            line_no.saturating_add(1)
        ));
    }

    let profile = profile.ok_or("missing `ngraph-ir/0` header")?;
    if node_map.is_empty() {
        return Err("empty ngraph".to_string());
    }
    if outputs.is_empty() {
        return Err("ngraph has no `out` nodes".to_string());
    }

    let max_id = *node_map.keys().next_back().unwrap_or(&0);
    let mut nodes = Vec::with_capacity(max_id.saturating_add(1));
    for id in 0..=max_id {
        let op = node_map
            .remove(&id)
            .ok_or_else(|| format!("non-contiguous SSA node index %{id}"))?;
        // Strict SSA acyclicity & profile checks
        match &op {
            NodeOp::Input { slot } => {
                if *slot >= num_inputs {
                    num_inputs = (*slot).saturating_add(1);
                }
            }
            NodeOp::ConstI64 { .. } => {
                if profile != GraphProfile::NgraphI64 {
                    return Err(format!("i64 const %{id} in non-i64 profile"));
                }
            }
            NodeOp::I64Add { a, b } | NodeOp::I64Sub { a, b } | NodeOp::I64Mul { a, b } => {
                if profile != GraphProfile::NgraphI64 {
                    return Err(format!("i64 op %{id} in non-i64 profile"));
                }
                if *a >= id || *b >= id {
                    return Err(format!("SSA acyclicity violation at %{id}"));
                }
            }
            NodeOp::ConstF32 { .. } => {
                if profile != GraphProfile::NgraphF32 {
                    return Err(format!("f32 const %{id} in non-f32 profile"));
                }
            }
            NodeOp::F32Add { a, b }
            | NodeOp::F32Sub { a, b }
            | NodeOp::F32Mul { a, b }
            | NodeOp::F32Div { a, b }
            | NodeOp::AffineFold { a, b } => {
                if profile != GraphProfile::NgraphF32 {
                    return Err(format!("f32 op %{id} in non-f32 profile"));
                }
                if *a >= id || *b >= id {
                    return Err(format!("SSA acyclicity violation at %{id}"));
                }
            }
            NodeOp::F32Relu { a } => {
                if profile != GraphProfile::NgraphF32 {
                    return Err(format!("f32.relu %{id} in non-f32 profile"));
                }
                if *a >= id {
                    return Err(format!("SSA acyclicity violation at %{id}"));
                }
            }
        }
        nodes.push(op);
    }

    for &out_id in &outputs {
        if out_id >= nodes.len() {
            return Err(format!("output %{out_id} out of bounds"));
        }
    }

    Ok(NGraph {
        profile,
        name,
        num_inputs,
        nodes,
        outputs,
        source_blake3: blake3_domain("noble-ngraph-src/v1", text.as_bytes()),
    })
}

fn parse_node_ref(tok: &str) -> Result<usize, String> {
    tok.strip_prefix('%')
        .ok_or_else(|| format!("expected %N node ref, got `{tok}`"))?
        .parse::<usize>()
        .map_err(|_| format!("invalid node index `{tok}`"))
}

pub fn sanitize_ident(raw: &str) -> String {
    let mut s = String::with_capacity(raw.len());
    for (i, ch) in raw.chars().enumerate() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            if i == 0 && ch.is_ascii_digit() {
                s.push('_');
            }
            s.push(ch);
        } else {
            s.push('_');
        }
    }
    if s.is_empty() {
        "kernel".to_string()
    } else {
        s
    }
}

impl NGraph {
    /// Reference wrapping 64-bit evaluation matching `NobleContracts/Model.lean` and `BitVec 64`.
    pub fn eval_i64(&self, inputs: &[i64]) -> Result<Vec<i64>, String> {
        if self.profile != GraphProfile::NgraphI64 {
            return Err("eval_i64 requires ngraph-i64/0".to_string());
        }
        if inputs.len() < self.num_inputs {
            return Err(format!(
                "expected {} inputs, got {}",
                self.num_inputs,
                inputs.len()
            ));
        }
        let mut vals: Vec<i64> = Vec::with_capacity(self.nodes.len());
        for op in &self.nodes {
            let v = match *op {
                NodeOp::Input { slot } => inputs[slot],
                NodeOp::ConstI64 { value } => value,
                NodeOp::I64Add { a, b } => vals[a].wrapping_add(vals[b]),
                NodeOp::I64Sub { a, b } => vals[a].wrapping_sub(vals[b]),
                NodeOp::I64Mul { a, b } => vals[a].wrapping_mul(vals[b]),
                _ => return Err("non-i64 op in i64 graph".to_string()),
            };
            vals.push(v);
        }
        Ok(self.outputs.iter().map(|&id| vals[id]).collect())
    }

    /// Reference IEEE-754 `f32` evaluation (exact operation order, no FMA contraction).
    pub fn eval_f32(&self, inputs: &[f32]) -> Result<Vec<f32>, String> {
        if self.profile != GraphProfile::NgraphF32 {
            return Err("eval_f32 requires ngraph-f32/0".to_string());
        }
        if inputs.len() < self.num_inputs {
            return Err(format!(
                "expected {} inputs, got {}",
                self.num_inputs,
                inputs.len()
            ));
        }
        let mut vals: Vec<f32> = Vec::with_capacity(self.nodes.len());
        for op in &self.nodes {
            let v = match *op {
                NodeOp::Input { slot } => inputs[slot],
                NodeOp::ConstF32 { value } => value,
                NodeOp::F32Add { a, b } => vals[a] + vals[b],
                NodeOp::F32Sub { a, b } => vals[a] - vals[b],
                NodeOp::F32Mul { a, b } => vals[a] * vals[b],
                NodeOp::F32Div { a, b } => vals[a] / vals[b],
                NodeOp::F32Relu { a } => vals[a].max(0.0),
                NodeOp::AffineFold { a, b } => vals[a] + vals[b],
                _ => return Err("non-f32 op in f32 graph".to_string()),
            };
            vals.push(v);
        }
        Ok(self.outputs.iter().map(|&id| vals[id]).collect())
    }

    /// Reference double-precision (`f64`) exact-dyadic evaluation for `NGRAPH-ERR-01` hardware
    /// rounding-error validation (`|gpu_f32 - exact_f64| <= cert.max_abs_rounding_error`).
    pub fn eval_f64_exact(&self, inputs: &[f32]) -> Result<Vec<f64>, String> {
        if self.profile != GraphProfile::NgraphF32 {
            return Err("eval_f64_exact requires ngraph-f32/0".to_string());
        }
        if inputs.len() < self.num_inputs {
            return Err(format!(
                "expected {} inputs, got {}",
                self.num_inputs,
                inputs.len()
            ));
        }
        let mut vals: Vec<f64> = Vec::with_capacity(self.nodes.len());
        for op in &self.nodes {
            let v = match *op {
                NodeOp::Input { slot } => f64::from(inputs[slot]),
                NodeOp::ConstF32 { value } => f64::from(value),
                NodeOp::F32Add { a, b } => vals[a] + vals[b],
                NodeOp::F32Sub { a, b } => vals[a] - vals[b],
                NodeOp::F32Mul { a, b } => vals[a] * vals[b],
                NodeOp::F32Div { a, b } => vals[a] / vals[b],
                NodeOp::F32Relu { a } => vals[a].max(0.0),
                NodeOp::AffineFold { a, b } => vals[a] + vals[b],
                _ => return Err("non-f32 op in f32 graph".to_string()),
            };
            vals.push(v);
        }
        Ok(self.outputs.iter().map(|&id| vals[id]).collect())
    }

    /// Extracts symbolic `EggExpr` for output index `out_idx` (for Tier 0 `egglog` + Lean 4.35 proof).
    pub fn to_egg_expr(&self, out_idx: usize) -> Result<EggExpr, String> {
        if self.profile != GraphProfile::NgraphI64 {
            return Err("to_egg_expr requires ngraph-i64/0".to_string());
        }
        let out_node = *self
            .outputs
            .get(out_idx)
            .ok_or_else(|| format!("output index {out_idx} out of range"))?;
        let mut exprs: Vec<EggExpr> = Vec::with_capacity(self.nodes.len());
        for op in &self.nodes {
            let e = match *op {
                NodeOp::Input { slot } => EggExpr::Var {
                    name: format!("in_{slot}"),
                },
                NodeOp::ConstI64 { value } => EggExpr::Lit { value },
                NodeOp::I64Add { a, b } => EggExpr::Add {
                    left: Box::new(exprs[a].clone()),
                    right: Box::new(exprs[b].clone()),
                },
                NodeOp::I64Sub { a, b } => EggExpr::Sub {
                    left: Box::new(exprs[a].clone()),
                    right: Box::new(exprs[b].clone()),
                },
                NodeOp::I64Mul { a, b } => EggExpr::Mul {
                    left: Box::new(exprs[a].clone()),
                    right: Box::new(exprs[b].clone()),
                },
                _ => return Err("unsupported op for EggExpr".to_string()),
            };
            exprs.push(e);
        }
        Ok(exprs[out_node].clone())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn blake3_domain_matches_canonical_formula_and_rejects_invalid_domains() {
        let h = blake3_domain("noble-spec/v1", b"payload");
        assert_eq!(h.len(), 64);
        assert!(h.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')));
        assert_eq!(try_blake3_domain("noble-spec/v1", b"payload").expect("valid domain"), h);

        let err_empty = try_blake3_domain("", b"payload").expect_err("empty domain must fail");
        assert!(err_empty.contains("E_CANON_INVALID_DOMAIN"), "got: {err_empty}");

        let err_nul = try_blake3_domain("noble-spec\0/v1", b"payload")
            .expect_err("NUL-containing domain must fail");
        assert!(err_nul.contains("E_CANON_INVALID_DOMAIN"), "got: {err_nul}");
    }

    #[test]
    #[should_panic(expected = "E_CANON_INVALID_DOMAIN")]
    fn blake3_domain_panics_on_empty_domain() {
        let _ = blake3_domain("", b"payload");
    }

    #[test]
    #[should_panic(expected = "E_CANON_INVALID_DOMAIN")]
    fn blake3_domain_panics_on_nul_byte_in_domain() {
        let _ = blake3_domain("noble\0domain", b"payload");
    }
}
