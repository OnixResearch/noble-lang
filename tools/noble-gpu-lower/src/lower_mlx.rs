use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::ir::{blake3_domain, EggExpr, GraphProfile, NGraph, NodeOp};

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct MlxArtifacts {
    pub mlx_cpp_source: String,
    pub mlx_cpp_blake3: String,
    pub mlx_py_source: String,
    pub mlx_py_blake3: String,
}

/// Emits Apple Silicon MLX C++ (`mlx::core::array`) and MLX Python (`mlx.core as mx`) lazy
/// array-graph bindings preserving explicit `int64` / `float32` dtypes.
pub fn emit_mlx(graph: &NGraph) -> MlxArtifacts {
    let (cpp_dtype, py_dtype) = match graph.profile {
        GraphProfile::NgraphI64 => ("mx::int64", "mx.int64"),
        GraphProfile::NgraphF32 => ("mx::float32", "mx.float32"),
    };

    // 1. MLX C++
    let mut cpp = String::new();
    cpp.push_str(&format!(
        "// Noble ngraph-ir/0 -> Apple MLX C++ lowering (out-of-TCB, source_blake3={})\n",
        graph.source_blake3
    ));
    cpp.push_str("#include \"mlx/mlx.h\"\n#include <cstdint>\n#include <vector>\n\nnamespace mx = mlx::core;\n\n");
    let cpp_args: Vec<String> = (0..graph.num_inputs)
        .map(|i| format!("const mx::array& in_{i}"))
        .collect();
    cpp.push_str(&format!(
        "inline std::vector<mx::array> noble_mlx_{}({}) {{\n",
        graph.name,
        cpp_args.join(", ")
    ));
    let mut names = Vec::with_capacity(graph.nodes.len());
    for (id, op) in graph.nodes.iter().enumerate() {
        let v = format!("v{id}");
        match *op {
            NodeOp::Input { slot } => {
                names.push(format!("in_{slot}"));
                continue;
            }
            NodeOp::ConstI64 { value } => {
                cpp.push_str(&format!(
                    "  mx::array {v} = mx::array(static_cast<int64_t>({value}LL), {cpp_dtype});\n"
                ));
            }
            NodeOp::I64Add { a, b } | NodeOp::F32Add { a, b } | NodeOp::AffineFold { a, b } => {
                cpp.push_str(&format!(
                    "  mx::array {v} = mx::add({}, {});\n",
                    names[a], names[b]
                ));
            }
            NodeOp::I64Sub { a, b } | NodeOp::F32Sub { a, b } => {
                cpp.push_str(&format!(
                    "  mx::array {v} = mx::subtract({}, {});\n",
                    names[a], names[b]
                ));
            }
            NodeOp::I64Mul { a, b } | NodeOp::F32Mul { a, b } => {
                cpp.push_str(&format!(
                    "  mx::array {v} = mx::multiply({}, {});\n",
                    names[a], names[b]
                ));
            }
            NodeOp::ConstF32 { value } => {
                cpp.push_str(&format!(
                    "  mx::array {v} = mx::array(static_cast<float>({value:.9e}f), {cpp_dtype});\n"
                ));
            }
            NodeOp::F32Div { a, b } => {
                cpp.push_str(&format!(
                    "  mx::array {v} = mx::divide({}, {});\n",
                    names[a], names[b]
                ));
            }
            NodeOp::F32Relu { a } => {
                cpp.push_str(&format!(
                    "  mx::array {v} = mx::maximum({}, mx::array(0.0f, {cpp_dtype}));\n",
                    names[a]
                ));
            }
        }
        names.push(v);
    }
    let out_list: Vec<String> = graph.outputs.iter().map(|&id| names[id].clone()).collect();
    cpp.push_str(&format!("  return {{{}}};\n}}\n", out_list.join(", ")));

    // 2. MLX Python
    let mut py = String::new();
    py.push_str(&format!(
        "# Noble ngraph-ir/0 -> Apple MLX Python lowering (out-of-TCB, source_blake3={})\n",
        graph.source_blake3
    ));
    py.push_str("import mlx.core as mx\n\n");
    let py_args: Vec<String> = (0..graph.num_inputs).map(|i| format!("in_{i}")).collect();
    py.push_str(&format!(
        "def noble_mlx_{}({}):\n",
        graph.name,
        py_args.join(", ")
    ));
    let mut pnames = Vec::with_capacity(graph.nodes.len());
    for (id, op) in graph.nodes.iter().enumerate() {
        let v = format!("v{id}");
        match *op {
            NodeOp::Input { slot } => {
                pnames.push(format!("in_{slot}"));
                continue;
            }
            NodeOp::ConstI64 { value } => {
                py.push_str(&format!("    {v} = mx.array({value}, dtype={py_dtype})\n"));
            }
            NodeOp::I64Add { a, b } | NodeOp::F32Add { a, b } | NodeOp::AffineFold { a, b } => {
                py.push_str(&format!("    {v} = mx.add({}, {})\n", pnames[a], pnames[b]));
            }
            NodeOp::I64Sub { a, b } | NodeOp::F32Sub { a, b } => {
                py.push_str(&format!(
                    "    {v} = mx.subtract({}, {})\n",
                    pnames[a], pnames[b]
                ));
            }
            NodeOp::I64Mul { a, b } | NodeOp::F32Mul { a, b } => {
                py.push_str(&format!(
                    "    {v} = mx.multiply({}, {})\n",
                    pnames[a], pnames[b]
                ));
            }
            NodeOp::ConstF32 { value } => {
                py.push_str(&format!(
                    "    {v} = mx.array({value:.9e}, dtype={py_dtype})\n"
                ));
            }
            NodeOp::F32Div { a, b } => {
                py.push_str(&format!(
                    "    {v} = mx.divide({}, {})\n",
                    pnames[a], pnames[b]
                ));
            }
            NodeOp::F32Relu { a } => {
                py.push_str(&format!(
                    "    {v} = mx.maximum({}, mx.array(0.0, dtype={py_dtype}))\n",
                    pnames[a]
                ));
            }
        }
        pnames.push(v);
    }
    let py_outs: Vec<String> = graph.outputs.iter().map(|&id| pnames[id].clone()).collect();
    if py_outs.len() == 1 {
        py.push_str(&format!("    return {}\n", py_outs[0]));
    } else {
        py.push_str(&format!("    return ({})\n", py_outs.join(", ")));
    }

    MlxArtifacts {
        mlx_cpp_blake3: blake3_domain("noble-mlx-cpp-artifact/v1", cpp.as_bytes()),
        mlx_cpp_source: cpp,
        mlx_py_blake3: blake3_domain("noble-mlx-py-artifact/v1", py.as_bytes()),
        mlx_py_source: py,
    }
}

/// Independent parser lifting emitted MLX Python `mx.int64` graph back into `EggExpr`
/// for Tier 0 formal translation validation!
pub fn parse_mlx_py_to_egg_expr(py_src: &str) -> Result<EggExpr, String> {
    let mut env: BTreeMap<String, EggExpr> = BTreeMap::new();
    for raw in py_src.lines() {
        let line = raw.trim();
        if let Some(rest) = line.strip_prefix("def noble_mlx_") {
            if let Some(open) = rest.find('(') {
                if let Some(close) = rest[open + 1..].find(')') {
                    for arg in rest[open + 1..open + 1 + close].split(',') {
                        let a = arg.trim();
                        if !a.is_empty() {
                            env.insert(
                                a.to_string(),
                                EggExpr::Var {
                                    name: a.to_string(),
                                },
                            );
                        }
                    }
                }
            }
            continue;
        }
        if let Some(ret) = line.strip_prefix("return ") {
            let k = ret.trim();
            return env
                .get(k)
                .cloned()
                .ok_or_else(|| format!("unknown MLX return `{k}`"));
        }
        if let Some((lhs, rhs)) = line.split_once('=') {
            let dst = lhs.trim().to_string();
            let rhs = rhs.trim();
            if let Some(inner) = rhs
                .strip_prefix("mx.array(")
                .and_then(|s| s.strip_suffix(')'))
            {
                let (val_s, dtype_s) = inner.split_once(',').ok_or("malformed mx.array")?;
                if !dtype_s.contains("mx.int64") {
                    return Err("parse_mlx_py_to_egg_expr supports mx.int64 only".to_string());
                }
                let value: i64 = val_s
                    .trim()
                    .parse()
                    .map_err(|e| format!("bad MLX int64 literal: {e}"))?;
                env.insert(dst, EggExpr::Lit { value });
            } else if let Some(inner) = rhs
                .strip_prefix("mx.add(")
                .and_then(|s| s.strip_suffix(')'))
            {
                let (a, b) = lookup_pair(inner, &env)?;
                env.insert(
                    dst,
                    EggExpr::Add {
                        left: Box::new(a),
                        right: Box::new(b),
                    },
                );
            } else if let Some(inner) = rhs
                .strip_prefix("mx.subtract(")
                .and_then(|s| s.strip_suffix(')'))
            {
                let (a, b) = lookup_pair(inner, &env)?;
                env.insert(
                    dst,
                    EggExpr::Sub {
                        left: Box::new(a),
                        right: Box::new(b),
                    },
                );
            } else if let Some(inner) = rhs
                .strip_prefix("mx.multiply(")
                .and_then(|s| s.strip_suffix(')'))
            {
                let (a, b) = lookup_pair(inner, &env)?;
                env.insert(
                    dst,
                    EggExpr::Mul {
                        left: Box::new(a),
                        right: Box::new(b),
                    },
                );
            }
        }
    }
    Err("no return found in MLX Python kernel".to_string())
}

fn lookup_pair(inner: &str, env: &BTreeMap<String, EggExpr>) -> Result<(EggExpr, EggExpr), String> {
    let (a_k, b_k) = inner.split_once(',').ok_or("missing comma in MLX call")?;
    let a = env
        .get(a_k.trim())
        .cloned()
        .ok_or_else(|| format!("unknown MLX operand `{}`", a_k.trim()))?;
    let b = env
        .get(b_k.trim())
        .cloned()
        .ok_or_else(|| format!("unknown MLX operand `{}`", b_k.trim()))?;
    Ok((a, b))
}
