use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use noble_ssa::ir::{blake3_domain, EggExpr, GraphProfile, NGraph, NodeOp};

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct MlxArtifacts {
    pub mlx_cpp_source: String,
    pub mlx_cpp_blake3: String,
    pub mlx_py_source: String,
    pub mlx_py_blake3: String,
    pub mlx_metal_kernel_source: String,
    pub mlx_metal_kernel_blake3: String,
    pub mlx_cpp_driver_source: String,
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

    // 3. Fused Apple Metal Shading Language (MSL) kernel body for `mx.fast.metal_kernel`
    let msl = emit_mlx_metal_kernel(graph);

    // 4. Standalone C++20 driver linking against `libmlx.dylib` on Apple Silicon
    let cpp_driver = emit_mlx_cpp_driver(graph, &cpp);

    MlxArtifacts {
        mlx_cpp_blake3: blake3_domain("noble-mlx-cpp-artifact/v1", cpp.as_bytes()),
        mlx_cpp_source: cpp,
        mlx_py_blake3: blake3_domain("noble-mlx-py-artifact/v1", py.as_bytes()),
        mlx_py_source: py,
        mlx_metal_kernel_blake3: blake3_domain("noble-mlx-metal-artifact/v1", msl.as_bytes()),
        mlx_metal_kernel_source: msl,
        mlx_cpp_driver_source: cpp_driver,
    }
}

fn emit_mlx_metal_kernel(graph: &NGraph) -> String {
    let mut s = String::new();
    s.push_str(&format!(
        "// Noble ngraph-ir/0 -> Apple Metal Shading Language (mx.fast.metal_kernel, source_blake3={})\n",
        graph.source_blake3
    ));
    s.push_str("uint idx = thread_position_in_grid.x;\n");
    s.push_str("if (idx >= (uint)in_0_shape[0]) return;\n");

    let mut names = Vec::with_capacity(graph.nodes.len());
    for (id, op) in graph.nodes.iter().enumerate() {
        let v = format!("v{id}");
        match (graph.profile, op) {
            (GraphProfile::NgraphI64, &NodeOp::Input { slot }) => {
                s.push_str(&format!("ulong {v} = (ulong)in_{slot}[idx];\n"));
            }
            (GraphProfile::NgraphI64, &NodeOp::ConstI64 { value }) => {
                s.push_str(&format!("ulong {v} = (ulong)({value}LL);\n"));
            }
            (GraphProfile::NgraphI64, &NodeOp::I64Add { a, b }) => {
                s.push_str(&format!("ulong {v} = {} + {};\n", names[a], names[b]));
            }
            (GraphProfile::NgraphI64, &NodeOp::I64Sub { a, b }) => {
                s.push_str(&format!("ulong {v} = {} - {};\n", names[a], names[b]));
            }
            (GraphProfile::NgraphI64, &NodeOp::I64Mul { a, b }) => {
                s.push_str(&format!("ulong {v} = {} * {};\n", names[a], names[b]));
            }
            (GraphProfile::NgraphF32, &NodeOp::Input { slot }) => {
                s.push_str(&format!("float {v} = in_{slot}[idx];\n"));
            }
            (GraphProfile::NgraphF32, &NodeOp::ConstF32 { value }) => {
                s.push_str(&format!("float {v} = {value:.9e}f;\n"));
            }
            (GraphProfile::NgraphF32, &NodeOp::F32Add { a, b })
            | (GraphProfile::NgraphF32, &NodeOp::AffineFold { a, b }) => {
                s.push_str(&format!("float {v} = {} + {};\n", names[a], names[b]));
            }
            (GraphProfile::NgraphF32, &NodeOp::F32Sub { a, b }) => {
                s.push_str(&format!("float {v} = {} - {};\n", names[a], names[b]));
            }
            (GraphProfile::NgraphF32, &NodeOp::F32Mul { a, b }) => {
                s.push_str(&format!("float {v} = {} * {};\n", names[a], names[b]));
            }
            (GraphProfile::NgraphF32, &NodeOp::F32Div { a, b }) => {
                s.push_str(&format!("float {v} = {} / {};\n", names[a], names[b]));
            }
            (GraphProfile::NgraphF32, &NodeOp::F32Relu { a }) => {
                s.push_str(&format!(
                    "float {v} = {} > 0.0f ? {} : 0.0f;\n",
                    names[a], names[a]
                ));
            }
            _ => {
                s.push_str(&format!("ulong {v} = 0UL;\n"));
            }
        }
        names.push(v);
    }

    for (out_idx, &id) in graph.outputs.iter().enumerate() {
        match graph.profile {
            GraphProfile::NgraphI64 => {
                s.push_str(&format!("out_{out_idx}[idx] = (long){};\n", names[id]));
            }
            GraphProfile::NgraphF32 => {
                s.push_str(&format!("out_{out_idx}[idx] = {};\n", names[id]));
            }
        }
    }
    s
}

fn emit_mlx_cpp_driver(graph: &NGraph, mlx_cpp_source: &str) -> String {
    let k = graph.num_inputs;
    let is_f32 = graph.profile == GraphProfile::NgraphF32;
    let elem_cpp = if is_f32 { "float" } else { "int64_t" };
    let dtype_cpp = if is_f32 { "mx::float32" } else { "mx::int64" };
    let call_args: Vec<String> = (0..k).map(|i| format!("in_arr[{i}]")).collect();

    let mut s = String::new();
    s.push_str(mlx_cpp_source);
    s.push_str(
        r#"
#include <chrono>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <sstream>

int main() {
  long long n_ll = 0;
  if (std::scanf("%lld", &n_ll) != 1 || n_ll <= 0) return 2;
  int n = static_cast<int>(n_ll);
"#,
    );
    s.push_str(&format!(
        "  std::vector<std::vector<{elem_cpp}>> cols({k}, std::vector<{elem_cpp}>(n));\n"
    ));
    s.push_str("  for (int row = 0; row < n; ++row) {\n");
    if is_f32 {
        s.push_str(&format!(
            "    for (int i = 0; i < {k}; ++i) {{ unsigned int bits = 0; if (std::scanf(\"%u\", &bits) != 1) return 3; float fv = 0.0f; std::memcpy(&fv, &bits, sizeof(float)); cols[i][row] = fv; }}\n"
        ));
    } else {
        s.push_str(&format!(
            "    for (int i = 0; i < {k}; ++i) {{ long long v = 0; if (std::scanf(\"%lld\", &v) != 1) return 3; cols[i][row] = static_cast<int64_t>(v); }}\n"
        ));
    }
    s.push_str("  }\n");
    s.push_str("  std::vector<mx::array> in_arr;\n");
    s.push_str(&format!("  in_arr.reserve({k});\n"));
    s.push_str(&format!(
        "  for (int i = 0; i < {k}; ++i) in_arr.emplace_back(cols[i].data(), mx::Shape{{n}}, {dtype_cpp});\n"
    ));
    s.push_str("  auto t0 = std::chrono::steady_clock::now();\n");
    s.push_str(&format!(
        "  auto outs = noble_mlx_{}({});\n",
        graph.name,
        call_args.join(", ")
    ));
    s.push_str(
        r#"  mx::eval(outs[0]);
  auto elapsed_us = std::chrono::duration_cast<std::chrono::microseconds>(
                        std::chrono::steady_clock::now() - t0)
                        .count();
  std::ostringstream dev_ss;
  dev_ss << mx::default_device();
  uint64_t checksum = 0xcbf29ce484222325ULL;
"#,
    );
    if is_f32 {
        s.push_str(
            r#"  const float* p = outs[0].data<float>();
  for (int row = 0; row < n; ++row) {
    uint32_t bits = 0;
    if (p[row] != 0.0f) std::memcpy(&bits, &p[row], sizeof(uint32_t));
    checksum ^= static_cast<uint64_t>(bits);
    checksum *= 0x100000001b3ULL;
  }
  std::printf("{\"device\":\"%s\",\"vectors\":%d,\"checksum_str\":\"%llu\",\"kernel_us\":%lld,\"outputs_u32_bits\":[",
              dev_ss.str().c_str(), n, static_cast<unsigned long long>(checksum), static_cast<long long>(elapsed_us));
  for (int row = 0; row < n; ++row) {
    uint32_t bits = 0;
    if (p[row] != 0.0f) std::memcpy(&bits, &p[row], sizeof(uint32_t));
    std::printf("%s%u", row == 0 ? "" : ",", bits);
  }
  std::printf("]}\n");
  return 0;
}
"#,
        );
    } else {
        s.push_str(
            r#"  const int64_t* p = outs[0].data<int64_t>();
  for (int row = 0; row < n; ++row) {
    checksum ^= static_cast<uint64_t>(p[row]);
    checksum *= 0x100000001b3ULL;
  }
  std::printf("{\"device\":\"%s\",\"vectors\":%d,\"checksum_str\":\"%llu\",\"kernel_us\":%lld}\n",
              dev_ss.str().c_str(), n, static_cast<unsigned long long>(checksum), static_cast<long long>(elapsed_us));
  return 0;
}
"#,
        );
    }
    s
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

/// Independent parser lifting emitted Apple Metal Shading Language (MSL) `ulong` kernel
/// (`mx.fast.metal_kernel` source) back into `EggExpr` for Tier 0 Lean 4.35 translation validation!
pub fn parse_mlx_metal_to_egg_expr(msl_src: &str) -> Result<EggExpr, String> {
    let mut env: BTreeMap<String, EggExpr> = BTreeMap::new();
    for raw in msl_src.lines() {
        let line = raw.trim();
        if line.is_empty()
            || line.starts_with("//")
            || line.starts_with("uint ")
            || line.starts_with("if ")
        {
            continue;
        }
        if let Some(rest) = line.strip_prefix("out_0[idx] = (long)") {
            let var = rest.trim_end_matches(';').trim();
            return env
                .get(var)
                .cloned()
                .ok_or_else(|| format!("unknown Metal output `{var}`"));
        }
        if let Some(rest) = line.strip_prefix("ulong ") {
            let (lhs, rhs) = rest
                .trim_end_matches(';')
                .split_once('=')
                .ok_or("malformed Metal ulong assignment")?;
            let dst = lhs.trim().to_string();
            let rhs = rhs.trim();
            if let Some(slot_s) = rhs
                .strip_prefix("(ulong)in_")
                .and_then(|s| s.strip_suffix("[idx]"))
            {
                env.insert(
                    dst,
                    EggExpr::Var {
                        name: format!("in_{slot_s}"),
                    },
                );
            } else if let Some(lit_s) = rhs
                .strip_prefix("(ulong)(")
                .and_then(|s| s.strip_suffix("LL)"))
            {
                let value: i64 = lit_s
                    .trim()
                    .parse()
                    .map_err(|e| format!("bad Metal i64 literal `{lit_s}`: {e}"))?;
                env.insert(dst, EggExpr::Lit { value });
            } else {
                let toks: Vec<&str> = rhs.split_whitespace().collect();
                if toks.len() == 3 {
                    let a = env
                        .get(toks[0])
                        .cloned()
                        .ok_or_else(|| format!("unknown Metal lhs `{}`", toks[0]))?;
                    let b = env
                        .get(toks[2])
                        .cloned()
                        .ok_or_else(|| format!("unknown Metal rhs `{}`", toks[2]))?;
                    let expr = match toks[1] {
                        "+" => EggExpr::Add {
                            left: Box::new(a),
                            right: Box::new(b),
                        },
                        "-" => EggExpr::Sub {
                            left: Box::new(a),
                            right: Box::new(b),
                        },
                        "*" => EggExpr::Mul {
                            left: Box::new(a),
                            right: Box::new(b),
                        },
                        other => return Err(format!("unsupported Metal op `{other}`")),
                    };
                    env.insert(dst, expr);
                }
            }
        }
    }
    Err("no out_0[idx] store found in Metal MSL kernel".to_string())
}
