use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use noble_ssa::ir::{blake3_domain, EggExpr, GraphProfile, NGraph, NodeOp};

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct CudaHipArtifacts {
    pub cuda_source: String,
    pub cuda_blake3: String,
    pub hip_source: String,
    pub hip_blake3: String,
    pub c11_diff_source: String,
    pub c11_diff_blake3: String,
}

fn emit_gpu_body(graph: &NGraph, is_hip: bool, is_host_c11: bool) -> String {
    let mut s = String::new();
    let prefix = if is_host_c11 {
        "static inline"
    } else {
        "__device__ __forceinline__"
    };
    let scalar_ty = match graph.profile {
        GraphProfile::NgraphI64 => "int64_t",
        GraphProfile::NgraphF32 => "float",
    };

    if is_host_c11 {
        s.push_str("#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n");
        s.push_str("#pragma STDC FP_CONTRACT OFF\n\n");
    } else if is_hip {
        s.push_str("#include <hip/hip_runtime.h>\n#include <stdint.h>\n");
        s.push_str("#pragma STDC FP_CONTRACT OFF\n\n");
    } else {
        s.push_str("#include <cuda_runtime.h>\n#include <stdint.h>\n");
        s.push_str("#pragma STDC FP_CONTRACT OFF\n\n");
    }

    // UB-free unsigned wrapping 64-bit arithmetic matching compiler-lab's C11/C++20 integer model
    s.push_str(&format!(
        "{prefix} int64_t noble_add_i64(int64_t a, int64_t b) {{ return (int64_t)((uint64_t)a + (uint64_t)b); }}\n"
    ));
    s.push_str(&format!(
        "{prefix} int64_t noble_sub_i64(int64_t a, int64_t b) {{ return (int64_t)((uint64_t)a - (uint64_t)b); }}\n"
    ));
    s.push_str(&format!(
        "{prefix} int64_t noble_mul_i64(int64_t a, int64_t b) {{ return (int64_t)((uint64_t)a * (uint64_t)b); }}\n\n"
    ));

    // Scalar kernel function (single output or out-params for multi-output)
    let mut params: Vec<String> = (0..graph.num_inputs)
        .map(|i| format!("{scalar_ty} in_{i}"))
        .collect();
    if graph.outputs.len() > 1 {
        for o in 0..graph.outputs.len() {
            params.push(format!("{scalar_ty}* out_{o}"));
        }
    }
    let ret_ty = if graph.outputs.len() == 1 {
        scalar_ty
    } else {
        "void"
    };
    s.push_str(&format!(
        "{prefix} {ret_ty} noble_scalar_{}({}) {{\n",
        graph.name,
        params.join(", ")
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
                s.push_str(&format!("  int64_t {v} = (int64_t){value}LL;\n"));
            }
            NodeOp::I64Add { a, b } => {
                s.push_str(&format!(
                    "  int64_t {v} = noble_add_i64({}, {});\n",
                    names[a], names[b]
                ));
            }
            NodeOp::I64Sub { a, b } => {
                s.push_str(&format!(
                    "  int64_t {v} = noble_sub_i64({}, {});\n",
                    names[a], names[b]
                ));
            }
            NodeOp::I64Mul { a, b } => {
                s.push_str(&format!(
                    "  int64_t {v} = noble_mul_i64({}, {});\n",
                    names[a], names[b]
                ));
            }
            NodeOp::ConstF32 { value } => {
                s.push_str(&format!("  float {v} = {value:.9e}f;\n"));
            }
            NodeOp::F32Add { a, b } => {
                let expr = if !is_host_c11 && !is_hip {
                    format!("__fadd_rn({}, {})", names[a], names[b])
                } else {
                    format!("({} + {})", names[a], names[b])
                };
                s.push_str(&format!("  float {v} = {expr};\n"));
            }
            NodeOp::F32Sub { a, b } => {
                let expr = if !is_host_c11 && !is_hip {
                    format!("__fsub_rn({}, {})", names[a], names[b])
                } else {
                    format!("({} - {})", names[a], names[b])
                };
                s.push_str(&format!("  float {v} = {expr};\n"));
            }
            NodeOp::F32Mul { a, b } => {
                let expr = if !is_host_c11 && !is_hip {
                    format!("__fmul_rn({}, {})", names[a], names[b])
                } else {
                    format!("({} * {})", names[a], names[b])
                };
                s.push_str(&format!("  float {v} = {expr};\n"));
            }
            NodeOp::F32Div { a, b } => {
                s.push_str(&format!("  float {v} = ({} / {});\n", names[a], names[b]));
            }
            NodeOp::F32Relu { a } => {
                s.push_str(&format!(
                    "  float {v} = ({0} > 0.0f) ? {0} : 0.0f;\n",
                    names[a]
                ));
            }
            NodeOp::AffineFold { a, b } => {
                s.push_str(&format!("  float {v} = ({} + {});\n", names[a], names[b]));
            }
        }
        names.push(v);
    }

    if graph.outputs.len() == 1 {
        s.push_str(&format!("  return {};\n", names[graph.outputs[0]]));
    } else {
        for (o, &id) in graph.outputs.iter().enumerate() {
            s.push_str(&format!("  *out_{o} = {};\n", names[id]));
        }
    }
    s.push_str("}\n\n");

    if !is_host_c11 {
        // GPU batch kernel using explicit 64-bit `int64_t` global index (never u32/i32 overflow!)
        let kprefix = if is_hip { "noble_hip" } else { "noble_cuda" };
        let mut kparams = Vec::new();
        for i in 0..graph.num_inputs {
            kparams.push(format!("const {scalar_ty}* __restrict__ in_{i}"));
        }
        for o in 0..graph.outputs.len() {
            kparams.push(format!("{scalar_ty}* __restrict__ out_{o}"));
        }
        kparams.push("int64_t batch_n".to_string());
        s.push_str(&format!(
            "extern \"C\" __global__ void {kprefix}_{}({}) {{\n",
            graph.name,
            kparams.join(", ")
        ));
        s.push_str(
            "  int64_t idx = (int64_t)blockIdx.x * (int64_t)blockDim.x + (int64_t)threadIdx.x;\n",
        );
        s.push_str("  if (idx >= batch_n) return;\n");
        let call_ins: Vec<String> = (0..graph.num_inputs)
            .map(|i| format!("in_{i}[idx]"))
            .collect();
        if graph.outputs.len() == 1 {
            s.push_str(&format!(
                "  out_0[idx] = noble_scalar_{}({});\n",
                graph.name,
                call_ins.join(", ")
            ));
        } else {
            let mut all_args = call_ins;
            for o in 0..graph.outputs.len() {
                all_args.push(format!("&out_{o}[idx]"));
            }
            s.push_str(&format!(
                "  noble_scalar_{}({});\n",
                graph.name,
                all_args.join(", ")
            ));
        }
        s.push_str("}\n");
    }

    s
}

/// Emits CUDA C++, HIP C++, and a standalone UB-free C11 `compiler-lab` differential harness
/// executable at `-O0` and `-O2` over stdin-fed 64-bit test vectors.
pub fn emit_cuda_hip_and_c11(graph: &NGraph) -> CudaHipArtifacts {
    let cuda_source = emit_gpu_body(graph, false, false);
    let hip_source = emit_gpu_body(graph, true, false);
    let mut c11 = emit_gpu_body(graph, false, true);

    if graph.profile == GraphProfile::NgraphI64 {
        // Append compiler-lab style 128-vector step-folding main() reading N vectors from stdin
        c11.push_str("int main(void) {\n");
        c11.push_str("  uint64_t checksum = 0xcbf29ce484222325ULL;\n");
        c11.push_str("  long long count = 0;\n");
        c11.push_str("  if (scanf(\"%lld\", &count) != 1) return 2;\n");
        c11.push_str("  for (long long row = 0; row < count; row++) {\n");
        for i in 0..graph.num_inputs {
            c11.push_str(&format!(
                "    long long raw_in_{i} = 0; if (scanf(\"%lld\", &raw_in_{i}) != 1) return 3;\n"
            ));
        }
        let call_args: Vec<String> = (0..graph.num_inputs)
            .map(|i| format!("(int64_t)raw_in_{i}"))
            .collect();
        if graph.outputs.len() == 1 {
            c11.push_str(&format!(
                "    int64_t r0 = noble_scalar_{}({});\n",
                graph.name,
                call_args.join(", ")
            ));
            c11.push_str("    checksum ^= (uint64_t)r0;\n");
            c11.push_str("    checksum *= 0x100000001b3ULL;\n");
        } else {
            let mut all_args = call_args;
            for o in 0..graph.outputs.len() {
                c11.push_str(&format!("    int64_t r{o} = 0;\n"));
                all_args.push(format!("&r{o}"));
            }
            c11.push_str(&format!(
                "    noble_scalar_{}({});\n",
                graph.name,
                all_args.join(", ")
            ));
            for o in 0..graph.outputs.len() {
                c11.push_str(&format!("    checksum ^= (uint64_t)r{o};\n"));
                c11.push_str("    checksum *= 0x100000001b3ULL;\n");
            }
        }
        c11.push_str("  }\n");
        c11.push_str("  printf(\"%llu\\n\", (unsigned long long)checksum);\n");
        c11.push_str("  return 0;\n}\n");
    }

    CudaHipArtifacts {
        cuda_blake3: blake3_domain("noble-cuda-artifact/v1", cuda_source.as_bytes()),
        cuda_source,
        hip_blake3: blake3_domain("noble-hip-artifact/v1", hip_source.as_bytes()),
        hip_source,
        c11_diff_blake3: blake3_domain("noble-c11-diff-artifact/v1", c11.as_bytes()),
        c11_diff_source: c11,
    }
}

/// Independent parser that lifts the *actually emitted* CUDA/HIP `noble_scalar_*` `int64_t` body
/// back into `EggExpr` for Tier 0 formal translation validation via `egglog` + Lean 4.35!
pub fn parse_cuda_hip_scalar_to_egg_expr(src: &str) -> Result<EggExpr, String> {
    let mut env: BTreeMap<String, EggExpr> = BTreeMap::new();
    let mut in_fn = false;

    for raw in src.lines() {
        let line = raw.trim();
        if line.contains("noble_scalar_") && line.ends_with('{') {
            in_fn = true;
            if let Some(open) = line.find('(') {
                if let Some(close) = line[open + 1..].find(')') {
                    let arg_str = &line[open + 1..open + 1 + close];
                    for part in arg_str.split(',') {
                        let toks: Vec<&str> = part.split_whitespace().collect();
                        if let Some(&var_name) = toks.last() {
                            if var_name.starts_with("in_") {
                                env.insert(
                                    var_name.to_string(),
                                    EggExpr::Var {
                                        name: var_name.to_string(),
                                    },
                                );
                            }
                        }
                    }
                }
            }
            continue;
        }
        if !in_fn {
            continue;
        }
        if line == "}" {
            break;
        }
        if let Some(rest) = line.strip_prefix("return ") {
            let var = rest.trim_end_matches(';').trim();
            return env
                .get(var)
                .cloned()
                .ok_or_else(|| format!("unknown CUDA/HIP return variable `{var}`"));
        }
        if let Some(rest) = line.strip_prefix("int64_t ") {
            let clean = rest.trim_end_matches(';');
            let (dst, rhs) = clean
                .split_once('=')
                .ok_or_else(|| format!("malformed CUDA/HIP stmt `{line}`"))?;
            let dst = dst.trim().to_string();
            let rhs = rhs.trim();
            if let Some(lit_s) = rhs.strip_prefix("(int64_t)") {
                let value: i64 = lit_s
                    .trim_end_matches("LL")
                    .trim()
                    .parse()
                    .map_err(|e| format!("bad CUDA/HIP i64 lit `{rhs}`: {e}"))?;
                env.insert(dst, EggExpr::Lit { value });
            } else if let Some(inner) = rhs
                .strip_prefix("noble_add_i64(")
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
                .strip_prefix("noble_sub_i64(")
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
                .strip_prefix("noble_mul_i64(")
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
            } else {
                return Err(format!("unsupported CUDA/HIP scalar op `{rhs}`"));
            }
        }
    }
    Err("no return statement found in CUDA/HIP scalar function".to_string())
}

fn lookup_pair(inner: &str, env: &BTreeMap<String, EggExpr>) -> Result<(EggExpr, EggExpr), String> {
    let (a_k, b_k) = inner
        .split_once(',')
        .ok_or("missing comma in CUDA/HIP call")?;
    let a = env
        .get(a_k.trim())
        .cloned()
        .ok_or_else(|| format!("unknown CUDA/HIP operand `{}`", a_k.trim()))?;
    let b = env
        .get(b_k.trim())
        .cloned()
        .ok_or_else(|| format!("unknown CUDA/HIP operand `{}`", b_k.trim()))?;
    Ok((a, b))
}
