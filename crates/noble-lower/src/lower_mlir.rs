use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use noble_ssa::ir::{blake3_domain, EggExpr, GraphProfile, NGraph, NodeOp};

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct MlirArtifact {
    pub dialect_profile: String,
    pub mlir_source: String,
    pub scalar_mlir_source: String,
    pub artifact_blake3: String,
}

/// Lowers a verified `ngraph-ir/0` DAG into canonical MLIR (`func` + `arith` + `memref`/`scf`
/// batch wrapper using explicit `index`/`i64` addressing — zero `i32` state-offset truncation).
pub fn emit_mlir(graph: &NGraph) -> Result<MlirArtifact, String> {
    let scalar_ty = match graph.profile {
        GraphProfile::NgraphI64 => "i64",
        GraphProfile::NgraphF32 => "f32",
    };
    let mut s = String::new();
    s.push_str(&format!(
        "// Noble ngraph-ir/0 -> MLIR lowering (out-of-TCB, source_blake3={})\n",
        graph.source_blake3
    ));
    s.push_str("module {\n");

    // 1. Pure scalar kernel `func.func @<name>_scalar(...) -> (...)`
    let args: Vec<String> = (0..graph.num_inputs)
        .map(|i| format!("%in_{i}: {scalar_ty}"))
        .collect();
    let rets: Vec<&str> = vec![scalar_ty; graph.outputs.len()];
    let ret_sig = if rets.len() == 1 {
        rets[0].to_string()
    } else {
        format!("({})", rets.join(", "))
    };
    s.push_str(&format!(
        "  func.func @{}_scalar({}) -> {} {{\n",
        graph.name,
        args.join(", "),
        ret_sig
    ));

    let mut ssa_names: Vec<String> = Vec::with_capacity(graph.nodes.len());
    for (id, op) in graph.nodes.iter().enumerate() {
        let name = format!("%v{id}");
        match *op {
            NodeOp::Input { slot } => {
                // Bind directly to argument name for clean SSA
                ssa_names.push(format!("%in_{slot}"));
                continue;
            }
            NodeOp::ConstI64 { value } => {
                s.push_str(&format!("    {name} = arith.constant {value} : i64\n"));
            }
            NodeOp::I64Add { a, b } => {
                s.push_str(&format!(
                    "    {name} = arith.addi {}, {} : i64\n",
                    ssa_names[a], ssa_names[b]
                ));
            }
            NodeOp::I64Sub { a, b } => {
                s.push_str(&format!(
                    "    {name} = arith.subi {}, {} : i64\n",
                    ssa_names[a], ssa_names[b]
                ));
            }
            NodeOp::I64Mul { a, b } => {
                s.push_str(&format!(
                    "    {name} = arith.muli {}, {} : i64\n",
                    ssa_names[a], ssa_names[b]
                ));
            }
            NodeOp::ConstF32 { value } => {
                s.push_str(&format!("    {name} = arith.constant {value:.9e} : f32\n"));
            }
            NodeOp::F32Add { a, b } => {
                s.push_str(&format!(
                    "    {name} = arith.addf {}, {} : f32\n",
                    ssa_names[a], ssa_names[b]
                ));
            }
            NodeOp::F32Sub { a, b } => {
                s.push_str(&format!(
                    "    {name} = arith.subf {}, {} : f32\n",
                    ssa_names[a], ssa_names[b]
                ));
            }
            NodeOp::F32Mul { a, b } => {
                s.push_str(&format!(
                    "    {name} = arith.mulf {}, {} : f32\n",
                    ssa_names[a], ssa_names[b]
                ));
            }
            NodeOp::F32Div { a, b } => {
                s.push_str(&format!(
                    "    {name} = arith.divf {}, {} : f32\n",
                    ssa_names[a], ssa_names[b]
                ));
            }
            NodeOp::F32Relu { a } => {
                s.push_str(&format!("    %z{id} = arith.constant 0.0 : f32\n"));
                s.push_str(&format!(
                    "    {name} = arith.maximumf {}, %z{id} : f32\n",
                    ssa_names[a]
                ));
            }
            NodeOp::AffineFold { a, b } => {
                s.push_str(&format!(
                    "    {name} = arith.addf {}, {} : f32 // affine-fold\n",
                    ssa_names[a], ssa_names[b]
                ));
            }
        }
        ssa_names.push(name);
    }

    let out_names: Vec<String> = graph
        .outputs
        .iter()
        .map(|&id| ssa_names[id].clone())
        .collect();
    s.push_str(&format!(
        "    func.return {} : {}\n",
        out_names.join(", "),
        rets.join(", ")
    ));
    s.push_str("  }\n");
    let scalar_mlir_source = format!("{s}}}\n");
    s.push('\n');

    // 2. Batch memref/scf wrapper ready for `mlir-opt` -> LLVM / NVVM (CUDA) / ROCDL (HIP)
    let mut batch_args = Vec::new();
    for i in 0..graph.num_inputs {
        batch_args.push(format!("%buf_in_{i}: memref<?x{scalar_ty}>"));
    }
    for o in 0..graph.outputs.len() {
        batch_args.push(format!("%buf_out_{o}: memref<?x{scalar_ty}>"));
    }
    batch_args.push("%batch_n: index".to_string());
    s.push_str(&format!(
        "  func.func @{}_batch({}) {{\n",
        graph.name,
        batch_args.join(", ")
    ));
    s.push_str("    %c0 = arith.constant 0 : index\n");
    s.push_str("    %c1 = arith.constant 1 : index\n");
    s.push_str("    scf.for %idx = %c0 to %batch_n step %c1 {\n");
    let mut call_args = Vec::new();
    for i in 0..graph.num_inputs {
        s.push_str(&format!(
            "      %x{i} = memref.load %buf_in_{i}[%idx] : memref<?x{scalar_ty}>\n"
        ));
        call_args.push(format!("%x{i}"));
    }
    let call_res: Vec<String> = (0..graph.outputs.len()).map(|o| format!("%r{o}")).collect();
    let in_tys: Vec<&str> = vec![scalar_ty; graph.num_inputs];
    s.push_str(&format!(
        "      {} = func.call @{}_scalar({}) : ({}) -> {}\n",
        call_res.join(", "),
        graph.name,
        call_args.join(", "),
        in_tys.join(", "),
        ret_sig
    ));
    for (o, r) in call_res.iter().enumerate() {
        s.push_str(&format!(
            "      memref.store {r}, %buf_out_{o}[%idx] : memref<?x{scalar_ty}>\n"
        ));
    }
    s.push_str("    }\n");
    s.push_str("    func.return\n");
    s.push_str("  }\n");
    s.push_str("}\n");

    Ok(MlirArtifact {
        dialect_profile: "mlir-arith-scf-memref/v1".to_string(),
        artifact_blake3: blake3_domain("noble-mlir-artifact/v1", s.as_bytes()),
        mlir_source: s,
        scalar_mlir_source,
    })
}

/// Independent parser that lifts the *actually emitted* MLIR `@*_scalar` `arith` SSA body
/// back into `EggExpr` for Tier 0 formal translation validation in `egglog` + Lean 4.35!
pub fn parse_mlir_scalar_to_egg_expr(mlir_src: &str, out_idx: usize) -> Result<EggExpr, String> {
    let mut env: BTreeMap<String, EggExpr> = BTreeMap::new();
    let mut in_scalar = false;
    let mut ret_exprs: Option<Vec<EggExpr>> = None;

    for raw in mlir_src.lines() {
        let line = raw.trim();
        if line.starts_with("func.func @") && line.contains("_scalar(") {
            in_scalar = true;
            if let Some(open) = line.find('(') {
                if let Some(close) = line[open + 1..].find(')') {
                    let arg_str = &line[open + 1..open + 1 + close];
                    for part in arg_str.split(',') {
                        let p = part.trim();
                        if let Some((var_tok, _ty)) = p.split_once(':') {
                            let v = var_tok.trim();
                            let clean = v.strip_prefix('%').unwrap_or(v).to_string();
                            env.insert(v.to_string(), EggExpr::Var { name: clean });
                        }
                    }
                }
            }
            continue;
        }
        if !in_scalar {
            continue;
        }
        if line == "}" {
            break;
        }
        if let Some(rest) = line.strip_prefix("func.return ") {
            let (vals_part, _) = rest
                .split_once(':')
                .ok_or("malformed func.return in MLIR")?;
            let mut outs = Vec::new();
            for tok in vals_part.split(',') {
                let k = tok.trim();
                let e = env
                    .get(k)
                    .cloned()
                    .ok_or_else(|| format!("undefined MLIR return SSA value `{k}`"))?;
                outs.push(e);
            }
            ret_exprs = Some(outs);
            continue;
        }
        if let Some((lhs, rhs)) = line.split_once('=') {
            let dst = lhs.trim().to_string();
            let rhs = rhs.trim();
            if let Some(rest) = rhs.strip_prefix("arith.constant ") {
                let (val_s, ty_s) = rest.split_once(':').ok_or("malformed arith.constant")?;
                if ty_s.trim() != "i64" {
                    return Err("parse_mlir_scalar_to_egg_expr supports i64 only".to_string());
                }
                let value: i64 = val_s
                    .trim()
                    .parse()
                    .map_err(|e| format!("bad MLIR i64 constant: {e}"))?;
                env.insert(dst, EggExpr::Lit { value });
            } else if let Some(rest) = rhs.strip_prefix("arith.addi ") {
                let (a, b) = parse_mlir_binop(rest, &env)?;
                env.insert(
                    dst,
                    EggExpr::Add {
                        left: Box::new(a),
                        right: Box::new(b),
                    },
                );
            } else if let Some(rest) = rhs.strip_prefix("arith.subi ") {
                let (a, b) = parse_mlir_binop(rest, &env)?;
                env.insert(
                    dst,
                    EggExpr::Sub {
                        left: Box::new(a),
                        right: Box::new(b),
                    },
                );
            } else if let Some(rest) = rhs.strip_prefix("arith.muli ") {
                let (a, b) = parse_mlir_binop(rest, &env)?;
                env.insert(
                    dst,
                    EggExpr::Mul {
                        left: Box::new(a),
                        right: Box::new(b),
                    },
                );
            } else {
                return Err(format!(
                    "unsupported MLIR op for i64 translation validation: `{rhs}`"
                ));
            }
        }
    }

    let outs = ret_exprs.ok_or("no func.return found in MLIR scalar function")?;
    outs.get(out_idx)
        .cloned()
        .ok_or_else(|| format!("MLIR output index {out_idx} out of range"))
}

fn parse_mlir_binop(
    rest: &str,
    env: &BTreeMap<String, EggExpr>,
) -> Result<(EggExpr, EggExpr), String> {
    let (ops_s, ty_s) = rest.split_once(':').ok_or("malformed MLIR binop")?;
    if ty_s.trim() != "i64" {
        return Err("non-i64 MLIR binop".to_string());
    }
    let (a_tok, b_tok) = ops_s.split_once(',').ok_or("missing comma in MLIR binop")?;
    let a = env
        .get(a_tok.trim())
        .cloned()
        .ok_or_else(|| format!("unknown MLIR operand `{}`", a_tok.trim()))?;
    let b = env
        .get(b_tok.trim())
        .cloned()
        .ok_or_else(|| format!("unknown MLIR operand `{}`", b_tok.trim()))?;
    Ok((a, b))
}
