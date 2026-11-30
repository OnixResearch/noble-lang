#![forbid(unsafe_code)]

use std::io::Read as _;
use std::time::Instant;

use noble_stepper::eval_pool::StatelessEvalPool;
use noble_stepper::rwkv_plane::{
    make_wave_s2_state_desc, verify_linear_cuda_plan, ControlOp, DType, IndexWidth, RwkvModelPlan,
    TensorDesc,
};
use noble_stepper::stepper::{
    BatchStepper, CustomWord, PrefixStepper, SsaBatchStepper, SsaPrefixStepper, SsaSlotTy, StackTy,
};
use serde::Deserialize;

#[derive(Deserialize)]
#[serde(tag = "mode", rename_all = "kebab-case")]
enum StepperRequest {
    Bench2048 {
        #[serde(default = "default_batch")]
        batch_size: usize,
        #[serde(default = "default_steps")]
        steps: usize,
    },
    MaskBatch {
        initial_in: Vec<StackTy>,
        target_out: Vec<StackTy>,
        #[serde(default)]
        custom_words: Vec<CustomWord>,
        #[serde(default)]
        allow_effects: bool,
        prefixes: Vec<Vec<String>>,
        vocab: Vec<String>,
    },
    EvalBatch {
        programs: Vec<Vec<String>>,
        vectors: Vec<Vec<i64>>,
        #[serde(default = "default_depth")]
        max_depth: usize,
        #[serde(default = "default_eval_steps")]
        max_steps: usize,
    },
    VerifyTensor {
        desc: TensorDesc,
        index_width: IndexWidth,
    },
    VerifyCudaPlan {
        ops: Vec<ControlOp>,
        index_width: IndexWidth,
    },
    RwkvSurgery {
        #[serde(default = "default_layers")]
        base_layers: usize,
        #[serde(default = "default_extra")]
        extra_layers: usize,
        #[serde(default = "default_batch_u64")]
        batch_size: u64,
        #[serde(default = "default_dim")]
        dim: usize,
        probes: Vec<Vec<i64>>,
    },
    MaskSsaBatch {
        params: Vec<(String, SsaSlotTy)>,
        return_ty: SsaSlotTy,
        prefixes: Vec<Vec<String>>,
        vocab: Vec<String>,
        #[serde(default = "default_ssa_steps")]
        max_steps: usize,
        #[serde(default)]
        iterate_idx: Option<String>,
        #[serde(default)]
        force_ret_before_budget: bool,
    },
    BenchSsa2048 {
        #[serde(default = "default_batch")]
        batch_size: usize,
    },
}

const fn default_ssa_steps() -> usize {
    128
}

const fn default_batch() -> usize {
    2048
}
const fn default_batch_u64() -> u64 {
    2048
}
const fn default_steps() -> usize {
    8
}
const fn default_depth() -> usize {
    32
}
const fn default_eval_steps() -> usize {
    256
}
const fn default_layers() -> usize {
    24
}
const fn default_extra() -> usize {
    2
}
const fn default_dim() -> usize {
    8
}

fn dispatch(req: StepperRequest) -> Result<serde_json::Value, String> {
    match req {
        StepperRequest::Bench2048 { batch_size, steps } => {
            let vocab: Vec<String> = vec![
                "0", "1", "2", "5", "26", "256", "dup", "drop", "swap", "over", "rot", "+", "-",
                "*", "=", "<", "<=", "and", "not", "pair", "unpair", "<EOS>",
            ]
            .into_iter()
            .map(String::from)
            .collect();
            let mut batch = BatchStepper::uniform(
                batch_size,
                vec![StackTy::I64, StackTy::I64],
                vec![StackTy::I64],
                32,
                steps + 4,
                false,
            );
            let t0 = Instant::now();
            let mut total_masks = 0usize;
            let script = ["dup", "+", "swap", "*", "1", "+", "0", "+"];
            for s in 0..steps {
                let masks = batch.mask_batch_bits(&vocab);
                total_masks += masks.len();
                let tok = script[s % script.len()].to_string();
                let toks = vec![tok; batch_size];
                let step_res = batch.step_batch(&toks)?;
                if step_res.iter().any(Result::is_err) {
                    return Err(format!("unexpected step failure at step {s}"));
                }
            }
            let final_masks = batch.mask_batch(&vocab);
            total_masks += final_masks.len();
            let elapsed_us = t0.elapsed().as_micros() as u64;
            let eos_legal_count = final_masks
                .iter()
                .filter(|m| *m.last().unwrap_or(&false))
                .count();
            let masks_per_sec = if elapsed_us > 0 {
                (total_masks as u128 * 1_000_000) / elapsed_us as u128
            } else {
                total_masks as u128 * 1_000_000
            };
            Ok(serde_json::json!({
                "status": "ok",
                "batch_size": batch_size,
                "steps": steps,
                "vocab_size": vocab.len(),
                "total_agent_masks": total_masks,
                "elapsed_us": elapsed_us,
                "agent_masks_per_sec": masks_per_sec,
                "eos_legal_count": eos_legal_count,
                "wave_s2_state_bytes": make_wave_s2_state_desc(batch_size as u64, 26, 16_384, DType::F32).max_bytes,
            }))
        }
        StepperRequest::MaskBatch {
            initial_in,
            target_out,
            custom_words,
            allow_effects,
            prefixes,
            vocab,
        } => {
            let mut agents = Vec::with_capacity(prefixes.len());
            let mut prefix_errors = Vec::new();
            for (idx, pref) in prefixes.iter().enumerate() {
                let mut st = PrefixStepper::new(
                    initial_in.clone(),
                    target_out.clone(),
                    32,
                    128,
                    allow_effects,
                );
                for cw in &custom_words {
                    st.register_word(cw.clone());
                }
                let mut err = None;
                for tok in pref {
                    if let Err(e) = st.step(tok) {
                        err = Some(e);
                        break;
                    }
                }
                prefix_errors.push(serde_json::json!({ "agent": idx, "error": err }));
                agents.push(st);
            }
            let batch = BatchStepper::from_agents(agents);
            let masks = batch.mask_batch(&vocab);
            let bitmasks = batch.mask_batch_bits(&vocab);
            Ok(serde_json::json!({
                "status": "ok",
                "batch_size": prefixes.len(),
                "vocab": vocab,
                "prefix_errors": prefix_errors,
                "masks": masks,
                "bitmasks": bitmasks,
            }))
        }
        StepperRequest::EvalBatch {
            programs,
            vectors,
            max_depth,
            max_steps,
        } => {
            let mut pool = StatelessEvalPool::new(max_depth, max_steps);
            let summary = pool.eval_batch(&programs, &vectors);
            Ok(serde_json::json!({
                "status": "ok",
                "summary": summary,
            }))
        }
        StepperRequest::VerifyTensor { desc, index_width } => {
            match desc.verify_bounds(index_width) {
                Ok(proof) => Ok(serde_json::json!({
                    "status": "ok",
                    "verified": true,
                    "proof": proof,
                })),
                Err(err) => Ok(serde_json::json!({
                    "status": "rejected",
                    "verified": false,
                    "error": err,
                })),
            }
        }
        StepperRequest::VerifyCudaPlan { ops, index_width } => {
            match verify_linear_cuda_plan(&ops, index_width) {
                Ok(receipt) => Ok(serde_json::json!({
                    "status": "ok",
                    "verified": true,
                    "receipt": receipt,
                })),
                Err(err) => Ok(serde_json::json!({
                    "status": "rejected",
                    "verified": false,
                    "error": err,
                })),
            }
        }
        StepperRequest::RwkvSurgery {
            base_layers,
            extra_layers,
            batch_size,
            dim,
            probes,
        } => {
            let base =
                RwkvModelPlan::quantized_micro("rwkv7_g1j_micro", base_layers, batch_size, dim);
            let before_scan = base.run_bounded_scan(&probes)?;
            let (grafted, report) = base.graft_zero_drift(extra_layers, &probes)?;
            let after_scan = grafted.run_bounded_scan(&probes)?;
            Ok(serde_json::json!({
                "status": "ok",
                "before_output_blake3": before_scan.output_blake3,
                "after_output_blake3": after_scan.output_blake3,
                "surgery_report": report,
            }))
        }
        StepperRequest::MaskSsaBatch {
            params,
            return_ty,
            prefixes,
            vocab,
            max_steps,
            iterate_idx,
            force_ret_before_budget,
        } => {
            let mut agents = Vec::with_capacity(prefixes.len());
            let mut prefix_errors = Vec::new();
            for (idx, pref) in prefixes.iter().enumerate() {
                let mut st = match &iterate_idx {
                    Some(iv) => SsaPrefixStepper::new_in_iterate(
                        params.clone(),
                        iv.clone(),
                        return_ty,
                        max_steps,
                    ),
                    None => SsaPrefixStepper::new(params.clone(), return_ty, max_steps),
                }
                .with_force_ret_before_budget(force_ret_before_budget);
                let mut err = None;
                for tok in pref {
                    if let Err(e) = st.step(tok) {
                        err = Some(e);
                        break;
                    }
                }
                prefix_errors.push(serde_json::json!({ "agent": idx, "error": err }));
                agents.push(st);
            }
            let phases: Vec<_> = agents.iter().map(|a| a.phase.clone()).collect();
            let batch = SsaBatchStepper::from_agents(agents);
            let masks = batch.mask_batch(&vocab);
            let bitmasks = batch.mask_batch_bits(&vocab);
            Ok(serde_json::json!({
                "status": "ok",
                "batch_size": prefixes.len(),
                "vocab": vocab,
                "phases": phases,
                "prefix_errors": prefix_errors,
                "masks": masks,
                "bitmasks": bitmasks,
            }))
        }
        StepperRequest::BenchSsa2048 { batch_size } => {
            let vocab: Vec<String> = vec![
                "%x", "%y", "%b0", "%b1", "%t0", "%t1", "%b2", "=", "add.i64", "mul.i64",
                "add.f64", "buf.pair", "buf.map", "buf.free", "ret", "1", "7", "2.5", "<EOS>",
            ]
            .into_iter()
            .map(String::from)
            .collect();
            let proto = SsaPrefixStepper::new(
                vec![
                    ("%x".into(), SsaSlotTy::I64),
                    ("%y".into(), SsaSlotTy::F64),
                    ("%b0".into(), SsaSlotTy::Buffer),
                    ("%b1".into(), SsaSlotTy::Buffer),
                ],
                SsaSlotTy::Buffer,
                64,
            );
            let mut agents = vec![proto; batch_size];
            let script = [
                "%t0", "=", "add.i64", "%x", "7", "%b2", "=", "buf.pair", "%b0", "%b1", "ret",
                "%b2",
            ];
            let t0 = Instant::now();
            let mut total_masks = 0usize;
            for tok in &script {
                for a in &mut agents {
                    let _ = a.mask_vocab_bits(&vocab);
                    total_masks += 1;
                    a.step(tok)?;
                }
            }
            let eos_legal_count = agents.iter().filter(|a| a.can_accept("<EOS>")).count();
            total_masks += agents.len();
            let elapsed_us = t0.elapsed().as_micros() as u64;
            let masks_per_sec = if elapsed_us > 0 {
                (total_masks as u128 * 1_000_000) / elapsed_us as u128
            } else {
                total_masks as u128 * 1_000_000
            };
            Ok(serde_json::json!({
                "status": "ok",
                "batch_size": batch_size,
                "steps": script.len(),
                "vocab_size": vocab.len(),
                "total_agent_masks": total_masks,
                "elapsed_us": elapsed_us,
                "agent_masks_per_sec": masks_per_sec,
                "eos_legal_count": eos_legal_count,
            }))
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() == 2 && args[1] == "--version" {
        println!("noble-stepper 0.1.0");
        return;
    }
    let input = if args.len() == 3 && args[1] == "--request" {
        match std::fs::read_to_string(&args[2]) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("{{\"status\":\"error\",\"error\":{:?}}}", e.to_string());
                std::process::exit(2);
            }
        }
    } else {
        let mut buf = String::new();
        if let Err(e) = std::io::stdin().read_to_string(&mut buf) {
            eprintln!("{{\"status\":\"error\",\"error\":{:?}}}", e.to_string());
            std::process::exit(2);
        }
        buf
    };

    let req: StepperRequest = match serde_json::from_str(&input) {
        Ok(r) => r,
        Err(e) => {
            println!(
                "{}",
                serde_json::json!({"status": "error", "error": format!("invalid request: {e}")})
            );
            std::process::exit(2);
        }
    };

    match dispatch(req) {
        Ok(val) => println!("{}", serde_json::to_string(&val).unwrap_or_default()),
        Err(e) => {
            println!("{}", serde_json::json!({"status": "error", "error": e}));
            std::process::exit(1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mask_ssa_batch_honors_force_ret_before_budget_flag_and_default() {
        let vocab = vec!["%t1", "ret", "%t0", "<EOS>"];
        let base_json = serde_json::json!({
            "mode": "mask-ssa-batch",
            "params": [["%a", "i64"], ["%b", "i64"]],
            "return_ty": "i64",
            "max_steps": 7,
            "prefixes": [["%t0", "=", "i64.add", "%a", "%b"]],
            "vocab": vocab,
        });
        let req_default: StepperRequest = serde_json::from_value(base_json.clone()).unwrap();
        let resp_default = dispatch(req_default).unwrap();
        assert_eq!(
            resp_default["masks"][0],
            serde_json::json!([true, true, false, false])
        );

        let mut forced_json = base_json;
        forced_json["force_ret_before_budget"] = serde_json::json!(true);
        let req_forced: StepperRequest = serde_json::from_value(forced_json).unwrap();
        let resp_forced = dispatch(req_forced).unwrap();
        assert_eq!(
            resp_forced["masks"][0],
            serde_json::json!([false, true, false, false])
        );
    }
}
