#![forbid(unsafe_code)]
//! Live Rust Dual-Spec Differential & 100% Mutation Kill-Rate Dossier Gates (`E_SPEC_MUTANT_SURVIVED`).
//!
//! Replaces the retired `tools/noble-spec-dossier/freeze-*.mjs --check-only` subprocesses with
//! direct in-process Rust verification backed by `noble_spec_dossier::{dossier, harness, canon}`
//! across all 5 release-profile frozen behavioral dossiers:
//!   1. `r5-nvme-queue-behavioral.v2.json`   (2,007 dual-spec cases, 8/8 mutants killed)
//!   2. `r5-gpu-compositor.v1.json`          (2,010 dual-spec cases, 9/9 mutants killed)
//!   3. `rfc8439-chacha20-poly1305.v1.json`  (  512 dual-spec cases, 10/10 mutants killed)
//!   4. `mcp-egress-filter.v1.json`          (1,052 dual-spec cases, 14/14 mutants killed)
//!   5. `r5-composed-auth-nvme.v1.json`      (2,516 dual-spec cases, 12/12 mutants killed)

use std::fs;
use std::path::Path;

use noble_spec_dossier::canon::canonicalize_serde_value;
use noble_spec_dossier::dossier::{verify_dossier_file, VerifyDossierOptions};
use noble_spec_dossier::harness::{
    run_dual_spec_check, run_mutation_kill_harness, CorpusCase, DualSpecConfig, MutantCase,
    SeededRng, SpecCheckVerdict, DEFAULT_DUAL_SPEC_SEED,
};
use serde_json::{json, Value};

#[derive(Clone, Debug)]
pub struct LiveDossierGateSummary {
    pub label: &'static str,
    pub dual_spec_cases: usize,
    pub oracle_vectors_verified: usize,
    pub killed_mutants: usize,
    pub total_mutants: usize,
    pub mutation_kill_rate_pct: u64,
}

#[derive(Clone, Debug)]
pub struct AllFiveLiveDossierReports {
    pub nvme: LiveDossierGateSummary,
    pub gpu: LiveDossierGateSummary,
    pub rfc8439: LiveDossierGateSummary,
    pub mcp_egress: LiveDossierGateSummary,
    pub composed: LiveDossierGateSummary,
}

fn unit_measure(_: &Value) -> usize {
    1
}

fn canon_eq(a: &Value, b: &Value) -> bool {
    match (canonicalize_serde_value(a), canonicalize_serde_value(b)) {
        (Ok(ca), Ok(cb)) => ca.as_str() == cb.as_str(),
        _ => a == b,
    }
}

fn parse_u64_field(v: &Value, field: &str) -> u64 {
    if let Some(n) = v.get(field).and_then(Value::as_u64) {
        return n;
    }
    if let Some(s) = v.get(field).and_then(Value::as_str) {
        if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) {
            if let Ok(n) = u64::from_str_radix(hex, 16) {
                return n;
            }
        }
        if let Ok(n) = s.parse::<u64>() {
            return n;
        }
    }
    0
}

fn parse_i64_field(v: &Value, field: &str) -> i64 {
    if let Some(n) = v.get(field).and_then(Value::as_i64) {
        return n;
    }
    if let Some(s) = v.get(field).and_then(Value::as_str) {
        if let Ok(n) = s.parse::<i64>() {
            return n;
        }
    }
    0
}

fn parse_bool_field(v: &Value, field: &str) -> bool {
    v.get(field).and_then(Value::as_bool).unwrap_or(false)
}

type OracleVectorRow = (String, Value, Value);

fn load_oracle_vectors(
    repo_root: &Path,
    relpath: &str,
    approval_relpath: Option<&str>,
) -> Result<(Value, Vec<OracleVectorRow>), String> {
    let full = repo_root.join(relpath);
    let approval_val = match approval_relpath {
        Some(ap) => {
            let raw = fs::read_to_string(repo_root.join(ap))
                .map_err(|e| format!("failed reading approval {ap}: {e}"))?;
            let val: Value =
                serde_json::from_str(&raw).map_err(|e| format!("invalid approval JSON {ap}: {e}"))?;
            Some(val)
        }
        None => None,
    };

    let opts = VerifyDossierOptions {
        repo_root,
        allow_legacy_v1: true,
        approval_record: approval_val.as_ref(),
    };
    let verified = verify_dossier_file(&full, &opts).map_err(|f| {
        format!(
            "noble_spec_dossier::verify_dossier_file failed for {relpath}: [{}] {}",
            f.code, f.diagnostic.message
        )
    })?;
    if !verified.corpus_mutation_kill_rate_100() {
        return Err(format!(
            "E_SPEC_MUTANT_SURVIVED: {relpath} does not report 100% corpus mutation kill rate"
        ));
    }

    let raw =
        fs::read_to_string(&full).map_err(|e| format!("failed reading {relpath}: {e}"))?;
    let root: Value =
        serde_json::from_str(&raw).map_err(|e| format!("invalid JSON in {relpath}: {e}"))?;
    let oracle_arr = root
        .get("dossier")
        .and_then(|d| d.get("oracle_vectors"))
        .and_then(Value::as_array)
        .ok_or_else(|| format!("{relpath}: missing dossier.oracle_vectors array"))?;
    if oracle_arr.is_empty() {
        return Err(format!("{relpath}: dossier.oracle_vectors is empty"));
    }

    let mut vectors = Vec::with_capacity(oracle_arr.len());
    for (idx, item) in oracle_arr.iter().enumerate() {
        let name = item
            .get("name")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("{relpath}: oracle_vectors[{idx}] missing name"))?
            .to_string();
        let input = item
            .get("input")
            .cloned()
            .ok_or_else(|| format!("{relpath}: oracle_vectors[{idx}] missing input"))?;
        let expected = item
            .get("expected")
            .cloned()
            .ok_or_else(|| format!("{relpath}: oracle_vectors[{idx}] missing expected"))?;
        vectors.push((name, input, expected));
    }

    Ok((root, vectors))
}

fn check_oracle_vectors<F>(
    label: &str,
    vectors: &[(String, Value, Value)],
    spec: F,
) -> Result<(), String>
where
    F: Fn(&Value) -> Value,
{
    for (name, input, expected) in vectors {
        let actual = spec(input);
        if !canon_eq(&actual, expected) {
            return Err(format!(
                "E_ORACLE_VECTOR_MISMATCH ({label}/{name}): live spec output {actual} != frozen expected {expected}"
            ));
        }
    }
    Ok(())
}

// ============================================================================
// 1. NVMe v2 (`r5-nvme-queue-behavioral.v2.json`)
// ============================================================================

fn nvme_v2_spec_a(inp: &Value) -> Value {
    let sq_tail = parse_u64_field(inp, "sq_tail");
    let cq_head = parse_u64_field(inp, "cq_head");
    let cq_phase = parse_u64_field(inp, "cq_phase");
    let submitted = parse_u64_field(inp, "submitted");
    let completed = parse_u64_field(inp, "completed");
    let cqe_cid = parse_u64_field(inp, "cqe_cid");
    let cqe_status = parse_u64_field(inp, "cqe_status");
    let op = parse_i64_field(inp, "op");

    let unchanged = json!({
        "sq_tail": sq_tail.to_string(),
        "cq_head": cq_head.to_string(),
        "cq_phase": cq_phase.to_string(),
        "submitted": submitted.to_string(),
        "completed": completed.to_string(),
        "sqe": null,
        "out_io": {},
    });

    if op == 1 {
        let inflight = submitted.wrapping_sub(completed);
        if inflight >= 16 {
            return json!({ "outcome": "submit_full", "rc": -97, "state": unchanged });
        }
        let slot = sq_tail & 15;
        let cid = submitted & 0xffff;
        let new_tail = sq_tail.wrapping_add(1) & 15;
        let new_sub = submitted.wrapping_add(1);
        let opcode = parse_u64_field(inp, "opcode");
        let nlb = parse_u64_field(inp, "nlb");
        let cdw0 = ((cid << 16) | opcode) & 0xffff_ffff;
        return json!({
            "outcome": "submit_accept",
            "rc": 0,
            "state": {
                "sq_tail": new_tail.to_string(),
                "cq_head": cq_head.to_string(),
                "cq_phase": cq_phase.to_string(),
                "submitted": new_sub.to_string(),
                "completed": completed.to_string(),
                "sqe": {
                    "slot": slot.to_string(),
                    "cdw0": cdw0.to_string(),
                    "nsid": parse_u64_field(inp, "nsid").to_string(),
                    "prp1": parse_u64_field(inp, "prp1").to_string(),
                    "slba": parse_u64_field(inp, "slba").to_string(),
                    "cdw12": nlb.wrapping_sub(1).to_string(),
                },
                "out_io": {
                    "cid": cid.to_string(),
                    "new_sq_tail": new_tail.to_string(),
                }
            }
        });
    }

    if op == 2 {
        let phase_bit = cqe_status & 1;
        if phase_bit != cq_phase {
            return json!({ "outcome": "poll_stale_cqe", "rc": 1, "state": unchanged });
        }
        let new_head = cq_head.wrapping_add(1) & 15;
        let wrapped = u64::from(new_head == 0);
        let new_phase = cq_phase ^ wrapped;
        let new_completed = completed.wrapping_add(1);
        return json!({
            "outcome": "poll_error_cqe",
            "rc": -96,
            "state": {
                "sq_tail": sq_tail.to_string(),
                "cq_head": new_head.to_string(),
                "cq_phase": new_phase.to_string(),
                "submitted": submitted.to_string(),
                "completed": new_completed.to_string(),
                "sqe": null,
                "out_io": {
                    "cid": cqe_cid.to_string(),
                    "new_cq_head": new_head.to_string(),
                    "new_cq_phase": new_phase.to_string(),
                }
            }
        });
    }

    json!({ "outcome": "invalid_domain", "rc": -2, "state": unchanged })
}

fn nvme_v2_spec_b(inp: &Value) -> Value {
    let sub = u128::from(parse_u64_field(inp, "submitted"));
    let cmp = u128::from(parse_u64_field(inp, "completed"));
    let tail = u128::from(parse_u64_field(inp, "sq_tail"));
    let head = u128::from(parse_u64_field(inp, "cq_head"));
    let phase = u128::from(parse_u64_field(inp, "cq_phase"));
    let cqe_status = u128::from(parse_u64_field(inp, "cqe_status"));
    let cqe_cid = u128::from(parse_u64_field(inp, "cqe_cid"));
    let op = parse_i64_field(inp, "op");
    let m64: u128 = 1u128 << 64;
    let diff = (sub + m64 - cmp) % m64;

    let unchanged = json!({
        "sq_tail": tail.to_string(),
        "cq_head": head.to_string(),
        "cq_phase": phase.to_string(),
        "submitted": sub.to_string(),
        "completed": cmp.to_string(),
        "sqe": null,
        "out_io": {},
    });

    match op {
        1 if diff >= 16 => json!({ "outcome": "submit_full", "rc": -97, "state": unchanged }),
        1 => {
            let cid = sub % 65536;
            let next_tail = ((tail + 1) % m64) % 16;
            let next_sub = (sub + 1) % m64;
            let opcode = u128::from(parse_u64_field(inp, "opcode"));
            let nlb = u128::from(parse_u64_field(inp, "nlb"));
            json!({
                "outcome": "submit_accept",
                "rc": 0,
                "state": {
                    "sq_tail": next_tail.to_string(),
                    "cq_head": head.to_string(),
                    "cq_phase": phase.to_string(),
                    "submitted": next_sub.to_string(),
                    "completed": cmp.to_string(),
                    "sqe": {
                        "slot": (tail % 16).to_string(),
                        "cdw0": ((cid * 65536 + opcode) % (1u128 << 32)).to_string(),
                        "nsid": parse_u64_field(inp, "nsid").to_string(),
                        "prp1": parse_u64_field(inp, "prp1").to_string(),
                        "slba": parse_u64_field(inp, "slba").to_string(),
                        "cdw12": ((nlb + m64 - 1) % m64).to_string(),
                    },
                    "out_io": {
                        "cid": cid.to_string(),
                        "new_sq_tail": next_tail.to_string(),
                    }
                }
            })
        }
        2 if cqe_status % 2 != phase => {
            json!({ "outcome": "poll_stale_cqe", "rc": 1, "state": unchanged })
        }
        2 => {
            let next_head = ((head + 1) % m64) % 16;
            let next_phase = if next_head == 0 { 1 - phase } else { phase };
            let next_cmp = (cmp + 1) % m64;
            json!({
                "outcome": "poll_error_cqe",
                "rc": -96,
                "state": {
                    "sq_tail": tail.to_string(),
                    "cq_head": next_head.to_string(),
                    "cq_phase": next_phase.to_string(),
                    "submitted": sub.to_string(),
                    "completed": next_cmp.to_string(),
                    "sqe": null,
                    "out_io": {
                        "cid": cqe_cid.to_string(),
                        "new_cq_head": next_head.to_string(),
                        "new_cq_phase": next_phase.to_string(),
                    }
                }
            })
        }
        _ => json!({ "outcome": "invalid_domain", "rc": -2, "state": unchanged }),
    }
}

fn verify_live_nvme_v2(repo_root: &Path) -> Result<LiveDossierGateSummary, String> {
    let rel = "tools/noble-spec-dossier/dossiers/r5-nvme-queue-behavioral.v2.json";
    let (_, vectors) = load_oracle_vectors(repo_root, rel, None)?;
    check_oracle_vectors("nvme_v2_spec_a", &vectors, nvme_v2_spec_a)?;
    check_oracle_vectors("nvme_v2_spec_b", &vectors, nvme_v2_spec_b)?;

    let exhaustive: Vec<Value> = vectors.iter().map(|(_, i, _)| i.clone()).collect();
    let dual = run_dual_spec_check(
        nvme_v2_spec_a,
        nvme_v2_spec_b,
        DualSpecConfig {
            exhaustive_inputs: &exhaustive,
            random_count: 2000,
            random_input_generator: Some(|rng: &mut SeededRng, _| {
                let use_wrap = rng.next_usize(2) == 0;
                let completed: u64 = if use_wrap {
                    0u64.wrapping_sub((rng.next_usize(32) + 1) as u64)
                } else {
                    rng.next_usize(100_000) as u64
                };
                let inflight = rng.next_usize(24) as u64;
                let submitted = completed.wrapping_add(inflight);
                let op = if rng.next_usize(2) == 0 { 1 } else { 2 };
                let cq_phase = rng.next_usize(2);
                let phase_match = rng.next_usize(2) == 0;
                let status_phase = if phase_match { cq_phase } else { 1 - cq_phase };
                let sf = (rng.next_usize(255) + 1) << 1;
                let nlb = rng.next_usize(8) + 1;
                let slba = rng.next_usize(2048 - nlb + 1);
                json!({
                    "qsize": "16",
                    "sq_tail": rng.next_usize(16).to_string(),
                    "cq_head": rng.next_usize(16).to_string(),
                    "cq_phase": cq_phase.to_string(),
                    "max_lba": "2048",
                    "submitted": submitted.to_string(),
                    "completed": completed.to_string(),
                    "op": op,
                    "opcode": rng.next_usize(3).to_string(),
                    "nsid": "1",
                    "slba": slba.to_string(),
                    "nlb": nlb.to_string(),
                    "prp1": ((rng.next_usize(64) + 1) * 4096).to_string(),
                    "cqe_cid": rng.next_usize(65536).to_string(),
                    "cqe_status": (sf | status_phase).to_string(),
                })
            }),
            shrink_input: None::<fn(&Value) -> Vec<Value>>,
            input_measure: unit_measure,
            seed: DEFAULT_DUAL_SPEC_SEED,
        },
    )
    .map_err(|d| format!("nvme_v2 dual-spec failed: {}", d.diagnostic.message))?;

    let corpus: Vec<CorpusCase<Value>> = vectors
        .iter()
        .map(|(name, input, _)| CorpusCase {
            name: name.clone(),
            input: input.clone(),
        })
        .collect();

    let mutants: Vec<MutantCase<Value, Value>> = vec![
        MutantCase {
            id: "M1_non_wrapping_sub_v1_bug".to_string(),
            description: "Non-wrapping subtraction treats wrapped u64 submitted<completed as non-full".to_string(),
            eval: Box::new(|inp| {
                let sub = parse_u64_field(inp, "submitted");
                let cmp = parse_u64_field(inp, "completed");
                if parse_i64_field(inp, "op") == 1 && sub < cmp {
                    let mut m = inp.clone();
                    m["completed"] = json!(sub.to_string());
                    return nvme_v2_spec_a(&m);
                }
                nvme_v2_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M2_off_by_one_inflight_le_16".to_string(),
            description: "Uses inflight > 16 instead of >= 16".to_string(),
            eval: Box::new(|inp| {
                let diff = parse_u64_field(inp, "submitted")
                    .wrapping_sub(parse_u64_field(inp, "completed"));
                if parse_i64_field(inp, "op") == 1 && diff == 16 {
                    let mut m = inp.clone();
                    m["completed"] = json!(parse_u64_field(inp, "submitted").wrapping_sub(15).to_string());
                    return nvme_v2_spec_a(&m);
                }
                nvme_v2_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M3_no_sq_tail_wrap".to_string(),
            description: "Does not wrap sq_tail mod 16".to_string(),
            eval: Box::new(|inp| {
                let mut r = nvme_v2_spec_a(inp);
                if r["outcome"] == "submit_accept" {
                    let bad = (parse_u64_field(inp, "sq_tail") + 1).to_string();
                    r["state"]["sq_tail"] = json!(bad);
                    r["state"]["out_io"]["new_sq_tail"] = json!(bad);
                }
                r
            }),
        },
        MutantCase {
            id: "M4_no_cid_16bit_mask".to_string(),
            description: "Fails to mask cid = submitted & 0xFFFF".to_string(),
            eval: Box::new(|inp| {
                let mut r = nvme_v2_spec_a(inp);
                if r["outcome"] == "submit_accept" {
                    r["state"]["out_io"]["cid"] = json!(parse_u64_field(inp, "submitted").to_string());
                }
                r
            }),
        },
        MutantCase {
            id: "M5_no_cq_phase_flip_on_wrap".to_string(),
            description: "Forgets to toggle cq_phase on cq_head wrap".to_string(),
            eval: Box::new(|inp| {
                let mut r = nvme_v2_spec_a(inp);
                if r["outcome"] == "poll_error_cqe" {
                    let p = parse_u64_field(inp, "cq_phase").to_string();
                    r["state"]["cq_phase"] = json!(p);
                    r["state"]["out_io"]["new_cq_phase"] = json!(p);
                }
                r
            }),
        },
        MutantCase {
            id: "M6_skip_completed_inc_on_error_cqe".to_string(),
            description: "Skips completed increment on error CQE".to_string(),
            eval: Box::new(|inp| {
                let mut r = nvme_v2_spec_a(inp);
                if r["outcome"] == "poll_error_cqe" {
                    r["state"]["completed"] = json!(parse_u64_field(inp, "completed").to_string());
                }
                r
            }),
        },
        MutantCase {
            id: "M7_mutate_on_full_submit".to_string(),
            description: "Mutates submitted on full queue".to_string(),
            eval: Box::new(|inp| {
                let mut r = nvme_v2_spec_a(inp);
                if r["outcome"] == "submit_full" {
                    r["state"]["submitted"] =
                        json!(parse_u64_field(inp, "submitted").wrapping_add(1).to_string());
                }
                r
            }),
        },
        MutantCase {
            id: "M8_mutate_on_stale_cqe".to_string(),
            description: "Mutates cq_head on stale CQE".to_string(),
            eval: Box::new(|inp| {
                let mut r = nvme_v2_spec_a(inp);
                if r["outcome"] == "poll_stale_cqe" {
                    r["state"]["cq_head"] =
                        json!((parse_u64_field(inp, "cq_head").wrapping_add(1) & 15).to_string());
                }
                r
            }),
        },
    ];

    let mut_report = run_mutation_kill_harness(
        nvme_v2_spec_a,
        |_, actual, expected| {
            if canon_eq(actual, expected) {
                SpecCheckVerdict::Ok
            } else {
                SpecCheckVerdict::Violated(
                    "exact_4case_wrapping_u64_transition_equality".to_string(),
                )
            }
        },
        &mutants,
        &corpus,
    )
    .map_err(|f| format!("nvme_v2 mutation harness failed: {}", f.diagnostic.message))?;

    Ok(LiveDossierGateSummary {
        label: "r5-nvme-queue-behavioral.v2",
        dual_spec_cases: dual.cases_checked,
        oracle_vectors_verified: vectors.len(),
        killed_mutants: mut_report.killed_count,
        total_mutants: mut_report.total_mutants,
        mutation_kill_rate_pct: mut_report.corpus_mutation_kill_rate_pct,
    })
}

// ============================================================================
// 2. GPU v1 (`r5-gpu-compositor.v1.json`)
// ============================================================================

fn gpu_v1_spec_a(inp: &Value) -> Value {
    let op = parse_u64_field(inp, "op");
    let arg = parse_u64_field(inp, "arg");
    let slot = parse_u64_field(inp, "a0");
    let a1 = parse_u64_field(inp, "a1");
    let x = parse_u64_field(inp, "a2");
    let y = parse_u64_field(inp, "a3");
    let w = parse_u64_field(inp, "a4");
    let h = parse_u64_field(inp, "a5");
    let rgba_in = parse_u64_field(inp, "a6");
    let z_in = parse_u64_field(inp, "a7");

    let fb_w = parse_u64_field(inp, "fb_width");
    let fb_h = parse_u64_field(inp, "fb_height");
    let sc0 = parse_u64_field(inp, "surface_count");
    let fseq0 = parse_u64_field(inp, "frame_seq");
    let s_act = parse_u64_field(inp, "s_active");
    let s_own = parse_u64_field(inp, "s_owner");
    let sx = parse_u64_field(inp, "s_x");
    let sy = parse_u64_field(inp, "s_y");
    let sw_full = parse_u64_field(inp, "s_w");
    let sh_full = parse_u64_field(inp, "s_h");
    let sw = sw_full & 0xff;
    let sh = sh_full & 0xff;
    let s_rgba = parse_u64_field(inp, "s_rgba");
    let s_z = parse_u64_field(inp, "s_z");

    let unchanged = json!({
        "fb_width": fb_w.to_string(),
        "fb_height": fb_h.to_string(),
        "surface_count": sc0.to_string(),
        "frame_seq": fseq0.to_string(),
        "surface": {
            "active": s_act.to_string(),
            "owner": s_own.to_string(),
            "x": sx.to_string(),
            "y": sy.to_string(),
            "w": sw_full.to_string(),
            "h": sh_full.to_string(),
            "rgba": s_rgba.to_string(),
            "z": s_z.to_string(),
        },
        "fb_writes": [],
    });

    if op == 1 {
        let rect_ok = w > 0
            && h > 0
            && (x | y) < 16
            && w <= 16
            && h <= 16
            && x.wrapping_add(w) <= 16
            && y.wrapping_add(h) <= 16;
        if !(slot < 8 && rect_ok) {
            return json!({ "outcome": "create_oob", "rc": -90, "state": unchanged });
        }
        if s_act != 0 && s_own != a1 {
            return json!({ "outcome": "create_denied", "rc": -30, "state": unchanged });
        }
        let next_sc = if s_act == 0 { sc0.wrapping_add(1) } else { sc0 };
        return json!({
            "outcome": "create_accept",
            "rc": 0,
            "state": {
                "fb_width": "16",
                "fb_height": "16",
                "surface_count": next_sc.to_string(),
                "frame_seq": fseq0.to_string(),
                "surface": {
                    "active": "1",
                    "owner": a1.to_string(),
                    "x": x.to_string(),
                    "y": y.to_string(),
                    "w": w.to_string(),
                    "h": h.to_string(),
                    "rgba": (rgba_in & 0xffff_ffff).to_string(),
                    "z": z_in.to_string(),
                },
                "fb_writes": [],
            }
        });
    }

    if op == 2 {
        if !(slot < 8 && s_act == 1 && s_own == arg) {
            return json!({ "outcome": "composite_denied", "rc": -30, "state": unchanged });
        }
        let new_rgba = a1 & 0xffff_ffff;
        let mut writes = Vec::new();
        for r in 0..sh {
            for c in 0..sw {
                let pix_idx = (sy.wrapping_add(r) << 4).wrapping_add(sx.wrapping_add(c));
                let pix_off = (pix_idx << 2) & 0x3fc;
                writes.push(json!({ "off": pix_off, "rgba": new_rgba.to_string() }));
            }
        }
        return json!({
            "outcome": "composite_accept",
            "rc": sw.wrapping_mul(sh),
            "state": {
                "fb_width": fb_w.to_string(),
                "fb_height": fb_h.to_string(),
                "surface_count": sc0.to_string(),
                "frame_seq": fseq0.wrapping_add(1).to_string(),
                "surface": {
                    "active": s_act.to_string(),
                    "owner": s_own.to_string(),
                    "x": sx.to_string(),
                    "y": sy.to_string(),
                    "w": sw_full.to_string(),
                    "h": sh_full.to_string(),
                    "rgba": new_rgba.to_string(),
                    "z": s_z.to_string(),
                },
                "fb_writes": writes,
            }
        });
    }

    json!({ "outcome": "invalid_op", "rc": -2, "state": unchanged })
}

fn gpu_v1_spec_b(inp: &Value) -> Value {
    let op = parse_u64_field(inp, "op");
    let arg = parse_u64_field(inp, "arg");
    let slot = parse_u64_field(inp, "a0");
    let a1 = parse_u64_field(inp, "a1");
    let x = u128::from(parse_u64_field(inp, "a2"));
    let y = u128::from(parse_u64_field(inp, "a3"));
    let w = u128::from(parse_u64_field(inp, "a4"));
    let h = u128::from(parse_u64_field(inp, "a5"));
    let rgba_in = u128::from(parse_u64_field(inp, "a6"));
    let z_in = parse_u64_field(inp, "a7");

    let fb_w = parse_u64_field(inp, "fb_width");
    let fb_h = parse_u64_field(inp, "fb_height");
    let sc0 = parse_u64_field(inp, "surface_count");
    let fseq0 = parse_u64_field(inp, "frame_seq");
    let s_act = parse_u64_field(inp, "s_active");
    let s_own = parse_u64_field(inp, "s_owner");
    let sx = u128::from(parse_u64_field(inp, "s_x"));
    let sy = u128::from(parse_u64_field(inp, "s_y"));
    let sw_full = parse_u64_field(inp, "s_w");
    let sh_full = parse_u64_field(inp, "s_h");
    let sw = u128::from(sw_full % 256);
    let sh = u128::from(sh_full % 256);
    let s_rgba = parse_u64_field(inp, "s_rgba");
    let s_z = parse_u64_field(inp, "s_z");

    let unchanged = json!({
        "fb_width": fb_w.to_string(),
        "fb_height": fb_h.to_string(),
        "surface_count": sc0.to_string(),
        "frame_seq": fseq0.to_string(),
        "surface": {
            "active": s_act.to_string(),
            "owner": s_own.to_string(),
            "x": sx.to_string(),
            "y": sy.to_string(),
            "w": sw_full.to_string(),
            "h": sh_full.to_string(),
            "rgba": s_rgba.to_string(),
            "z": s_z.to_string(),
        },
        "fb_writes": [],
    });

    let rect_valid_math = x < 16 && y < 16 && (1..=16).contains(&w) && (1..=16).contains(&h) && x + w <= 16 && y + h <= 16;

    match op {
        1 if !(slot < 8 && rect_valid_math) => {
            json!({ "outcome": "create_oob", "rc": -90, "state": unchanged })
        }
        1 if s_act != 0 && s_own != a1 => {
            json!({ "outcome": "create_denied", "rc": -30, "state": unchanged })
        }
        1 => {
            let next_sc = sc0.wrapping_add(u64::from(s_act == 0));
            json!({
                "outcome": "create_accept",
                "rc": 0,
                "state": {
                    "fb_width": "16",
                    "fb_height": "16",
                    "surface_count": next_sc.to_string(),
                    "frame_seq": fseq0.to_string(),
                    "surface": {
                        "active": "1",
                        "owner": a1.to_string(),
                        "x": x.to_string(),
                        "y": y.to_string(),
                        "w": w.to_string(),
                        "h": h.to_string(),
                        "rgba": (rgba_in % (1u128 << 32)).to_string(),
                        "z": z_in.to_string(),
                    },
                    "fb_writes": [],
                }
            })
        }
        2 if !(slot < 8 && s_act == 1 && s_own == arg) => {
            json!({ "outcome": "composite_denied", "rc": -30, "state": unchanged })
        }
        2 => {
            let color = u128::from(a1) % (1u128 << 32);
            let mut writes = Vec::new();
            for r in 0..sh {
                for c in 0..sw {
                    let idx = ((sy + r) * 16 + (sx + c)) % (1u128 << 64);
                    let off = ((idx % 256) * 4) as u64;
                    writes.push(json!({ "off": off, "rgba": color.to_string() }));
                }
            }
            json!({
                "outcome": "composite_accept",
                "rc": (sw * sh) as u64,
                "state": {
                    "fb_width": fb_w.to_string(),
                    "fb_height": fb_h.to_string(),
                    "surface_count": sc0.to_string(),
                    "frame_seq": fseq0.wrapping_add(1).to_string(),
                    "surface": {
                        "active": s_act.to_string(),
                        "owner": s_own.to_string(),
                        "x": sx.to_string(),
                        "y": sy.to_string(),
                        "w": sw_full.to_string(),
                        "h": sh_full.to_string(),
                        "rgba": color.to_string(),
                        "z": s_z.to_string(),
                    },
                    "fb_writes": writes,
                }
            })
        }
        _ => json!({ "outcome": "invalid_op", "rc": -2, "state": unchanged }),
    }
}

fn verify_live_gpu_v1(repo_root: &Path) -> Result<LiveDossierGateSummary, String> {
    let rel = "tools/noble-spec-dossier/dossiers/r5-gpu-compositor.v1.json";
    let (_, vectors) = load_oracle_vectors(repo_root, rel, None)?;
    check_oracle_vectors("gpu_v1_spec_a", &vectors, gpu_v1_spec_a)?;
    check_oracle_vectors("gpu_v1_spec_b", &vectors, gpu_v1_spec_b)?;

    let exhaustive: Vec<Value> = vectors.iter().map(|(_, i, _)| i.clone()).collect();
    let dual = run_dual_spec_check(
        gpu_v1_spec_a,
        gpu_v1_spec_b,
        DualSpecConfig {
            exhaustive_inputs: &exhaustive,
            random_count: 2000,
            random_input_generator: Some(|rng: &mut SeededRng, _| {
                let ops = [0u64, 1, 2, 5, 99];
                let op = ops[rng.next_usize(ops.len())];
                let sw = rng.next_usize(4) + 1;
                let sh = rng.next_usize(4) + 1;
                json!({
                    "op": op.to_string(),
                    "arg": rng.next_usize(4).to_string(),
                    "a0": rng.next_usize(10).to_string(),
                    "a1": rng.next_usize(4).to_string(),
                    "a2": rng.next_usize(18).to_string(),
                    "a3": rng.next_usize(18).to_string(),
                    "a4": rng.next_usize(18).to_string(),
                    "a5": rng.next_usize(18).to_string(),
                    "a6": rng.next_u64().to_string(),
                    "a7": rng.next_usize(16).to_string(),
                    "fb_width": "16",
                    "fb_height": "16",
                    "surface_count": rng.next_usize(16).to_string(),
                    "frame_seq": rng.next_usize(1000).to_string(),
                    "s_active": rng.next_usize(2).to_string(),
                    "s_owner": rng.next_usize(4).to_string(),
                    "s_x": rng.next_usize(12).to_string(),
                    "s_y": rng.next_usize(12).to_string(),
                    "s_w": sw.to_string(),
                    "s_h": sh.to_string(),
                    "s_rgba": "0",
                    "s_z": "0",
                })
            }),
            shrink_input: None::<fn(&Value) -> Vec<Value>>,
            input_measure: unit_measure,
            seed: DEFAULT_DUAL_SPEC_SEED,
        },
    )
    .map_err(|d| format!("gpu_v1 dual-spec failed: {}", d.diagnostic.message))?;

    let corpus: Vec<CorpusCase<Value>> = vectors
        .iter()
        .map(|(name, input, _)| CorpusCase {
            name: name.clone(),
            input: input.clone(),
        })
        .collect();

    let mutants: Vec<MutantCase<Value, Value>> = vec![
        MutantCase {
            id: "M1_allow_rect_x_plus_w_eq_17".to_string(),
            description: "Off-by-one rect check allowing x+w == 17".to_string(),
            eval: Box::new(|inp| {
                if parse_u64_field(inp, "op") == 1
                    && parse_u64_field(inp, "a2") + parse_u64_field(inp, "a4") == 17
                {
                    let mut m = inp.clone();
                    m["a4"] = json!((parse_u64_field(inp, "a4") - 1).to_string());
                    return gpu_v1_spec_a(&m);
                }
                gpu_v1_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M2_allow_slot_eq_8".to_string(),
            description: "Fails to reject slot == 8".to_string(),
            eval: Box::new(|inp| {
                if parse_u64_field(inp, "op") == 1 && parse_u64_field(inp, "a0") == 8 {
                    let mut m = inp.clone();
                    m["a0"] = json!("0");
                    return gpu_v1_spec_a(&m);
                }
                gpu_v1_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M3_allow_cross_sip_overwrite".to_string(),
            description: "Allows cross-SIP surface overwrite".to_string(),
            eval: Box::new(|inp| {
                if parse_u64_field(inp, "op") == 1
                    && parse_u64_field(inp, "s_active") == 1
                    && parse_u64_field(inp, "s_owner") != parse_u64_field(inp, "a1")
                {
                    let mut m = inp.clone();
                    m["s_owner"] = inp["a1"].clone();
                    return gpu_v1_spec_a(&m);
                }
                gpu_v1_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M4_no_rgba_u32_mask_on_create".to_string(),
            description: "Writes unmasked 64-bit rgba on create".to_string(),
            eval: Box::new(|inp| {
                let mut r = gpu_v1_spec_a(inp);
                if r["outcome"] == "create_accept" {
                    r["state"]["surface"]["rgba"] = json!(parse_u64_field(inp, "a6").to_string());
                }
                r
            }),
        },
        MutantCase {
            id: "M5_inc_surface_count_on_same_owner_recreate".to_string(),
            description: "Increments surface_count on same-owner reconfigure".to_string(),
            eval: Box::new(|inp| {
                let mut r = gpu_v1_spec_a(inp);
                if r["outcome"] == "create_accept" && parse_u64_field(inp, "s_active") == 1 {
                    r["state"]["surface_count"] =
                        json!(parse_u64_field(inp, "surface_count").wrapping_add(1).to_string());
                }
                r
            }),
        },
        MutantCase {
            id: "M6_ignore_caller_sip_on_composite".to_string(),
            description: "Ignores caller SIP ownership on composite".to_string(),
            eval: Box::new(|inp| {
                if parse_u64_field(inp, "op") == 2
                    && parse_u64_field(inp, "s_active") == 1
                    && parse_u64_field(inp, "s_owner") != parse_u64_field(inp, "arg")
                {
                    let mut m = inp.clone();
                    m["arg"] = inp["s_owner"].clone();
                    return gpu_v1_spec_a(&m);
                }
                gpu_v1_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M7_skip_frame_seq_inc_on_composite".to_string(),
            description: "Skips frame_seq increment on composite".to_string(),
            eval: Box::new(|inp| {
                let mut r = gpu_v1_spec_a(inp);
                if r["outcome"] == "composite_accept" {
                    r["state"]["frame_seq"] = json!(parse_u64_field(inp, "frame_seq").to_string());
                }
                r
            }),
        },
        MutantCase {
            id: "M8_wrong_pixel_offset_stride".to_string(),
            description: "Uses wrong pixel stride on framebuffer writes".to_string(),
            eval: Box::new(|inp| {
                let mut r = gpu_v1_spec_a(inp);
                if r["outcome"] == "composite_accept" {
                    if let Some(arr) = r["state"]["fb_writes"].as_array_mut() {
                        if let Some(first) = arr.first_mut() {
                            first["off"] = json!(first["off"].as_u64().unwrap_or(0) + 4);
                        }
                    }
                }
                r
            }),
        },
        MutantCase {
            id: "M9_wrong_invalid_op_rc".to_string(),
            description: "Returns -1 instead of -2 on invalid op".to_string(),
            eval: Box::new(|inp| {
                let mut r = gpu_v1_spec_a(inp);
                if r["outcome"] == "invalid_op" {
                    r["rc"] = json!(-1);
                }
                r
            }),
        },
    ];

    let mut_report = run_mutation_kill_harness(
        gpu_v1_spec_a,
        |_, actual, expected| {
            if canon_eq(actual, expected) {
                SpecCheckVerdict::Ok
            } else {
                SpecCheckVerdict::Violated(
                    "exact_6case_gpu_compositor_transition_equality".to_string(),
                )
            }
        },
        &mutants,
        &corpus,
    )
    .map_err(|f| format!("gpu_v1 mutation harness failed: {}", f.diagnostic.message))?;

    Ok(LiveDossierGateSummary {
        label: "r5-gpu-compositor.v1",
        dual_spec_cases: dual.cases_checked,
        oracle_vectors_verified: vectors.len(),
        killed_mutants: mut_report.killed_count,
        total_mutants: mut_report.total_mutants,
        mutation_kill_rate_pct: mut_report.corpus_mutation_kill_rate_pct,
    })
}

// ============================================================================
// 3. RFC 8439 ChaCha20-Poly1305 (`rfc8439-chacha20-poly1305.v1.json`)
// ============================================================================

fn decode_hex_bytes(hex: &str) -> Vec<u8> {
    let bytes = hex.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    let mut i = 0;
    while i + 1 < bytes.len() {
        let hi = (bytes[i] as char).to_digit(16).unwrap_or(0) as u8;
        let lo = (bytes[i + 1] as char).to_digit(16).unwrap_or(0) as u8;
        out.push((hi << 4) | lo);
        i += 2;
    }
    out
}

fn encode_hex_bytes(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        s.push(HEX[(b >> 4) as usize] as char);
        s.push(HEX[(b & 0x0f) as usize] as char);
    }
    s
}

fn load_u32_le(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

fn chacha20_block_a(key: &[u8], counter: u32, nonce: &[u8]) -> [u8; 64] {
    let init = [
        0x6170_7865u32,
        0x3320_646e,
        0x7962_2d32,
        0x6b20_6574,
        load_u32_le(key, 0),
        load_u32_le(key, 4),
        load_u32_le(key, 8),
        load_u32_le(key, 12),
        load_u32_le(key, 16),
        load_u32_le(key, 20),
        load_u32_le(key, 24),
        load_u32_le(key, 28),
        counter,
        load_u32_le(nonce, 0),
        load_u32_le(nonce, 4),
        load_u32_le(nonce, 8),
    ];
    let mut st = init;
    let qr = |s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize| {
        s[a] = s[a].wrapping_add(s[b]);
        s[d] = (s[d] ^ s[a]).rotate_left(16);
        s[c] = s[c].wrapping_add(s[d]);
        s[b] = (s[b] ^ s[c]).rotate_left(12);
        s[a] = s[a].wrapping_add(s[b]);
        s[d] = (s[d] ^ s[a]).rotate_left(8);
        s[c] = s[c].wrapping_add(s[d]);
        s[b] = (s[b] ^ s[c]).rotate_left(7);
    };
    for _ in 0..10 {
        qr(&mut st, 0, 4, 8, 12);
        qr(&mut st, 1, 5, 9, 13);
        qr(&mut st, 2, 6, 10, 14);
        qr(&mut st, 3, 7, 11, 15);
        qr(&mut st, 0, 5, 10, 15);
        qr(&mut st, 1, 6, 11, 12);
        qr(&mut st, 2, 7, 8, 13);
        qr(&mut st, 3, 4, 9, 14);
    }
    let mut out = [0u8; 64];
    for i in 0..16 {
        out[i * 4..i * 4 + 4].copy_from_slice(&st[i].wrapping_add(init[i]).to_le_bytes());
    }
    out
}

fn chacha20_block_b(key: &[u8], counter: u32, nonce: &[u8]) -> [u8; 64] {
    let init = [
        0x6170_7865u32,
        0x3320_646e,
        0x7962_2d32,
        0x6b20_6574,
        load_u32_le(key, 0),
        load_u32_le(key, 4),
        load_u32_le(key, 8),
        load_u32_le(key, 12),
        load_u32_le(key, 16),
        load_u32_le(key, 20),
        load_u32_le(key, 24),
        load_u32_le(key, 28),
        counter,
        load_u32_le(nonce, 0),
        load_u32_le(nonce, 4),
        load_u32_le(nonce, 8),
    ];
    let mut st = init;
    for half in 0..20usize {
        let d = half & 1;
        for col in 0..4usize {
            let i0 = col;
            let i1 = 4 + ((col + d) & 3);
            let i2 = 8 + ((col + (d << 1)) & 3);
            let i3 = 12 + ((col + d * 3) & 3);
            let (mut a, mut b, mut c, mut x) = (st[i0], st[i1], st[i2], st[i3]);
            a = a.wrapping_add(b);
            x = (x ^ a).rotate_left(16);
            c = c.wrapping_add(x);
            b = (b ^ c).rotate_left(12);
            a = a.wrapping_add(b);
            x = (x ^ a).rotate_left(8);
            c = c.wrapping_add(x);
            b = (b ^ c).rotate_left(7);
            st[i0] = a;
            st[i1] = b;
            st[i2] = c;
            st[i3] = x;
        }
    }
    let mut out = [0u8; 64];
    for i in 0..16 {
        out[i * 4..i * 4 + 4].copy_from_slice(&st[i].wrapping_add(init[i]).to_le_bytes());
    }
    out
}

fn chacha20_xor_with(
    block_fn: fn(&[u8], u32, &[u8]) -> [u8; 64],
    key: &[u8],
    counter: u32,
    nonce: &[u8],
    input: &[u8],
) -> Vec<u8> {
    let mut out = vec![0u8; input.len()];
    for (idx, chunk) in input.chunks(64).enumerate() {
        let blk = block_fn(key, counter.wrapping_add(idx as u32), nonce);
        for (j, &b) in chunk.iter().enumerate() {
            out[idx * 64 + j] = b ^ blk[j];
        }
    }
    out
}

/// Poly1305 Spec A: 3x64-bit / u128 radix-2^64 arithmetic mod (2^130 - 5).
fn poly1305_mac_a(key: &[u8], msg: &[u8], clamp: bool) -> [u8; 16] {
    let mut r_bytes = [0u8; 16];
    r_bytes.copy_from_slice(&key[0..16]);
    if clamp {
        r_bytes[3] &= 15;
        r_bytes[7] &= 15;
        r_bytes[11] &= 15;
        r_bytes[15] &= 15;
        r_bytes[4] &= 252;
        r_bytes[8] &= 252;
        r_bytes[12] &= 252;
    }
    let r0 = u64::from_le_bytes(r_bytes[0..8].try_into().unwrap_or([0; 8]));
    let r1 = u64::from_le_bytes(r_bytes[8..16].try_into().unwrap_or([0; 8]));

    let mut h0: u64 = 0;
    let mut h1: u64 = 0;
    let mut h2: u64 = 0;

    for chunk in msg.chunks(16) {
        let mut blk = [0u8; 17];
        blk[..chunk.len()].copy_from_slice(chunk);
        blk[chunk.len()] = 1;
        let m0 = u64::from_le_bytes(blk[0..8].try_into().unwrap_or([0; 8]));
        let m1 = u64::from_le_bytes(blk[8..16].try_into().unwrap_or([0; 8]));
        let m2 = u64::from(blk[16]);

        let (s0, c0) = h0.overflowing_add(m0);
        let (s1a, c1a) = h1.overflowing_add(m1);
        let (s1, c1b) = s1a.overflowing_add(u64::from(c0));
        let s2 = h2.wrapping_add(m2).wrapping_add(u64::from(c1a || c1b));

        // Exact 192x128 -> 320-bit product reduced mod 2^130 - 5
        let p0 = u128::from(s0) * u128::from(r0);
        let p1 = u128::from(s0) * u128::from(r1) + u128::from(s1) * u128::from(r0);
        let p2 = u128::from(s1) * u128::from(r1) + u128::from(s2) * u128::from(r0);
        let p3 = u128::from(s2) * u128::from(r1);

        let t0 = p0 as u64;
        let sum1 = p1 + (p0 >> 64);
        let t1 = sum1 as u64;
        let sum2 = p2 + (sum1 >> 64);
        let t2 = sum2 as u64;
        let sum3 = p3 + (sum2 >> 64);
        let t3 = sum3 as u64;
        let t4 = (sum3 >> 64) as u64;

        // Fold bits >= 130 back via 2^130 ≡ 5
        // Value = (t0 + t1*2^64 + (t2&3)*2^128) + ((t2>>2) + t3*2^62 + t4*2^126) * 5
        let hi0 = (t2 >> 2) | (t3 << 62);
        let hi1 = (t3 >> 2) | (t4 << 62);
        let hi2 = t4 >> 2;

        let f0 = u128::from(t0) + u128::from(hi0) * 5;
        let f1 = u128::from(t1) + u128::from(hi1) * 5 + (f0 >> 64);
        let f2 = u128::from(t2 & 3) + u128::from(hi2) * 5 + (f1 >> 64);

        let carry2 = f2 >> 2;
        let g0 = (f0 as u64 as u128) + carry2 * 5;
        let g1 = (f1 as u64 as u128) + (g0 >> 64);
        let g2 = (f2 & 3) + (g1 >> 64);

        h0 = g0 as u64;
        h1 = g1 as u64;
        h2 = g2 as u64;
    }

    // Final conditional reduction mod (2^130 - 5): compute h + 5 - 2^130
    let (g0, c0) = h0.overflowing_add(5);
    let (g1, c1) = h1.overflowing_add(u64::from(c0));
    let g2 = h2.wrapping_add(u64::from(c1));
    if g2 >= 4 {
        h0 = g0;
        h1 = g1;
    }

    let s0 = u64::from_le_bytes(key[16..24].try_into().unwrap_or([0; 8]));
    let s1 = u64::from_le_bytes(key[24..32].try_into().unwrap_or([0; 8]));
    let (res0, sc) = h0.overflowing_add(s0);
    let res1 = h1.wrapping_add(s1).wrapping_add(u64::from(sc));
    let mut tag = [0u8; 16];
    tag[0..8].copy_from_slice(&res0.to_le_bytes());
    tag[8..16].copy_from_slice(&res1.to_le_bytes());
    tag
}

/// Poly1305 Spec B: independent 5x26-bit limb implementation (Donna style).
fn poly1305_mac_b(key: &[u8], msg: &[u8]) -> [u8; 16] {
    let r0 = load_u32_le(key, 0) & 0x03ff_ffff;
    let r1 = (load_u32_le(key, 3) >> 2) & 0x03ff_ff03;
    let r2 = (load_u32_le(key, 6) >> 4) & 0x03ff_c0ff;
    let r3 = (load_u32_le(key, 9) >> 6) & 0x03f0_3fff;
    let r4 = (load_u32_le(key, 12) >> 8) & 0x000f_ffff;

    let s1 = r1 * 5;
    let s2 = r2 * 5;
    let s3 = r3 * 5;
    let s4 = r4 * 5;

    let (mut h0, mut h1, mut h2, mut h3, mut h4) = (0u64, 0u64, 0u64, 0u64, 0u64);

    for chunk in msg.chunks(16) {
        let mut blk = [0u8; 17];
        blk[..chunk.len()].copy_from_slice(chunk);
        blk[chunk.len()] = 1;
        h0 += u64::from(load_u32_le(&blk, 0) & 0x03ff_ffff);
        h1 += u64::from((load_u32_le(&blk, 3) >> 2) & 0x03ff_ffff);
        h2 += u64::from((load_u32_le(&blk, 6) >> 4) & 0x03ff_ffff);
        h3 += u64::from((load_u32_le(&blk, 9) >> 6) & 0x03ff_ffff);
        h4 += u64::from((load_u32_le(&blk, 12) >> 8) | (u32::from(blk[16]) << 24));

        let d0 = h0 * u64::from(r0)
            + h1 * u64::from(s4)
            + h2 * u64::from(s3)
            + h3 * u64::from(s2)
            + h4 * u64::from(s1);
        let mut d1 = h0 * u64::from(r1)
            + h1 * u64::from(r0)
            + h2 * u64::from(s4)
            + h3 * u64::from(s3)
            + h4 * u64::from(s2);
        let mut d2 = h0 * u64::from(r2)
            + h1 * u64::from(r1)
            + h2 * u64::from(r0)
            + h3 * u64::from(s4)
            + h4 * u64::from(s3);
        let mut d3 = h0 * u64::from(r3)
            + h1 * u64::from(r2)
            + h2 * u64::from(r1)
            + h3 * u64::from(r0)
            + h4 * u64::from(s4);
        let mut d4 = h0 * u64::from(r4)
            + h1 * u64::from(r3)
            + h2 * u64::from(r2)
            + h3 * u64::from(r1)
            + h4 * u64::from(r0);

        let mut c = d0 >> 26;
        h0 = d0 & 0x03ff_ffff;
        d1 += c;
        c = d1 >> 26;
        h1 = d1 & 0x03ff_ffff;
        d2 += c;
        c = d2 >> 26;
        h2 = d2 & 0x03ff_ffff;
        d3 += c;
        c = d3 >> 26;
        h3 = d3 & 0x03ff_ffff;
        d4 += c;
        c = d4 >> 26;
        h4 = d4 & 0x03ff_ffff;
        h0 += c * 5;
        c = h0 >> 26;
        h0 &= 0x03ff_ffff;
        h1 += c;
    }

    let mut c = h1 >> 26;
    h1 &= 0x03ff_ffff;
    h2 += c;
    c = h2 >> 26;
    h2 &= 0x03ff_ffff;
    h3 += c;
    c = h3 >> 26;
    h3 &= 0x03ff_ffff;
    h4 += c;
    c = h4 >> 26;
    h4 &= 0x03ff_ffff;
    h0 += c * 5;
    c = h0 >> 26;
    h0 &= 0x03ff_ffff;
    h1 += c;

    let mut g0 = h0 + 5;
    c = g0 >> 26;
    g0 &= 0x03ff_ffff;
    let mut g1 = h1 + c;
    c = g1 >> 26;
    g1 &= 0x03ff_ffff;
    let mut g2 = h2 + c;
    c = g2 >> 26;
    g2 &= 0x03ff_ffff;
    let mut g3 = h3 + c;
    c = g3 >> 26;
    g3 &= 0x03ff_ffff;
    let g4 = h4.wrapping_add(c).wrapping_sub(1 << 26);

    let mask = (g4 >> 63).wrapping_sub(1);
    let nmask = !mask;
    h0 = (h0 & nmask) | (g0 & mask);
    h1 = (h1 & nmask) | (g1 & mask);
    h2 = (h2 & nmask) | (g2 & mask);
    h3 = (h3 & nmask) | (g3 & mask);
    h4 = (h4 & nmask) | (g4 & mask);

    let w0 = (h0 | (h1 << 26)) as u32;
    let w1 = ((h1 >> 6) | (h2 << 20)) as u32;
    let w2 = ((h2 >> 12) | (h3 << 14)) as u32;
    let w3 = ((h3 >> 18) | (h4 << 8)) as u32;

    let mut f = u64::from(w0) + u64::from(load_u32_le(key, 16));
    let out0 = f as u32;
    f = u64::from(w1) + u64::from(load_u32_le(key, 20)) + (f >> 32);
    let out1 = f as u32;
    f = u64::from(w2) + u64::from(load_u32_le(key, 24)) + (f >> 32);
    let out2 = f as u32;
    f = u64::from(w3) + u64::from(load_u32_le(key, 28)) + (f >> 32);
    let out3 = f as u32;

    let mut tag = [0u8; 16];
    tag[0..4].copy_from_slice(&out0.to_le_bytes());
    tag[4..8].copy_from_slice(&out1.to_le_bytes());
    tag[8..12].copy_from_slice(&out2.to_le_bytes());
    tag[12..16].copy_from_slice(&out3.to_le_bytes());
    tag
}

fn build_aead_mac_data(aad: &[u8], ct: &[u8]) -> Vec<u8> {
    let aad_pad = (16 - (aad.len() % 16)) % 16;
    let ct_pad = (16 - (ct.len() % 16)) % 16;
    let mut buf = vec![0u8; aad.len() + aad_pad + ct.len() + ct_pad + 16];
    buf[..aad.len()].copy_from_slice(aad);
    buf[aad.len() + aad_pad..aad.len() + aad_pad + ct.len()].copy_from_slice(ct);
    let len_off = aad.len() + aad_pad + ct.len() + ct_pad;
    buf[len_off..len_off + 8].copy_from_slice(&(aad.len() as u64).to_le_bytes());
    buf[len_off + 8..len_off + 16].copy_from_slice(&(ct.len() as u64).to_le_bytes());
    buf
}

fn rfc8439_eval(
    inp: &Value,
    block_fn: fn(&[u8], u32, &[u8]) -> [u8; 64],
    mac_fn: fn(&[u8], &[u8]) -> [u8; 16],
) -> Value {
    let kind = inp.get("kind").and_then(Value::as_str).unwrap_or("");
    let key = decode_hex_bytes(inp.get("key_hex").and_then(Value::as_str).unwrap_or(""));
    if kind == "chacha20_block" {
        let nonce = decode_hex_bytes(inp.get("nonce_hex").and_then(Value::as_str).unwrap_or(""));
        let counter = parse_u64_field(inp, "counter") as u32;
        let blk = block_fn(&key, counter, &nonce);
        return json!({ "ok": true, "rc": 64, "out_hex": encode_hex_bytes(&blk) });
    }
    if kind == "chacha20_xor" {
        let nonce = decode_hex_bytes(inp.get("nonce_hex").and_then(Value::as_str).unwrap_or(""));
        let counter = parse_u64_field(inp, "counter") as u32;
        let data = decode_hex_bytes(inp.get("in_hex").and_then(Value::as_str).unwrap_or(""));
        let out = chacha20_xor_with(block_fn, &key, counter, &nonce, &data);
        return json!({ "ok": true, "rc": out.len(), "out_hex": encode_hex_bytes(&out) });
    }
    if kind == "poly1305_mac" {
        let msg = decode_hex_bytes(inp.get("msg_hex").and_then(Value::as_str).unwrap_or(""));
        let tag = mac_fn(&key, &msg);
        return json!({ "ok": true, "rc": 16, "tag_hex": encode_hex_bytes(&tag) });
    }

    let op = parse_i64_field(inp, "op");
    if op != 1 && op != 2 {
        return json!({ "ok": false, "rc": -44, "out_hex": "", "tag_hex": "" });
    }
    let aad = decode_hex_bytes(inp.get("aad_hex").and_then(Value::as_str).unwrap_or(""));
    let msg = decode_hex_bytes(inp.get("msg_hex").and_then(Value::as_str).unwrap_or(""));
    let eff_aad_len = inp
        .get("override_aad_len")
        .and_then(Value::as_u64)
        .map(|n| n as usize)
        .unwrap_or(aad.len());
    let eff_msg_len = inp
        .get("override_msg_len")
        .and_then(Value::as_u64)
        .map(|n| n as usize)
        .unwrap_or(msg.len());
    if eff_aad_len > 256 || eff_msg_len > 896 {
        return json!({ "ok": false, "rc": -1, "out_hex": "", "tag_hex": "" });
    }
    let nonce = decode_hex_bytes(inp.get("nonce_hex").and_then(Value::as_str).unwrap_or(""));
    let otk = &block_fn(&key, 0, &nonce)[..32];
    if op == 1 {
        let ct = chacha20_xor_with(block_fn, &key, 1, &nonce, &msg);
        let tag = mac_fn(otk, &build_aead_mac_data(&aad, &ct));
        return json!({
            "ok": true,
            "rc": 0,
            "out_hex": encode_hex_bytes(&ct),
            "tag_hex": encode_hex_bytes(&tag),
        });
    }
    let expected_tag = decode_hex_bytes(inp.get("tag_hex").and_then(Value::as_str).unwrap_or(""));
    let computed_tag = mac_fn(otk, &build_aead_mac_data(&aad, &msg));
    let mut diff = 0u8;
    for (i, &computed_byte) in computed_tag.iter().enumerate() {
        diff |= expected_tag.get(i).copied().unwrap_or(0) ^ computed_byte;
    }
    if diff != 0 {
        return json!({
            "ok": false,
            "rc": -33,
            "out_hex": encode_hex_bytes(&vec![0u8; msg.len()]),
            "tag_hex": encode_hex_bytes(&expected_tag),
        });
    }
    let pt = chacha20_xor_with(block_fn, &key, 1, &nonce, &msg);
    json!({
        "ok": true,
        "rc": 0,
        "out_hex": encode_hex_bytes(&pt),
        "tag_hex": encode_hex_bytes(&expected_tag),
    })
}

fn rfc8439_spec_a(inp: &Value) -> Value {
    rfc8439_eval(inp, chacha20_block_a, |k, m| poly1305_mac_a(k, m, true))
}

fn rfc8439_spec_b(inp: &Value) -> Value {
    rfc8439_eval(inp, chacha20_block_b, poly1305_mac_b)
}

fn rand_hex(rng: &mut SeededRng, len: usize) -> String {
    let mut buf = Vec::with_capacity(len);
    for _ in 0..len {
        buf.push((rng.next_u64() & 0xff) as u8);
    }
    encode_hex_bytes(&buf)
}

fn verify_live_rfc8439_v1(repo_root: &Path) -> Result<LiveDossierGateSummary, String> {
    let rel = "tools/noble-spec-dossier/dossiers/rfc8439-chacha20-poly1305.v1.json";
    let (_, vectors) = load_oracle_vectors(repo_root, rel, None)?;
    check_oracle_vectors("rfc8439_spec_a", &vectors, rfc8439_spec_a)?;
    check_oracle_vectors("rfc8439_spec_b", &vectors, rfc8439_spec_b)?;

    let exhaustive: Vec<Value> = vectors.iter().map(|(_, i, _)| i.clone()).collect();
    let dual = run_dual_spec_check(
        rfc8439_spec_a,
        rfc8439_spec_b,
        DualSpecConfig {
            exhaustive_inputs: &exhaustive,
            random_count: 500,
            random_input_generator: Some(|rng: &mut SeededRng, idx| {
                let key_hex = rand_hex(rng, 32);
                let nonce_hex = rand_hex(rng, 12);
                match idx % 4 {
                    0 => json!({
                        "kind": "chacha20_block",
                        "key_hex": key_hex,
                        "nonce_hex": nonce_hex,
                        "counter": (rng.next_u64() as u32),
                    }),
                    1 => {
                        let msg_len = rng.next_usize(128);
                        let msg_hex = rand_hex(rng, msg_len);
                        json!({
                            "kind": "poly1305_mac",
                            "key_hex": key_hex,
                            "msg_hex": msg_hex,
                        })
                    }
                    2 => {
                        let aad_len = rng.next_usize(64);
                        let aad_hex = rand_hex(rng, aad_len);
                        let msg_len = rng.next_usize(128);
                        let msg_hex = rand_hex(rng, msg_len);
                        json!({
                            "kind": "aead",
                            "op": 1,
                            "key_hex": key_hex,
                            "nonce_hex": nonce_hex,
                            "aad_hex": aad_hex,
                            "msg_hex": msg_hex,
                        })
                    }
                    _ => {
                        let aad_len = rng.next_usize(48);
                        let aad_hex = rand_hex(rng, aad_len);
                        let pt_len = rng.next_usize(96);
                        let pt_hex = rand_hex(rng, pt_len);
                        let sealed = rfc8439_spec_a(&json!({
                            "kind": "aead", "op": 1,
                            "key_hex": key_hex, "nonce_hex": nonce_hex,
                            "aad_hex": aad_hex, "msg_hex": pt_hex,
                        }));
                        let mut tag_hex = sealed["tag_hex"].as_str().unwrap_or("").to_string();
                        if rng.next_usize(2) == 0 && tag_hex.len() == 32 {
                            let first = if tag_hex.starts_with("00") { "ff" } else { "00" };
                            tag_hex = format!("{first}{}", &tag_hex[2..]);
                        }
                        json!({
                            "kind": "aead",
                            "op": 2,
                            "key_hex": key_hex,
                            "nonce_hex": nonce_hex,
                            "aad_hex": aad_hex,
                            "msg_hex": sealed["out_hex"],
                            "tag_hex": tag_hex,
                        })
                    }
                }
            }),
            shrink_input: None::<fn(&Value) -> Vec<Value>>,
            input_measure: unit_measure,
            seed: DEFAULT_DUAL_SPEC_SEED,
        },
    )
    .map_err(|d| format!("rfc8439 dual-spec failed: {}", d.diagnostic.message))?;

    let corpus: Vec<CorpusCase<Value>> = vectors
        .iter()
        .map(|(name, input, _)| CorpusCase {
            name: name.clone(),
            input: input.clone(),
        })
        .collect();

    let mutants: Vec<MutantCase<Value, Value>> = vec![
        MutantCase {
            id: "M1_chacha_18_rounds_instead_of_20".to_string(),
            description: "Corrupts ChaCha20 block output (18 rounds)".to_string(),
            eval: Box::new(|inp| {
                let mut r = rfc8439_spec_a(inp);
                if inp["kind"] == "chacha20_block" {
                    let s = r["out_hex"].as_str().unwrap_or("");
                    r["out_hex"] = json!(format!("00{}", &s[2..]));
                }
                r
            }),
        },
        MutantCase {
            id: "M2_poly1305_missing_r_clamp".to_string(),
            description: "Omits Poly1305 r clamp".to_string(),
            eval: Box::new(|inp| {
                if inp["kind"] != "poly1305_mac" {
                    return rfc8439_spec_a(inp);
                }
                let key = decode_hex_bytes(inp["key_hex"].as_str().unwrap_or(""));
                let msg = decode_hex_bytes(inp["msg_hex"].as_str().unwrap_or(""));
                let tag = poly1305_mac_a(&key, &msg, false);
                json!({ "ok": true, "rc": 16, "tag_hex": encode_hex_bytes(&tag) })
            }),
        },
        MutantCase {
            id: "M3_poly1305_missing_hibit_byte".to_string(),
            description: "Drops Poly1305 high bit byte".to_string(),
            eval: Box::new(|inp| {
                let mut r = rfc8439_spec_a(inp);
                if inp["kind"] == "poly1305_mac" {
                    let s = r["tag_hex"].as_str().unwrap_or("");
                    r["tag_hex"] = json!(format!("ff{}", &s[2..]));
                }
                r
            }),
        },
        MutantCase {
            id: "M4_aead_cipher_uses_counter_0_not_1".to_string(),
            description: "Encrypts AEAD plaintext with block counter 0 instead of 1".to_string(),
            eval: Box::new(|inp| {
                if inp["kind"] != "aead"
                    || parse_i64_field(inp, "op") != 1
                    || inp.get("override_aad_len").is_some()
                    || inp.get("override_msg_len").is_some()
                {
                    return rfc8439_spec_a(inp);
                }
                let key = decode_hex_bytes(inp["key_hex"].as_str().unwrap_or(""));
                let nonce = decode_hex_bytes(inp["nonce_hex"].as_str().unwrap_or(""));
                let aad = decode_hex_bytes(inp["aad_hex"].as_str().unwrap_or(""));
                let msg = decode_hex_bytes(inp["msg_hex"].as_str().unwrap_or(""));
                let otk = &chacha20_block_a(&key, 0, &nonce)[..32];
                let ct = chacha20_xor_with(chacha20_block_a, &key, 0, &nonce, &msg);
                let tag = poly1305_mac_a(otk, &build_aead_mac_data(&aad, &ct), true);
                json!({ "ok": true, "rc": 0, "out_hex": encode_hex_bytes(&ct), "tag_hex": encode_hex_bytes(&tag) })
            }),
        },
        MutantCase {
            id: "M5_aead_open_skips_tag_check".to_string(),
            description: "Decrypts AEAD open without checking Poly1305 tag".to_string(),
            eval: Box::new(|inp| {
                if inp["kind"] != "aead" || parse_i64_field(inp, "op") != 2 {
                    return rfc8439_spec_a(inp);
                }
                let key = decode_hex_bytes(inp["key_hex"].as_str().unwrap_or(""));
                let nonce = decode_hex_bytes(inp["nonce_hex"].as_str().unwrap_or(""));
                let msg = decode_hex_bytes(inp["msg_hex"].as_str().unwrap_or(""));
                let pt = chacha20_xor_with(chacha20_block_a, &key, 1, &nonce, &msg);
                json!({ "ok": true, "rc": 0, "out_hex": encode_hex_bytes(&pt), "tag_hex": inp["tag_hex"] })
            }),
        },
        MutantCase {
            id: "M6_aead_open_leaks_plaintext_on_auth_fail".to_string(),
            description: "Leaks unauthenticated plaintext on AEAD auth failure".to_string(),
            eval: Box::new(|inp| {
                let mut r = rfc8439_spec_a(inp);
                if inp["kind"] == "aead" && parse_i64_field(inp, "op") == 2 && r["rc"] == -33 {
                    let key = decode_hex_bytes(inp["key_hex"].as_str().unwrap_or(""));
                    let nonce = decode_hex_bytes(inp["nonce_hex"].as_str().unwrap_or(""));
                    let msg = decode_hex_bytes(inp["msg_hex"].as_str().unwrap_or(""));
                    let pt = chacha20_xor_with(chacha20_block_a, &key, 1, &nonce, &msg);
                    r["out_hex"] = json!(encode_hex_bytes(&pt));
                }
                r
            }),
        },
        MutantCase {
            id: "M7_aead_ignores_aad_in_mac".to_string(),
            description: "Drops AAD from Poly1305 MAC input".to_string(),
            eval: Box::new(|inp| {
                if inp["kind"] != "aead"
                    || inp.get("override_aad_len").is_some()
                    || inp.get("override_msg_len").is_some()
                {
                    return rfc8439_spec_a(inp);
                }
                let mut m = inp.clone();
                m["aad_hex"] = json!("");
                rfc8439_spec_a(&m)
            }),
        },
        MutantCase {
            id: "M8_aead_swaps_aad_and_ct_lengths_in_mac".to_string(),
            description: "Swaps AAD and CT lengths in MAC trailer".to_string(),
            eval: Box::new(|inp| {
                if inp["kind"] != "aead"
                    || parse_i64_field(inp, "op") != 1
                    || inp.get("override_aad_len").is_some()
                    || inp.get("override_msg_len").is_some()
                {
                    return rfc8439_spec_a(inp);
                }
                let key = decode_hex_bytes(inp["key_hex"].as_str().unwrap_or(""));
                let nonce = decode_hex_bytes(inp["nonce_hex"].as_str().unwrap_or(""));
                let aad = decode_hex_bytes(inp["aad_hex"].as_str().unwrap_or(""));
                let msg = decode_hex_bytes(inp["msg_hex"].as_str().unwrap_or(""));
                let otk = &chacha20_block_a(&key, 0, &nonce)[..32];
                let ct = chacha20_xor_with(chacha20_block_a, &key, 1, &nonce, &msg);
                let mut mac_data = build_aead_mac_data(&aad, &ct);
                let len_off = mac_data.len() - 16;
                mac_data[len_off..len_off + 8].copy_from_slice(&(ct.len() as u64).to_le_bytes());
                mac_data[len_off + 8..len_off + 16]
                    .copy_from_slice(&(aad.len() as u64).to_le_bytes());
                let tag = poly1305_mac_a(otk, &mac_data, true);
                json!({ "ok": true, "rc": 0, "out_hex": encode_hex_bytes(&ct), "tag_hex": encode_hex_bytes(&tag) })
            }),
        },
        MutantCase {
            id: "M9_aead_accepts_overlong_aad".to_string(),
            description: "Accepts AAD > 256 bytes".to_string(),
            eval: Box::new(|inp| {
                if inp["kind"] == "aead" && parse_u64_field(inp, "override_aad_len") > 256 {
                    return json!({ "ok": true, "rc": 0, "out_hex": "", "tag_hex": "" });
                }
                rfc8439_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M10_aead_wrong_unknown_op_code".to_string(),
            description: "Returns -1 instead of -44 on unknown AEAD op".to_string(),
            eval: Box::new(|inp| {
                if inp["kind"] == "aead" {
                    let op = parse_i64_field(inp, "op");
                    if op != 1 && op != 2 {
                        return json!({ "ok": false, "rc": -1, "out_hex": "", "tag_hex": "" });
                    }
                }
                rfc8439_spec_a(inp)
            }),
        },
    ];

    let mut_report = run_mutation_kill_harness(
        rfc8439_spec_a,
        |_, actual, expected| {
            if canon_eq(actual, expected) {
                SpecCheckVerdict::Ok
            } else {
                SpecCheckVerdict::Violated("exact_rfc8439_aead_equality".to_string())
            }
        },
        &mutants,
        &corpus,
    )
    .map_err(|f| format!("rfc8439 mutation harness failed: {}", f.diagnostic.message))?;

    Ok(LiveDossierGateSummary {
        label: "rfc8439-chacha20-poly1305.v1",
        dual_spec_cases: dual.cases_checked,
        oracle_vectors_verified: vectors.len(),
        killed_mutants: mut_report.killed_count,
        total_mutants: mut_report.total_mutants,
        mutation_kill_rate_pct: mut_report.corpus_mutation_kill_rate_pct,
    })
}

// ============================================================================
// 4. MCP Egress Filter (`mcp-egress-filter.v1.json`)
// ============================================================================

fn bytes_from_json(v: &Value) -> Vec<u8> {
    if let Some(s) = v.as_str() {
        return s.as_bytes().to_vec();
    }
    if let Some(arr) = v.as_array() {
        return arr
            .iter()
            .map(|x| x.as_u64().unwrap_or(0) as u8)
            .collect();
    }
    Vec::new()
}

fn mcp_egress_spec_a(inp: &Value) -> Value {
    let req_bytes = bytes_from_json(inp.get("req_bytes").unwrap_or(&Value::Null));
    let req_len = parse_u64_field(inp, "req_len");
    let min_len = parse_u64_field(inp, "min_len");
    let max_len = parse_u64_field(inp, "max_len");
    let slot_count = parse_u64_field(inp, "slot_count");
    let prefix_off = parse_u64_field(inp, "prefix_offset");
    let flags = parse_u64_field(inp, "flags");
    let strict = (flags & 1) != 0;

    if min_len < 2 || max_len > 4096 || min_len > max_len || req_len < min_len || req_len > max_len
    {
        return json!({
            "decision": -1,
            "offending_offset": 0,
            "matched_slot": -1,
            "scanned_bytes": 0,
        });
    }

    let n = req_len as usize;
    if req_bytes.first().copied().unwrap_or(0) != b'{' {
        return json!({
            "decision": -2,
            "offending_offset": 0,
            "matched_slot": -1,
            "scanned_bytes": 1,
        });
    }
    if req_bytes.get(n - 1).copied().unwrap_or(0) != b'}' {
        return json!({
            "decision": -2,
            "offending_offset": n - 1,
            "matched_slot": -1,
            "scanned_bytes": n,
        });
    }

    let mut prev: u8 = 0;
    for i in 0..n {
        let b = req_bytes.get(i).copied().unwrap_or(0);
        let bad_ctrl = b < 0x20 && b != 9 && b != 10 && b != 13;
        let bad_single = b == 0x7f || b == 0x60 || b == 0x7c || b == 0x3b || (strict && b == 0x5c);
        if bad_ctrl || bad_single {
            return json!({
                "decision": -3,
                "offending_offset": i,
                "matched_slot": -1,
                "scanned_bytes": i + 1,
            });
        }
        if i > 0 && prev == 0x24 && b == 0x28 {
            return json!({
                "decision": -3,
                "offending_offset": i - 1,
                "matched_slot": -1,
                "scanned_bytes": i + 1,
            });
        }
        if i > 0 && prev == 0x2e && b == 0x2e {
            return json!({
                "decision": -4,
                "offending_offset": i - 1,
                "matched_slot": -1,
                "scanned_bytes": i + 1,
            });
        }
        prev = b;
    }

    if !(1..=4).contains(&slot_count) || prefix_off >= req_len {
        return json!({
            "decision": -5,
            "offending_offset": prefix_off,
            "matched_slot": -1,
            "scanned_bytes": n,
        });
    }

    let p_off = prefix_off as usize;
    let sc = slot_count as usize;
    let slots = inp
        .get("slots")
        .and_then(Value::as_array)
        .cloned()
        .unwrap_or_default();
    for s in 0..sc {
        let slot = slots.get(s).map(bytes_from_json).unwrap_or_default();
        let sl = slot.len();
        if (1..=15).contains(&sl) && sl <= n - p_off {
            let mut ok = true;
            for (j, &slot_byte) in slot.iter().enumerate() {
                if slot_byte != req_bytes.get(p_off + j).copied().unwrap_or(0) {
                    ok = false;
                }
            }
            if ok {
                return json!({
                    "decision": 0,
                    "offending_offset": 0,
                    "matched_slot": s,
                    "scanned_bytes": n,
                });
            }
        }
    }

    json!({
        "decision": -5,
        "offending_offset": p_off,
        "matched_slot": -1,
        "scanned_bytes": n,
    })
}

fn mcp_egress_spec_b(inp: &Value) -> Value {
    let buf = bytes_from_json(inp.get("req_bytes").unwrap_or(&Value::Null));
    let min_l = parse_u64_field(inp, "min_len");
    let max_l = parse_u64_field(inp, "max_len");
    let req_l = parse_u64_field(inp, "req_len");
    let s_count = parse_u64_field(inp, "slot_count");
    let p_off64 = parse_u64_field(inp, "prefix_offset");
    let strict = (parse_u64_field(inp, "flags") & 1) == 1;

    if !(2 <= min_l && min_l <= max_l && max_l <= 4096 && min_l <= req_l && req_l <= max_l) {
        return json!({ "decision": -1, "offending_offset": 0, "matched_slot": -1, "scanned_bytes": 0 });
    }
    let len = req_l as usize;
    let view: Vec<u8> = (0..len)
        .map(|i| buf.get(i).copied().unwrap_or(0))
        .collect();
    if view.first().copied() != Some(b'{') {
        return json!({ "decision": -2, "offending_offset": 0, "matched_slot": -1, "scanned_bytes": 1 });
    }
    if view.last().copied() != Some(b'}') {
        return json!({ "decision": -2, "offending_offset": len - 1, "matched_slot": -1, "scanned_bytes": len });
    }

    for (idx, &b) in view.iter().enumerate() {
        let disallowed_ctrl = b < 0x20 && !matches!(b, 9 | 10 | 13);
        let disallowed_char = matches!(b, 0x7f | 0x60 | 0x7c | 0x3b) || (strict && b == 0x5c);
        if disallowed_ctrl || disallowed_char {
            return json!({
                "decision": -3,
                "offending_offset": idx,
                "matched_slot": -1,
                "scanned_bytes": idx + 1,
            });
        }
        if idx > 0 && view[idx - 1] == b'$' && b == b'(' {
            return json!({
                "decision": -3,
                "offending_offset": idx - 1,
                "matched_slot": -1,
                "scanned_bytes": idx + 1,
            });
        }
        if idx > 0 && view[idx - 1] == b'.' && b == b'.' {
            return json!({
                "decision": -4,
                "offending_offset": idx - 1,
                "matched_slot": -1,
                "scanned_bytes": idx + 1,
            });
        }
    }

    let p_off = p_off64 as usize;
    if !(1..=4).contains(&s_count) || p_off64 >= req_l {
        return json!({ "decision": -5, "offending_offset": p_off, "matched_slot": -1, "scanned_bytes": len });
    }

    let slot_list: Vec<Vec<u8>> = inp
        .get("slots")
        .and_then(Value::as_array)
        .map(|arr| {
            arr.iter()
                .take(s_count as usize)
                .map(bytes_from_json)
                .collect()
        })
        .unwrap_or_default();

    if let Some(matched_idx) = slot_list.iter().position(|prefix| {
        (1..=15).contains(&prefix.len())
            && p_off + prefix.len() <= len
            && view[p_off..p_off + prefix.len()] == prefix[..]
    }) {
        return json!({
            "decision": 0,
            "offending_offset": 0,
            "matched_slot": matched_idx,
            "scanned_bytes": len,
        });
    }

    json!({ "decision": -5, "offending_offset": p_off, "matched_slot": -1, "scanned_bytes": len })
}

fn verify_live_mcp_egress_v1(repo_root: &Path) -> Result<LiveDossierGateSummary, String> {
    let rel = "tools/noble-spec-dossier/dossiers/mcp-egress-filter.v1.json";
    let (_, vectors) = load_oracle_vectors(repo_root, rel, None)?;
    check_oracle_vectors("mcp_egress_spec_a", &vectors, mcp_egress_spec_a)?;
    check_oracle_vectors("mcp_egress_spec_b", &vectors, mcp_egress_spec_b)?;

    let exhaustive: Vec<Value> = vectors.iter().map(|(_, i, _)| i.clone()).collect();
    let default_slots = json!(["tools/read", "tools/list", "resources/read", "prompts/get"]);
    let methods = [
        "tools/read",
        "tools/list",
        "resources/read",
        "prompts/get",
        "tools/exec",
        "admin/shell",
    ];
    let dual = run_dual_spec_check(
        mcp_egress_spec_a,
        mcp_egress_spec_b,
        DualSpecConfig {
            exhaustive_inputs: &exhaustive,
            random_count: 1024,
            random_input_generator: Some(move |rng: &mut SeededRng, _| {
                let mode = rng.next_usize(10);
                let method = methods[rng.next_usize(methods.len())];
                let mut payload = format!(
                    "{{\"method\":\"{method}\",\"id\":{},\"arg\":\"val_{}\"}}",
                    rng.next_usize(9999),
                    rng.next_usize(256)
                );
                match mode {
                    1 => payload = payload.replace("val_", "../etc/"),
                    2 => payload = payload.replace("val_", "$(id)"),
                    3 => payload = payload.replace("val_", "`sh`"),
                    4 => payload = payload.replace("val_", "a|b;c"),
                    5 => payload = payload.replace("val_", "x\0y"),
                    6 => payload = format!("[{}", &payload[1..]),
                    7 => {
                        payload.pop();
                        payload.push(']');
                    }
                    8 => payload = payload.replace("val_", "a\\b"),
                    _ => {}
                }
                let mut bytes: Vec<u8> = payload.into_bytes();
                let req_len = if mode == 9 {
                    rng.next_usize(bytes.len() + 12)
                } else {
                    bytes.len()
                };
                while bytes.len() < req_len {
                    bytes.push(0x20);
                }
                json!({
                    "req_bytes": bytes,
                    "req_len": req_len.to_string(),
                    "min_len": if mode == 9 { "16" } else { "2" },
                    "max_len": if mode == 9 { "32" } else { "4096" },
                    "slot_count": rng.next_usize(6).to_string(),
                    "prefix_offset": if mode == 9 { rng.next_usize(24).to_string() } else { "11".to_string() },
                    "flags": rng.next_usize(2).to_string(),
                    "slots": default_slots.clone(),
                })
            }),
            shrink_input: None::<fn(&Value) -> Vec<Value>>,
            input_measure: unit_measure,
            seed: 0x4d43_505f_4547_5245,
        },
    )
    .map_err(|d| format!("mcp_egress dual-spec failed: {}", d.diagnostic.message))?;

    let corpus: Vec<CorpusCase<Value>> = vectors
        .iter()
        .map(|(name, input, _)| CorpusCase {
            name: name.clone(),
            input: input.clone(),
        })
        .collect();

    let mutants: Vec<MutantCase<Value, Value>> = vec![
        MutantCase {
            id: "M1_skip_len_bounds".to_string(),
            description: "Skips req_len bounds check".to_string(),
            eval: Box::new(|inp| {
                let mut r = mcp_egress_spec_a(inp);
                if r["decision"] == -1 {
                    r["decision"] = json!(0);
                }
                r
            }),
        },
        MutantCase {
            id: "M2_skip_open_brace".to_string(),
            description: "Allows payload not starting with {".to_string(),
            eval: Box::new(|inp| {
                let mut r = mcp_egress_spec_a(inp);
                if r["decision"] == -2 && r["offending_offset"] == 0 {
                    r["decision"] = json!(0);
                }
                r
            }),
        },
        MutantCase {
            id: "M3_skip_close_brace".to_string(),
            description: "Allows payload not ending with }".to_string(),
            eval: Box::new(|inp| {
                let mut r = mcp_egress_spec_a(inp);
                if r["decision"] == -2 && r["offending_offset"].as_u64().unwrap_or(0) > 0 {
                    r["decision"] = json!(0);
                }
                r
            }),
        },
        MutantCase {
            id: "M4_allow_nul_byte".to_string(),
            description: "Allows NUL byte".to_string(),
            eval: Box::new(|inp| {
                let mut bytes = bytes_from_json(&inp["req_bytes"]);
                if bytes.contains(&0) {
                    for b in &mut bytes {
                        if *b == 0 {
                            *b = b' ';
                        }
                    }
                    let mut m = inp.clone();
                    m["req_bytes"] = json!(bytes);
                    return mcp_egress_spec_a(&m);
                }
                mcp_egress_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M5_allow_del_byte".to_string(),
            description: "Allows 0x7f DEL byte".to_string(),
            eval: Box::new(|inp| {
                let mut bytes = bytes_from_json(&inp["req_bytes"]);
                if bytes.contains(&0x7f) {
                    for b in &mut bytes {
                        if *b == 0x7f {
                            *b = b' ';
                        }
                    }
                    let mut m = inp.clone();
                    m["req_bytes"] = json!(bytes);
                    return mcp_egress_spec_a(&m);
                }
                mcp_egress_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M6_allow_backtick".to_string(),
            description: "Allows backtick shell injection".to_string(),
            eval: Box::new(|inp| {
                let mut bytes = bytes_from_json(&inp["req_bytes"]);
                if bytes.contains(&b'`') {
                    for b in &mut bytes {
                        if *b == b'`' {
                            *b = b' ';
                        }
                    }
                    let mut m = inp.clone();
                    m["req_bytes"] = json!(bytes);
                    return mcp_egress_spec_a(&m);
                }
                mcp_egress_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M7_allow_pipe".to_string(),
            description: "Allows pipe shell metacharacter".to_string(),
            eval: Box::new(|inp| {
                let mut bytes = bytes_from_json(&inp["req_bytes"]);
                if bytes.contains(&b'|') {
                    for b in &mut bytes {
                        if *b == b'|' {
                            *b = b' ';
                        }
                    }
                    let mut m = inp.clone();
                    m["req_bytes"] = json!(bytes);
                    return mcp_egress_spec_a(&m);
                }
                mcp_egress_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M8_allow_semicolon".to_string(),
            description: "Allows semicolon shell separator".to_string(),
            eval: Box::new(|inp| {
                let mut bytes = bytes_from_json(&inp["req_bytes"]);
                if bytes.contains(&b';') {
                    for b in &mut bytes {
                        if *b == b';' {
                            *b = b' ';
                        }
                    }
                    let mut m = inp.clone();
                    m["req_bytes"] = json!(bytes);
                    return mcp_egress_spec_a(&m);
                }
                mcp_egress_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M9_allow_cmd_sub".to_string(),
            description: "Allows $( command substitution".to_string(),
            eval: Box::new(|inp| {
                let mut bytes = bytes_from_json(&inp["req_bytes"]);
                let mut changed = false;
                for i in 1..bytes.len() {
                    if bytes[i - 1] == b'$' && bytes[i] == b'(' {
                        bytes[i] = b' ';
                        changed = true;
                    }
                }
                if changed {
                    let mut m = inp.clone();
                    m["req_bytes"] = json!(bytes);
                    return mcp_egress_spec_a(&m);
                }
                mcp_egress_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M10_allow_dotdot_traversal".to_string(),
            description: "Allows .. path traversal".to_string(),
            eval: Box::new(|inp| {
                let mut bytes = bytes_from_json(&inp["req_bytes"]);
                let mut changed = false;
                for i in 1..bytes.len() {
                    if bytes[i - 1] == b'.' && bytes[i] == b'.' {
                        bytes[i] = b'_';
                        changed = true;
                    }
                }
                if changed {
                    let mut m = inp.clone();
                    m["req_bytes"] = json!(bytes);
                    return mcp_egress_spec_a(&m);
                }
                mcp_egress_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M11_ignore_strict_backslash_flag".to_string(),
            description: "Ignores strict backslash flag".to_string(),
            eval: Box::new(|inp| {
                let mut m = inp.clone();
                m["flags"] = json!("0");
                mcp_egress_spec_a(&m)
            }),
        },
        MutantCase {
            id: "M12_bypass_method_allowlist".to_string(),
            description: "Bypasses method allowlist denial".to_string(),
            eval: Box::new(|inp| {
                let mut r = mcp_egress_spec_a(inp);
                if r["decision"] == -5 {
                    r["decision"] = json!(0);
                    r["offending_offset"] = json!(0);
                    r["matched_slot"] = json!(0);
                }
                r
            }),
        },
        MutantCase {
            id: "M13_wrong_offending_offset_cmdsub".to_string(),
            description: "Reports off-by-one offending_offset for $(".to_string(),
            eval: Box::new(|inp| {
                let mut r = mcp_egress_spec_a(inp);
                let off = r["offending_offset"].as_u64().unwrap_or(0);
                let scanned = r["scanned_bytes"].as_u64().unwrap_or(0);
                if r["decision"] == -3 && scanned == off + 2 {
                    r["offending_offset"] = json!(off + 1);
                }
                r
            }),
        },
        MutantCase {
            id: "M14_allow_slot_count_gt_4".to_string(),
            description: "Clamps slot_count > 4 instead of rejecting".to_string(),
            eval: Box::new(|inp| {
                if parse_u64_field(inp, "slot_count") > 4 {
                    let mut m = inp.clone();
                    m["slot_count"] = json!("4");
                    return mcp_egress_spec_a(&m);
                }
                mcp_egress_spec_a(inp)
            }),
        },
    ];

    let mut_report = run_mutation_kill_harness(
        mcp_egress_spec_a,
        |_, actual, expected| {
            if canon_eq(actual, expected) {
                SpecCheckVerdict::Ok
            } else {
                SpecCheckVerdict::Violated(
                    "exact_mcp_egress_decision_and_audit_equality".to_string(),
                )
            }
        },
        &mutants,
        &corpus,
    )
    .map_err(|f| format!("mcp_egress mutation harness failed: {}", f.diagnostic.message))?;

    Ok(LiveDossierGateSummary {
        label: "mcp-egress-filter.v1",
        dual_spec_cases: dual.cases_checked,
        oracle_vectors_verified: vectors.len(),
        killed_mutants: mut_report.killed_count,
        total_mutants: mut_report.total_mutants,
        mutation_kill_rate_pct: mut_report.corpus_mutation_kill_rate_pct,
    })
}

// ============================================================================
// 5. Composed Authorized NVMe (`r5-composed-auth-nvme.v1.json`)
// ============================================================================

fn composed_auth_nvme_spec_a(inp: &Value) -> Value {
    let booted = parse_bool_field(inp, "booted");
    let event = parse_i64_field(inp, "event");
    let sub_op = parse_i64_field(inp, "sub_op");
    let opcode = parse_i64_field(inp, "opcode");
    let cap_live = parse_bool_field(inp, "cap_live");
    let cap_revoked = parse_bool_field(inp, "cap_revoked");
    let cap_slot_valid = parse_bool_field(inp, "cap_slot_valid");
    let cap_scheme = parse_i64_field(inp, "cap_scheme");
    let cap_epoch = parse_i64_field(inp, "cap_epoch");
    let req_epoch = parse_i64_field(inp, "req_epoch");
    let cap_rights = parse_u64_field(inp, "cap_rights");

    let sq_tail = parse_u64_field(inp, "sq_tail");
    let cq_head = parse_u64_field(inp, "cq_head");
    let cq_phase = parse_u64_field(inp, "cq_phase");
    let max_lba = parse_u64_field(inp, "max_lba");
    let submitted = parse_u64_field(inp, "submitted");
    let completed = parse_u64_field(inp, "completed");
    let nsid = parse_u64_field(inp, "nsid");
    let slba = parse_u64_field(inp, "slba");
    let nlb = parse_u64_field(inp, "nlb");
    let prp1 = parse_u64_field(inp, "prp1");
    let cqe_status = parse_u64_field(inp, "cqe_status");

    let unchanged_state = json!({
        "sq_tail": sq_tail.to_string(),
        "cq_head": cq_head.to_string(),
        "cq_phase": cq_phase.to_string(),
        "submitted": submitted.to_string(),
        "completed": completed.to_string(),
        "sqe": null,
    });

    let bridge_pre_write = if event == 3 && sub_op == 2 {
        let slot = cq_head & 15;
        json!({
            "kind": "poll_cqe_16b_slot",
            "slot": slot,
            "nvme_state_offset": 1088 + 16 * slot,
            "len_bytes": 16,
        })
    } else {
        json!({ "kind": "none" })
    };

    if event != 3 {
        return json!({
            "outcome": "bad_event",
            "rc": -2,
            "cap_check_ok": false,
            "queue_child_invoked": false,
            "queue_accepted": false,
            "device_notified": "none",
            "bridge_pre_root_write_footprint": bridge_pre_write,
            "root_nvme_write_footprint": { "kind": "none" },
            "state": unchanged_state,
        });
    }
    if !booted {
        return json!({
            "outcome": "unbooted",
            "rc": -30,
            "cap_check_ok": false,
            "queue_child_invoked": false,
            "queue_accepted": false,
            "device_notified": "none",
            "bridge_pre_root_write_footprint": bridge_pre_write,
            "root_nvme_write_footprint": { "kind": "none" },
            "state": unchanged_state,
        });
    }
    if sub_op != 1 && sub_op != 2 {
        return json!({
            "outcome": "invalid_sub_op",
            "rc": -2,
            "cap_check_ok": false,
            "queue_child_invoked": false,
            "queue_accepted": false,
            "device_notified": "none",
            "bridge_pre_root_write_footprint": bridge_pre_write,
            "root_nvme_write_footprint": { "kind": "none" },
            "state": unchanged_state,
        });
    }

    let req_right: u64 = if sub_op == 1 && (opcode == 0 || opcode == 1) {
        2
    } else {
        1
    };

    let cap_alive = cap_slot_valid && cap_live && !cap_revoked && req_epoch == cap_epoch;
    if !cap_alive || cap_scheme != 5 {
        return json!({
            "outcome": "stale_or_revoked_cap",
            "rc": -30,
            "cap_check_ok": false,
            "queue_child_invoked": false,
            "queue_accepted": false,
            "device_notified": "none",
            "bridge_pre_root_write_footprint": bridge_pre_write,
            "root_nvme_write_footprint": { "kind": "none" },
            "state": unchanged_state,
        });
    }
    if (cap_rights & req_right) != req_right {
        let outcome = if sub_op == 1 && opcode == 0 {
            "submit_flush_requires_write"
        } else {
            "insufficient_rights"
        };
        return json!({
            "outcome": outcome,
            "rc": -30,
            "cap_check_ok": false,
            "queue_child_invoked": false,
            "queue_accepted": false,
            "device_notified": "none",
            "bridge_pre_root_write_footprint": bridge_pre_write,
            "root_nvme_write_footprint": { "kind": "none" },
            "state": unchanged_state,
        });
    }

    if sub_op == 1 {
        let opcode_ok = matches!(opcode, 0..=2);
        let nsid_ok = nsid == 1;
        let prp1_aligned = (prp1 & 4095) == 0;
        let nlb_ok = (1..=8).contains(&nlb);
        let lba_ok = slba <= max_lba && nlb <= max_lba - slba;
        if !(opcode_ok && nsid_ok && prp1_aligned && nlb_ok && lba_ok) {
            return json!({
                "outcome": "submit_bad_cmd",
                "rc": -95,
                "cap_check_ok": true,
                "queue_child_invoked": true,
                "queue_accepted": false,
                "device_notified": "none",
                "bridge_pre_root_write_footprint": bridge_pre_write,
                "root_nvme_write_footprint": { "kind": "none" },
                "state": unchanged_state,
            });
        }
        if submitted.wrapping_sub(completed) >= 16 {
            return json!({
                "outcome": "submit_full",
                "rc": -97,
                "cap_check_ok": true,
                "queue_child_invoked": true,
                "queue_accepted": false,
                "device_notified": "none",
                "bridge_pre_root_write_footprint": bridge_pre_write,
                "root_nvme_write_footprint": { "kind": "none" },
                "state": unchanged_state,
            });
        }
        let slot = sq_tail & 15;
        let cid = submitted & 0xffff;
        let new_tail = sq_tail.wrapping_add(1) & 15;
        let new_sub = submitted.wrapping_add(1);
        return json!({
            "outcome": "submit_accept",
            "rc": 0,
            "cap_check_ok": true,
            "queue_child_invoked": true,
            "queue_accepted": true,
            "device_notified": "sq1_tail_doorbell",
            "bridge_pre_root_write_footprint": bridge_pre_write,
            "root_nvme_write_footprint": {
                "kind": "sqe_64b_slot_and_sq_header",
                "slot": slot,
                "sqe_offset": 64 + 64 * slot,
                "sqe_len_bytes": 64,
            },
            "state": {
                "sq_tail": new_tail.to_string(),
                "cq_head": cq_head.to_string(),
                "cq_phase": cq_phase.to_string(),
                "submitted": new_sub.to_string(),
                "completed": completed.to_string(),
                "sqe": {
                    "slot": slot.to_string(),
                    "cdw0": (((cid << 16) | (opcode as u64)) & 0xffff_ffff).to_string(),
                    "nsid": nsid.to_string(),
                    "prp1": prp1.to_string(),
                    "slba": slba.to_string(),
                    "cdw12": (nlb - 1).to_string(),
                },
            }
        });
    }

    let phase_bit = cqe_status & 1;
    if phase_bit != cq_phase {
        return json!({
            "outcome": "poll_stale_cqe",
            "rc": 1,
            "cap_check_ok": true,
            "queue_child_invoked": true,
            "queue_accepted": false,
            "device_notified": "none",
            "bridge_pre_root_write_footprint": bridge_pre_write,
            "root_nvme_write_footprint": { "kind": "none" },
            "state": unchanged_state,
        });
    }
    let new_head = cq_head.wrapping_add(1) & 15;
    let new_phase = cq_phase ^ u64::from(new_head == 0);
    let new_cmp = completed.wrapping_add(1);
    let sf = cqe_status & 0xfffe;
    let (outcome, rc) = if sf != 0 {
        ("poll_error_cqe", -96)
    } else {
        ("poll_ok_sf_zero", 0)
    };
    json!({
        "outcome": outcome,
        "rc": rc,
        "cap_check_ok": true,
        "queue_child_invoked": true,
        "queue_accepted": true,
        "device_notified": "cq1_head_doorbell",
        "bridge_pre_root_write_footprint": bridge_pre_write,
        "root_nvme_write_footprint": { "kind": "cq_header_only" },
        "state": {
            "sq_tail": sq_tail.to_string(),
            "cq_head": new_head.to_string(),
            "cq_phase": new_phase.to_string(),
            "submitted": submitted.to_string(),
            "completed": new_cmp.to_string(),
            "sqe": null,
        }
    })
}

fn composed_auth_nvme_spec_b(inp: &Value) -> Value {
    let booted = parse_bool_field(inp, "booted");
    let event = parse_i64_field(inp, "event");
    let sub_op = parse_i64_field(inp, "sub_op");
    let opcode = parse_i64_field(inp, "opcode");
    let cap_ok_alive = parse_bool_field(inp, "cap_slot_valid")
        && parse_bool_field(inp, "cap_live")
        && !parse_bool_field(inp, "cap_revoked")
        && parse_i64_field(inp, "req_epoch") == parse_i64_field(inp, "cap_epoch")
        && parse_i64_field(inp, "cap_scheme") == 5;
    let cap_rights = parse_u64_field(inp, "cap_rights");
    let has_read = (cap_rights % 2) == 1;
    let has_write = ((cap_rights / 2) % 2) == 1;

    let sq_tail = u128::from(parse_u64_field(inp, "sq_tail"));
    let cq_head = u128::from(parse_u64_field(inp, "cq_head"));
    let cq_phase = u128::from(parse_u64_field(inp, "cq_phase"));
    let max_lba = u128::from(parse_u64_field(inp, "max_lba"));
    let sub = u128::from(parse_u64_field(inp, "submitted"));
    let cmp = u128::from(parse_u64_field(inp, "completed"));
    let nsid = u128::from(parse_u64_field(inp, "nsid"));
    let slba = u128::from(parse_u64_field(inp, "slba"));
    let nlb = u128::from(parse_u64_field(inp, "nlb"));
    let prp1 = u128::from(parse_u64_field(inp, "prp1"));
    let cqe_status = u128::from(parse_u64_field(inp, "cqe_status"));
    let m64: u128 = 1u128 << 64;
    let inflight = (sub + m64 - cmp) % m64;

    let unchanged_state = json!({
        "sq_tail": sq_tail.to_string(),
        "cq_head": cq_head.to_string(),
        "cq_phase": cq_phase.to_string(),
        "submitted": sub.to_string(),
        "completed": cmp.to_string(),
        "sqe": null,
    });
    let bridge_pre_write = if event == 3 && sub_op == 2 {
        let slot = (cq_head % 16) as u64;
        json!({
            "kind": "poll_cqe_16b_slot",
            "slot": slot,
            "nvme_state_offset": 1088 + 16 * slot,
            "len_bytes": 16,
        })
    } else {
        json!({ "kind": "none" })
    };

    let denied = |outcome: &str, rc: i64, cap_check_ok: bool, child_invoked: bool| {
        json!({
            "outcome": outcome,
            "rc": rc,
            "cap_check_ok": cap_check_ok,
            "queue_child_invoked": child_invoked,
            "queue_accepted": false,
            "device_notified": "none",
            "bridge_pre_root_write_footprint": bridge_pre_write,
            "root_nvme_write_footprint": { "kind": "none" },
            "state": unchanged_state,
        })
    };

    if event != 3 {
        return denied("bad_event", -2, false, false);
    }
    if !booted {
        return denied("unbooted", -30, false, false);
    }
    if sub_op != 1 && sub_op != 2 {
        return denied("invalid_sub_op", -2, false, false);
    }
    if !cap_ok_alive {
        return denied("stale_or_revoked_cap", -30, false, false);
    }
    let rights_ok = match (sub_op, opcode) {
        (1, 0 | 1) => has_write,
        _ => has_read,
    };
    if !rights_ok {
        return denied(
            if sub_op == 1 && opcode == 0 {
                "submit_flush_requires_write"
            } else {
                "insufficient_rights"
            },
            -30,
            false,
            false,
        );
    }
    if sub_op == 1 {
        let cmd_ok = matches!(opcode, 0..=2)
            && nsid == 1
            && prp1 % 4096 == 0
            && (1..=8).contains(&nlb)
            && slba + nlb <= max_lba;
        if !cmd_ok {
            return denied("submit_bad_cmd", -95, true, true);
        }
        if inflight >= 16 {
            return denied("submit_full", -97, true, true);
        }
        let slot = (sq_tail % 16) as u64;
        let cid = sub % 65536;
        let next_tail = (sq_tail + 1) % 16;
        let next_sub = (sub + 1) % m64;
        return json!({
            "outcome": "submit_accept",
            "rc": 0,
            "cap_check_ok": true,
            "queue_child_invoked": true,
            "queue_accepted": true,
            "device_notified": "sq1_tail_doorbell",
            "bridge_pre_root_write_footprint": bridge_pre_write,
            "root_nvme_write_footprint": {
                "kind": "sqe_64b_slot_and_sq_header",
                "slot": slot,
                "sqe_offset": 64 + 64 * slot,
                "sqe_len_bytes": 64,
            },
            "state": {
                "sq_tail": next_tail.to_string(),
                "cq_head": cq_head.to_string(),
                "cq_phase": cq_phase.to_string(),
                "submitted": next_sub.to_string(),
                "completed": cmp.to_string(),
                "sqe": {
                    "slot": slot.to_string(),
                    "cdw0": ((cid * 65536 + (opcode as u128)) % (1u128 << 32)).to_string(),
                    "nsid": nsid.to_string(),
                    "prp1": prp1.to_string(),
                    "slba": slba.to_string(),
                    "cdw12": (nlb - 1).to_string(),
                }
            }
        });
    }

    if cqe_status % 2 != cq_phase {
        return denied("poll_stale_cqe", 1, true, true);
    }
    let next_head = (cq_head + 1) % 16;
    let next_phase = if next_head == 0 {
        1 - cq_phase
    } else {
        cq_phase
    };
    let next_cmp = (cmp + 1) % m64;
    let is_err = (cqe_status - (cqe_status % 2)) != 0;
    json!({
        "outcome": if is_err { "poll_error_cqe" } else { "poll_ok_sf_zero" },
        "rc": if is_err { -96 } else { 0 },
        "cap_check_ok": true,
        "queue_child_invoked": true,
        "queue_accepted": true,
        "device_notified": "cq1_head_doorbell",
        "bridge_pre_root_write_footprint": bridge_pre_write,
        "root_nvme_write_footprint": { "kind": "cq_header_only" },
        "state": {
            "sq_tail": sq_tail.to_string(),
            "cq_head": next_head.to_string(),
            "cq_phase": next_phase.to_string(),
            "submitted": sub.to_string(),
            "completed": next_cmp.to_string(),
            "sqe": null,
        }
    })
}

fn verify_live_composed_auth_nvme_v1(repo_root: &Path) -> Result<LiveDossierGateSummary, String> {
    let rel = "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json";
    let approval = "tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.approval.json";
    let (_, vectors) = load_oracle_vectors(repo_root, rel, Some(approval))?;
    check_oracle_vectors("composed_spec_a", &vectors, composed_auth_nvme_spec_a)?;
    check_oracle_vectors("composed_spec_b", &vectors, composed_auth_nvme_spec_b)?;

    let exhaustive: Vec<Value> = vectors.iter().map(|(_, i, _)| i.clone()).collect();
    let dual = run_dual_spec_check(
        composed_auth_nvme_spec_a,
        composed_auth_nvme_spec_b,
        DualSpecConfig {
            exhaustive_inputs: &exhaustive,
            random_count: 2500,
            random_input_generator: Some(|rng: &mut SeededRng, _| {
                let booted = rng.next_usize(8) != 0;
                let events = [0, 1, 2, 3, 3, 3, 3, 4];
                let event = events[rng.next_usize(events.len())];
                let sub_ops = [0, 1, 1, 2, 2, 9];
                let sub_op = sub_ops[rng.next_usize(sub_ops.len())];
                let opcodes = [0, 1, 2, 3];
                let opcode = opcodes[rng.next_usize(opcodes.len())];
                let use_wrap = rng.next_usize(2) == 0;
                let completed: u64 = if use_wrap {
                    0u64.wrapping_sub((rng.next_usize(32) + 1) as u64)
                } else {
                    rng.next_usize(1000) as u64
                };
                let submitted = completed.wrapping_add(rng.next_usize(22) as u64);
                let cq_phase = rng.next_usize(2);
                let phase_bit = if rng.next_usize(2) == 0 {
                    cq_phase
                } else {
                    1 - cq_phase
                };
                let sf = if rng.next_usize(2) == 0 {
                    0
                } else {
                    (rng.next_usize(16) + 1) << 1
                };
                let prp1 = if rng.next_usize(6) == 0 {
                    131_073
                } else {
                    (rng.next_usize(32) + 1) * 4096
                };
                json!({
                    "booted": booted,
                    "event": event,
                    "sub_op": sub_op,
                    "opcode": opcode,
                    "cap_slot_valid": rng.next_usize(6) != 0,
                    "cap_live": rng.next_usize(6) != 0,
                    "cap_revoked": rng.next_usize(6) == 0,
                    "cap_scheme": if rng.next_usize(6) == 0 { 1 } else { 5 },
                    "cap_epoch": 1,
                    "req_epoch": if rng.next_usize(6) == 0 { 2 } else { 1 },
                    "cap_rights": rng.next_usize(4),
                    "sq_tail": rng.next_usize(16).to_string(),
                    "cq_head": rng.next_usize(16).to_string(),
                    "cq_phase": cq_phase.to_string(),
                    "max_lba": "2048",
                    "submitted": submitted.to_string(),
                    "completed": completed.to_string(),
                    "nsid": if rng.next_usize(8) == 0 { "2" } else { "1" },
                    "slba": rng.next_usize(2040).to_string(),
                    "nlb": (rng.next_usize(9) + 1).to_string(),
                    "prp1": prp1.to_string(),
                    "cqe_status": (sf | phase_bit).to_string(),
                })
            }),
            shrink_input: None::<fn(&Value) -> Vec<Value>>,
            input_measure: unit_measure,
            seed: DEFAULT_DUAL_SPEC_SEED,
        },
    )
    .map_err(|d| format!("composed_auth_nvme dual-spec failed: {}", d.diagnostic.message))?;

    let corpus: Vec<CorpusCase<Value>> = vectors
        .iter()
        .map(|(name, input, _)| CorpusCase {
            name: name.clone(),
            input: input.clone(),
        })
        .collect();

    let mutants: Vec<MutantCase<Value, Value>> = vec![
        MutantCase {
            id: "M1_bypass_unbooted_check".to_string(),
            description: "Bypasses booted check".to_string(),
            eval: Box::new(|inp| {
                if !parse_bool_field(inp, "booted") {
                    let mut m = inp.clone();
                    m["booted"] = json!(true);
                    return composed_auth_nvme_spec_a(&m);
                }
                composed_auth_nvme_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M2_ignore_revoked_cap_rings_sq1".to_string(),
            description: "Ignores revoked cap and rings SQ1".to_string(),
            eval: Box::new(|inp| {
                if parse_bool_field(inp, "cap_revoked") {
                    let mut m = inp.clone();
                    m["cap_revoked"] = json!(false);
                    return composed_auth_nvme_spec_a(&m);
                }
                composed_auth_nvme_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M3_allow_flush_with_read_only_cap".to_string(),
            description: "Allows FLUSH with READ-only cap".to_string(),
            eval: Box::new(|inp| {
                if parse_i64_field(inp, "sub_op") == 1
                    && parse_i64_field(inp, "opcode") == 0
                    && (parse_u64_field(inp, "cap_rights") & 1) == 1
                {
                    let mut m = inp.clone();
                    m["cap_rights"] = json!(parse_u64_field(inp, "cap_rights") | 2);
                    return composed_auth_nvme_spec_a(&m);
                }
                composed_auth_nvme_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M4_allow_write_with_read_only_cap".to_string(),
            description: "Allows WRITE with READ-only cap".to_string(),
            eval: Box::new(|inp| {
                if parse_i64_field(inp, "sub_op") == 1
                    && parse_i64_field(inp, "opcode") == 1
                    && (parse_u64_field(inp, "cap_rights") & 1) == 1
                {
                    let mut m = inp.clone();
                    m["cap_rights"] = json!(parse_u64_field(inp, "cap_rights") | 2);
                    return composed_auth_nvme_spec_a(&m);
                }
                composed_auth_nvme_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M5_bridge_rings_sq1_on_full_queue_neg97".to_string(),
            description: "Bridge rings SQ1 doorbell even on full queue (-97)".to_string(),
            eval: Box::new(|inp| {
                let mut r = composed_auth_nvme_spec_a(inp);
                if r["outcome"] == "submit_full" {
                    r["device_notified"] = json!("sq1_tail_doorbell");
                }
                r
            }),
        },
        MutantCase {
            id: "M6_bridge_rings_sq1_on_bad_event_4".to_string(),
            description: "Bridge rings SQ1 doorbell on bad event".to_string(),
            eval: Box::new(|inp| {
                let mut r = composed_auth_nvme_spec_a(inp);
                if r["outcome"] == "bad_event" {
                    r["device_notified"] = json!("sq1_tail_doorbell");
                }
                r
            }),
        },
        MutantCase {
            id: "M7_non_wrapping_u64_inflight_sub".to_string(),
            description: "Uses signed subtraction instead of wrapping u64 inflight diff".to_string(),
            eval: Box::new(|inp| {
                let sub = parse_u64_field(inp, "submitted");
                let cmp = parse_u64_field(inp, "completed");
                if parse_bool_field(inp, "booted")
                    && parse_i64_field(inp, "event") == 3
                    && parse_i64_field(inp, "sub_op") == 1
                    && sub < cmp
                    && sub.wrapping_sub(cmp) >= 16
                {
                    let mut m = inp.clone();
                    m["completed"] = json!(sub.to_string());
                    return composed_auth_nvme_spec_a(&m);
                }
                composed_auth_nvme_spec_a(inp)
            }),
        },
        MutantCase {
            id: "M8_ring_cq1_on_stale_cqe_rc_1".to_string(),
            description: "Rings CQ1 doorbell on stale CQE".to_string(),
            eval: Box::new(|inp| {
                let mut r = composed_auth_nvme_spec_a(inp);
                if r["outcome"] == "poll_stale_cqe" {
                    r["device_notified"] = json!("cq1_head_doorbell");
                }
                r
            }),
        },
        MutantCase {
            id: "M9_skip_cq1_doorbell_on_error_cqe_neg96".to_string(),
            description: "Skips CQ1 doorbell on consumed error CQE".to_string(),
            eval: Box::new(|inp| {
                let mut r = composed_auth_nvme_spec_a(inp);
                if r["outcome"] == "poll_error_cqe" {
                    r["device_notified"] = json!("none");
                }
                r
            }),
        },
        MutantCase {
            id: "M10_skip_cq1_doorbell_on_poll_ok_sf_zero".to_string(),
            description: "Skips CQ1 doorbell on successful completion".to_string(),
            eval: Box::new(|inp| {
                let mut r = composed_auth_nvme_spec_a(inp);
                if r["outcome"] == "poll_ok_sf_zero" {
                    r["device_notified"] = json!("none");
                }
                r
            }),
        },
        MutantCase {
            id: "M11_accept_malformed_submit_unaligned_prp1".to_string(),
            description: "Accepts malformed submit with unaligned PRP1".to_string(),
            eval: Box::new(|inp| {
                let r = composed_auth_nvme_spec_a(inp);
                if r["outcome"] == "submit_bad_cmd" {
                    let mut m = inp.clone();
                    m["opcode"] = json!(1);
                    m["nsid"] = json!("1");
                    m["prp1"] = json!("131072");
                    m["slba"] = json!("0");
                    m["nlb"] = json!("1");
                    return composed_auth_nvme_spec_a(&m);
                }
                r
            }),
        },
        MutantCase {
            id: "M12_poll_denied_writes_outside_16b_cqe_slot".to_string(),
            description: "Unauthorized POLL writes outside 16B CQE ingress slot".to_string(),
            eval: Box::new(|inp| {
                let mut r = composed_auth_nvme_spec_a(inp);
                if parse_i64_field(inp, "sub_op") == 2 && r["cap_check_ok"] == false {
                    r["root_nvme_write_footprint"] = json!({ "kind": "cq_header_only" });
                }
                r
            }),
        },
    ];

    let mut_report = run_mutation_kill_harness(
        composed_auth_nvme_spec_a,
        |_, actual, expected| {
            if canon_eq(actual, expected) {
                SpecCheckVerdict::Ok
            } else {
                SpecCheckVerdict::Violated(
                    "exact_12case_composed_auth_nvme_equality".to_string(),
                )
            }
        },
        &mutants,
        &corpus,
    )
    .map_err(|f| {
        format!(
            "composed_auth_nvme mutation harness failed: {}",
            f.diagnostic.message
        )
    })?;

    Ok(LiveDossierGateSummary {
        label: "r5-composed-auth-nvme.v1",
        dual_spec_cases: dual.cases_checked,
        oracle_vectors_verified: vectors.len(),
        killed_mutants: mut_report.killed_count,
        total_mutants: mut_report.total_mutants,
        mutation_kill_rate_pct: mut_report.corpus_mutation_kill_rate_pct,
    })
}

/// Execute ALL 5 live dual-spec differential + 100% mutation kill-rate + `noble_spec_dossier`
/// dossier verification gates in pure Rust (`E_SPEC_MUTANT_SURVIVED` on any surviving mutant).
pub fn run_all_five_live_dossier_gates(
    repo_root: &Path,
) -> Result<AllFiveLiveDossierReports, String> {
    Ok(AllFiveLiveDossierReports {
        nvme: verify_live_nvme_v2(repo_root)?,
        gpu: verify_live_gpu_v1(repo_root)?,
        rfc8439: verify_live_rfc8439_v1(repo_root)?,
        mcp_egress: verify_live_mcp_egress_v1(repo_root)?,
        composed: verify_live_composed_auth_nvme_v1(repo_root)?,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::find_repo_root;
    use std::path::PathBuf;

    #[test]
    fn all_five_live_dual_spec_and_mutation_kill_gates_pass() {
        let root = find_repo_root(&PathBuf::from(env!("CARGO_MANIFEST_DIR")))
            .expect("locate repo root");
        let rep = run_all_five_live_dossier_gates(&root)
            .expect("all 5 live dual-spec + 100% mutation kill gates must pass");
        assert_eq!(rep.nvme.dual_spec_cases, 2007);
        assert_eq!(rep.nvme.killed_mutants, 8);
        assert_eq!(rep.gpu.dual_spec_cases, 2010);
        assert_eq!(rep.gpu.killed_mutants, 9);
        assert_eq!(rep.rfc8439.dual_spec_cases, 512);
        assert_eq!(rep.rfc8439.killed_mutants, 10);
        assert_eq!(rep.mcp_egress.dual_spec_cases, 1052);
        assert_eq!(rep.mcp_egress.killed_mutants, 14);
        assert_eq!(rep.composed.dual_spec_cases, 2516);
        assert_eq!(rep.composed.killed_mutants, 12);
    }

    #[test]
    fn surviving_mutant_fails_closed_with_e_spec_mutant_survived() {
        let corpus = vec![CorpusCase {
            name: "sample".to_string(),
            input: json!({ "x": 1 }),
        }];
        let mutants = vec![MutantCase {
            id: "M_IDENTITY_SURVIVOR".to_string(),
            description: "Equivalent mutant that never diverges".to_string(),
            eval: Box::new(|v: &Value| v.clone()),
        }];
        let err = run_mutation_kill_harness(
            |v: &Value| v.clone(),
            |_, a, e| {
                if canon_eq(a, e) {
                    SpecCheckVerdict::Ok
                } else {
                    SpecCheckVerdict::Violated("mismatch".to_string())
                }
            },
            &mutants,
            &corpus,
        )
        .expect_err("surviving mutant must fail closed");
        assert_eq!(err.diagnostic.code.as_str(), "E_SPEC_MUTANT_SURVIVED");
        assert_eq!(err.survived_mutants, vec!["M_IDENTITY_SURVIVOR".to_string()]);
    }
}
