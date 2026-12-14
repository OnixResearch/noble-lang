#![forbid(unsafe_code)]
//! Levenshtein measurement aggregator and self-contained HTML chart generator.
//!
//! Ports:
//! - `verification/levenshtein/report.mjs` (`levenshtein-report`)
//! - `verification/levenshtein/balls.mjs` (`levenshtein-balls`)

use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};

use serde_json::{json, Map, Value};

use crate::common::{blake3_hex, repo_root_default};

const NOBLE_ARMS: &[&str] = &["scalar_ra", "scalar_so", "myers_ra", "myers_so"];
const SHAPES: &[&str] = &[
    "6x7", "16x20", "32x32", "63x64", "64x64", "65x80", "128x128", "256x256", "16x32768", "0x0",
];

fn detect_cpu_model() -> String {
    if let Ok(cpuinfo) = fs::read_to_string("/proc/cpuinfo") {
        for line in cpuinfo.lines() {
            if let Some(rest) = line.strip_prefix("model name") {
                if let Some((_, val)) = rest.split_once(':') {
                    let trimmed = val.trim();
                    if !trimmed.is_empty() {
                        return trimmed.to_string();
                    }
                }
            }
        }
    }
    "unknown-x86_64-cpu".to_string()
}

fn median_f64(values: &[f64]) -> Result<f64, String> {
    if values.is_empty() {
        return Err("cannot compute median of empty slice".to_string());
    }
    let mut sorted = values.to_vec();
    sorted.sort_by(|a, b| a.total_cmp(b));
    Ok(sorted[sorted.len() / 2])
}

fn round3(v: f64) -> f64 {
    (v * 1000.0).round() / 1000.0
}

pub fn generate_levenshtein_report(out_dir: &Path, repo_root: &Path) -> Result<Value, String> {
    let read_out = |name: &str| -> Result<Vec<u8>, String> {
        let p = out_dir.join(name);
        fs::read(&p).map_err(|e| format!("Failed reading {}: {e}", p.display()))
    };
    let digest_repo = |rel: &str| -> Result<String, String> {
        let p = repo_root.join(rel);
        let bytes = fs::read(&p).map_err(|e| format!("Failed reading {}: {e}", p.display()))?;
        Ok(blake3_hex(&bytes))
    };

    let mut builds = Map::new();
    let mut ssa_hashes: BTreeMap<String, String> = BTreeMap::new();

    for &name in NOBLE_ARMS {
        let json_bytes = read_out(&format!("{name}.json"))?;
        let c: Value = serde_json::from_slice(&json_bytes)
            .map_err(|e| format!("Invalid JSON in {name}.json: {e}"))?;
        let backend = if name.ends_with("_ra") {
            "regalloc"
        } else {
            "superopt"
        };
        let src_stem = if name.starts_with("scalar") {
            "levenshtein_scalar"
        } else {
            "levenshtein"
        };
        let expected_schema = format!("noble-lower-compile-store-world-{backend}/v1");
        let schema = c.get("schema").and_then(Value::as_str).unwrap_or("");
        if schema != expected_schema {
            return Err(format!(
                "{name}.json schema mismatch: expected '{expected_schema}', got '{schema}'"
            ));
        }
        let status = c.get("status").and_then(Value::as_str).unwrap_or("");
        if status != "ok" {
            return Err(format!("{name}.json status != 'ok' (got '{status}')"));
        }
        let fn_name = c.get("fn_name").and_then(Value::as_str).unwrap_or("");
        let expected_fn = format!("noble_{src_stem}");
        if fn_name != expected_fn {
            return Err(format!(
                "{name}.json fn_name mismatch: expected '{expected_fn}', got '{fn_name}'"
            ));
        }
        let so_bytes = read_out(&format!("{name}.so"))?;
        let bin_bytes = read_out(&format!("{name}.bin"))?;
        let elf_b3 = blake3_hex(&so_bytes);
        let bin_b3 = blake3_hex(&bin_bytes);
        if c.get("elf_blake3").and_then(Value::as_str) != Some(elf_b3.as_str()) {
            return Err(format!("{name}.json elf_blake3 mismatch"));
        }
        if c.get("raw_text_blake3").and_then(Value::as_str) != Some(bin_b3.as_str()) {
            return Err(format!("{name}.json raw_text_blake3 mismatch"));
        }
        let expected_size = c
            .get("regalloc_text_len")
            .or_else(|| c.get("text_bytes"))
            .and_then(Value::as_u64)
            .ok_or_else(|| format!("{name}.json missing text length"))?;
        if bin_bytes.is_empty() || (bin_bytes.len() as u64) != expected_size {
            return Err(format!(
                "{name}.bin size {} != reported {expected_size}",
                bin_bytes.len()
            ));
        }
        let stack_bound = c
            .get("static_stack_bound_bytes")
            .and_then(Value::as_u64)
            .ok_or_else(|| format!("{name}.json missing static_stack_bound_bytes"))?;
        if stack_bound > 4096 {
            return Err(format!("{name}.json stack bound {stack_bound} > 4096"));
        }
        let ssa_b3 = c
            .get("ssa_blake3")
            .and_then(Value::as_str)
            .ok_or_else(|| format!("{name}.json missing ssa_blake3"))?
            .to_string();
        ssa_hashes.insert(name.to_string(), ssa_b3.clone());
        let src_b3 = digest_repo(&format!("kernels/search/{src_stem}.nssa"))?;
        builds.insert(
            name.to_string(),
            json!({
                "backend": backend,
                "bytes": bin_bytes.len(),
                "stack_bound": stack_bound,
                "source_blake3": src_b3,
                "elf_blake3": elf_b3,
                "text_blake3": bin_b3,
                "ssa_blake3": ssa_b3,
            }),
        );
    }

    for family in ["scalar", "myers"] {
        let ra = ssa_hashes.get(&format!("{family}_ra"));
        let so = ssa_hashes.get(&format!("{family}_so"));
        if ra != so {
            return Err(format!("{family}_ra and {family}_so ssa_blake3 mismatch"));
        }
    }

    let raw_samples = read_out("samples.csv")?;
    let samples_text = String::from_utf8(raw_samples.clone())
        .map_err(|e| format!("samples.csv is not valid UTF-8: {e}"))?;
    let mut lines = samples_text.trim_end_matches('\n').lines();
    let guard = lines
        .next()
        .ok_or_else(|| "samples.csv is empty".to_string())?;
    let guard_parts: Vec<&str> = guard.split(',').collect();
    if guard_parts.len() != 4 || guard_parts[0] != "guarded" || guard_parts[1] != "6000" {
        return Err(format!("Malformed guard header in samples.csv: '{guard}'"));
    }
    let count: usize = guard_parts[2]
        .parse()
        .map_err(|_| format!("Invalid arm count in guard header: '{guard}'"))?;
    if count != 5 && count != 6 {
        return Err(format!("Expected 5 or 6 arms in guard header, got {count}"));
    }
    let pinned_cpu: u64 = guard_parts[3]
        .parse()
        .map_err(|_| format!("Invalid CPU id in guard header: '{guard}'"))?;

    let all_arm_names = [
        "scalar_ra",
        "scalar_so",
        "myers_ra",
        "myers_so",
        "paste_scalar",
        "paste_simd",
    ];
    let names = &all_arm_names[..count];
    let mut results = Map::new();

    for &shape in SHAPES {
        let (m_str, n_str) = shape
            .split_once('x')
            .ok_or_else(|| format!("Invalid shape '{shape}'"))?;
        let m: usize = m_str.parse().map_err(|_| format!("Invalid m in '{shape}'"))?;
        let n: usize = n_str.parse().map_err(|_| format!("Invalid n in '{shape}'"))?;
        let pairs: usize = if m > 0 { 1 } else { 2016 };
        let reps: usize = if m > 0 { 1 + (250_000 / (m * n)) } else { 1 };

        let mut ns_by_arm: BTreeMap<&str, Vec<f64>> =
            names.iter().map(|&arm| (arm, Vec::with_capacity(31))).collect();

        for sample in 1..=31usize {
            for i in 0..names.len() {
                let expected_name = names[(i + sample) % names.len()];
                let row = lines.next().ok_or_else(|| {
                    format!("Truncated samples.csv at shape {shape} sample {sample}")
                })?;
                let fields: Vec<&str> = row.split(',').collect();
                if fields.len() != 7 {
                    return Err(format!("Expected 7 CSV fields, got '{}'", row));
                }
                let expected_prefix = [
                    m.to_string(),
                    n.to_string(),
                    pairs.to_string(),
                    expected_name.to_string(),
                    sample.to_string(),
                    reps.to_string(),
                ];
                for (col, exp) in expected_prefix.iter().enumerate() {
                    if fields[col] != exp.as_str() {
                        return Err(format!(
                            "CSV field {col} mismatch in row '{row}': expected '{exp}', got '{}'",
                            fields[col]
                        ));
                    }
                }
                let elapsed: u64 = fields[6]
                    .parse()
                    .map_err(|_| format!("Invalid elapsed ns in row '{row}'"))?;
                if elapsed == 0 {
                    return Err(format!("Elapsed ns must be > 0 in row '{row}'"));
                }
                let ns_per_pair = (elapsed as f64) / ((reps * pairs) as f64);
                if let Some(vec) = ns_by_arm.get_mut(expected_name) {
                    vec.push(ns_per_pair);
                }
            }
        }

        let myers_so = ns_by_arm
            .get("myers_so")
            .ok_or_else(|| "missing myers_so arm".to_string())?;
        let mut median_map = Map::new();
        let mut speedup_map = Map::new();
        for &arm in names {
            let xs = ns_by_arm
                .get(arm)
                .ok_or_else(|| format!("missing arm {arm}"))?;
            median_map.insert(arm.to_string(), json!(round3(median_f64(xs)?)));
            let ratios: Vec<f64> = xs
                .iter()
                .zip(myers_so.iter())
                .map(|(x, base)| x / base)
                .collect();
            speedup_map.insert(arm.to_string(), json!(round3(median_f64(&ratios)?)));
        }

        let key = if m > 0 { shape } else { "64_words" };
        results.insert(
            key.to_string(),
            json!({
                "pairs": pairs,
                "reps": reps,
                "median_ns_per_pair": median_map,
                "paired_speedup_of_myers_so": speedup_map,
            }),
        );
    }

    if let Some(extra) = lines.next() {
        return Err(format!("Unexpected trailing CSV row in samples.csv: '{extra}'"));
    }

    let input_paths = [
        "workflows/noble-levenshtein.ncl",
        "kernels/search/levenshtein.h",
        "tools/pqc-silicon-harness/zen5_guard.c",
        "tools/noble-spec-dossier/dossiers/levenshtein.v1.json",
        "verification/levenshtein/reference.c",
        "verification/levenshtein/bench.c",
        "verification/levenshtein/plan.h",
        "verification/levenshtein/corpus.h",
        "verification/levenshtein/corpus.lean",
    ];
    let mut inputs_blake3 = Map::new();
    for rel in input_paths {
        if repo_root.join(rel).exists() {
            inputs_blake3.insert(rel.to_string(), Value::String(digest_repo(rel)?));
        }
    }

    let bench_b3 = blake3_hex(&read_out("bench")?);
    let samples_b3 = blake3_hex(&raw_samples);
    let has_simd = names.contains(&"paste_simd");

    let report = json!({
        "schema": "noble-levenshtein-measurement/v1",
        "scope": "Finite guarded differential tests and warm timings, not certification. References are C translations.",
        "cpu": detect_cpu_model(),
        "pinned_logical_cpu": pinned_cpu,
        "samples_per_arm": 31,
        "guarded_per_arm": 6000,
        "paste_simd": if has_simd { "AVX512BW/VL; scalar above 32767" } else { "unmeasured: no AVX512BW/VL" },
        "inputs_blake3": inputs_blake3,
        "bench_blake3": bench_b3,
        "samples_blake3": samples_b3,
        "builds": builds,
        "results": results,
    });

    let report_path = out_dir.join("report.json");
    let mut f = OpenOptions::new()
        .write(true)
        .create_new(true)
        .open(&report_path)
        .map_err(|e| format!("Failed creating {}: {e}", report_path.display()))?;
    let serialized = serde_json::to_string_pretty(&report)
        .map_err(|e| format!("JSON encode error: {e}"))?;
    f.write_all(format!("{serialized}\n").as_bytes())
        .map_err(|e| format!("Failed writing {}: {e}", report_path.display()))?;

    Ok(report)
}

#[derive(Clone, Copy)]
struct WorkloadDef {
    key: &'static str,
    title: &'static str,
    batch: bool,
}

const BALLS_WORKLOADS: &[WorkloadDef] = &[
    WorkloadDef { key: "6x7", title: "6 \u{00d7} 7", batch: false },
    WorkloadDef { key: "16x20", title: "16 \u{00d7} 20", batch: false },
    WorkloadDef { key: "32x32", title: "32 \u{00d7} 32", batch: false },
    WorkloadDef { key: "63x64", title: "63 \u{00d7} 64", batch: false },
    WorkloadDef { key: "64x64", title: "64 \u{00d7} 64", batch: false },
    WorkloadDef { key: "65x80", title: "65 \u{00d7} 80", batch: false },
    WorkloadDef { key: "128x128", title: "128 \u{00d7} 128", batch: false },
    WorkloadDef { key: "256x256", title: "256 \u{00d7} 256", batch: false },
    WorkloadDef { key: "16x32768", title: "16 \u{00d7} 32,768", batch: false },
    WorkloadDef { key: "64_words", title: "64 words", batch: true },
];

#[derive(Clone, Copy)]
struct ArmInfo {
    key: &'static str,
    label: &'static str,
    mono: &'static str,
    color: &'static str,
    dark_text: bool,
}

const ARM_TABLE: &[ArmInfo] = &[
    ArmInfo { key: "scalar_ra", label: "Scalar \u{00b7} regalloc", mono: "SR", color: "#4c6ef5", dark_text: false },
    ArmInfo { key: "scalar_so", label: "Scalar \u{00b7} superopt", mono: "SS", color: "#12b886", dark_text: true },
    ArmInfo { key: "myers_ra", label: "Myers \u{00b7} regalloc", mono: "MR", color: "#f08c00", dark_text: true },
    ArmInfo { key: "myers_so", label: "Myers \u{00b7} superopt", mono: "MS", color: "#e64980", dark_text: false },
    ArmInfo { key: "paste_scalar", label: "C \u{00b7} scalar", mono: "C", color: "#7950f2", dark_text: false },
    ArmInfo { key: "paste_simd", label: "C \u{00b7} AVX-512", mono: "V", color: "#2f9e44", dark_text: false },
];

const REQUIRED_ARMS: &[&str] = &[
    "scalar_ra",
    "scalar_so",
    "myers_ra",
    "myers_so",
    "paste_scalar",
];

fn validate_text(val: Option<&Value>, max_len: usize, field: &str) -> Result<String, String> {
    let raw = val
        .and_then(Value::as_str)
        .ok_or_else(|| format!("{field} must be a string"))?;
    let cleaned: String = raw
        .chars()
        .map(|c| if c.is_control() { ' ' } else { c })
        .collect::<String>()
        .trim()
        .to_string();
    if cleaned.is_empty() || cleaned.chars().count() > max_len {
        return Err(format!(
            "{field} must be 1..{max_len} printable characters"
        ));
    }
    Ok(cleaned)
}

fn validate_digest(val: Option<&Value>, field: &str) -> Result<String, String> {
    let s = val
        .and_then(Value::as_str)
        .ok_or_else(|| format!("{field} must be a 64-character lowercase hexadecimal digest"))?;
    if s.len() != 64 || !s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(format!(
            "{field} must be a 64-character lowercase hexadecimal digest"
        ));
    }
    Ok(s.to_string())
}

fn validate_positive_f64(val: Option<&Value>, field: &str) -> Result<f64, String> {
    let x = val
        .and_then(Value::as_f64)
        .ok_or_else(|| format!("{field} must be a finite positive number"))?;
    if !x.is_finite() || x <= 0.0 || x > 1e12 {
        return Err(format!("{field} must be a finite positive number"));
    }
    Ok(x)
}

fn format_thousands(v: u64) -> String {
    let s = v.to_string();
    let mut out = String::with_capacity(s.len() + s.len() / 3);
    for (idx, ch) in s.chars().rev().enumerate() {
        if idx > 0 && idx % 3 == 0 {
            out.push(',');
        }
        out.push(ch);
    }
    out.chars().rev().collect()
}

pub fn render_levenshtein_balls_html(report: &Value) -> Result<String, String> {
    let obj = report
        .as_object()
        .ok_or_else(|| "report must be a JSON object".to_string())?;
    let schema = obj.get("schema").and_then(Value::as_str).unwrap_or("");
    if schema != "noble-levenshtein-measurement/v1" {
        return Err(format!(
            "unsupported schema '{schema}'; expected noble-levenshtein-measurement/v1"
        ));
    }
    let results = obj
        .get("results")
        .and_then(Value::as_object)
        .ok_or_else(|| "report.results must be an object".to_string())?;

    if results.len() != BALLS_WORKLOADS.len()
        || !BALLS_WORKLOADS.iter().all(|w| results.contains_key(w.key))
    {
        return Err("report.results must contain exactly the 10 planned workloads".to_string());
    }

    let first_medians = results
        .get(BALLS_WORKLOADS[0].key)
        .and_then(|v| v.get("median_ns_per_pair"))
        .and_then(Value::as_object)
        .ok_or_else(|| "first workload is missing median_ns_per_pair".to_string())?;
    let arm_keys: BTreeSet<&str> = first_medians.keys().map(String::as_str).collect();
    for &req in REQUIRED_ARMS {
        if !arm_keys.contains(req) {
            return Err("report must contain the four Noble arms and paste_scalar".to_string());
        }
    }
    let known_arms: BTreeSet<&str> = ARM_TABLE.iter().map(|a| a.key).collect();
    for &k in &arm_keys {
        if !known_arms.contains(k) {
            return Err(format!("unknown arm in report: {k}"));
        }
    }
    let has_simd = arm_keys.contains("paste_simd");
    let active_arms: Vec<ArmInfo> = ARM_TABLE
        .iter()
        .copied()
        .filter(|a| arm_keys.contains(a.key))
        .collect();

    let mut workloads_json = Vec::with_capacity(BALLS_WORKLOADS.len());
    for w in BALLS_WORKLOADS {
        let r = results
            .get(w.key)
            .and_then(Value::as_object)
            .ok_or_else(|| format!("{}: expected workload object", w.key))?;
        let (expected_pairs, expected_reps) = if w.batch {
            (2016u64, 1u64)
        } else {
            let (ms, ns) = w
                .key
                .split_once('x')
                .ok_or_else(|| format!("bad workload key {}", w.key))?;
            let m: u64 = ms.parse().map_err(|_| format!("bad m in {}", w.key))?;
            let n: u64 = ns.parse().map_err(|_| format!("bad n in {}", w.key))?;
            (1u64, 1 + (250_000 / (m * n)))
        };
        let pairs = r.get("pairs").and_then(Value::as_u64).unwrap_or(0);
        let reps = r.get("reps").and_then(Value::as_u64).unwrap_or(0);
        if pairs != expected_pairs || reps != expected_reps {
            return Err(format!("{}: wrong number of pairs or repetitions", w.key));
        }

        for field in ["median_ns_per_pair", "paired_speedup_of_myers_so"] {
            let rec = r
                .get(field)
                .and_then(Value::as_object)
                .ok_or_else(|| format!("{}: missing {field}", w.key))?;
            let rec_keys: BTreeSet<&str> = rec.keys().map(String::as_str).collect();
            if rec_keys != arm_keys {
                return Err(format!("{}: incomplete {field}", w.key));
            }
            for arm in &active_arms {
                validate_positive_f64(rec.get(arm.key), &format!("{}.{field}.{}", w.key, arm.key))?;
            }
        }

        let fallback = w.key == "16x32768" && has_simd;
        let medians = r
            .get("median_ns_per_pair")
            .and_then(Value::as_object)
            .ok_or_else(|| format!("{}: missing median_ns_per_pair", w.key))?;
        let mut rows: Vec<(f64, Value)> = active_arms
            .iter()
            .map(|arm| {
                let ns = medians
                    .get(arm.key)
                    .and_then(Value::as_f64)
                    .unwrap_or(1.0);
                let label = if fallback && arm.key == "paste_simd" {
                    "C \u{00b7} fallback"
                } else {
                    arm.label
                };
                (
                    ns,
                    json!({
                        "key": arm.key,
                        "label": label,
                        "mono": arm.mono,
                        "color": arm.color,
                        "darkText": arm.dark_text,
                        "ns": ns,
                    }),
                )
            })
            .collect();
        rows.sort_by(|a, b| a.0.total_cmp(&b.0));
        let sorted_rows: Vec<Value> = rows.into_iter().map(|(_, v)| v).collect();
        let meta = if w.batch {
            "2,016 pairs \u{00b7} allocation included".to_string()
        } else {
            format!(
                "{} {} per sample",
                format_thousands(reps),
                if reps == 1 { "call" } else { "calls" }
            )
        };
        workloads_json.push(json!({
            "key": w.key,
            "title": w.title,
            "meta": meta,
            "fallback": fallback,
            "rows": sorted_rows,
        }));
    }

    if obj.get("samples_per_arm").and_then(Value::as_u64) != Some(31)
        || obj.get("guarded_per_arm").and_then(Value::as_u64) != Some(6000)
    {
        return Err("sample and guard counts must match plan.h".to_string());
    }
    let pin = obj
        .get("pinned_logical_cpu")
        .and_then(Value::as_u64)
        .ok_or_else(|| "invalid pinned CPU".to_string())?;
    let cpu = validate_text(obj.get("cpu"), 200, "cpu")?;
    let samples = validate_digest(obj.get("samples_blake3"), "samples_blake3")?;

    let payload = serde_json::to_string(&json!({
        "workloads": workloads_json,
        "cpu": cpu,
        "pin": pin,
        "samples": samples,
        "hasSimd": has_simd,
    }))
    .map_err(|e| format!("JSON encode error: {e}"))?
    .replace('<', "\\u003c");

    Ok(format!(
        r#"<!doctype html>
<html lang="en">
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; base-uri 'none'; form-action 'none'">
<title>Byte Levenshtein</title>
<style>
* {{ box-sizing:border-box }}
body {{ margin:0; background:#fafafa; color:#19191d; font:16px 'Liberation Mono',monospace; overflow:hidden }}
main {{ position:absolute; left:50%; top:50%; width:720px; height:864px; transform-origin:center }}
nav {{ display:flex; justify-content:space-between; padding:14px 28px 0; height:54px }}
select,button {{ align-self:start; cursor:pointer; font:14px monospace; background:white; border:1px solid #bbb; padding:6px 10px; border-radius:7px }}
h1 {{ text-align:center; font:700 29px 'Courier New',monospace; margin:4px 0 10px }}
#subtitle {{ text-align:center; font-size:14px; color:#55555c; height:34px }}
#rows {{ margin:auto; width:664px; height:562px; background:#ededee; padding:10px; display:grid; grid-auto-rows:1fr; list-style:none }}
li {{ display:grid; align-items:center; grid-template-columns:46px 277px 1fr; gap:10px; min-height:0 }}
.icon,.label {{ display:flex; align-items:center; height:46px; border-radius:3px; color:white; box-shadow:0 2px 6px #0002 }}
.icon {{ justify-content:center; background:var(--color); font:bold 16px monospace; border-radius:7px }}
.label {{ justify-content:space-between; background:#3e3e41; padding:0 10px; font-size:13px }}
.ball {{ width:58px; height:58px; background:var(--color); border-radius:50%; box-shadow:0 3px 7px #0003; will-change:transform }}
footer {{ padding:17px 29px; font:15px/1.44 system-ui,sans-serif; color:#46464f }}
#provenance {{ font:12px monospace; color:#616169 }}
</style>
<main>
  <nav><select id="workload" aria-label="Workload"></select><button id="play">Pause</button></nav>
  <h1>Noble &middot; Byte Levenshtein</h1><div id="subtitle"></div>
  <ol id="rows" aria-label="Fastest first"></ol>
  <footer><div id="legend">Median ns per pair &middot; lower is faster.</div><div id="details"></div><div id="provenance"></div></footer>
</main>
<script type="application/json" id="data">{payload}</script>
<script>
'use strict';
const data = JSON.parse(document.getElementById('data').textContent);
const $ = id => document.getElementById(id);
const selector = $('workload');
for (const w of data.workloads) selector.add(new Option(w.title, w.key));
selector.value = '64_words';
function show(scene) {{
  $('subtitle').textContent = scene.title + ' · ' + scene.meta;
  $('details').textContent = data.cpu + ' · logical CPU ' + data.pin + ' · 6,000 guarded cases each.';
  $('provenance').textContent = 'Local benchmark · samples BLAKE3 ' + data.samples.slice(0, 16) + ' · not certification';
  $('rows').replaceChildren();
  for (const row of scene.rows) {{
    const lane = document.createElement('li');
    lane.style.setProperty('--color', row.color);
    const icon = document.createElement('span');
    icon.className = 'icon';
    icon.textContent = row.mono;
    if (row.darkText) icon.style.color = '#151515';
    const label = document.createElement('span');
    label.className = 'label';
    const time = document.createElement('b');
    time.textContent = row.ns.toFixed(1);
    label.append(row.label + ' ', time);
    const ball = document.createElement('div');
    ball.className = 'ball';
    lane.append(icon, label, ball);
    $('rows').append(lane);
  }}
}}
selector.onchange = () => show(data.workloads.find(w => w.key === selector.value));
show(data.workloads.find(w => w.key === selector.value));
</script>
</html>
"#
    ))
}

pub fn run_levenshtein_report_cli(args: &[String]) -> Result<(), String> {
    let out_dir = args
        .first()
        .map(PathBuf::from)
        .ok_or_else(|| "Usage: noble-workflow-tools levenshtein-report <out_dir>".to_string())?;
    let repo_root = repo_root_default();
    let _ = generate_levenshtein_report(&out_dir, &repo_root)?;
    Ok(())
}

pub fn run_levenshtein_balls_cli(args: &[String]) -> Result<(), String> {
    let report_path = args
        .first()
        .map(PathBuf::from)
        .ok_or_else(|| "Usage: noble-workflow-tools levenshtein-balls <report.json>".to_string())?;
    let raw = fs::read_to_string(&report_path)
        .map_err(|e| format!("cannot read {}: {e}", report_path.display()))?;
    let report: Value = serde_json::from_str(&raw)
        .map_err(|e| format!("cannot parse {}: {e}", report_path.display()))?;
    let html = render_levenshtein_balls_html(&report)?;
    print!("{html}");
    Ok(())
}
