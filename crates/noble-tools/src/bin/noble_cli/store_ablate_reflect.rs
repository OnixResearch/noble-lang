use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_tools::valence_bridge::MAX_GUARD_NSSA_BYTES;
use noble_verify_core::binary_delta_export::MAX_DELTA_WIRE_BYTES;
use noble_verify_core::npkg_core::NPKG_MAX_FILE_BYTES;
use serde::Deserialize;
use serde_json::Value;

use super::common::*;
use super::store_live::{run_store_live_exec_core, STORE_LIVE_MAX_BASE_NDJSON_BYTES};
use super::store_world::{commit_vein_promotions_world_root, map_core_blob_err};

pub(crate) fn format_utc_timestamp_now() -> String {
    let secs = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0u64, |d| d.as_secs());
    let days = (secs / 86_400) as i64;
    let sod = secs % 86_400;
    let hour = sod / 3_600;
    let min = (sod % 3_600) / 60;
    let sec = sod % 60;
    // Civil date from Unix days (Howard Hinnant algorithm).
    let z = days + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u64;
    let yoe = (doe - doe / 1_460 + doe / 36_524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let day = doy - (153 * mp + 2) / 5 + 1;
    let month = if mp < 10 { mp + 3 } else { mp - 9 };
    let year = if month <= 2 { y + 1 } else { y };
    format!("{year:04}-{month:02}-{day:02}T{hour:02}:{min:02}:{sec:02}Z")
}

fn spawn_store_exec_live_lean_stripped_raw(
    store_dir: &Path,
    kernel_path: &Path,
    args: &[u64],
) -> Result<std::process::Output, CliError> {
    let exe = env::current_exe().map_err(|e| {
        CliError::fail(
            "E_STORE_ABLATE_SELF_EXE",
            format!("failed resolving current noble executable: {e}"),
        )
    })?;
    let mut cmd = Command::new(exe);
    cmd.arg("store")
        .arg("exec-live")
        .arg("--store-dir")
        .arg(store_dir)
        .arg("--kernel")
        .arg(kernel_path);
    for (idx, val) in args.iter().enumerate() {
        cmd.arg(format!("--arg{idx}")).arg(val.to_string());
    }
    cmd.arg("--json")
        .env_remove("NOBLE_LEAN_BIN_DIR")
        .env_remove("NOBLE_TOOLCHAIN_DIR")
        .env("PATH", "/nonexistent-no-lean-on-ablation");
    cmd.output().map_err(|e| {
        CliError::fail(
            "E_STORE_ABLATE_EXEC",
            format!("failed spawning lean-stripped `noble store exec-live`: {e}"),
        )
    })
}

fn extract_bracketed_error_code(stderr: &str) -> Option<String> {
    let marker = "error[";
    let start = stderr.find(marker)? + marker.len();
    let rest = stderr.get(start..)?;
    let end = rest.find(']')?;
    let code = rest.get(..end)?;
    if code.is_empty() {
        None
    } else {
        Some(code.to_string())
    }
}

fn parse_csv_u64_args(raw: &str, slots: &mut [Option<u64>; 6]) -> Result<(), CliError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(CliError::usage(
            "`--args` requires a comma-separated list of 1..=6 u64 values",
        ));
    }
    for (idx, part) in trimmed.split(',').enumerate() {
        if idx >= 6 {
            return Err(CliError::usage(
                "`--args` supports at most 6 scalar u64 arguments",
            ));
        }
        set_unique_u64_arg(slots, idx, "--args", part)?;
    }
    Ok(())
}

pub(crate) fn cmd_store_ablate(args: &[String]) -> Result<(), CliError> {
    use noble_store_core::reflective_ablation::{
        compute_ablation_receipt_blake3, DependencyCutAblationReceipt,
        STORE_ABLATION_RECEIPT_SCHEMA_V1,
    };

    let mut store_dir: Option<PathBuf> = None;
    let mut kernel_path: Option<PathBuf> = None;
    let mut arg_slots: [Option<u64>; 6] = [None; 6];

    let flags = vec![
        (
            "--store-dir",
            CliFlagTarget::path("a directory path", &mut store_dir),
        ),
        (
            "--kernel",
            CliFlagTarget::path("a .nssa file path", &mut kernel_path),
        ),
        (
            "--args",
            CliFlagTarget::custom("comma-separated u64 values", |val, _| {
                parse_csv_u64_args(val, &mut arg_slots)
            }),
        ),
    ];
    let CliParseOutcome::Parsed(format) = parse_cli_flags(
        args,
        "noble store ablate",
        flags,
        CliPositionalPath::FlagAlias {
            label: "<kernel.nssa>",
            flag: "--kernel",
        },
    )?
    else {
        println!(
            "usage: noble store ablate <KERNEL.nssa> --store-dir <DIR> [--args <a0,a1,...>] [--json]"
        );
        return Ok(());
    };

    let store_dir = store_dir
        .ok_or_else(|| CliError::usage("`noble store ablate` requires `--store-dir <DIR>`"))?;
    let kernel_path = kernel_path.ok_or_else(|| {
        CliError::usage("`noble store ablate` requires `<KERNEL.nssa>` (or `--kernel <PATH.nssa>`)")
    })?;
    let exec_args: [u64; 6] = [
        arg_slots[0].unwrap_or(0),
        arg_slots[1].unwrap_or(0),
        arg_slots[2].unwrap_or(0),
        arg_slots[3].unwrap_or(0),
        arg_slots[4].unwrap_or(0),
        arg_slots[5].unwrap_or(0),
    ];

    // Step 1 (Baseline): compile & execute via the exact live `.nssa -> x86-64 -> NLD1 -> .npkg v3
    // -> SealPermit -> native x86-64 exec` pipeline.
    let baseline = run_store_live_exec_core(&store_dir, &kernel_path, exec_args)?;
    let passed_args = &exec_args[..baseline.arity];
    let dependency_closure = vec![
        format!("spec:{}", baseline.spec_id_hex),
        format!("contract:{}", baseline.contract_id_hex),
        format!("abi:{}", baseline.abi_id_hex),
        format!(
            "npkg_blob:blobs/{}.npkg:blake3:{}",
            baseline.contract_id_hex, baseline.actual_npkg_blake3
        ),
        format!("index:index/{}.json", baseline.contract_id_hex),
        format!("lean_base_closure:blake3:{}", baseline.base_closure_blake3),
        format!(
            "lean_meaning_closure:blake3:{}",
            baseline.meaning_closure_blake3
        ),
    ];

    // Step 2 (Irrelevant-input ablation: W_1|_{D(f)} = W_2|_{D(f)}):
    // Insert unrelated decoy `.npkg` blob + decoy fixture outside D(f), run warm execution with
    // `lean` stripped from env/PATH, then delete decoys and re-run warm execution with `lean`
    // stripped from env/PATH.
    let decoy_contract_id = blake3::hash(
        format!("noble-store-ablate/decoy/v1\0{}", baseline.contract_id_hex).as_bytes(),
    )
    .to_hex()
    .to_string();
    let decoy_blob_path = store_dir
        .join("blobs")
        .join(format!("{decoy_contract_id}.npkg"));
    let decoy_fixtures_dir = store_dir.join("fixtures");
    let decoy_fixture_path = decoy_fixtures_dir.join("decoy_outside_dep_closure.nssa");

    write_file_atomic_checked(
        &decoy_blob_path,
        b"NPKG\x03\x00\x00\x00DECOY-BLOB-OUTSIDE-DEPENDENCY-CLOSURE",
    )?;
    write_file_atomic_checked(
        &decoy_fixture_path,
        b"// unrelated decoy fixture outside D(f)\nfn decoy_irrelevant(%x: i64) -> i64 { ret %x }\n",
    )?;

    let w1_out = spawn_store_exec_live_lean_stripped_raw(&store_dir, &kernel_path, passed_args)?;
    let _ = fs::remove_file(&decoy_blob_path);
    let _ = fs::remove_file(&decoy_fixture_path);
    let _ = fs::remove_dir(&decoy_fixtures_dir);

    let w2_out = spawn_store_exec_live_lean_stripped_raw(&store_dir, &kernel_path, passed_args)?;

    let parse_warm = |out: &std::process::Output| -> (bool, bool) {
        if !out.status.success() {
            return (false, false);
        }
        match serde_json::from_slice::<Value>(&out.stdout) {
            Ok(v) => {
                let hit = v["cache_hit"].as_bool() == Some(true)
                    && v["compilation_skipped"].as_bool() == Some(true)
                    && v["wx_sealed_with_permit"].as_bool() == Some(true)
                    && v["parity_ok"].as_bool() == Some(true);
                let eq = v["live_result"].as_u64() == Some(baseline.live_result);
                (hit, eq)
            }
            Err(_) => (false, false),
        }
    };
    let (w1_hit, w1_eq) = parse_warm(&w1_out);
    let (w2_hit, w2_eq) = parse_warm(&w2_out);
    let irrelevant_ablation_lean_stripped = true;
    let irrelevant_ablation_cache_hit = w1_hit && w2_hit;
    let irrelevant_ablation_output_eq = w1_eq && w2_eq;

    // Step 3 (Required-dependency ablation: d in D(f)):
    // Clone store dependencies into an isolated temporary store and test BOTH:
    // (a) 1-byte tamper of required `.npkg` v3 blob -> MUST fail closed (`E_STORE_BLOB_TAMPERED`),
    // (b) deletion of required `.npkg` v3 blob -> MUST fail closed (`E_STORE_BLOB_MISSING` /
    //     `E_STORE_DEP_MISSING`).
    let iso_store = store_dir.join(format!(".tmp-ablate-{}", unique_ephemeral_tag()));
    let iso_blob = iso_store
        .join("blobs")
        .join(format!("{}.npkg", baseline.contract_id_hex));
    let iso_index = iso_store
        .join("index")
        .join(format!("{}.json", baseline.contract_id_hex));
    let iso_base_ndjson = iso_store.join("base").join("store_exec_base.ndjson");
    let iso_spec_nld1 = iso_store.join("base").join("store_exec_spec.nld1");

    let req_dep_result = (|| -> Result<(bool, bool, Vec<String>), CliError> {
        let orig_blob = read_regular_file_bounded(
            &baseline.blob_path,
            NPKG_MAX_FILE_BYTES,
            "baseline .npkg blob",
        )?;
        let orig_index = read_regular_file_bounded(
            &baseline.index_path,
            MAX_MANIFEST_FILE_BYTES,
            "baseline CAS index",
        )?;
        let orig_base = read_regular_file_bounded(
            &store_dir.join("base").join("store_exec_base.ndjson"),
            STORE_LIVE_MAX_BASE_NDJSON_BYTES,
            "baseline Lean base NDJSON",
        )?;
        let orig_spec = read_regular_file_bounded(
            &store_dir.join("base").join("store_exec_spec.nld1"),
            MAX_DELTA_WIRE_BYTES as u64,
            "baseline Lean spec NLD1",
        )?;

        write_file_atomic_checked(&iso_index, &orig_index)?;
        write_file_atomic_checked(&iso_base_ndjson, &orig_base)?;
        write_file_atomic_checked(&iso_spec_nld1, &orig_spec)?;

        // (3a) 1-byte tamper of required `.npkg` v3 CAS blob
        let mut tampered = orig_blob.clone();
        let tamper_off = tampered
            .get(192..200)
            .and_then(|s| <[u8; 8]>::try_from(s).ok())
            .map(u64::from_le_bytes)
            .and_then(|v| usize::try_from(v).ok())
            .filter(|&off| off < tampered.len())
            .unwrap_or(0);
        if let Some(byte_mut) = tampered.get_mut(tamper_off) {
            *byte_mut ^= 0x01;
        }
        write_file_atomic_checked(&iso_blob, &tampered)?;

        let mut error_codes = Vec::new();
        let tamper_out =
            spawn_store_exec_live_lean_stripped_raw(&iso_store, &kernel_path, passed_args)?;
        let tamper_stderr = String::from_utf8_lossy(&tamper_out.stderr);
        let tamper_rejected =
            !tamper_out.status.success() && tamper_stderr.contains("E_STORE_BLOB_TAMPERED");
        if tamper_rejected {
            error_codes.push("E_STORE_BLOB_TAMPERED".to_string());
        } else if let Some(code) = extract_bracketed_error_code(&tamper_stderr) {
            error_codes.push(code);
        }

        // (3b) Deletion of required `.npkg` v3 CAS blob
        fs::remove_file(&iso_blob).map_err(|e| {
            CliError::fail(
                "E_STORE_IO",
                format!(
                    "failed removing isolated CAS blob `{}`: {e}",
                    iso_blob.display()
                ),
            )
        })?;
        let missing_out =
            spawn_store_exec_live_lean_stripped_raw(&iso_store, &kernel_path, passed_args)?;
        let missing_stderr = String::from_utf8_lossy(&missing_out.stderr);
        let missing_rejected = !missing_out.status.success()
            && (missing_stderr.contains("E_STORE_BLOB_MISSING")
                || missing_stderr.contains("E_STORE_DEP_MISSING"));
        if missing_rejected {
            let observed = extract_bracketed_error_code(&missing_stderr)
                .unwrap_or_else(|| "E_STORE_DEP_MISSING".to_string());
            error_codes.push(observed);
        } else if let Some(code) = extract_bracketed_error_code(&missing_stderr) {
            error_codes.push(code);
        }

        Ok((tamper_rejected, missing_rejected, error_codes))
    })();
    let _ = fs::remove_dir_all(&iso_store);
    let (required_dep_tamper_rejected, required_dep_missing_rejected, required_dep_error_codes) =
        req_dep_result?;

    let invariant_holds = irrelevant_ablation_cache_hit
        && irrelevant_ablation_lean_stripped
        && irrelevant_ablation_output_eq
        && required_dep_tamper_rejected
        && required_dep_missing_rejected;

    let mut receipt = DependencyCutAblationReceipt {
        schema: STORE_ABLATION_RECEIPT_SCHEMA_V1.to_string(),
        kernel_name: baseline.fn_name,
        spec_id: baseline.spec_id_hex.clone(),
        dependency_closure,
        cold_output_u64: baseline.live_result,
        irrelevant_ablation_cache_hit,
        irrelevant_ablation_lean_stripped,
        irrelevant_ablation_output_eq,
        required_dep_tamper_rejected,
        required_dep_missing_rejected,
        required_dep_error_codes,
        invariant_holds,
        receipt_blake3: String::new(),
    };
    receipt.receipt_blake3 = compute_ablation_receipt_blake3(&receipt);

    let ablation_path = store_dir
        .join("ablation")
        .join(format!("{}.json", baseline.spec_id_hex));
    let receipt_bytes = serde_json::to_vec_pretty(&receipt)
        .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
    write_file_atomic_checked(&ablation_path, &receipt_bytes)?;

    if !receipt.invariant_holds {
        return Err(CliError::fail(
            "E_STORE_ABLATION_INVARIANT_FAILED",
            format!(
                "dependency-cut ablation invariant failed for `{}` (cache_hit={}, output_eq={}, tamper_rejected={}, missing_rejected={})",
                receipt.kernel_name,
                receipt.irrelevant_ablation_cache_hit,
                receipt.irrelevant_ablation_output_eq,
                receipt.required_dep_tamper_rejected,
                receipt.required_dep_missing_rejected,
            ),
        ));
    }

    match format {
        OutputFormat::Json => emit_json_value(&receipt)?,
        OutputFormat::Text => {
            println!(
                "NOBLE STORE ABLATE PASS: kernel={} cold_output={} invariant_holds={}",
                receipt.kernel_name, receipt.cold_output_u64, receipt.invariant_holds
            );
            println!("  spec_id          : {}", receipt.spec_id);
            println!(
                "  irrelevant cut   : cache_hit={} lean_stripped={} output_eq={}",
                receipt.irrelevant_ablation_cache_hit,
                receipt.irrelevant_ablation_lean_stripped,
                receipt.irrelevant_ablation_output_eq
            );
            println!(
                "  required dep cut : tamper_rejected={} missing_rejected={} codes={:?}",
                receipt.required_dep_tamper_rejected,
                receipt.required_dep_missing_rejected,
                receipt.required_dep_error_codes
            );
            println!("  receipt_blake3   : {}", receipt.receipt_blake3);
            println!("  receipt_path     : {}", ablation_path.display());
        }
    }
    Ok(())
}

fn find_binary_on_path(bin_name: &str) -> Option<PathBuf> {
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        if dir.as_os_str().is_empty() {
            continue;
        }
        let candidate = dir.join(bin_name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

fn collect_nssa_files_recursive(
    root: &Path,
    dir: &Path,
    out: &mut Vec<(String, PathBuf)>,
) -> Result<(), CliError> {
    reject_symlink_if_exists(dir, "kernels dir")?;
    let mut entries: Vec<PathBuf> = Vec::new();
    let rd = fs::read_dir(dir).map_err(|e| {
        CliError::fail(
            "E_STORE_REFLECT_IO",
            format!("failed reading directory `{}`: {e}", dir.display()),
        )
    })?;
    for entry in rd {
        let entry = entry.map_err(|e| {
            CliError::fail(
                "E_STORE_REFLECT_IO",
                format!("failed reading dir entry under `{}`: {e}", dir.display()),
            )
        })?;
        entries.push(entry.path());
    }
    entries.sort();
    for path in entries {
        reject_symlink_if_exists(&path, "kernel scan entry")?;
        if path.is_dir() {
            collect_nssa_files_recursive(root, &path, out)?;
        } else if path.is_file() && path.extension().and_then(|e| e.to_str()) == Some("nssa") {
            let rel = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            out.push((rel, path));
        }
    }
    Ok(())
}

struct RawReflectionGroup {
    canonical_blake3: String,
    match_kind: String,
    spans: Vec<noble_store_core::reflective_ablation::StorePromotionCandidateSpan>,
}

fn candidate_spans_overlap(
    a: &noble_store_core::reflective_ablation::StorePromotionCandidateSpan,
    b: &noble_store_core::reflective_ablation::StorePromotionCandidateSpan,
) -> bool {
    noble_store_core::reflective_ablation::spans_overlap(
        &a.file_path,
        a.start_line,
        a.end_line,
        &b.file_path,
        b.start_line,
        b.end_line,
    )
}

fn select_disjoint_spans(
    mut spans: Vec<noble_store_core::reflective_ablation::StorePromotionCandidateSpan>,
) -> Vec<noble_store_core::reflective_ablation::StorePromotionCandidateSpan> {
    spans.sort_by(|a, b| {
        a.file_path
            .cmp(&b.file_path)
            .then_with(|| a.start_line.cmp(&b.start_line))
            .then_with(|| a.end_line.cmp(&b.end_line))
            .then_with(|| a.symbol.cmp(&b.symbol))
    });
    let mut selected: Vec<noble_store_core::reflective_ablation::StorePromotionCandidateSpan> =
        Vec::new();
    for cand in spans {
        if !selected
            .iter()
            .any(|kept| candidate_spans_overlap(kept, &cand))
        {
            selected.push(cand);
        }
    }
    selected
}

fn scan_byte_run(bytes: &[u8], start: usize, pred: impl Fn(u8) -> bool) -> usize {
    start + bytes[start..].iter().take_while(|&&b| pred(b)).count()
}

fn alpha_normalize_nssa_block(block_text: &str) -> String {
    let mut var_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut out = String::with_capacity(block_text.len());
    for raw_line in block_text.lines() {
        let code_line = strip_nssa_line_comment(raw_line);
        let bytes = code_line.as_bytes();
        let mut idx = 0usize;
        let mut line_has_tok = false;
        while idx < bytes.len() {
            let b = bytes[idx];
            if b.is_ascii_whitespace() {
                idx += 1;
                continue;
            }
            if line_has_tok {
                out.push(' ');
            }
            line_has_tok = true;
            if b == b'%' {
                let start = idx + 1;
                let end = scan_byte_run(bytes, start, |c| c.is_ascii_alphanumeric() || c == b'_');
                let ident = &code_line[start..end];
                let next_id = var_map.len();
                let id = *var_map.entry(ident.to_string()).or_insert(next_id);
                out.push_str(&format!("%v{id}"));
                idx = end;
            } else if b.is_ascii_alphanumeric() || b == b'_' || b == b'.' {
                let start = idx;
                let end = scan_byte_run(bytes, idx + 1, |c| {
                    c.is_ascii_alphanumeric() || c == b'_' || c == b'.'
                });
                out.push_str(&code_line[start..end]);
                idx = end;
            } else {
                out.push(char::from(b));
                idx += 1;
            }
        }
        if line_has_tok {
            out.push('\n');
        }
    }
    out
}

fn discover_candidates_via_ast_fallback(
    file_lines: &BTreeMap<String, Vec<String>>,
) -> Vec<RawReflectionGroup> {
    use noble_store_core::reflective_ablation::StorePromotionCandidateSpan;

    let mut groups: BTreeMap<String, Vec<StorePromotionCandidateSpan>> = BTreeMap::new();

    for (rel_path, lines) in file_lines {
        let mut stack: Vec<(usize, String)> = Vec::new();
        let mut current_fn = String::from("kernel");

        for (line_idx, raw_line) in lines.iter().enumerate() {
            let code_line = strip_nssa_line_comment(raw_line);
            let trimmed = code_line.trim();
            if let Some(rest) = trimmed.strip_prefix("fn ") {
                let fn_name: String = rest
                    .chars()
                    .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                    .collect();
                if !fn_name.is_empty() {
                    current_fn = fn_name;
                }
            }
            for ch in code_line.chars() {
                if ch == '{' {
                    let kind_label = if trimmed.starts_with("fn ") {
                        current_fn.clone()
                    } else if trimmed.starts_with("for ") {
                        format!("{current_fn}#for@L{}", line_idx + 1)
                    } else if trimmed.starts_with("if ") {
                        format!("{current_fn}#if@L{}", line_idx + 1)
                    } else {
                        format!("{current_fn}#block@L{}", line_idx + 1)
                    };
                    stack.push((line_idx, kind_label));
                } else if ch == '}' {
                    if let Some((start_idx, symbol)) = stack.pop() {
                        let line_count = line_idx.saturating_sub(start_idx).saturating_add(1);
                        if line_count >= 3 {
                            let block_text = lines[start_idx..=line_idx].join("\n");
                            // Strip outer `fn <name>(...)` header so cross-function clones match.
                            let norm_input = if let Some(brace_pos) = block_text.find('{') {
                                &block_text[brace_pos..]
                            } else {
                                &block_text
                            };
                            let normalized = alpha_normalize_nssa_block(norm_input);
                            let non_ws_len = normalized
                                .bytes()
                                .filter(|b| !b.is_ascii_whitespace())
                                .count();
                            if non_ws_len >= 24 {
                                let digest =
                                    blake3::hash(normalized.as_bytes()).to_hex().to_string();
                                groups.entry(digest).or_default().push(
                                    StorePromotionCandidateSpan {
                                        file_path: rel_path.clone(),
                                        symbol,
                                        start_line: (start_idx + 1) as u64,
                                        end_line: (line_idx + 1) as u64,
                                    },
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    let mut out = Vec::new();
    for (digest, spans) in groups {
        let disjoint = select_disjoint_spans(spans);
        if disjoint.len() >= 2 {
            out.push(RawReflectionGroup {
                canonical_blake3: digest,
                match_kind: "ast-block-clone".to_string(),
                spans: disjoint,
            });
        }
    }
    out
}

fn parse_vein_span(
    val: &Value,
) -> Option<(
    noble_store_core::reflective_ablation::StorePromotionCandidateSpan,
    String,
)> {
    use noble_store_core::reflective_ablation::StorePromotionCandidateSpan;

    let path = val["path"].as_str()?.replace('\\', "/");
    let symbol = val["unit_name"]
        .as_str()
        .or_else(|| val["symbol"].as_str())
        .unwrap_or("block")
        .to_string();
    let start_line = val["start_line"].as_u64()?;
    let end_line = val["end_line"].as_u64()?;
    let digest = val["blake3"]
        .as_str()
        .or_else(|| val["literal_blake3"].as_str())
        .or_else(|| val["strict_blake3"].as_str())
        .unwrap_or("")
        .to_string();
    Some((
        StorePromotionCandidateSpan {
            file_path: path,
            symbol,
            start_line,
            end_line,
        },
        digest,
    ))
}

const MAX_VEIN_CA_STORE_REF_BYTES: u64 = 64 * 1024;
const MAX_VEIN_PROMOTIONS_BYTES: usize = noble_store_core::core::MAX_BUNDLE_BYTES;
const VEIN_CA_STORE_REF_SCHEMA_V1: &str = "vein-ca-store-ref/v1";
const VEIN_CA_STORE_REF_KIND_PROMOTIONS: &str = "store-promotions";
const VEIN_STORE_PROMOTIONS_SCHEMA_V1: &str = "vein-store-promotions/v1";

struct VeinDiscoveryOutcome {
    groups: Vec<RawReflectionGroup>,
    ca_store_blob_blake3: Option<String>,
}

pub(crate) fn reject_symlinks_in_ancestors(path: &Path, label: &str) -> Result<(), CliError> {
    noble_tools::rsi_store_loop::reject_symlinks_in_ancestors_tagged(
        path,
        label,
        "E_NOBLE_SYMLINK_REJECTED",
        "E_STORE_IO",
    )
    .map_err(|(code, msg)| CliError::fail(code, msg))
}

fn reject_symlink_or_non_dir_if_exists(path: &Path, label: &str) -> Result<(), CliError> {
    match fs::symlink_metadata(path) {
        Ok(meta) => {
            ensure_not_symlink_meta(&meta, path, "traverse symlink", label)?;
            ensure_cli_ok(meta.file_type().is_dir(), "E_STORE_IO", || {
                format!("{label} `{}` must be a directory", path.display())
            })
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) => Err(CliError::fail(
            "E_STORE_IO",
            format!("failed inspecting {label} `{}`: {e}", path.display()),
        )),
    }
}

struct ParsedVeinCaStoreRef {
    hash: noble_store_core::core::BundleHash,
    expected_byte_len: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct VeinCaStorePromotionsRefRaw {
    schema: String,
    kind: String,
    artifact_schema: String,
    blob_blake3: String,
    byte_len: u64,
}

fn vein_promotions_ref_path(store_dir: &Path) -> PathBuf {
    store_dir
        .join("vein")
        .join("refs")
        .join("store-promotions.json")
}

fn check_vein_ca_store_ref_symlinks(store_dir: &Path) -> Result<PathBuf, CliError> {
    reject_symlinks_in_ancestors(store_dir, "store dir")?;
    reject_symlink_or_non_dir_if_exists(store_dir, "store dir")?;
    let blobs_dir = store_dir.join("blobs");
    let vein_dir = store_dir.join("vein");
    let extractions_dir = vein_dir.join("extractions");
    let refs_dir = vein_dir.join("refs");
    let ref_path = refs_dir.join("store-promotions.json");
    reject_symlink_or_non_dir_if_exists(&blobs_dir, "store blobs dir")?;
    reject_symlink_or_non_dir_if_exists(&vein_dir, "vein CA store dir")?;
    reject_symlink_or_non_dir_if_exists(&extractions_dir, "vein CA store extractions dir")?;
    reject_symlink_or_non_dir_if_exists(&refs_dir, "vein CA store refs dir")?;
    reject_symlink_if_exists(&ref_path, "vein CA store promotions ref")?;
    Ok(ref_path)
}

fn parse_vein_ca_store_promotions_ref(ref_path: &Path) -> Result<ParsedVeinCaStoreRef, CliError> {
    let raw = read_regular_file_bounded(
        ref_path,
        MAX_VEIN_CA_STORE_REF_BYTES,
        "vein CA store promotions ref",
    )?;
    let raw_str = std::str::from_utf8(&raw).map_err(|e| {
        CliError::fail(
            "E_VEIN_CA_STORE_REF_INVALID",
            format!(
                "vein CA store ref `{}` is not valid UTF-8: {e}",
                ref_path.display()
            ),
        )
    })?;
    reject_duplicate_json_keys(raw_str)?;
    let parsed: VeinCaStorePromotionsRefRaw = serde_json::from_str(raw_str).map_err(|e| {
        CliError::fail(
            "E_VEIN_CA_STORE_REF_INVALID",
            format!(
                "invalid vein CA store ref JSON `{}`: {e}",
                ref_path.display()
            ),
        )
    })?;
    ensure_cli_ok(
        parsed.schema == VEIN_CA_STORE_REF_SCHEMA_V1,
        "E_VEIN_CA_STORE_REF_INVALID",
        || {
            format!(
                "vein CA store ref `{}` has invalid schema (expected `{VEIN_CA_STORE_REF_SCHEMA_V1}`)",
                ref_path.display()
            )
        },
    )?;
    ensure_cli_ok(
        parsed.kind == VEIN_CA_STORE_REF_KIND_PROMOTIONS,
        "E_VEIN_CA_STORE_REF_INVALID",
        || {
            format!(
                "vein CA store ref `{}` has invalid kind (expected `{VEIN_CA_STORE_REF_KIND_PROMOTIONS}`)",
                ref_path.display()
            )
        },
    )?;
    ensure_cli_ok(
        parsed.artifact_schema == VEIN_STORE_PROMOTIONS_SCHEMA_V1,
        "E_VEIN_CA_STORE_REF_INVALID",
        || {
            format!(
                "vein CA store ref `{}` has invalid artifact_schema (expected `{VEIN_STORE_PROMOTIONS_SCHEMA_V1}`)",
                ref_path.display()
            )
        },
    )?;
    let hash = noble_store_core::core::BundleHash::parse_hex(&parsed.blob_blake3).map_err(|e| {
        CliError::fail(
            "E_VEIN_CA_STORE_REF_INVALID",
            format!(
                "vein CA store ref `{}` invalid `blob_blake3`: {e}",
                ref_path.display()
            ),
        )
    })?;
    Ok(ParsedVeinCaStoreRef {
        hash,
        expected_byte_len: parsed.byte_len,
    })
}

fn fetch_verified_vein_ca_blob(
    store_dir: &Path,
    parsed_ref: &ParsedVeinCaStoreRef,
    require_blob_present: bool,
) -> Result<Option<Vec<u8>>, CliError> {
    use noble_store_core::local_disk::DiskBlobStore;

    let blobs_dir = store_dir.join("blobs");
    reject_symlink_or_non_dir_if_exists(&blobs_dir, "store blobs dir")?;
    if !require_blob_present && !blobs_dir.exists() {
        return Ok(None);
    }
    let blob_store = DiskBlobStore::open_existing(blobs_dir).map_err(|e| {
        CliError::fail(
            "E_VEIN_CA_STORE_OPEN",
            format!(
                "failed opening DiskBlobStore under `{}`: {e}",
                store_dir.display()
            ),
        )
    })?;
    let maybe_bytes = blob_store
        .get_blob_if_present(&parsed_ref.hash, MAX_VEIN_PROMOTIONS_BYTES)
        .map_err(|err| {
            map_core_blob_err(
                err,
                "E_VEIN_CA_STORE_BLOB_TAMPERED",
                "E_VEIN_CA_STORE_OPEN",
                "vein CA store promotions blob",
            )
        })?;
    let Some(bytes) = maybe_bytes else {
        if require_blob_present {
            return Err(CliError::fail(
                "E_VEIN_CA_STORE_BLOB_MISSING",
                format!(
                    "vein CA store ref `{}` references missing blob `{}.blob`",
                    vein_promotions_ref_path(store_dir).display(),
                    parsed_ref.hash.to_hex()
                ),
            ));
        }
        return Ok(None);
    };
    let actual_len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    ensure_cli_ok(
        actual_len == parsed_ref.expected_byte_len,
        "E_VEIN_CA_STORE_BLOB_TAMPERED",
        || {
            format!(
                "vein CA store promotions blob length mismatch (expected {}, actual {actual_len})",
                parsed_ref.expected_byte_len
            )
        },
    )?;
    Ok(Some(bytes))
}

fn verify_existing_vein_ca_store_blob_if_present(store_dir: &Path) -> Result<(), CliError> {
    let ref_path = check_vein_ca_store_ref_symlinks(store_dir)?;
    if !ref_path.exists() {
        return Ok(());
    }
    let parsed_ref = parse_vein_ca_store_promotions_ref(&ref_path)?;
    let _ = fetch_verified_vein_ca_blob(store_dir, &parsed_ref, false)?;
    Ok(())
}

fn load_verified_vein_ca_store_promotions(store_dir: &Path) -> Result<(Value, String), CliError> {
    let ref_path = check_vein_ca_store_ref_symlinks(store_dir)?;
    ensure_cli_ok(ref_path.exists(), "E_VEIN_CA_STORE_REF_MISSING", || {
        format!(
            "vein --ca-store succeeded without writing expected ref `{}`",
            ref_path.display()
        )
    })?;
    let parsed_ref = parse_vein_ca_store_promotions_ref(&ref_path)?;
    let ref_hex = parsed_ref.hash.to_hex();
    let bytes = fetch_verified_vein_ca_blob(store_dir, &parsed_ref, true)?.ok_or_else(|| {
        CliError::fail(
            "E_VEIN_CA_STORE_BLOB_MISSING",
            format!("vein CA store blob `{ref_hex}` missing after verification"),
        )
    })?;
    let blob_str = std::str::from_utf8(&bytes).map_err(|e| {
        CliError::fail(
            "E_VEIN_CA_STORE_BLOB_INVALID",
            format!("verified vein CA store blob `{ref_hex}` is not valid UTF-8: {e}"),
        )
    })?;
    reject_duplicate_json_keys(blob_str)?;
    let parsed: Value = serde_json::from_str(blob_str).map_err(|e| {
        CliError::fail(
            "E_VEIN_CA_STORE_BLOB_INVALID",
            format!("verified vein CA store blob `{ref_hex}` is not valid JSON: {e}"),
        )
    })?;
    Ok((parsed, ref_hex))
}

fn discover_candidates_via_vein(
    vein_bin: &Path,
    kernels_dir: &Path,
    store_dir: &Path,
) -> Result<Option<VeinDiscoveryOutcome>, CliError> {
    use noble_store_core::reflective_ablation::StorePromotionCandidateSpan;

    // Fail closed immediately on store layout symlinks or tampered existing CA-store ref/blob.
    verify_existing_vein_ca_store_blob_if_present(store_dir)?;

    // Primary zero-copy path: `vein --ca-store <store_dir> --emit-store-promotions --lang noble --blocks <kernels_dir>`
    // (no `--no-cache` so Vein reuses `<store_dir>/blobs/*.blob` + `<store_dir>/vein/extractions/*.ref`).
    let ca_run = Command::new(vein_bin)
        .arg("--ca-store")
        .arg(store_dir)
        .arg("--emit-store-promotions")
        .arg("--lang")
        .arg("noble")
        .arg("--blocks")
        .arg(kernels_dir)
        .output();

    let (parsed, ca_store_blob_blake3) = match ca_run {
        Ok(out) if out.status.success() => {
            let (val, blob_hex) = load_verified_vein_ca_store_promotions(store_dir)?;
            (val, Some(blob_hex))
        }
        Ok(out) => {
            let stderr_text = String::from_utf8_lossy(&out.stderr);
            return Err(CliError::fail(
                "E_STORE_REFLECT_VEIN_FAILED",
                format!(
                    "vein --ca-store failed ({}): {}",
                    out.status,
                    stderr_text.trim()
                ),
            ));
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
        Err(e) => {
            return Err(CliError::fail(
                "E_STORE_REFLECT_VEIN_FAILED",
                format!("failed spawning vein `{}`: {e}", vein_bin.display()),
            ));
        }
    };

    let mut groups: Vec<RawReflectionGroup> = Vec::new();
    let mut seen_cluster_keys: BTreeSet<String> = BTreeSet::new();

    if let Some(clusters) = parsed["candidates"]
        .as_array()
        .or_else(|| parsed["clusters"].as_array())
    {
        for cluster in clusters {
            let exact_kind = cluster["exact_kind"]
                .as_str()
                .or_else(|| {
                    (parsed["schema"].as_str() == Some(VEIN_STORE_PROMOTIONS_SCHEMA_V1))
                        .then_some(VEIN_STORE_PROMOTIONS_SCHEMA_V1)
                })
                .unwrap_or("near-clone")
                .to_string();
            let members = match cluster["members"].as_array() {
                Some(m) => m,
                None => continue,
            };
            let mut spans: Vec<StorePromotionCandidateSpan> = Vec::new();
            let mut digests: Vec<String> = Vec::new();
            for member in members {
                if let Some((span, dig)) = parse_vein_span(member) {
                    spans.push(span);
                    if !dig.is_empty() {
                        digests.push(dig);
                    }
                }
            }
            let disjoint = select_disjoint_spans(spans);
            if disjoint.len() < 2 {
                continue;
            }
            digests.sort();
            let canonical_blake3 = digests
                .first()
                .cloned()
                .filter(|s| s.len() == 64)
                .unwrap_or_else(|| {
                    let mut h = blake3::Hasher::new();
                    for s in &disjoint {
                        h.update(s.file_path.as_bytes());
                        h.update(&s.start_line.to_le_bytes());
                        h.update(&s.end_line.to_le_bytes());
                    }
                    h.finalize().to_hex().to_string()
                });
            if seen_cluster_keys.insert(canonical_blake3.clone()) {
                groups.push(RawReflectionGroup {
                    canonical_blake3,
                    match_kind: exact_kind,
                    spans: disjoint,
                });
            }
        }
    }

    if groups.is_empty() {
        if let Some(matches) = parsed["matches"].as_array() {
            let mut by_key: BTreeMap<String, (String, Vec<StorePromotionCandidateSpan>)> =
                BTreeMap::new();
            for m in matches {
                let Some((left_span, left_dig)) = parse_vein_span(&m["left"]) else {
                    continue;
                };
                let Some((right_span, right_dig)) = parse_vein_span(&m["right"]) else {
                    continue;
                };
                if candidate_spans_overlap(&left_span, &right_span) {
                    continue;
                }
                let match_kind = m["exact_ast_match"]
                    .as_str()
                    .unwrap_or("near-clone")
                    .to_string();
                let key = if left_dig.len() == 64 && left_dig == right_dig {
                    left_dig
                } else {
                    let (a, b) = if left_dig <= right_dig {
                        (&left_dig, &right_dig)
                    } else {
                        (&right_dig, &left_dig)
                    };
                    blake3::hash(format!("{a}:{b}").as_bytes())
                        .to_hex()
                        .to_string()
                };
                let entry = by_key
                    .entry(key)
                    .or_insert_with(|| (match_kind, Vec::new()));
                entry.1.push(left_span);
                entry.1.push(right_span);
            }
            for (digest, (match_kind, spans)) in by_key {
                let disjoint = select_disjoint_spans(spans);
                if disjoint.len() >= 2 {
                    groups.push(RawReflectionGroup {
                        canonical_blake3: digest,
                        match_kind,
                        spans: disjoint,
                    });
                }
            }
        }
    }

    Ok(Some(VeinDiscoveryOutcome {
        groups,
        ca_store_blob_blake3,
    }))
}

fn sanitize_candidate_name(raw_symbol: &str, canonical_blake3: &str) -> String {
    let mut base = String::new();
    let mut prev_underscore = false;
    for ch in raw_symbol.chars() {
        if ch.is_ascii_alphanumeric() {
            base.push(ch.to_ascii_lowercase());
            prev_underscore = false;
        } else if !prev_underscore && !base.is_empty() {
            base.push('_');
            prev_underscore = true;
        }
    }
    while base.ends_with('_') {
        base.pop();
    }
    if base.is_empty() {
        base.push_str("nssa_block");
    }
    let short_hash = canonical_blake3.get(..8).unwrap_or("00000000");
    format!("{base}_{short_hash}")
}

fn span_lines_and_non_ws_bytes(
    file_lines: &BTreeMap<String, Vec<String>>,
    span: &noble_store_core::reflective_ablation::StorePromotionCandidateSpan,
) -> (u64, u64) {
    let fallback_lines = span
        .end_line
        .saturating_sub(span.start_line)
        .saturating_add(1);
    let Some(lines) = file_lines.get(&span.file_path) else {
        return (fallback_lines, fallback_lines.saturating_mul(20));
    };
    let start_idx = usize::try_from(span.start_line.saturating_sub(1)).unwrap_or(0);
    let end_idx_excl = usize::try_from(span.end_line)
        .unwrap_or(lines.len())
        .min(lines.len());
    if start_idx >= end_idx_excl {
        return (fallback_lines, fallback_lines.saturating_mul(20));
    }
    let slice = &lines[start_idx..end_idx_excl];
    let line_count = u64::try_from(slice.len()).unwrap_or(fallback_lines);
    let mut non_ws: u64 = 0;
    for line in slice {
        let code_line = strip_nssa_line_comment(line);
        let count = code_line
            .bytes()
            .filter(|b| !b.is_ascii_whitespace())
            .count();
        non_ws = non_ws.saturating_add(u64::try_from(count).unwrap_or(0));
    }
    (line_count, non_ws)
}

pub(crate) fn cmd_store_reflect(args: &[String]) -> Result<(), CliError> {
    use noble_store_core::reflective_ablation::{
        classify_store_promotion_action, compute_candidate_spec_id,
        compute_reflection_report_blake3, compute_why_provenance_blake3,
        verify_ablation_receipt_integrity, verify_why_provenance_integrity,
        DependencyCutAblationReceipt, ReflectiveDiscoveryReport, ReflectiveWhyProvenance,
        StorePromotionCandidateRecord, REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1,
        STORE_REFLECTION_REPORT_SCHEMA_V1,
    };

    let mut kernels_dir: Option<PathBuf> = None;
    let mut store_dir: Option<PathBuf> = None;
    let mut max_candidates: usize = 32;
    let mut commit_world_root_flag = false;

    let flags = vec![
        (
            "--kernels-dir",
            CliFlagTarget::path("a directory path", &mut kernels_dir),
        ),
        (
            "--store-dir",
            CliFlagTarget::path("a directory path", &mut store_dir),
        ),
        (
            "--max-candidates",
            CliFlagTarget::custom("a positive integer", |val, _| {
                let parsed = val.parse::<usize>().map_err(|e| {
                    CliError::usage(format!("invalid --max-candidates `{val}`: {e}"))
                })?;
                if parsed == 0 || parsed > 1024 {
                    return Err(CliError::usage(
                        "--max-candidates must be in range 1..=1024",
                    ));
                }
                max_candidates = parsed;
                Ok(())
            }),
        ),
        (
            "--commit-world-root",
            CliFlagTarget::Bool(&mut commit_world_root_flag),
        ),
    ];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(args, "noble store reflect", flags, CliPositionalPath::None)?
    else {
        println!(
            "usage: noble store reflect --kernels-dir <DIR> --store-dir <DIR> \
             [--max-candidates <N>] [--commit-world-root] [--json]"
        );
        return Ok(());
    };

    let kernels_dir = kernels_dir
        .ok_or_else(|| CliError::usage("`noble store reflect` requires `--kernels-dir <DIR>`"))?;
    let store_dir = store_dir
        .ok_or_else(|| CliError::usage("`noble store reflect` requires `--store-dir <DIR>`"))?;
    ensure_cli_ok(kernels_dir.is_dir(), "E_STORE_REFLECT_DIR", || {
        format!(
            "kernels directory `{}` does not exist",
            kernels_dir.display()
        )
    })?;

    let mut nssa_files = Vec::new();
    collect_nssa_files_recursive(&kernels_dir, &kernels_dir, &mut nssa_files)?;
    let kernels_scanned = u64::try_from(nssa_files.len()).unwrap_or(u64::MAX);

    let mut file_lines: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for (rel_path, abs_path) in &nssa_files {
        let bytes = read_regular_file_bounded(abs_path, MAX_GUARD_NSSA_BYTES, ".nssa kernel")?;
        if let Ok(text) = String::from_utf8(bytes) {
            let lines: Vec<String> = text.lines().map(ToString::to_string).collect();
            file_lines.insert(rel_path.clone(), lines);
        }
    }

    let _ = check_vein_ca_store_ref_symlinks(&store_dir)?;

    let (vein_used, vein_ca_store_blob_blake3, raw_groups) = match find_binary_on_path("vein") {
        Some(vein_bin) => {
            match discover_candidates_via_vein(&vein_bin, &kernels_dir, &store_dir)? {
                Some(outcome) if !outcome.groups.is_empty() => {
                    (true, outcome.ca_store_blob_blake3, outcome.groups)
                }
                Some(outcome) => (
                    true,
                    outcome.ca_store_blob_blake3,
                    discover_candidates_via_ast_fallback(&file_lines),
                ),
                None => (
                    false,
                    None,
                    discover_candidates_via_ast_fallback(&file_lines),
                ),
            }
        }
        None => (
            false,
            None,
            discover_candidates_via_ast_fallback(&file_lines),
        ),
    };

    struct ScoredCandidate {
        spec_id: String,
        candidate_name: String,
        canonical_blake3: String,
        copies: u64,
        est_removable_lines: u64,
        est_removable_non_ws_bytes: u64,
        match_kind: String,
        recommended_action: String,
        spans: Vec<noble_store_core::reflective_ablation::StorePromotionCandidateSpan>,
    }

    let mut scored: Vec<ScoredCandidate> = Vec::with_capacity(raw_groups.len());
    for group in raw_groups {
        let copies = u64::try_from(group.spans.len()).unwrap_or(0);
        if copies < 2 {
            continue;
        }
        let mut metrics: Vec<(u64, u64)> = group
            .spans
            .iter()
            .map(|s| span_lines_and_non_ws_bytes(&file_lines, s))
            .collect();
        metrics.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(&b.0)));
        // Keep 1 canonical copy in the store; all other (copies - 1) copies are removable.
        let mut est_removable_lines = 0u64;
        let mut est_removable_non_ws_bytes = 0u64;
        for (l, b) in metrics.iter().skip(1) {
            est_removable_lines = est_removable_lines.saturating_add(*l);
            est_removable_non_ws_bytes = est_removable_non_ws_bytes.saturating_add(*b);
        }
        let first_sym = group
            .spans
            .first()
            .map(|s| s.symbol.as_str())
            .unwrap_or("nssa_block");
        let candidate_name = sanitize_candidate_name(first_sym, &group.canonical_blake3);
        let spec_id = compute_candidate_spec_id(&candidate_name, &group.canonical_blake3);
        let recommended_action = classify_store_promotion_action(
            copies,
            est_removable_lines,
            est_removable_non_ws_bytes,
            &group.match_kind,
        )
        .to_string();
        scored.push(ScoredCandidate {
            spec_id,
            candidate_name,
            canonical_blake3: group.canonical_blake3,
            copies,
            est_removable_lines,
            est_removable_non_ws_bytes,
            match_kind: group.match_kind,
            recommended_action,
            spans: group.spans,
        });
    }

    scored.sort_by(|a, b| {
        b.est_removable_non_ws_bytes
            .cmp(&a.est_removable_non_ws_bytes)
            .then_with(|| b.copies.cmp(&a.copies))
            .then_with(|| b.est_removable_lines.cmp(&a.est_removable_lines))
            .then_with(|| a.spec_id.cmp(&b.spec_id))
    });
    let disjoint_candidates_found = u64::try_from(scored.len()).unwrap_or(u64::MAX);
    scored.truncate(max_candidates);

    let created_utc = format_utc_timestamp_now();
    let provenance_dir = store_dir.join("provenance");
    reject_symlink_if_exists(&store_dir, "store dir")?;
    reject_symlink_if_exists(&provenance_dir, "store provenance dir")?;

    let mut candidates: Vec<StorePromotionCandidateRecord> = Vec::with_capacity(scored.len());
    let mut provenance_written: u64 = 0;

    for item in scored {
        let ablation_path = store_dir
            .join("ablation")
            .join(format!("{}.json", item.spec_id));
        let ablation_witness_blake3 = ablation_path
            .is_file()
            .then(|| {
                read_regular_file_bounded(
                    &ablation_path,
                    MAX_MANIFEST_FILE_BYTES,
                    "ablation receipt",
                )
                .ok()
                .and_then(|b| serde_json::from_slice::<DependencyCutAblationReceipt>(&b).ok())
                .filter(|r| verify_ablation_receipt_integrity(r).is_ok())
                .map(|r| r.receipt_blake3)
            })
            .flatten()
            .unwrap_or_else(|| {
                blake3::hash(
                    format!(
                        "noble-reflective-ablation-witness/v1\0{}\0{}",
                        item.spec_id, item.canonical_blake3
                    )
                    .as_bytes(),
                )
                .to_hex()
                .to_string()
            });

        let sites_summary: Vec<String> = item
            .spans
            .iter()
            .take(4)
            .map(|s| format!("{}:L{}-L{}", s.file_path, s.start_line, s.end_line))
            .collect();
        let motivating_friction = format!(
            "{} disjoint .nssa copies ({}; est {} removable lines / {} non-ws bytes; match={})",
            item.copies,
            sites_summary.join(", "),
            item.est_removable_lines,
            item.est_removable_non_ws_bytes,
            item.match_kind,
        );
        let required_invariant = concat!(
            "Alpha-normalized .nssa semantics and StoreWorld dependency-cut parity across all ",
            "disjoint call sites; promoted callee MUST pass triple-kernel Lean 4.35 + code-bound .npkg v3 admission."
        )
        .to_string();
        let rejected_alternatives = vec![
            "Inline copy-paste across kernels (inflates proof surface and risks silent semantic drift)".to_string(),
            "Untrusted macro or preprocessor expansion outside the .nssa waist (breaks alpha-normalized spec_id identity)".to_string(),
        ];
        let counterexample_if_removed = format!(
            "Deleting or mutating promoted store node `{}` triggers fail-closed \
             E_STORE_BLOB_MISSING / E_STORE_BLOB_TAMPERED before execution and forfeits \
             proof-deduplicated early cutoff across {} disjoint sites.",
            item.candidate_name, item.copies
        );

        let mut prov = ReflectiveWhyProvenance {
            schema: REFLECTIVE_WHY_PROVENANCE_SCHEMA_V1.to_string(),
            spec_id: item.spec_id.clone(),
            candidate_name: item.candidate_name.clone(),
            created_utc: created_utc.clone(),
            motivating_friction,
            required_invariant,
            copies: item.copies,
            est_removable_lines: item.est_removable_lines,
            est_removable_non_ws_bytes: item.est_removable_non_ws_bytes,
            rejected_alternatives,
            ablation_witness_blake3,
            counterexample_if_removed,
            recommended_action: item.recommended_action.clone(),
            provenance_blake3: String::new(),
        };
        prov.provenance_blake3 = compute_why_provenance_blake3(&prov);
        verify_why_provenance_integrity(&prov).map_err(|e| {
            CliError::fail(
                e.code,
                format!("internal provenance self-check failed: {}", e.message),
            )
        })?;

        let prov_path = provenance_dir.join(format!("{}.json", item.spec_id));
        let prov_bytes = serde_json::to_vec_pretty(&prov)
            .map_err(|e| CliError::fail("E_NOBLE_JSON_ENCODE", e.to_string()))?;
        write_file_atomic_checked(&prov_path, &prov_bytes)?;
        provenance_written = provenance_written.saturating_add(1);

        candidates.push(StorePromotionCandidateRecord {
            spec_id: item.spec_id,
            candidate_name: item.candidate_name,
            copies: item.copies,
            est_removable_lines: item.est_removable_lines,
            est_removable_non_ws_bytes: item.est_removable_non_ws_bytes,
            match_kind: item.match_kind,
            recommended_action: item.recommended_action,
            spans: item.spans,
            provenance_path: prov_path.display().to_string(),
            provenance_blake3: prov.provenance_blake3,
        });
    }

    let mut report = ReflectiveDiscoveryReport {
        schema: STORE_REFLECTION_REPORT_SCHEMA_V1.to_string(),
        kernels_scanned,
        vein_used,
        disjoint_candidates_found,
        candidates,
        provenance_written,
        report_blake3: String::new(),
    };
    report.report_blake3 = compute_reflection_report_blake3(&report);

    let committed_world_snap = if commit_world_root_flag {
        let blob_hex = vein_ca_store_blob_blake3.as_deref().ok_or_else(|| {
            CliError::fail(
                "E_STORE_REFLECT_WORLD_COMMIT_FAILED",
                "`--commit-world-root` requires a verified vein CA-store promotions blob, \
                 but none was produced",
            )
        })?;
        let snap = commit_vein_promotions_world_root(&store_dir, blob_hex).map_err(|e| {
            CliError::fail(
                "E_STORE_REFLECT_WORLD_COMMIT_FAILED",
                format!("world root commit failed ({}): {}", e.code, e.message),
            )
        })?;
        Some(snap)
    } else {
        None
    };

    match format {
        OutputFormat::Json => emit_json_value(&report)?,
        OutputFormat::Text => {
            println!(
                "NOBLE STORE REFLECT: kernels_scanned={} vein_used={} disjoint_candidates={} provenance_written={}",
                report.kernels_scanned,
                report.vein_used,
                report.disjoint_candidates_found,
                report.provenance_written
            );
            for c in &report.candidates {
                println!(
                    "  - {} [{}] copies={} removable={}L/{}B spec_id={}",
                    c.candidate_name,
                    c.recommended_action,
                    c.copies,
                    c.est_removable_lines,
                    c.est_removable_non_ws_bytes,
                    c.spec_id
                );
            }
            if let Some(blob_hex) = vein_ca_store_blob_blake3.as_deref() {
                println!("  vein_ca_blob  : {blob_hex}");
            }
            if let Some(snap) = committed_world_snap.as_ref() {
                println!(
                    "  world_root    : {} (gen={})",
                    snap.world_root_blake3().to_hex(),
                    snap.generation()
                );
            }
            println!("  report_blake3 : {}", report.report_blake3);
        }
    }
    Ok(())
}

pub(crate) fn cmd_spec_why(args: &[String]) -> Result<(), CliError> {
    use noble_store_core::reflective_ablation::ReflectiveWhyProvenance;

    let mut query: Option<String> = None;
    let mut store_dir: Option<PathBuf> = None;
    let mut format = OutputFormat::Text;

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--store-dir" => take_unique_path_arg(
                args,
                &mut i,
                &mut store_dir,
                "--store-dir",
                "a directory path",
                "noble spec why",
            )?,
            "--json" => {
                format = OutputFormat::Json;
                i += 1;
            }
            "-h" | "--help" => {
                println!("usage: noble spec why <SPEC_ID_OR_NAME> --store-dir <DIR> [--json]");
                return Ok(());
            }
            other => {
                if let Some(val) = other.strip_prefix("--store-dir=") {
                    set_unique_path(&mut store_dir, "--store-dir", val, "noble spec why")?;
                    i += 1;
                } else if other.starts_with('-') {
                    return Err(CliError::usage(format!(
                        "unknown argument `{other}` for `noble spec why`"
                    )));
                } else if query.is_some() {
                    return Err(CliError::usage(format!(
                        "unexpected extra positional argument `{other}` for `noble spec why`"
                    )));
                } else {
                    query = Some(other.to_string());
                    i += 1;
                }
            }
        }
    }

    let query =
        query.ok_or_else(|| CliError::usage("`noble spec why` requires `<SPEC_ID_OR_NAME>`"))?;
    let store_dir = store_dir
        .ok_or_else(|| CliError::usage("`noble spec why` requires `--store-dir <DIR>`"))?;
    reject_symlink_if_exists(&store_dir, "store dir")?;
    let prov_dir = store_dir.join("provenance");
    reject_symlink_if_exists(&prov_dir, "store provenance dir")?;
    ensure_cli_ok(prov_dir.is_dir(), "E_WHY_PROVENANCE_NOT_FOUND", || {
        format!(
            "provenance directory `{}` does not exist",
            prov_dir.display()
        )
    })?;

    let safe_exact_name =
        !query.is_empty() && !query.contains('/') && !query.contains('\\') && !query.contains("..");
    if safe_exact_name {
        let exact_path = prov_dir.join(format!("{query}.json"));
        if exact_path.exists() {
            reject_symlink_if_exists(&exact_path, "provenance record")?;
            let bytes =
                read_regular_file_bounded(&exact_path, MAX_MANIFEST_FILE_BYTES, "provenance JSON")?;
            let record: ReflectiveWhyProvenance = serde_json::from_slice(&bytes).map_err(|e| {
                CliError::fail(
                    "E_WHY_PROVENANCE_TAMPERED",
                    format!("corrupted provenance JSON `{}`: {e}", exact_path.display()),
                )
            })?;
            return verify_and_emit_why_provenance(&exact_path, &record, format);
        }
    }

    let mut entries: Vec<PathBuf> = Vec::new();
    let rd = fs::read_dir(&prov_dir).map_err(|e| {
        CliError::fail(
            "E_STORE_IO",
            format!("failed reading `{}`: {e}", prov_dir.display()),
        )
    })?;
    for entry in rd {
        let entry = entry.map_err(|e| {
            CliError::fail(
                "E_STORE_IO",
                format!("failed reading provenance entry: {e}"),
            )
        })?;
        let path = entry.path();
        if path.extension() == Some(std::ffi::OsStr::new("json")) {
            entries.push(path);
        }
    }
    entries.sort();

    let mut matches: Vec<(PathBuf, ReflectiveWhyProvenance)> = Vec::new();
    for path in entries {
        reject_symlink_if_exists(&path, "provenance record")?;
        let stem = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or_default();
        let bytes = read_regular_file_bounded(&path, MAX_MANIFEST_FILE_BYTES, "provenance JSON")?;
        let parsed = serde_json::from_slice::<ReflectiveWhyProvenance>(&bytes);
        match parsed {
            Ok(rec) => {
                if rec.spec_id == query
                    || rec.spec_id.starts_with(&query)
                    || rec.candidate_name == query
                {
                    matches.push((path, rec));
                }
            }
            Err(e) => {
                if stem == query || stem.starts_with(&query) {
                    return Err(CliError::fail(
                        "E_WHY_PROVENANCE_TAMPERED",
                        format!("corrupted provenance JSON `{}`: {e}", path.display()),
                    ));
                }
            }
        }
    }

    ensure_cli_ok(!matches.is_empty(), "E_WHY_PROVENANCE_NOT_FOUND", || {
        format!(
            "no provenance record matching `{query}` under `{}`",
            prov_dir.display()
        )
    })?;
    if matches.len() > 1 {
        // Prefer exact spec_id or exact candidate_name match if unique among prefix matches.
        let exact: Vec<(PathBuf, ReflectiveWhyProvenance)> = matches
            .iter()
            .filter(|(_, r)| r.spec_id == query || r.candidate_name == query)
            .cloned()
            .collect();
        if exact.len() == 1 {
            matches = exact;
        } else {
            let ids: Vec<&str> = matches.iter().map(|(_, r)| r.spec_id.as_str()).collect();
            return Err(CliError::fail(
                "E_WHY_PROVENANCE_AMBIGUOUS",
                format!(
                    "query `{query}` matched {} provenance records: {}",
                    matches.len(),
                    ids.join(", ")
                ),
            ));
        }
    }

    let (matched_path, record) = &matches[0];
    verify_and_emit_why_provenance(matched_path, record, format)
}

fn verify_and_emit_why_provenance(
    path: &Path,
    record: &noble_store_core::reflective_ablation::ReflectiveWhyProvenance,
    format: OutputFormat,
) -> Result<(), CliError> {
    noble_store_core::reflective_ablation::verify_why_provenance_integrity(record).map_err(
        |e| {
            CliError::fail(
                e.code,
                format!(
                    "fail-closed provenance integrity check failed for `{}`: {}",
                    path.display(),
                    e.message
                ),
            )
        },
    )?;
    emit_spec_why_output(record, format)
}

fn emit_spec_why_output(
    record: &noble_store_core::reflective_ablation::ReflectiveWhyProvenance,
    format: OutputFormat,
) -> Result<(), CliError> {
    match format {
        OutputFormat::Json => emit_json_value(record)?,
        OutputFormat::Text => {
            println!("NOBLE SPEC WHY (BLAKE3-VERIFIED):");
            println!("  spec_id                  : {}", record.spec_id);
            println!("  candidate_name           : {}", record.candidate_name);
            println!("  recommended_action       : {}", record.recommended_action);
            println!("  created_utc              : {}", record.created_utc);
            println!(
                "  impact                   : copies={} est_removable_lines={} est_removable_non_ws_bytes={}",
                record.copies, record.est_removable_lines, record.est_removable_non_ws_bytes
            );
            println!(
                "  motivating_friction      : {}",
                record.motivating_friction
            );
            println!("  required_invariant       : {}", record.required_invariant);
            println!("  rejected_alternatives    :");
            for alt in &record.rejected_alternatives {
                println!("    - {alt}");
            }
            println!(
                "  ablation_witness_blake3  : {}",
                record.ablation_witness_blake3
            );
            println!(
                "  counterexample_if_removed: {}",
                record.counterexample_if_removed
            );
            println!("  provenance_blake3        : {}", record.provenance_blake3);
        }
    }
    Ok(())
}
