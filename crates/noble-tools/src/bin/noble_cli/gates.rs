use std::collections::BTreeSet;
use std::env;
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

use noble_tools::self_dogfood_gate::{
    run_self_dogfood_gate, run_spec_breaker_preflight, AlphaHashStageSummary,
    GatekeeperStageSummary, HygieneStageSummary, SelfDogfoodGateReport, SpecBreakerPreflightPolicy,
    SpecBreakerPreflightReport, SpecBreakerStageSummary, TwoLevelStageSummary,
};
use noble_tools::two_level_guard::{run_two_level_spec_guard, TwoLevelGuardReport};
use noble_tools::valence_bridge::{
    export_valence_cache_for_nssa, guard_nssa_with_fastvc_cache_and_hints,
    parse_and_validate_distilled_hints_json, parse_and_validate_valence_cache_json,
    DistilledHintMatch, DistilledHintStore, DistilledHintsLookupReport, FastVcDiagnostic,
    FastVcReport, NssaGuardDiagnostic, NssaGuardReport, NssaGuardedFunction, ValenceBridgeError,
    ValenceCacheFunctionLookup, ValenceCacheLookupReport, GUARD_NSSA_BATCH_SCHEMA_V1,
    MAX_DISTILLED_HINTS_BYTES, MAX_GUARD_NSSA_BYTES, MAX_VALENCE_CACHE_BYTES,
    MAX_VALENCE_EVIDENCE_BYTES,
};
use noble_verify_core::npkg_core::NPKG_MAX_FILE_BYTES;
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::vcgen_refine_pipeline::AnnotatedNssaSpec;
use serde_json::{json, Value};

use super::common::*;
use super::dispatch::resolve_sibling_binary;

fn map_valence_err(err: ValenceBridgeError) -> CliError {
    CliError::fail(err.code, err.message)
}

fn read_stdin_bounded(max_bytes: u64) -> Result<Vec<u8>, CliError> {
    let mut buf = Vec::new();
    let limit = max_bytes.saturating_add(1);
    std::io::stdin()
        .take(limit)
        .read_to_end(&mut buf)
        .map_err(|e| CliError::fail("E_NOBLE_IO_READ", format!("failed to read stdin: {e}")))?;
    if (buf.len() as u64) > max_bytes {
        return Err(CliError::fail(
            "E_NOBLE_FILE_TOO_LARGE",
            format!("stdin .nssa input exceeds limit {max_bytes} B"),
        ));
    }
    Ok(buf)
}

fn load_validated_valence_cache_file(
    path: &Path,
) -> Result<noble_tools::valence_bridge::ValenceVerificationCache, CliError> {
    let bytes = read_regular_file_bounded(path, MAX_VALENCE_CACHE_BYTES, "Valence cache JSON")?;
    let raw = String::from_utf8(bytes).map_err(|e| {
        CliError::fail(
            "E_VALENCE_CACHE_JSON",
            format!("Valence cache `{}` is not valid UTF-8: {e}", path.display()),
        )
    })?;
    reject_duplicate_json_keys(&raw)?;
    parse_and_validate_valence_cache_json(&raw).map_err(|err| CliError::fail(err.code, err.message))
}

fn load_validated_distilled_hints_file(path: &Path) -> Result<DistilledHintStore, CliError> {
    let bytes = read_regular_file_bounded(
        path,
        MAX_DISTILLED_HINTS_BYTES,
        "Valence distilled hints JSON",
    )?;
    let raw = String::from_utf8(bytes).map_err(|e| {
        CliError::fail(
            "E_VALENCE_HINTS_JSON",
            format!(
                "Valence distilled hints `{}` is not valid UTF-8: {e}",
                path.display()
            ),
        )
    })?;
    reject_duplicate_json_keys(&raw)?;
    parse_and_validate_distilled_hints_json(&raw)
        .map_err(|err| CliError::fail(err.code, err.message))
}

pub(crate) fn print_guard_nssa_text(report: NssaGuardReport) {
    let NssaGuardReport {
        schema,
        ok: report_ok,
        file,
        functions,
        diagnostics,
        fastvc,
        cache,
        distilled_hints,
    } = report;
    let status = if report_ok { "PASS" } else { "FAIL" };
    println!("NOBLE GUARD-NSSA {status}: {file} (schema={schema})");
    for func in functions {
        let NssaGuardedFunction {
            name,
            canonical_fn_blake3,
            has_precondition,
            param_count,
        } = func;
        println!(
            "  fn {name} (params={param_count}, @pre={has_precondition}) blake3={canonical_fn_blake3}"
        );
    }
    if let Some(fvc) = fastvc {
        let FastVcReport {
            ok: fvc_ok,
            trust_role,
            execution_admitted,
            spec_verified,
            solver_status,
            proved_obligations,
            verus_checked_certs,
            bundle_blake3,
            ct_policy_declared,
            ct_hazard_count,
            bounds_error_count,
            overflow_hazard_count,
            missing_invariant_count,
            diagnostics: fvc_diags,
        } = fvc;
        println!(
            "  fastvc: ok={fvc_ok}, status={solver_status}, proved={proved_obligations}, verus_certs={verus_checked_certs}, bounds_err={bounds_error_count}, overflow={overflow_hazard_count}, ct_hazards={ct_hazard_count} (ct_policy={ct_policy_declared}), missing_inv={missing_invariant_count}, trust_role={trust_role}, spec_verified={spec_verified}, execution_admitted={execution_admitted}"
        );
        if let Some(b3) = bundle_blake3 {
            println!("  fastvc_bundle_blake3: {b3}");
        }
        for d in fvc_diags {
            let FastVcDiagnostic {
                code,
                severity,
                function,
                line,
                message,
                hint,
            } = d;
            println!("  [fastvc {severity} {code} {function}:{line}] {message} (hint: {hint})");
        }
    }
    if let Some(c) = cache {
        let ValenceCacheLookupReport {
            cache_schema,
            total_functions,
            hit_count,
            miss_count,
            early_cutoff_eligible,
            execution_admitted,
            lookups,
        } = c;
        println!(
            "  valence_cache: hits={hit_count}/{total_functions}, misses={miss_count}, early_cutoff_eligible={early_cutoff_eligible}, schema={cache_schema}, execution_admitted={execution_admitted}"
        );
        for entry in lookups {
            let ValenceCacheFunctionLookup {
                function,
                canonical_fn_blake3: _,
                cache_hit,
                verdict,
                key_hash,
                proof_artifact_hash,
                contract_hash: _,
                policy_hash: _,
                provenance_badge,
            } = entry;
            let hit_tag = if cache_hit { "HIT" } else { "MISS" };
            println!(
                "    [{hit_tag}] fn {function}: verdict={} badge=\"{provenance_badge}\" key_hash={} proof_hash={}",
                verdict.as_str(),
                key_hash.as_deref().unwrap_or("<none>"),
                proof_artifact_hash.as_deref().unwrap_or("<none>"),
            );
        }
    }
    if let Some(h) = distilled_hints {
        let DistilledHintsLookupReport {
            hints_schema,
            trust_role,
            execution_admitted,
            matched_count,
            matches,
        } = h;
        println!(
            "  distilled_hints: matched={matched_count}, schema={hints_schema}, trust_role={trust_role}, execution_admitted={execution_admitted}"
        );
        for m in matches {
            let DistilledHintMatch {
                hint_id: _,
                function_name,
                match_basis,
                kind,
                hint_text,
                source_proof_hash: _,
                observed_success_count,
                trust_role: _,
                execution_admitted: _,
            } = m;
            println!(
                "    [{match_basis} {} x{observed_success_count}] fn {function_name}: {hint_text}",
                kind.as_str()
            );
        }
    }
    for diag in diagnostics {
        let NssaGuardDiagnostic {
            code,
            severity,
            line,
            message,
        } = diag;
        println!("  [{severity} {code} line {line}] {message}");
    }
}

pub(crate) fn cmd_guard_nssa(args: &[String]) -> Result<u8, CliError> {
    let mut file_paths: Vec<PathBuf> = Vec::new();
    let mut stdin_label: Option<PathBuf> = None;
    let mut cache_path: Option<PathBuf> = None;
    let mut hints_path: Option<PathBuf> = None;
    let mut use_stdin = false;
    let mut run_fastvc = false;
    let mut format = OutputFormat::Text;
    let mut i = 0usize;

    while i < args.len() {
        match args[i].as_str() {
            "--json" => {
                format = OutputFormat::Json;
                i += 1;
            }
            "--fastvc" => {
                run_fastvc = true;
                i += 1;
            }
            "--stdin" => {
                use_stdin = true;
                i += 1;
            }
            "--file" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| CliError::usage("--file requires a path argument"))?;
                push_guard_file_arg(val, "--file", use_stdin, &mut stdin_label, &mut file_paths)?;
                i += 2;
            }
            "--cache" => take_unique_path_arg(
                args,
                &mut i,
                &mut cache_path,
                "--cache",
                "a valence-cache.json path",
                "noble guard-nssa",
            )?,
            "--hints" => take_unique_path_arg(
                args,
                &mut i,
                &mut hints_path,
                "--hints",
                "a valence.distilled-hints.v1 JSON path",
                "noble guard-nssa",
            )?,
            "-h" | "--help" => {
                eprintln!(
                    "usage: noble guard-nssa (<FILE.nssa>... | --stdin [--file <LABEL>]) [--fastvc] [--cache <FILE>] [--hints <FILE>] [--json]"
                );
                return Ok(0);
            }
            other => {
                if let Some(val) = other.strip_prefix("--file=") {
                    push_guard_file_arg(
                        val,
                        "--file=",
                        use_stdin,
                        &mut stdin_label,
                        &mut file_paths,
                    )?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--cache=") {
                    set_unique_path(&mut cache_path, "--cache", val, "noble guard-nssa")?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--hints=") {
                    set_unique_path(&mut hints_path, "--hints", val, "noble guard-nssa")?;
                    i += 1;
                } else if other.starts_with('-') {
                    return Err(CliError::usage(format!(
                        "unknown argument `{other}` for `noble guard-nssa`"
                    )));
                } else {
                    file_paths.push(PathBuf::from(other));
                    i += 1;
                }
            }
        }
    }

    let validated_cache = cache_path
        .as_deref()
        .map(load_validated_valence_cache_file)
        .transpose()?;
    let validated_hints = hints_path
        .as_deref()
        .map(load_validated_distilled_hints_file)
        .transpose()?;

    if use_stdin {
        if file_paths.len() > 1 || (stdin_label.is_some() && !file_paths.is_empty()) {
            return Err(CliError::usage(
                "`noble guard-nssa --stdin` accepts at most one `--file <LABEL>`",
            ));
        }
        let label = stdin_label
            .or_else(|| file_paths.into_iter().next())
            .map(|p| p.display().to_string())
            .unwrap_or_else(|| "<stdin>".to_string());
        let bytes = read_stdin_bounded(MAX_GUARD_NSSA_BYTES)?;
        let source = String::from_utf8(bytes).map_err(|e| {
            CliError::fail(
                "E_SW_PARSE",
                format!(".nssa source is not valid UTF-8: {e}"),
            )
        })?;
        let report = guard_nssa_with_fastvc_cache_and_hints(
            &label,
            &source,
            run_fastvc,
            validated_cache.as_ref(),
            validated_hints.as_ref(),
        )
        .map_err(|e| CliError::fail(e.code, e.message))?;
        return emit_guard_nssa_single(report, format);
    }

    if file_paths.is_empty() {
        return Err(CliError::usage(
            "usage: noble guard-nssa (<FILE.nssa>... | --stdin) [--fastvc] [--cache <FILE>] [--hints <FILE>] [--json]",
        ));
    }

    if file_paths.len() == 1 {
        let path = &file_paths[0];
        let label = path.display().to_string();
        let bytes = read_regular_file_bounded(path, MAX_GUARD_NSSA_BYTES, ".nssa source")?;
        let source = String::from_utf8(bytes).map_err(|e| {
            CliError::fail(
                "E_SW_PARSE",
                format!(".nssa source is not valid UTF-8: {e}"),
            )
        })?;
        let report = guard_nssa_with_fastvc_cache_and_hints(
            &label,
            &source,
            run_fastvc,
            validated_cache.as_ref(),
            validated_hints.as_ref(),
        )
        .map_err(|e| CliError::fail(e.code, e.message))?;
        return emit_guard_nssa_single(report, format);
    }

    // Batch mode for multiple `.nssa` files (used by pre-commit and `cargo xtask dev-check`).
    let mut reports = Vec::with_capacity(file_paths.len());
    let mut passed = 0usize;
    let mut failed = 0usize;
    for path in &file_paths {
        let label = path.display().to_string();
        let bytes = read_regular_file_bounded(path, MAX_GUARD_NSSA_BYTES, ".nssa source")?;
        let source = String::from_utf8(bytes).map_err(|e| {
            CliError::fail(
                "E_SW_PARSE",
                format!(".nssa source is not valid UTF-8: {e}"),
            )
        })?;
        let report = guard_nssa_with_fastvc_cache_and_hints(
            &label,
            &source,
            run_fastvc,
            validated_cache.as_ref(),
            validated_hints.as_ref(),
        )
        .map_err(|e| CliError::fail(e.code, e.message))?;
        if report.ok {
            passed = passed.saturating_add(1);
        } else {
            failed = failed.saturating_add(1);
        }
        reports.push(report);
    }

    let all_ok = failed == 0;
    match format {
        OutputFormat::Json => {
            let payload = json!({
                "schema": GUARD_NSSA_BATCH_SCHEMA_V1,
                "ok": all_ok,
                "total": reports.len(),
                "passed": passed,
                "failed": failed,
                "fastvc": run_fastvc,
                "reports": reports,
            });
            emit_json_value(&payload)?;
        }
        OutputFormat::Text => {
            for report in reports {
                print_guard_nssa_text(report);
            }
            let status = if all_ok { "PASS" } else { "FAIL" };
            println!(
                "NOBLE GUARD-NSSA BATCH {status}: passed={passed}, failed={failed}, total={}",
                passed.saturating_add(failed)
            );
        }
    }
    Ok(if all_ok { 0 } else { 1 })
}

struct BuildVerifiedLoweringResult {
    backend: &'static str,
    fn_name: String,
    text_len_bytes: usize,
    text_blake3: String,
    elf_blake3: Option<String>,
    static_stack_bound_bytes: usize,
    out_bin: Option<String>,
    out_elf: Option<String>,
}

fn compute_build_verified_binding_digest(
    canonical_fn_blake3: &str,
    text_blake3: Option<&str>,
    elf_blake3: Option<&str>,
    cached_proof_hash: Option<&str>,
) -> String {
    let mut h = blake3::Hasher::new();
    h.update(BUILD_VERIFIED_BINDING_DOMAIN_V1.as_bytes());
    h.update(&[0u8]);
    for part in [
        canonical_fn_blake3,
        text_blake3.unwrap_or(""),
        elf_blake3.unwrap_or(""),
        cached_proof_hash.unwrap_or(""),
    ] {
        let b = part.as_bytes();
        let len = u64::try_from(b.len()).unwrap_or(u64::MAX);
        h.update(&len.to_le_bytes());
        h.update(b);
    }
    h.finalize().to_hex().to_string()
}

fn lower_for_build_verified(
    nssa_path: &Path,
    exec_source: &str,
    fn_name_hint: &str,
    out_dir: Option<&Path>,
    explicit_bin_dir: Option<&Path>,
) -> Result<BuildVerifiedLoweringResult, CliError> {
    if let Some(dir) = out_dir {
        fs::create_dir_all(dir).map_err(|e| {
            CliError::fail(
                "E_BUILD_VERIFIED_IO",
                format!("failed creating --out-dir `{}`: {e}", dir.display()),
            )
        })?;
    }

    let safe_stem: String = fn_name_hint
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                c
            } else {
                '_'
            }
        })
        .collect();
    let stem = if safe_stem.is_empty() {
        "kernel".to_string()
    } else {
        safe_stem
    };

    // Prefer sibling `noble-lower` binary when available (or required when --bin-dir is explicit).
    let sibling_lower = match resolve_sibling_binary(SiblingBinary::NobleLower, explicit_bin_dir) {
        Ok(p) => Some(p),
        Err(err) if explicit_bin_dir.is_some() => return Err(err),
        Err(_) => None,
    };

    if let Some(lower_bin) = sibling_lower {
        let temp_scratch = if out_dir.is_none() {
            let pid = std::process::id();
            let dir = std::env::temp_dir().join(format!("noble-build-verified-{pid}"));
            fs::create_dir_all(&dir).map_err(|e| {
                CliError::fail(
                    "E_BUILD_VERIFIED_IO",
                    format!("failed creating scratch dir: {e}"),
                )
            })?;
            Some(dir)
        } else {
            None
        };
        let target_dir = out_dir
            .or(temp_scratch.as_deref())
            .ok_or_else(|| CliError::fail("E_BUILD_VERIFIED_IO", "missing output dir"))?;
        let out_bin_path = target_dir.join(format!("{stem}.bin"));
        let out_elf_path = target_dir.join(format!("{stem}.so"));

        let ssa_arg_path = if exec_source != fs::read_to_string(nssa_path).unwrap_or_default() {
            let p = target_dir.join(format!("{stem}.exec.nssa"));
            fs::write(&p, exec_source).map_err(|e| {
                CliError::fail(
                    "E_BUILD_VERIFIED_IO",
                    format!("failed writing exec nssa: {e}"),
                )
            })?;
            p
        } else {
            nssa_path.to_path_buf()
        };

        let run = Command::new(&lower_bin)
            .args([
                "compile-store-world-regalloc",
                "--ssa",
                &ssa_arg_path.to_string_lossy(),
                "--out-bin",
                &out_bin_path.to_string_lossy(),
                "--out-elf",
                &out_elf_path.to_string_lossy(),
            ])
            .output()
            .map_err(|e| {
                CliError::fail(
                    "E_BUILD_VERIFIED_LOWER",
                    format!("failed spawning `{}`: {e}", lower_bin.display()),
                )
            })?;

        let parsed = if run.status.success() {
            serde_json::from_slice::<Value>(&run.stdout).ok()
        } else {
            None
        };

        if let Some(meta) = parsed {
            if meta["status"].as_str() == Some("ok") {
                let bin_bytes = fs::read(&out_bin_path).map_err(|e| {
                    CliError::fail(
                        "E_BUILD_VERIFIED_IO",
                        format!(
                            "failed reading lowered bin `{}`: {e}",
                            out_bin_path.display()
                        ),
                    )
                })?;
                let text_blake3 = encode_hex(blake3::hash(&bin_bytes).as_bytes());
                let elf_blake3 = fs::read(&out_elf_path)
                    .ok()
                    .map(|b| encode_hex(blake3::hash(&b).as_bytes()));
                let static_stack_bound_bytes = meta["static_stack_bound_bytes"]
                    .as_u64()
                    .and_then(|v| usize::try_from(v).ok())
                    .unwrap_or(0);
                let fn_name = meta["fn_name"].as_str().unwrap_or(fn_name_hint).to_string();
                let res = BuildVerifiedLoweringResult {
                    backend: "noble-lower:compile-store-world-regalloc",
                    fn_name,
                    text_len_bytes: bin_bytes.len(),
                    text_blake3,
                    elf_blake3,
                    static_stack_bound_bytes,
                    out_bin: out_dir.map(|_| out_bin_path.display().to_string()),
                    out_elf: out_dir.map(|_| out_elf_path.display().to_string()),
                };
                if let Some(s) = temp_scratch {
                    let _ = fs::remove_dir_all(&s);
                }
                return Ok(res);
            }
        }
        if let Some(s) = temp_scratch {
            let _ = fs::remove_dir_all(&s);
        }
        ensure_cmd_output_ok(
            &run,
            "E_BUILD_VERIFIED_LOWER",
            "noble-lower compile-store-world-regalloc failed",
            true,
        )?;
    }

    // In-process fallback using the same `noble_lower::store_world_regalloc` compiler crate.
    let art =
        noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc(exec_source, None)
            .map_err(|e| {
                cli_coded_err(
                    "E_BUILD_VERIFIED_LOWER",
                    "noble-lower regalloc lowering failed",
                    &e.code,
                    &e.message,
                )
            })?;
    let mut out_bin_str = None;
    let mut out_elf_str = None;
    if let Some(dir) = out_dir {
        let bin_p = dir.join(format!("{stem}.bin"));
        let elf_p = dir.join(format!("{stem}.so"));
        fs::write(&bin_p, &art.text_bytes).map_err(|e| {
            CliError::fail(
                "E_BUILD_VERIFIED_IO",
                format!("failed writing `{}`: {e}", bin_p.display()),
            )
        })?;
        fs::write(&elf_p, &art.elf_bytes).map_err(|e| {
            CliError::fail(
                "E_BUILD_VERIFIED_IO",
                format!("failed writing `{}`: {e}", elf_p.display()),
            )
        })?;
        out_bin_str = Some(bin_p.display().to_string());
        out_elf_str = Some(elf_p.display().to_string());
    }

    Ok(BuildVerifiedLoweringResult {
        backend: "noble-lower-inproc:compile-store-world-regalloc",
        fn_name: art.fn_name,
        text_len_bytes: art.text_bytes.len(),
        text_blake3: art.text_blake3,
        elf_blake3: Some(art.elf_blake3),
        static_stack_bound_bytes: art.static_stack_bound_bytes,
        out_bin: out_bin_str,
        out_elf: out_elf_str,
    })
}

pub(crate) fn cmd_build_verified(
    args: &[String],
    explicit_bin_dir: Option<&Path>,
) -> Result<u8, CliError> {
    let started = Instant::now();
    let mut nssa_path: Option<PathBuf> = None;
    let mut cache_path: Option<PathBuf> = None;
    let mut hints_path: Option<PathBuf> = None;
    let mut out_dir: Option<PathBuf> = None;
    let mut store_dir: Option<PathBuf> = None;

    let flags = vec![
        (
            "--cache",
            CliFlagTarget::path("a valence-cache.json path", &mut cache_path),
        ),
        (
            "--hints",
            CliFlagTarget::path("a valence.distilled-hints.v1 JSON path", &mut hints_path),
        ),
        (
            "--out-dir",
            CliFlagTarget::path("a directory path", &mut out_dir),
        ),
        (
            "--store-dir",
            CliFlagTarget::path("a directory path", &mut store_dir),
        ),
    ];
    let CliParseOutcome::Parsed(format) = parse_cli_flags(
        args,
        "noble build-verified",
        flags,
        CliPositionalPath::Slot {
            label: "<FILE.nssa>",
            slot: &mut nssa_path,
        },
    )?
    else {
        eprintln!(
            "usage: noble build-verified <FILE.nssa> [--cache <FILE>] [--hints <FILE>] [--out-dir <DIR>] [--store-dir <DIR>] [--json]"
        );
        return Ok(0);
    };

    let path = nssa_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble build-verified <FILE.nssa> [--cache <FILE>] [--hints <FILE>] [--out-dir <DIR>] [--json]",
        )
    })?;
    let label = path.display().to_string();
    let bytes = read_regular_file_bounded(&path, MAX_GUARD_NSSA_BYTES, ".nssa source")?;
    let source = String::from_utf8(bytes).map_err(|e| {
        CliError::fail(
            "E_SW_PARSE",
            format!(".nssa source is not valid UTF-8: {e}"),
        )
    })?;

    let validated_cache = cache_path
        .as_deref()
        .map(load_validated_valence_cache_file)
        .transpose()?;
    let validated_hints = hints_path
        .as_deref()
        .map(load_validated_distilled_hints_file)
        .transpose()?;

    // Stage 1: <50ms guard-nssa + FastVC pre-check (fail-closed BEFORE codegen!)
    let guard_report = guard_nssa_with_fastvc_cache_and_hints(
        &label,
        &source,
        true,
        validated_cache.as_ref(),
        validated_hints.as_ref(),
    )
    .map_err(|e| CliError::fail(e.code, e.message))?;

    let primary_fn_name = guard_report
        .functions
        .first()
        .map(|f| f.name.clone())
        .unwrap_or_default();
    let primary_fn_blake3 = guard_report
        .functions
        .first()
        .map(|f| f.canonical_fn_blake3.clone())
        .unwrap_or_default();

    if !guard_report.ok {
        let elapsed_ms = (started.elapsed().as_micros() as f64) / 1000.0;
        let payload = json!({
            "schema": SCHEMA_BUILD_VERIFIED_V1,
            "ok": false,
            "stage_failed": "guard_fastvc",
            "trust_role": "untrusted_build_pipeline",
            "independent_kernel_verified": false,
            "spec_verified": false,
            "execution_admitted": false,
            "file": label,
            "canonical_fn_blake3": if primary_fn_blake3.is_empty() { Value::Null } else { json!(primary_fn_blake3) },
            "cache_status": "aborted_precheck_failed",
            "codegen_skipped": true,
            "lowering_size_bytes": Value::Null,
            "distilled_hints": guard_report.distilled_hints,
            "guard": guard_report,
            "lowering": Value::Null,
            "next_verification_binding": Value::Null,
            "elapsed_ms": elapsed_ms,
        });
        match format {
            OutputFormat::Json => emit_json_value(&payload)?,
            OutputFormat::Text => {
                println!("NOBLE BUILD-VERIFIED FAIL (guard_fastvc): {label} ({elapsed_ms:.2} ms)");
                for diag in &guard_report.diagnostics {
                    println!(
                        "  [{} {} line {}] {}",
                        diag.severity, diag.code, diag.line, diag.message
                    );
                }
                print_distilled_hints_line(guard_report.distilled_hints.as_ref());
            }
        }
        return Ok(1);
    }

    // Stage 2: Early-cutoff proof-cache check against `--cache`
    let early_cutoff_hit = guard_report
        .cache
        .as_ref()
        .is_some_and(|c| c.early_cutoff_eligible);
    let cache_status = if early_cutoff_hit {
        "early_cutoff_hit"
    } else if cache_path.is_some() {
        "miss"
    } else {
        "no_cache"
    };

    let primary_cache_lookup = guard_report.cache.as_ref().and_then(|c| c.lookups.first());
    let cached_key_hash = primary_cache_lookup.and_then(|l| l.key_hash.clone());
    let cached_proof_hash = primary_cache_lookup.and_then(|l| l.proof_artifact_hash.clone());

    // Stage 3: Invoke `noble-lower` when not cut off by a verified Valence cache hit
    let lowering_opt = if early_cutoff_hit {
        None
    } else {
        let exec_source = AnnotatedNssaSpec::extract_executable_nssa(&source);
        Some(lower_for_build_verified(
            &path,
            &exec_source,
            &primary_fn_name,
            out_dir.as_deref(),
            explicit_bin_dir,
        )?)
    };

    let elapsed_ms = (started.elapsed().as_micros() as f64) / 1000.0;
    let binding_digest = compute_build_verified_binding_digest(
        &primary_fn_blake3,
        lowering_opt.as_ref().map(|l| l.text_blake3.as_str()),
        lowering_opt.as_ref().and_then(|l| l.elf_blake3.as_deref()),
        cached_proof_hash.as_deref(),
    );

    let lowering_size_bytes = lowering_opt.as_ref().map(|l| l.text_len_bytes);
    let lowering_json = match &lowering_opt {
        Some(l) => json!({
            "backend": l.backend,
            "fn_name": l.fn_name,
            "text_len_bytes": l.text_len_bytes,
            "text_blake3": l.text_blake3,
            "elf_blake3": l.elf_blake3,
            "static_stack_bound_bytes": l.static_stack_bound_bytes,
            "out_bin": l.out_bin,
            "out_elf": l.out_elf,
        }),
        None => Value::Null,
    };

    let next_binding_json = json!({
        "required_verifier": "noble-pcc / noble-witness-check (triple-kernel Option B or NoStdLeanKernel NLD1 replay)",
        "canonical_fn_blake3": primary_fn_blake3,
        "artifact_text_blake3": lowering_opt.as_ref().map(|l| l.text_blake3.as_str()),
        "artifact_elf_blake3": lowering_opt.as_ref().and_then(|l| l.elf_blake3.as_deref()),
        "cached_receipt_key_hash": cached_key_hash,
        "cached_proof_artifact_hash": cached_proof_hash,
        "binding_digest_blake3": binding_digest,
        "independent_kernel_verified": false,
        "execution_admitted": false,
    });

    let effective_store_dir = store_dir
        .clone()
        .or_else(|| out_dir.as_ref().map(|d| d.join("noble-store")));
    let store_castore_uri = crate::publish_build_artifact_to_fleet_castore(
        effective_store_dir,
        lowering_opt.as_ref().and_then(|l| l.out_bin.as_deref()),
    )?;

    let payload = json!({
        "schema": SCHEMA_BUILD_VERIFIED_V1,
        "ok": true,
        "trust_role": "untrusted_build_pipeline",
        "independent_kernel_verified": false,
        "spec_verified": false,
        "execution_admitted": false,
        "file": label,
        "canonical_fn_blake3": primary_fn_blake3,
        "functions": guard_report.functions,
        "cache_status": cache_status,
        "codegen_skipped": early_cutoff_hit,
        "lowering_size_bytes": lowering_size_bytes,
        "fastvc": guard_report.fastvc,
        "cache": guard_report.cache,
        "distilled_hints": guard_report.distilled_hints,
        "lowering": lowering_json,
        "store_castore_uri": store_castore_uri,
        "next_verification_binding": next_binding_json,
        "elapsed_ms": elapsed_ms,
    });

    match format {
        OutputFormat::Json => emit_json_value(&payload)?,
        OutputFormat::Text => {
            println!(
                "NOBLE BUILD-VERIFIED PASS: {label} (fn={primary_fn_name}, cache={cache_status}, codegen_skipped={early_cutoff_hit}, {elapsed_ms:.2} ms)"
            );
            println!("  canonical_fn_blake3       : {primary_fn_blake3}");
            print_distilled_hints_line(guard_report.distilled_hints.as_ref());
            if let Some(l) = &lowering_opt {
                println!(
                    "  lowering                  : {} ({} bytes, stack={} B, text_blake3={})",
                    l.backend, l.text_len_bytes, l.static_stack_bound_bytes, l.text_blake3
                );
            } else {
                println!(
                    "  lowering                  : skipped (early-cutoff verified cache hit; proof_hash={})",
                    cached_proof_hash.as_deref().unwrap_or("<none>")
                );
            }
            println!(
                "  verification_status       : independent_kernel_verified=false, execution_admitted=false (next_binding={binding_digest})"
            );
        }
    }

    Ok(0)
}

pub(crate) fn resolve_repo_root_for_gate(explicit: Option<&Path>) -> Result<PathBuf, CliError> {
    if let Some(dir) = explicit {
        return fs::canonicalize(dir).map_err(|e| {
            CliError::fail(
                "E_DOGFOOD_REPO_ROOT",
                format!("failed resolving --repo-root `{}`: {e}", dir.display()),
            )
        });
    }
    let cwd = env::current_dir()
        .map_err(|e| CliError::fail("E_DOGFOOD_REPO_ROOT", format!("failed reading cwd: {e}")))?;
    Ok(cwd
        .ancestors()
        .find(|dir| {
            dir.join("kernels/dogfood/noble_hygiene_scan.nssa")
                .is_file()
                && dir.join("tools/noble-spec-dossier/dossiers").is_dir()
        })
        .map_or_else(|| cwd.clone(), Path::to_path_buf))
}

pub(crate) fn cmd_dogfood_gate(args: &[String]) -> Result<u8, CliError> {
    let mut repo_root_arg: Option<PathBuf> = None;
    let flags = vec![(
        "--repo-root",
        CliFlagTarget::path("a directory path", &mut repo_root_arg),
    )];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(args, "noble dogfood-gate", flags, CliPositionalPath::None)?
    else {
        eprintln!("usage: noble dogfood-gate [--repo-root <DIR>] [--json]");
        return Ok(0);
    };

    let root = resolve_repo_root_for_gate(repo_root_arg.as_deref())?;
    let report = run_self_dogfood_gate(&root);
    let ok = report.ok;

    match format {
        OutputFormat::Json => emit_json_value(&report)?,
        OutputFormat::Text => {
            let SelfDogfoodGateReport {
                schema,
                ok: all_ok,
                trust_role,
                execution_admitted,
                hygiene_scan,
                alpha_hash_prep,
                agent_eval_admit,
                spec_breaker_dossiers,
                two_level,
                total_elapsed_ms,
            } = report;
            let HygieneStageSummary {
                ok: h_ok,
                kernel_path: _,
                canonical_ssa_blake3: _,
                regalloc_text_bytes: h_bytes,
                regalloc_text_blake3: _,
                scanned_files,
                total_bytes_scanned,
                negative_controls_passed: h_neg,
                failures: h_fail,
                elapsed_ms: h_ms,
            } = hygiene_scan;
            let AlphaHashStageSummary {
                ok: a_ok,
                kernel_path: _,
                canonical_ssa_blake3: _,
                regalloc_text_bytes: a_bytes,
                regalloc_text_blake3: _,
                kernels_checked,
                parity_100_percent,
                idempotence_verified,
                alpha_equivalence_verified,
                negative_controls_passed: a_neg,
                failures: a_fail,
                elapsed_ms: a_ms,
            } = alpha_hash_prep;
            let GatekeeperStageSummary {
                ok: g_ok,
                kernel_path: _,
                canonical_ssa_blake3: _,
                regalloc_text_bytes: g_bytes,
                regalloc_text_blake3: _,
                positive_controls_passed,
                adversarial_denials_passed,
                failures: g_fail,
                elapsed_ms: g_ms,
            } = agent_eval_admit;
            let SpecBreakerStageSummary {
                ok: s_ok,
                committed_dossiers_verified,
                hardened_v2_dossiers_passed,
                adversarial_selftest_cases_passed,
                all_mutation_kill_rate_100,
                failures: s_fail,
                elapsed_ms: s_ms,
            } = spec_breaker_dossiers;
            let TwoLevelStageSummary {
                ok: tl_ok,
                dossiers_audited: tl_dossiers,
                level1_leaks_found: tl_leaks,
                abi_bindings_verified: tl_abi,
                cross_route_separation_verified: tl_sep,
                kernels_separated: tl_kernels,
                adversarial_controls_rejected: tl_controls,
                report_blake3: _,
                failures: tl_fail,
                elapsed_ms: tl_ms,
            } = two_level;

            let status = if all_ok { "PASS" } else { "FAIL" };
            println!(
                "NOBLE DOGFOOD-GATE {status} (schema={schema}, trust_role={trust_role}, execution_admitted={execution_admitted}, total={total_elapsed_ms:.1} ms)"
            );
            println!(
                "  [{}] noble_hygiene_scan.nssa   : files={scanned_files} ({total_bytes_scanned} B), controls={h_neg}, x86={h_bytes} B ({h_ms:.1} ms)",
                if h_ok { "PASS" } else { "FAIL" }
            );
            println!(
                "  [{}] noble_alpha_hash_prep.nssa: kernels={kernels_checked}, parity={parity_100_percent}, idemp={idempotence_verified}, alpha_eq={alpha_equivalence_verified}, controls={a_neg}, x86={a_bytes} B ({a_ms:.1} ms)",
                if a_ok { "PASS" } else { "FAIL" }
            );
            println!(
                "  [{}] agent_eval_admit.nssa     : allow={positive_controls_passed}, deny={adversarial_denials_passed}, x86={g_bytes} B ({g_ms:.1} ms)",
                if g_ok { "PASS" } else { "FAIL" }
            );
            println!(
                "  [{}] spec_breaker_dossiers     : verified={committed_dossiers_verified}, hardened_v2={hardened_v2_dossiers_passed}, selftest={adversarial_selftest_cases_passed}, kill100={all_mutation_kill_rate_100} ({s_ms:.1} ms)",
                if s_ok { "PASS" } else { "FAIL" }
            );
            println!(
                "  [{}] two_level_guard           : dossiers={tl_dossiers}, leaks={tl_leaks}, abi={tl_abi}, sep={tl_sep} ({tl_kernels} kernels), controls={tl_controls} ({tl_ms:.1} ms)",
                if tl_ok { "PASS" } else { "FAIL" }
            );
            for err in h_fail
                .into_iter()
                .chain(a_fail)
                .chain(g_fail)
                .chain(s_fail)
                .chain(tl_fail)
            {
                println!("  FAIL: {err}");
            }
        }
    }

    Ok(if ok { 0 } else { 1 })
}

pub(crate) fn cmd_two_level_guard(args: &[String]) -> Result<u8, CliError> {
    let mut repo_root_arg: Option<PathBuf> = None;
    let flags = vec![(
        "--repo-root",
        CliFlagTarget::path("a directory path", &mut repo_root_arg),
    )];
    let CliParseOutcome::Parsed(format) = parse_cli_flags(
        args,
        "noble two-level-guard",
        flags,
        CliPositionalPath::None,
    )?
    else {
        eprintln!("usage: noble two-level-guard [--repo-root <DIR>] [--json]");
        return Ok(0);
    };

    let root = resolve_repo_root_for_gate(repo_root_arg.as_deref())?;
    let report = run_two_level_spec_guard(&root);
    let ok = report.ok;

    match format {
        OutputFormat::Json => emit_json_value(&report)?,
        OutputFormat::Text => {
            let TwoLevelGuardReport {
                schema,
                ok: all_ok,
                trust_role,
                execution_admitted,
                dossiers_audited,
                level1_leaks_found,
                abi_bindings_verified,
                cross_route_separation_verified,
                kernels_separated,
                adversarial_controls_rejected,
                elapsed_ms,
                report_blake3,
                dossier_audits: _,
                kernel_separations: _,
                adversarial_controls: _,
                failures,
            } = report;
            let status = if all_ok { "PASS" } else { "FAIL" };
            println!(
                "NOBLE TWO-LEVEL-GUARD {status} (schema={schema}, trust_role={trust_role}, execution_admitted={execution_admitted}, elapsed={elapsed_ms:.1} ms)"
            );
            println!(
                "  level1_purity        : dossiers={dossiers_audited}, leaks={level1_leaks_found}, abi_bindings={abi_bindings_verified}"
            );
            println!(
                "  cross_route_sep      : verified={cross_route_separation_verified}, kernels_separated={kernels_separated}"
            );
            println!("  adversarial_controls : rejected={adversarial_controls_rejected}");
            println!("  report_blake3        : {report_blake3}");
            for err in failures {
                println!("  FAIL: {err}");
            }
        }
    }

    Ok(if ok { 0 } else { 1 })
}

pub(crate) fn cmd_spec_breaker_gate(args: &[String]) -> Result<u8, CliError> {
    let mut dossier_path: Option<PathBuf> = None;
    let mut repo_root_arg: Option<PathBuf> = None;
    let mut strict_redteam = false;
    let mut max_score: Option<u32> = None;
    let mut format = OutputFormat::Text;
    let mut i = 0usize;

    while i < args.len() {
        match args[i].as_str() {
            "--dossier" => take_unique_path_arg(
                args,
                &mut i,
                &mut dossier_path,
                "--dossier",
                "a JSON path",
                "noble spec-breaker-gate",
            )?,
            "--repo-root" => take_unique_path_arg(
                args,
                &mut i,
                &mut repo_root_arg,
                "--repo-root",
                "a directory path",
                "noble spec-breaker-gate",
            )?,
            "--strict-redteam" => {
                strict_redteam = true;
                i += 1;
            }
            "--max-score" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| CliError::usage("--max-score requires an integer 0..=100"))?;
                let parsed = val.parse::<u32>().map_err(|_| {
                    CliError::usage(format!("invalid --max-score `{val}` (expected integer)"))
                })?;
                max_score = Some(parsed);
                i += 2;
            }
            "--json" => {
                format = OutputFormat::Json;
                i += 1;
            }
            "-h" | "--help" => {
                eprintln!(
                    "usage: noble spec-breaker-gate <DOSSIER.json> [--repo-root <DIR>] [--strict-redteam] [--max-score <N>] [--json]"
                );
                return Ok(0);
            }
            other => {
                if let Some(val) = other.strip_prefix("--dossier=") {
                    set_unique_path(
                        &mut dossier_path,
                        "--dossier",
                        val,
                        "noble spec-breaker-gate",
                    )?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--repo-root=") {
                    set_unique_path(
                        &mut repo_root_arg,
                        "--repo-root",
                        val,
                        "noble spec-breaker-gate",
                    )?;
                    i += 1;
                } else if let Some(val) = other.strip_prefix("--max-score=") {
                    let parsed = val.parse::<u32>().map_err(|_| {
                        CliError::usage(format!("invalid --max-score `{val}` (expected integer)"))
                    })?;
                    max_score = Some(parsed);
                    i += 1;
                } else if other.starts_with('-') {
                    return Err(CliError::usage(format!(
                        "unknown argument `{other}` for `noble spec-breaker-gate`"
                    )));
                } else {
                    set_unique_path(
                        &mut dossier_path,
                        "<DOSSIER.json>",
                        other,
                        "noble spec-breaker-gate",
                    )?;
                    i += 1;
                }
            }
        }
    }

    let path = dossier_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble spec-breaker-gate <DOSSIER.json> [--repo-root <DIR>] [--strict-redteam] [--max-score <N>] [--json]",
        )
    })?;
    let root = resolve_repo_root_for_gate(repo_root_arg.as_deref())?;
    let policy = SpecBreakerPreflightPolicy {
        allow_legacy_v1: true,
        require_zero_blocking_findings: true,
        require_zero_redteam_exploits: strict_redteam,
        max_vulnerability_score: max_score,
    };
    let report = run_spec_breaker_preflight(&path, &root, policy);
    let ok = report.ok;

    match format {
        OutputFormat::Json => emit_json_value(&report)?,
        OutputFormat::Text => {
            let SpecBreakerPreflightReport {
                schema,
                ok: pass,
                trust_role,
                execution_admitted,
                dossier_path: dpath,
                error_code,
                error_message,
                spec_id,
                contract_id,
                abi_id: _,
                dossier_blake3,
                frozen,
                integrity_verified,
                mutation_kill_rate_100,
                vulnerability_score,
                risk_grade,
                blocking_findings_count,
                blocking_finding_ids: _,
                redteam_attack_classes_tested,
                redteam_attack_classes_refuted,
                redteam_surviving_exploits_count,
                elapsed_ms,
            } = report;
            let status = if pass { "PASS" } else { "FAIL" };
            println!(
                "NOBLE SPEC-BREAKER-GATE {status}: {dpath} (schema={schema}, trust_role={trust_role}, execution_admitted={execution_admitted}, {elapsed_ms:.1} ms)"
            );
            println!(
                "  frozen={frozen}, integrity={integrity_verified}, mutation_kill_100={mutation_kill_rate_100}, blocking={blocking_findings_count}, grade={}, score={}",
                risk_grade.as_deref().unwrap_or("<none>"),
                vulnerability_score
                    .map(|s| s.to_string())
                    .unwrap_or_else(|| "<none>".to_string()),
            );
            println!(
                "  redteam={redteam_attack_classes_refuted}/{redteam_attack_classes_tested} refuted (surviving={redteam_surviving_exploits_count}), spec_id={}, contract_id={}, dossier_blake3={}",
                spec_id.as_deref().unwrap_or("<none>"),
                contract_id.as_deref().unwrap_or("<none>"),
                dossier_blake3.as_deref().unwrap_or("<none>"),
            );
            if let Some(code) = error_code {
                println!(
                    "  error [{code}]: {}",
                    error_message
                        .as_deref()
                        .unwrap_or("spec-breaker gate failed")
                );
            }
        }
    }

    Ok(if ok { 0 } else { 1 })
}

pub(crate) fn cmd_valence_export(args: &[String]) -> Result<(), CliError> {
    let mut nssa_path: Option<PathBuf> = None;
    let mut spec_id: Option<String> = None;
    let mut contract_id: Option<String> = None;
    let mut npkg_path: Option<PathBuf> = None;
    let mut evidence_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;
    let mut repos = BTreeSet::new();

    let flags = vec![
        ("--nssa", CliFlagTarget::path("a file path", &mut nssa_path)),
        (
            "--spec-id",
            CliFlagTarget::string("a 64-hex BLAKE3 digest", &mut spec_id),
        ),
        (
            "--contract-id",
            CliFlagTarget::string("a 64-hex BLAKE3 digest", &mut contract_id),
        ),
        ("--npkg", CliFlagTarget::path("a file path", &mut npkg_path)),
        (
            "--evidence",
            CliFlagTarget::path("a file path", &mut evidence_path),
        ),
        (
            "--repo",
            CliFlagTarget::custom("a repository name", |val, is_eq| {
                if val.trim().is_empty() {
                    return Err(CliError::usage(if is_eq {
                        "--repo= requires a non-empty repository name"
                    } else {
                        "--repo requires a non-empty repository name"
                    }));
                }
                repos.insert(val.trim().to_string());
                Ok(())
            }),
        ),
        ("--out", CliFlagTarget::path("a file path", &mut out_path)),
    ];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(args, "noble valence-export", flags, CliPositionalPath::None)?
    else {
        eprintln!(
            "usage: noble valence-export --nssa <FILE> --spec-id <HEX> --contract-id <HEX> [--npkg <PATH>] [--evidence <PATH>] [--repo <NAME>] [--out <PATH>] [--json]"
        );
        return Ok(());
    };

    let nssa_path = nssa_path
        .ok_or_else(|| CliError::usage("`noble valence-export` requires --nssa <FILE>"))?;
    let spec_id = spec_id
        .ok_or_else(|| CliError::usage("`noble valence-export` requires --spec-id <HEX>"))?;
    let contract_id = contract_id
        .ok_or_else(|| CliError::usage("`noble valence-export` requires --contract-id <HEX>"))?;

    let nssa_bytes = read_regular_file_bounded(&nssa_path, MAX_GUARD_NSSA_BYTES, ".nssa source")?;
    let nssa_source = String::from_utf8(nssa_bytes).map_err(|e| {
        CliError::fail(
            "E_SW_PARSE",
            format!(".nssa source is not valid UTF-8: {e}"),
        )
    })?;

    let npkg_bytes = match &npkg_path {
        Some(p) => Some(read_regular_file_bounded(
            p,
            NPKG_MAX_FILE_BYTES,
            ".npkg container",
        )?),
        None => None,
    };

    let evidence_source = match &evidence_path {
        Some(p) => {
            let ev_bytes =
                read_regular_file_bounded(p, MAX_VALENCE_EVIDENCE_BYTES, "Noble evidence JSON")?;
            let ev_str = String::from_utf8(ev_bytes).map_err(|e| {
                CliError::fail(
                    "E_VALENCE_EVIDENCE_JSON",
                    format!("evidence JSON is not valid UTF-8: {e}"),
                )
            })?;
            Some(ev_str)
        }
        None => None,
    };

    let display_path = nssa_path.display().to_string();
    let cache = export_valence_cache_for_nssa(
        &display_path,
        &nssa_source,
        &spec_id,
        &contract_id,
        npkg_bytes.as_deref(),
        evidence_source.as_deref(),
        repos,
    )
    .map_err(map_valence_err)?;

    let rendered = encode_json_pretty(&cache)?;

    if let Some(out) = &out_path {
        write_regular_file_checked(out, format!("{rendered}\n").as_bytes())?;
    }

    match format {
        OutputFormat::Json => {
            println!("{rendered}");
        }
        OutputFormat::Text => {
            println!(
                "NOBLE VALENCE-EXPORT: schema={} entries={}",
                cache.schema,
                cache.entries.len()
            );
            for (key_hash, receipt) in &cache.entries {
                println!(
                    "  key={key_hash} verdict={} badge=\"{}\" fn={}",
                    receipt.verdict.as_str(),
                    receipt.provenance_badge,
                    receipt.canonical_fn_blake3
                );
            }
            if let Some(out) = &out_path {
                println!("  wrote: {}", out.display());
            }
        }
    }

    Ok(())
}
