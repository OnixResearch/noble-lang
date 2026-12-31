use std::path::PathBuf;
use std::time::Instant;

use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export, BinaryDeltaHeader, MAX_DELTA_WIRE_BYTES, NLD1_SCHEMA_ID,
};
use noble_verify_core::lean_kernel_nostd::{
    BaseCheckpointRoots, DeltaVerifyPolicy, KernelCheckLimits,
};
use noble_verify_core::option_b_dag::ExportDag;
use noble_verify_core::ports::{NoStdLeanKernel, NOSTD_LEAN_KERNEL_ID};
use noble_verify_core::pqc_lms::encode_hex;
use noble_verify_ext::encode_delta_from_dag;
use serde_json::json;

use super::common::*;

const MAX_DELTA_NDJSON_FILE_BYTES: u64 = 64 * 1024 * 1024;

const DELTA_KERNEL_LIMITS: KernelCheckLimits = KernelCheckLimits {
    max_steps: 20_000_000,
    max_depth: 512,
    max_expr_nodes: 1_000_000,
    max_decls: 100_000,
};

fn print_delta_usage() {
    eprintln!(
        "usage:\n\
           noble delta encode --base <base.ndjson> --full <full.ndjson> --out <delta.nld1> [--json]\n\
           noble delta verify --base <base.ndjson> --delta <delta.nld1> [--target-decl <NAME>] [--json]"
    );
}

pub(crate) fn cmd_delta(args: &[String]) -> Result<(), CliError> {
    dispatch_subcommand_table(
        args,
        "noble delta",
        "encode | verify",
        print_delta_usage,
        &[("encode", cmd_delta_encode), ("verify", cmd_delta_verify)],
    )
}

fn cmd_delta_encode(args: &[String]) -> Result<(), CliError> {
    let started = Instant::now();
    let mut base_path: Option<PathBuf> = None;
    let mut full_path: Option<PathBuf> = None;
    let mut out_path: Option<PathBuf> = None;

    let flags = vec![
        ("--base", CliFlagTarget::path("a file path", &mut base_path)),
        ("--full", CliFlagTarget::path("a file path", &mut full_path)),
        ("--out", CliFlagTarget::path("a file path", &mut out_path)),
    ];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(args, "noble delta encode", flags, CliPositionalPath::None)?
    else {
        print_delta_usage();
        return Err(CliError::help("noble delta encode"));
    };

    let base_path = base_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble delta encode --base <base.ndjson> --full <full.ndjson> --out <delta.nld1> [--json]",
        )
    })?;
    let full_path = full_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble delta encode --base <base.ndjson> --full <full.ndjson> --out <delta.nld1> [--json]",
        )
    })?;
    let out_path = out_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble delta encode --base <base.ndjson> --full <full.ndjson> --out <delta.nld1> [--json]",
        )
    })?;

    let base_bytes = read_regular_file_bounded(
        &base_path,
        MAX_DELTA_NDJSON_FILE_BYTES,
        "base NDJSON export",
    )?;
    let full_bytes = read_regular_file_bounded(
        &full_path,
        MAX_DELTA_NDJSON_FILE_BYTES,
        "full NDJSON export",
    )?;

    let kernel = NoStdLeanKernel::new();
    let checkpoint = kernel
        .checkpoint_base_env(
            &base_bytes,
            BaseCheckpointRoots::AllDeclsInDag,
            MAX_DELTA_NDJSON_FILE_BYTES as usize,
            &DELTA_KERNEL_LIMITS,
        )
        .map_err(|e| CliError::fail(e.code, e.message))?;

    let full_dag = ExportDag::parse_ndjson(&full_bytes, MAX_DELTA_NDJSON_FILE_BYTES as usize)
        .map_err(|e| CliError::fail(e.code, format!("failed to parse full NDJSON export: {e}")))?;

    let delta_wire = encode_delta_from_dag(
        &full_dag,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .map_err(|e| CliError::fail(e.code, e.message))?;

    let decoded =
        decode_binary_delta_export(&delta_wire).map_err(|e| CliError::fail(e.code, e.message))?;
    let BinaryDeltaHeader {
        version,
        flags: _,
        base_closure_blake3,
        base_decl_count,
        delta_decl_count,
        string_table_len,
        name_table_len,
        level_table_len,
        expr_table_len,
        delta_payload_blake3,
    } = *decoded.header();

    write_regular_file_no_symlink(&out_path, &delta_wire, "NLD1 delta output")?;

    let elapsed_ms = (started.elapsed().as_micros() as f64) / 1000.0;
    let base_closure_hex = encode_hex(&base_closure_blake3);
    let delta_payload_hex = encode_hex(&delta_payload_blake3);
    let delta_wire_bytes = delta_wire.len();
    let full_ndjson_bytes = full_bytes.len();
    let byte_reduction_x = if delta_wire_bytes == 0 {
        0.0
    } else {
        (full_ndjson_bytes as f64) / (delta_wire_bytes as f64)
    };

    match format {
        OutputFormat::Json => {
            let out = json!({
                "ok": true,
                "schema": NLD1_SCHEMA_ID,
                "wire_version": version,
                "trust_role": "nostd_lean_kernel_delta_encode",
                "execution_admitted": false,
                "base_path": base_path.display().to_string(),
                "full_path": full_path.display().to_string(),
                "out_path": out_path.display().to_string(),
                "base_closure_blake3": base_closure_hex,
                "delta_payload_blake3": delta_payload_hex,
                "base_decl_count": base_decl_count,
                "delta_decl_count": delta_decl_count,
                "string_table_len": string_table_len,
                "name_table_len": name_table_len,
                "level_table_len": level_table_len,
                "expr_table_len": expr_table_len,
                "full_ndjson_bytes": full_ndjson_bytes,
                "delta_wire_bytes": delta_wire_bytes,
                "byte_reduction_x": byte_reduction_x,
                "elapsed_ms": elapsed_ms,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!("NOBLE DELTA ENCODE PASS: {}", out_path.display());
            println!("  schema               : {NLD1_SCHEMA_ID} (v{version})");
            println!("  trust_role           : nostd_lean_kernel_delta_encode (execution_admitted=false)");
            println!("  base_closure_blake3  : {base_closure_hex}");
            println!("  delta_payload_blake3 : {delta_payload_hex}");
            println!("  declarations         : base={base_decl_count}, delta={delta_decl_count}");
            println!(
                "  wire_bytes           : delta={delta_wire_bytes} B (full={full_ndjson_bytes} B, reduction={byte_reduction_x:.2}x)"
            );
            println!("  elapsed_ms           : {elapsed_ms:.3}");
        }
    }
    Ok(())
}

fn cmd_delta_verify(args: &[String]) -> Result<(), CliError> {
    let total_t0 = Instant::now();
    let mut base_path: Option<PathBuf> = None;
    let mut delta_path: Option<PathBuf> = None;
    let mut target_decl: Option<String> = None;

    let flags = vec![
        ("--base", CliFlagTarget::path("a file path", &mut base_path)),
        (
            "--delta",
            CliFlagTarget::path("a file path", &mut delta_path),
        ),
        (
            "--target-decl",
            CliFlagTarget::custom("a declaration name", |val, is_eq| {
                if val.is_empty() {
                    return Err(CliError::usage(if is_eq {
                        "--target-decl= requires a non-empty declaration name"
                    } else {
                        "--target-decl requires a non-empty declaration name"
                    }));
                }
                if target_decl.is_some() {
                    return Err(CliError::usage(
                        "duplicate --target-decl argument for `noble delta verify`",
                    ));
                }
                target_decl = Some(val.to_string());
                Ok(())
            }),
        ),
    ];
    let CliParseOutcome::Parsed(format) =
        parse_cli_flags(args, "noble delta verify", flags, CliPositionalPath::None)?
    else {
        print_delta_usage();
        return Err(CliError::help("noble delta verify"));
    };

    let base_path = base_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble delta verify --base <base.ndjson> --delta <delta.nld1> [--target-decl <NAME>] [--json]",
        )
    })?;
    let delta_path = delta_path.ok_or_else(|| {
        CliError::usage(
            "usage: noble delta verify --base <base.ndjson> --delta <delta.nld1> [--target-decl <NAME>] [--json]",
        )
    })?;

    let base_bytes = read_regular_file_bounded(
        &base_path,
        MAX_DELTA_NDJSON_FILE_BYTES,
        "base NDJSON export",
    )?;
    let delta_bytes = read_regular_file_bounded(
        &delta_path,
        MAX_DELTA_WIRE_BYTES as u64,
        "NLD1 delta export",
    )?;

    let kernel = NoStdLeanKernel::new();

    let ckpt_t0 = Instant::now();
    let checkpoint = kernel
        .checkpoint_base_env(
            &base_bytes,
            BaseCheckpointRoots::AllDeclsInDag,
            MAX_DELTA_NDJSON_FILE_BYTES as usize,
            &DELTA_KERNEL_LIMITS,
        )
        .map_err(|e| CliError::fail(e.code, e.message))?;
    let base_checkpoint_ms = (ckpt_t0.elapsed().as_micros() as f64) / 1000.0;

    let policy = DeltaVerifyPolicy {
        target_root: target_decl,
        expected_statement: None,
        max_wire_bytes: MAX_DELTA_WIRE_BYTES,
        limits: DELTA_KERNEL_LIMITS,
    };

    let replay_t0 = Instant::now();
    let report = kernel
        .verify_binary_delta_export(&checkpoint, &delta_bytes, &policy)
        .map_err(|e| CliError::fail(e.code, e.message))?;
    let elapsed_ms = (replay_t0.elapsed().as_micros() as f64) / 1000.0;
    let total_ms = (total_t0.elapsed().as_micros() as f64) / 1000.0;

    let base_closure_hex = encode_hex(&report.base_closure_blake3());
    let delta_payload_hex = encode_hex(&report.delta_payload_blake3());

    const DELTA_REPLAY_NOTICE: &str = "Standalone generic NLD1 delta replay via embedded #![no_std] CIC kernel — verifies delta declarations against the base closure with permitted axioms subset of [propext, Classical.choice, Quot.sound]. Does NOT bind a consumer target binary or admit execution (execution_admitted=false).";

    match format {
        OutputFormat::Json => {
            let out = json!({
                "ok": true,
                "schema": NLD1_SCHEMA_ID,
                "trust_role": "nostd_lean_kernel_delta_replay",
                "kernel_id": NOSTD_LEAN_KERNEL_ID,
                "execution_admitted": false,
                "notice": DELTA_REPLAY_NOTICE,
                "base_path": base_path.display().to_string(),
                "delta_path": delta_path.display().to_string(),
                "target_decl": report.target_root(),
                "base_closure_blake3": base_closure_hex,
                "delta_payload_blake3": delta_payload_hex,
                "base_decl_count": report.base_decl_count(),
                "delta_checked_decls": report.delta_checked_decls(),
                "delta_checked_theorems": report.delta_checked_theorems(),
                "delta_checked_defs": report.delta_checked_defs(),
                "axioms_used": report.axioms_used(),
                "target_axioms_used": report.target_axioms_used(),
                "steps_used": report.steps_used(),
                "delta_expr_nodes_allocated": report.delta_expr_nodes_allocated(),
                "total_expr_nodes_in_env": report.total_expr_nodes_in_env(),
                "delta_wire_bytes": report.delta_wire_bytes(),
                "elapsed_ms": elapsed_ms,
                "base_checkpoint_ms": base_checkpoint_ms,
                "total_ms": total_ms,
            });
            emit_json_value(&out)?;
        }
        OutputFormat::Text => {
            println!("NOBLE DELTA VERIFY PASS: {}", delta_path.display());
            println!("  schema               : {NLD1_SCHEMA_ID}");
            println!("  trust_role           : nostd_lean_kernel_delta_replay (execution_admitted=false)");
            println!("  kernel_id            : {NOSTD_LEAN_KERNEL_ID}");
            if let Some(root) = report.target_root() {
                println!("  target_decl          : {root}");
            }
            println!("  base_closure_blake3  : {base_closure_hex}");
            println!("  delta_payload_blake3 : {delta_payload_hex}");
            println!(
                "  checked              : base_decls={}, delta_decls={} (theorems={}, defs={}), steps={}",
                report.base_decl_count(),
                report.delta_checked_decls(),
                report.delta_checked_theorems(),
                report.delta_checked_defs(),
                report.steps_used()
            );
            println!("  axioms_used (env)    : {:?}", report.axioms_used());
            if let Some(target_axioms) = report.target_axioms_used() {
                println!("  target_axioms_used   : {target_axioms:?}");
            }
            println!("  delta_wire_bytes     : {} B", report.delta_wire_bytes());
            println!(
                "  elapsed_ms           : {elapsed_ms:.3} ms (base_checkpoint_ms={base_checkpoint_ms:.3} ms, total_ms={total_ms:.3} ms)"
            );
        }
    }
    Ok(())
}

// ============================================================================
// Unified `noble init`, `noble export-ffi`, and `noble prove` subcommands
// ============================================================================
