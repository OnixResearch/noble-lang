#![forbid(unsafe_code)]
//! Verbatim Lean 4.35 x86-64 machine-byte extractors & SMP crypto pipeline verdict gate.
//!
//! Ports:
//! - `tools/noble-smp-crypto-pipeline/extract_bytes.mjs` (`extract-bytes smp-crypto`)
//! - `tools/noble-smp-spsc-bench/extract_bytes.mjs` (`extract-bytes smp-spsc`)
//! - `workflows/noble-smp-crypto-pipeline.ncl` inline verdict evaluator (`smp-crypto-verdict`)

use std::fs;
use std::path::{Path, PathBuf};

use serde::Serialize;
use serde_json::{json, Value};

use crate::common::{
    extract_lean_chunks_from_source, extract_lean_static_stack_bound, repo_root_default,
    strip_lean_comments, ParsedArgs,
};

#[derive(Clone, Copy, Debug)]
struct SmpKernelSpec {
    macro_prefix: &'static str,
    name: &'static str,
    lean_path: &'static str,
    def_name: &'static str,
    prog_name: &'static str,
    plan_name: Option<&'static str>,
}

const SMP_CRYPTO_KERNELS: &[SmpKernelSpec] = &[
    SmpKernelSpec {
        macro_prefix: "SMP_SPSC",
        name: "smp_tso_spsc_handoff",
        lean_path: "verification/gpu-lower/proofs/NobleSmpTsoSpscE2E.lean",
        def_name: "smpSpscChunks",
        prog_name: "smpSpscProg",
        plan_name: None,
    },
    SmpKernelSpec {
        macro_prefix: "RFC8439_CT_VERIFY",
        name: "rfc8439_ct_verify",
        lean_path: "verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean",
        def_name: "aeadCtVerifyRegAllocChunks",
        prog_name: "aeadCtVerifyProg",
        plan_name: Some("aeadCtVerifyRegAllocPlan"),
    },
    SmpKernelSpec {
        macro_prefix: "CHACHA20_BLOCK",
        name: "chacha20_block",
        lean_path: "verification/gpu-lower/proofs/NobleChaCha20SimdByteProof.lean",
        def_name: "chacha20SimdChunks",
        prog_name: "chacha20SimdProg",
        plan_name: None,
    },
    SmpKernelSpec {
        macro_prefix: "POLY1305_MAC",
        name: "poly1305_mac",
        lean_path: "verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean",
        def_name: "poly1305RegAllocChunks",
        prog_name: "poly1305Prog",
        plan_name: Some("poly1305RegAllocPlan"),
    },
    SmpKernelSpec {
        macro_prefix: "KECCAK_F1600",
        name: "keccak_f1600",
        lean_path: "verification/gpu-lower/proofs/NobleSha3KeccakFastByteProof.lean",
        def_name: "keccakF1600FastChunks",
        prog_name: "keccakF1600FastStaticStackBound",
        plan_name: None,
    },
    SmpKernelSpec {
        macro_prefix: "SMP_CRYPTO_GATE",
        name: "smp_crypto_pipeline_gate",
        lean_path: "verification/gpu-lower/proofs/NobleSmpCryptoPipelineE2E.lean",
        def_name: "smpCryptoGateChunks",
        prog_name: "smpCryptoGateProg",
        plan_name: None,
    },
];

#[derive(Clone, Debug, Serialize)]
pub struct ExtractedKernelSummary {
    pub name: String,
    pub lean_module: String,
    pub def_name: String,
    pub byte_len: usize,
    pub stack_bound_bytes: u64,
}

#[derive(Clone, Debug, Serialize)]
pub struct SmpCryptoExtractReceipt {
    pub schema: String,
    pub kernel_count: usize,
    pub total_proved_code_bytes: usize,
    pub out_header: String,
    pub kernels: Vec<ExtractedKernelSummary>,
}

#[derive(Clone, Debug, Serialize)]
pub struct SmpSpscExtractReceipt {
    pub extracted_from: String,
    pub symbol: String,
    pub byte_len: usize,
    pub out_header: String,
}

fn format_c_byte_array(bytes: &[u8]) -> Vec<String> {
    let mut rows = Vec::new();
    for (idx, chunk) in bytes.chunks(16).enumerate() {
        let row = chunk
            .iter()
            .map(|b| format!("0x{b:02x}u"))
            .collect::<Vec<_>>()
            .join(", ");
        let trailing = if (idx + 1) * 16 < bytes.len() { "," } else { "" };
        rows.push(format!("  {row}{trailing}"));
    }
    rows
}

pub fn extract_smp_crypto_header(
    repo_root: &Path,
    out_header: &Path,
) -> Result<SmpCryptoExtractReceipt, String> {
    let mut lines = vec![
        "/* Auto-generated verbatim from Noble Lean 4.35 triple-kernel proofs. */".to_string(),
        "#ifndef NOBLE_SMP_CRYPTO_PIPELINE_BYTES_H".to_string(),
        "#define NOBLE_SMP_CRYPTO_PIPELINE_BYTES_H".to_string(),
        "#include <stddef.h>".to_string(),
        "#include <stdint.h>".to_string(),
        String::new(),
    ];

    let mut summary = Vec::with_capacity(SMP_CRYPTO_KERNELS.len());
    let mut total_bytes = 0usize;

    for k in SMP_CRYPTO_KERNELS {
        let abs_path = repo_root.join(k.lean_path);
        let raw_src = fs::read_to_string(&abs_path)
            .map_err(|e| format!("Failed reading {}: {e}", abs_path.display()))?;
        let clean_src = strip_lean_comments(&raw_src)?;
        let bytes = extract_lean_chunks_from_source(&raw_src, k.def_name, k.lean_path, false)?;
        let stack_bound =
            extract_lean_static_stack_bound(&clean_src, k.prog_name, k.plan_name, k.lean_path)?;
        total_bytes += bytes.len();

        lines.push(format!(
            "/* {} ({} :: {}, {} B, stack {} B) */",
            k.name,
            k.lean_path,
            k.def_name,
            bytes.len(),
            stack_bound
        ));
        lines.push(format!("#define {}_CODE_LEN {}u", k.macro_prefix, bytes.len()));
        lines.push(format!("#define {}_STACK_BOUND {}u", k.macro_prefix, stack_bound));
        lines.push(format!(
            "static const uint8_t {}_CODE_BYTES[{}_CODE_LEN] = {{",
            k.macro_prefix, k.macro_prefix
        ));
        lines.extend(format_c_byte_array(&bytes));
        lines.push("};".to_string());
        lines.push(String::new());

        let lean_module = Path::new(k.lean_path)
            .file_name()
            .map(|n| n.to_string_lossy().into_owned())
            .unwrap_or_else(|| k.lean_path.to_string());

        summary.push(ExtractedKernelSummary {
            name: k.name.to_string(),
            lean_module,
            def_name: k.def_name.to_string(),
            byte_len: bytes.len(),
            stack_bound_bytes: stack_bound,
        });
    }

    lines.push("#endif /* NOBLE_SMP_CRYPTO_PIPELINE_BYTES_H */".to_string());
    if let Some(parent) = out_header.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("Failed creating {}: {e}", parent.display()))?;
    }
    let body = format!("{}\n", lines.join("\n"));
    fs::write(out_header, body)
        .map_err(|e| format!("Failed writing {}: {e}", out_header.display()))?;

    Ok(SmpCryptoExtractReceipt {
        schema: "noble-smp-crypto-pipeline-extract/v1".to_string(),
        kernel_count: summary.len(),
        total_proved_code_bytes: total_bytes,
        out_header: out_header.to_string_lossy().into_owned(),
        kernels: summary,
    })
}

pub fn extract_smp_spsc_header(
    lean_path: &Path,
    out_header: &Path,
) -> Result<SmpSpscExtractReceipt, String> {
    let raw_src = fs::read_to_string(lean_path)
        .map_err(|e| format!("Failed reading {}: {e}", lean_path.display()))?;
    let bytes = extract_lean_chunks_from_source(
        &raw_src,
        "smpSpscChunks",
        &lean_path.display().to_string(),
        true,
    )?;

    let mut lines = vec![
        "/* Auto-generated verbatim from verification/gpu-lower/proofs/NobleSmpTsoSpscE2E.lean */"
            .to_string(),
        "#ifndef NOBLE_SMP_SPSC_BYTES_H".to_string(),
        "#define NOBLE_SMP_SPSC_BYTES_H".to_string(),
        "#include <stddef.h>".to_string(),
        "#include <stdint.h>".to_string(),
        format!("#define SMP_SPSC_CODE_LEN {}u", bytes.len()),
        "static const uint8_t SMP_SPSC_CODE_BYTES[SMP_SPSC_CODE_LEN] = {".to_string(),
    ];
    lines.extend(format_c_byte_array(&bytes));
    lines.push("};".to_string());
    lines.push("#endif".to_string());

    if let Some(parent) = out_header.parent() {
        fs::create_dir_all(parent)
            .map_err(|e| format!("Failed creating {}: {e}", parent.display()))?;
    }
    fs::write(out_header, format!("{}\n", lines.join("\n")))
        .map_err(|e| format!("Failed writing {}: {e}", out_header.display()))?;

    let extracted_from = lean_path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| lean_path.to_string_lossy().into_owned());

    Ok(SmpSpscExtractReceipt {
        extracted_from,
        symbol: "NobleSmpTsoSpscE2E.smpSpscChunks".to_string(),
        byte_len: bytes.len(),
        out_header: out_header.to_string_lossy().into_owned(),
    })
}

pub fn evaluate_smp_crypto_verdict(out_root: &Path) -> Result<(Value, bool), String> {
    let read_json = |name: &str| -> Result<Value, String> {
        let p = out_root.join(name);
        let raw = fs::read_to_string(&p)
            .map_err(|e| format!("Failed reading {}: {e}", p.display()))?;
        serde_json::from_str(&raw).map_err(|e| format!("Invalid JSON in {}: {e}", p.display()))
    };
    let ext = read_json("extract-receipt.json")?;
    let bench = read_json("bench-receipt.json")?;
    let tamper = read_json("tamper-receipt.json")?;

    let ext_kernels = ext.get("kernel_count").and_then(Value::as_u64).unwrap_or(0);
    let ext_bytes = ext
        .get("total_proved_code_bytes")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let bench_status = bench.get("status").and_then(Value::as_str).unwrap_or("");
    let packets = bench
        .get("packets_per_phase")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let bench_mismatches = bench
        .get("total_mismatches")
        .and_then(Value::as_u64)
        .unwrap_or(1);
    let bench_clobbers = bench
        .get("total_callee_saved_clobbers")
        .and_then(Value::as_u64)
        .unwrap_or(1);
    let mfence = bench
        .get("mfence_instructions")
        .and_then(Value::as_u64)
        .unwrap_or(1);
    let wx_clean = bench.get("wx_clean").and_then(Value::as_bool).unwrap_or(false);
    let prot_none = bench
        .get("prot_none_guards")
        .and_then(Value::as_bool)
        .unwrap_or(false);
    let four_core_speedup = bench
        .pointer("/four_core_sharded/speedup_vs_1core")
        .and_then(Value::as_f64)
        .unwrap_or(0.0);
    let wipe_rate = bench
        .get("tamper_zero_wipe_rate_pct")
        .and_then(Value::as_f64)
        .unwrap_or(0.0);

    let tamper_status = tamper.get("status").and_then(Value::as_str).unwrap_or("");
    let flips_wiped = tamper
        .get("exhaustive_1bit_tag_flips_zero_wiped")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let bad_hdr_wiped = tamper
        .get("bad_header_controls_zero_wiped")
        .and_then(Value::as_u64)
        .unwrap_or(0);
    let tamper_mismatches = tamper.get("mismatches").and_then(Value::as_u64).unwrap_or(1);
    let tamper_clobbers = tamper
        .get("callee_saved_clobbers")
        .and_then(Value::as_u64)
        .unwrap_or(1);

    let ok = ext_kernels == 6
        && ext_bytes == 8673
        && bench_status == "PASS"
        && packets >= 100_000
        && bench_mismatches == 0
        && bench_clobbers == 0
        && mfence == 0
        && wx_clean
        && prot_none
        && four_core_speedup > 2.0
        && (wipe_rate - 100.0).abs() < 1e-9
        && tamper_status == "PASS"
        && flips_wiped == 128
        && bad_hdr_wiped == 5
        && tamper_mismatches == 0
        && tamper_clobbers == 0;

    let verdict = json!({
        "schema": "noble-smp-crypto-pipeline-verdict/v1",
        "verdict": if ok { "all_passed" } else { "denied" },
        "kernel_count": ext_kernels,
        "total_proved_code_bytes": ext_bytes,
        "packets_per_phase": packets,
        "one_core_pps": bench.pointer("/one_core_baseline/packets_per_sec").cloned().unwrap_or(Value::Null),
        "four_core_pps": bench.pointer("/four_core_sharded/packets_per_sec").cloned().unwrap_or(Value::Null),
        "four_core_speedup": four_core_speedup,
        "six_core_async_tso_pps": bench.pointer("/six_core_async_tso_pipeline/packets_per_sec").cloned().unwrap_or(Value::Null),
        "exhaustive_1bit_tag_flips_zero_wiped": flips_wiped,
        "bad_header_controls_zero_wiped": bad_hdr_wiped,
        "total_mismatches": bench_mismatches + tamper_mismatches,
        "total_callee_saved_clobbers": bench_clobbers + tamper_clobbers,
    });

    let verdict_path = out_root.join("pipeline-verdict.json");
    let serialized = serde_json::to_string_pretty(&verdict)
        .map_err(|e| format!("Failed serializing verdict: {e}"))?;
    fs::write(&verdict_path, format!("{serialized}\n"))
        .map_err(|e| format!("Failed writing {}: {e}", verdict_path.display()))?;

    Ok((verdict, ok))
}

pub fn run_extract_bytes_cli(args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err(
            "Usage: noble-workflow-tools extract-bytes <smp-crypto <out.h> [--repo-root DIR] | smp-spsc <lean.lean> <out.h> | lean-chunks <lean.lean> <defName>>"
                .to_string(),
        );
    }
    let parsed = ParsedArgs::parse(&args[1..])?;
    match args[0].as_str() {
        "smp-crypto" => {
            let out_header = parsed
                .positionals
                .first()
                .map(PathBuf::from)
                .ok_or_else(|| "smp-crypto requires <out_header.h>".to_string())?;
            let repo_root = parsed
                .get("repo-root")
                .map(PathBuf::from)
                .unwrap_or_else(repo_root_default);
            let receipt = extract_smp_crypto_header(&repo_root, &out_header)?;
            let out = serde_json::to_string_pretty(&receipt)
                .map_err(|e| format!("JSON encode error: {e}"))?;
            println!("{out}");
            Ok(())
        }
        "smp-spsc" => {
            let lean_path = parsed
                .positionals
                .first()
                .map(PathBuf::from)
                .ok_or_else(|| "smp-spsc requires <NobleSmpTsoSpscE2E.lean> <out_header.h>".to_string())?;
            let out_header = parsed
                .positionals
                .get(1)
                .map(PathBuf::from)
                .ok_or_else(|| "smp-spsc requires <NobleSmpTsoSpscE2E.lean> <out_header.h>".to_string())?;
            let receipt = extract_smp_spsc_header(&lean_path, &out_header)?;
            let out = serde_json::to_string(&receipt)
                .map_err(|e| format!("JSON encode error: {e}"))?;
            println!("{out}");
            Ok(())
        }
        "lean-chunks" => {
            let lean_path = parsed
                .positionals
                .first()
                .map(PathBuf::from)
                .ok_or_else(|| "lean-chunks requires <file.lean> <defName>".to_string())?;
            let def_name = parsed
                .positionals
                .get(1)
                .ok_or_else(|| "lean-chunks requires <file.lean> <defName>".to_string())?;
            let bytes = crate::common::extract_lean_chunks_from_file(&lean_path, def_name, true)?;
            let out = json!({
                "lean_file": lean_path.to_string_lossy(),
                "def_name": def_name,
                "byte_len": bytes.len(),
                "blake3": crate::common::blake3_hex(&bytes),
            });
            println!(
                "{}",
                serde_json::to_string_pretty(&out).map_err(|e| format!("JSON error: {e}"))?
            );
            Ok(())
        }
        other => Err(format!(
            "Unknown extract-bytes mode '{other}' (expected smp-crypto, smp-spsc, or lean-chunks)"
        )),
    }
}

pub fn run_smp_crypto_verdict_cli(args: &[String]) -> Result<(), String> {
    let out_root = args
        .first()
        .map(PathBuf::from)
        .ok_or_else(|| "Usage: noble-workflow-tools smp-crypto-verdict <out_root>".to_string())?;
    let (verdict, _ok) = evaluate_smp_crypto_verdict(&out_root)?;
    let label = verdict
        .get("verdict")
        .and_then(Value::as_str)
        .unwrap_or("denied");
    println!("noble-smp-crypto-verdict:{label}");
    Ok(())
}
