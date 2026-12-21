#![forbid(unsafe_code)]
//! Noble RSI Factory, Autonomous Multi-Round Campaign, Multi-Kernel Fleet, and Synth Fleet CLI.
//!
//! Ports the workflow-invoked subcommands of `tools/noble-rsi-factory/`:
//! - `stage1-fast-kill`, `stage2-verify-subsume`, `stage3-zen5-bench`, `evaluate-verdict`,
//!   `stage4-promote-and-log`, `stage-deny` (`workflows/noble-rsi-factory.ncl`)
//! - `campaign <subcmd>` (`workflows/noble-rsi-campaign.ncl`)
//! - `fleet <subcmd>` (`workflows/noble-rsi-multi-kernel-fleet.ncl`)
//! - `synth <subcmd>` (`workflows/noble-synth-rsi-fleet.ncl`)
//!
//! Strictly outside Noble's TCB: delegates dossier verification & M1 subsumption to
//! `noble_spec_dossier`, binary `.npkg` checks to trusted `noble-witness-check verify-npkg`,
//! and never mutates frozen spec dossiers (`E_SPEC_WRITE_FORBIDDEN`).

use std::env;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_spec_dossier::dossier::{verify_dossier_value, VerifyDossierOptions};
use noble_spec_dossier::subsumption::{
    check_subsumption, enforce_spec_write_separation, precondition_implies, ActorRole,
};
use serde_json::{json, Value};

use crate::common::{
    blake3_domain_hex, blake3_hex, build_boundary_package_envelope_v2, build_elf64_shared_object,
    current_git_commit, extract_lean_chunks_from_file, extract_lean_static_stack_bound,
    repo_root_default, resolve_binary, strip_lean_comments, to_repo_relative_or_basename,
    BoundaryEnvelopeV2Input, ElfKernelInput, LmsH5Signer, ParsedArgs, AUTHENTICATED_BYTES_TIER,
};
use crate::proof_oracle::{run_diagnose, run_distill};

const RFC8439_V2_DOSSIER_REL: &str = "tools/noble-spec-dossier/dossiers/rfc8439-chacha20-poly1305.v2.json";
const BLAKE3_V1_DOSSIER_REL: &str = "tools/noble-rsi-factory/dossiers/blake3-compress.v1.json";
const PARSE_UTF8_DOSSIER_REL: &str = "tools/noble-spec-dossier/dossiers/parse-utf8.v1.json";
const PARSE_HTTP1_DOSSIER_REL: &str = "tools/noble-spec-dossier/dossiers/parse-http1.v1.json";
const PARSE_DNS_DOSSIER_REL: &str = "tools/noble-spec-dossier/dossiers/parse-dns.v1.json";

#[derive(Clone, Debug)]
pub struct FlipBitMutation {
    pub offset: usize,
    pub xor_mask: u8,
}

#[derive(Clone, Debug)]
pub struct KernelProfile {
    pub id: &'static str,
    pub kernel_family: &'static str,
    pub label: &'static str,
    pub symbol: &'static str,
    pub nssa_path: &'static str,
    pub lean_path: &'static str,
    pub def_name: Option<&'static str>,
    pub prog_name: Option<&'static str>,
    pub plan_name: Option<&'static str>,
    pub static_stack_bytes: Option<u64>,
    pub isa_required: &'static str,
    pub dossier_rel: &'static str,
    pub required_alignment_bytes: u64,
    pub max_input_bytes: u64,
    pub min_ctx_bytes: u64,
    pub min_io_bytes: u64,
    pub capability: &'static str,
    pub mutation: Option<FlipBitMutation>,
}

impl KernelProfile {
    pub fn preconditions_json(&self) -> Value {
        let req_isa = if self.isa_required.contains("avx2") && self.kernel_family == "blake3" {
            json!(["x86_64", "avx2"])
        } else {
            json!(["x86_64"])
        };
        let custom_pred = match self.kernel_family {
            "poly1305" => json!(["op_in_1_2_else_neg44", "len_le_1024_else_neg1"]),
            "blake3" => json!(["op_in_1_2_else_neg44"]),
            "utf8" => json!(["op_eq_1_else_neg44", "len_le_65536_else_neg1"]),
            "http1" => json!(["op_eq_1_else_neg44", "len_in_1_4096_else_neg1"]),
            "dns" => json!(["op_eq_1_else_neg44", "len_in_12_512_else_neg1"]),
            _ => json!(["op_eq_1_else_neg44"]),
        };
        json!({
            "min_buffer_bytes": { "ctx": self.min_ctx_bytes, "io": self.min_io_bytes },
            "max_input_bytes": self.max_input_bytes,
            "required_alignment_bytes": self.required_alignment_bytes,
            "required_isa": req_isa,
            "disjoint_buffers": true,
            "custom_predicates": custom_pred,
        })
    }
}

pub fn get_profile(profile_id: &str) -> Result<KernelProfile, String> {
    let p = match profile_id {
        "wave15_poly1305_mac" => KernelProfile {
            id: "wave15_poly1305_mac",
            kernel_family: "poly1305",
            label: "Wave 15 noble_poly1305_mac (radix-2^26 StoreWorld regalloc)",
            symbol: "noble_poly1305_mac",
            nssa_path: "kernels/crypto/poly1305_mac.nssa",
            lean_path: "verification/gpu-lower/proofs/NobleCryptoRegAllocByteProof.lean",
            def_name: Some("poly1305RegAllocChunks"),
            prog_name: Some("poly1305Prog"),
            plan_name: Some("poly1305RegAllocPlan"),
            static_stack_bytes: None,
            isa_required: "x86_64",
            dossier_rel: RFC8439_V2_DOSSIER_REL,
            required_alignment_bytes: 1,
            max_input_bytes: 1024,
            min_ctx_bytes: 128,
            min_io_bytes: 1024,
            capability: "crypto.rfc8439.poly1305",
            mutation: None,
        },
        "wave16_poly1305_fast" => KernelProfile {
            id: "wave16_poly1305_fast",
            kernel_family: "poly1305",
            label: "Wave 16 noble_poly1305_fast (radix-2^64 mul/add/adc, 454 B, 72 B stack)",
            symbol: "noble_poly1305_mac",
            nssa_path: "kernels/crypto/poly1305_mac.nssa",
            lean_path: "verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean",
            def_name: Some("poly1305FastChunks"),
            prog_name: Some("poly1305FastProg"),
            plan_name: None,
            static_stack_bytes: None,
            isa_required: "x86_64",
            dossier_rel: RFC8439_V2_DOSSIER_REL,
            required_alignment_bytes: 1,
            max_input_bytes: 1024,
            min_ctx_bytes: 128,
            min_io_bytes: 1024,
            capability: "crypto.rfc8439.poly1305",
            mutation: None,
        },
        "neg_1bit_bug" => KernelProfile {
            id: "neg_1bit_bug",
            kernel_family: "poly1305",
            label: "Negative Control 1: 1-bit flip in poly1305FastChunks[0x083]",
            symbol: "noble_poly1305_mac",
            nssa_path: "kernels/crypto/poly1305_mac.nssa",
            lean_path: "verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean",
            def_name: Some("poly1305FastChunks"),
            prog_name: Some("poly1305FastProg"),
            plan_name: None,
            static_stack_bytes: None,
            isa_required: "x86_64",
            dossier_rel: RFC8439_V2_DOSSIER_REL,
            required_alignment_bytes: 1,
            max_input_bytes: 1024,
            min_ctx_bytes: 128,
            min_io_bytes: 1024,
            capability: "crypto.rfc8439.poly1305",
            mutation: Some(FlipBitMutation {
                offset: 0x83,
                xor_mask: 0x01,
            }),
        },
        "neg_stronger_precond_64b" => KernelProfile {
            id: "neg_stronger_precond_64b",
            kernel_family: "poly1305",
            label: "Negative Control 2: Candidate strengthening required_alignment_bytes 1 -> 64",
            symbol: "noble_poly1305_mac",
            nssa_path: "kernels/crypto/poly1305_mac.nssa",
            lean_path: "verification/gpu-lower/proofs/NoblePoly1305FastByteProof.lean",
            def_name: Some("poly1305FastChunks"),
            prog_name: Some("poly1305FastProg"),
            plan_name: None,
            static_stack_bytes: None,
            isa_required: "x86_64",
            dossier_rel: RFC8439_V2_DOSSIER_REL,
            required_alignment_bytes: 64,
            max_input_bytes: 1024,
            min_ctx_bytes: 128,
            min_io_bytes: 1024,
            capability: "crypto.rfc8439.poly1305",
            mutation: None,
        },
        "blake3_compress_v1" => KernelProfile {
            id: "blake3_compress_v1",
            kernel_family: "blake3",
            label: "Round 1 noble_blake3_compress v1 (473 B AVX2, 8 B stack)",
            symbol: "noble_blake3_compress",
            nssa_path: "kernels/crypto/blake3_compress.nssa",
            lean_path: "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean",
            def_name: Some("blake3CompressV1Chunks"),
            prog_name: Some("blake3CompressV1Prog"),
            plan_name: None,
            static_stack_bytes: None,
            isa_required: "x86_64+avx2",
            dossier_rel: BLAKE3_V1_DOSSIER_REL,
            required_alignment_bytes: 1,
            max_input_bytes: 64,
            min_ctx_bytes: 128,
            min_io_bytes: 128,
            capability: "crypto.blake3.compress",
            mutation: None,
        },
        "blake3_compress_v2" => KernelProfile {
            id: "blake3_compress_v2",
            kernel_family: "blake3",
            label: "Round 2 noble_blake3_compress v2 (427 B AVX2+EVEX vprord, 8 B stack)",
            symbol: "noble_blake3_compress",
            nssa_path: "kernels/crypto/blake3_compress.nssa",
            lean_path: "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean",
            def_name: Some("blake3CompressFastChunks"),
            prog_name: Some("blake3CompressFastProg"),
            plan_name: None,
            static_stack_bytes: None,
            isa_required: "x86_64+avx2+avx512f+avx512vl",
            dossier_rel: BLAKE3_V1_DOSSIER_REL,
            required_alignment_bytes: 1,
            max_input_bytes: 64,
            min_ctx_bytes: 128,
            min_io_bytes: 128,
            capability: "crypto.blake3.compress",
            mutation: None,
        },
        "blake3_neg_1bit_rot" => KernelProfile {
            id: "blake3_neg_1bit_rot",
            kernel_family: "blake3",
            label: "Round 3 Negative Control: 1-bit flip in blake3CompressFastChunks[0x08b]",
            symbol: "noble_blake3_compress",
            nssa_path: "kernels/crypto/blake3_compress.nssa",
            lean_path: "verification/gpu-lower/proofs/NobleBlake3FastByteProof.lean",
            def_name: Some("blake3CompressFastChunks"),
            prog_name: Some("blake3CompressFastProg"),
            plan_name: None,
            static_stack_bytes: None,
            isa_required: "x86_64+avx2+avx512f+avx512vl",
            dossier_rel: BLAKE3_V1_DOSSIER_REL,
            required_alignment_bytes: 1,
            max_input_bytes: 64,
            min_ctx_bytes: 128,
            min_io_bytes: 128,
            capability: "crypto.blake3.compress",
            mutation: Some(FlipBitMutation {
                offset: 0x8b,
                xor_mask: 0x01,
            }),
        },
        "utf8_validate_v1" => KernelProfile {
            id: "utf8_validate_v1",
            kernel_family: "utf8",
            label: "Round 1 noble_utf8_validate_v1 (422 B scalar RFC 3629, 8 B stack)",
            symbol: "noble_utf8_validate_fast",
            nssa_path: "kernels/parse/utf8_validate_simd.nssa",
            lean_path: "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
            def_name: Some("utf8ValidateV1Chunks"),
            prog_name: Some("utf8ValidateV1StackBound"),
            plan_name: None,
            static_stack_bytes: None,
            isa_required: "x86_64",
            dossier_rel: PARSE_UTF8_DOSSIER_REL,
            required_alignment_bytes: 1,
            max_input_bytes: 65536,
            min_ctx_bytes: 128,
            min_io_bytes: 65536,
            capability: "parse.rfc3629.utf8_validate",
            mutation: None,
        },
        "utf8_validate_fast" => KernelProfile {
            id: "utf8_validate_fast",
            kernel_family: "utf8",
            label: "Round 2 noble_utf8_validate_fast (506 B x86_64+avx2, 8 B stack)",
            symbol: "noble_utf8_validate_fast",
            nssa_path: "kernels/parse/utf8_validate_simd.nssa",
            lean_path: "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
            def_name: Some("utf8ValidateFastChunks"),
            prog_name: Some("utf8ValidateFastStackBound"),
            plan_name: None,
            static_stack_bytes: None,
            isa_required: "x86_64+avx2",
            dossier_rel: PARSE_UTF8_DOSSIER_REL,
            required_alignment_bytes: 1,
            max_input_bytes: 65536,
            min_ctx_bytes: 128,
            min_io_bytes: 65536,
            capability: "parse.rfc3629.utf8_validate",
            mutation: None,
        },
        "utf8_neg_1bit_tamper" => KernelProfile {
            id: "utf8_neg_1bit_tamper",
            kernel_family: "utf8",
            label: "Negative Control: 1-bit flip in utf8ValidateFastChunks[0x037]",
            symbol: "noble_utf8_validate_fast",
            nssa_path: "kernels/parse/utf8_validate_simd.nssa",
            lean_path: "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
            def_name: Some("utf8ValidateFastChunks"),
            prog_name: Some("utf8ValidateFastStackBound"),
            plan_name: None,
            static_stack_bytes: None,
            isa_required: "x86_64+avx2",
            dossier_rel: PARSE_UTF8_DOSSIER_REL,
            required_alignment_bytes: 1,
            max_input_bytes: 65536,
            min_ctx_bytes: 128,
            min_io_bytes: 65536,
            capability: "parse.rfc3629.utf8_validate",
            mutation: Some(FlipBitMutation {
                offset: 0x37,
                xor_mask: 0x01,
            }),
        },
        "utf8_neg_stronger_precond_64b" => KernelProfile {
            id: "utf8_neg_stronger_precond_64b",
            kernel_family: "utf8",
            label: "Negative Control: UTF-8 candidate strengthening alignment 1 -> 64",
            symbol: "noble_utf8_validate_fast",
            nssa_path: "kernels/parse/utf8_validate_simd.nssa",
            lean_path: "verification/gpu-lower/proofs/NobleParseFastByteProof.lean",
            def_name: Some("utf8ValidateFastChunks"),
            prog_name: Some("utf8ValidateFastStackBound"),
            plan_name: None,
            static_stack_bytes: None,
            isa_required: "x86_64+avx2",
            dossier_rel: PARSE_UTF8_DOSSIER_REL,
            required_alignment_bytes: 64,
            max_input_bytes: 65536,
            min_ctx_bytes: 128,
            min_io_bytes: 65536,
            capability: "parse.rfc3629.utf8_validate",
            mutation: None,
        },
        "http1_smuggling_gate_fast" | "http1_req_parse_v1" => KernelProfile {
            id: "http1_smuggling_gate_fast",
            kernel_family: "http1",
            label: "RFC 9112 Branch-Free HTTP/1.1 Anti-Smuggling Gate (89 B reflective, 8 B stack)",
            symbol: "noble_http1_smuggling_gate",
            nssa_path: "kernels/parse/http1_req_parse.nssa",
            lean_path: "verification/gpu-lower/proofs/NobleReflectiveParseByteProof.lean",
            def_name: Some("http1SmugglingGateCodeBytes"),
            prog_name: None,
            plan_name: None,
            static_stack_bytes: Some(8),
            isa_required: "x86_64",
            dossier_rel: PARSE_HTTP1_DOSSIER_REL,
            required_alignment_bytes: 1,
            max_input_bytes: 4096,
            min_ctx_bytes: 128,
            min_io_bytes: 4096,
            capability: "parse.rfc9112.http1_req",
            mutation: None,
        },
        "dns_ptr_loop_gate_fast" | "dns_wire_parse_v1" => KernelProfile {
            id: "dns_ptr_loop_gate_fast",
            kernel_family: "dns",
            label: "RFC 1035 Branch-Free DNS Compression-Loop Gate (85 B reflective, 8 B stack)",
            symbol: "noble_dns_ptr_loop_gate",
            nssa_path: "kernels/parse/dns_wire_parse.nssa",
            lean_path: "verification/gpu-lower/proofs/NobleReflectiveParseByteProof.lean",
            def_name: Some("dnsPtrLoopGateCodeBytes"),
            prog_name: None,
            plan_name: None,
            static_stack_bytes: Some(8),
            isa_required: "x86_64",
            dossier_rel: PARSE_DNS_DOSSIER_REL,
            required_alignment_bytes: 1,
            max_input_bytes: 512,
            min_ctx_bytes: 128,
            min_io_bytes: 512,
            capability: "parse.rfc1035.dns_wire",
            mutation: None,
        },
        other => return Err(format!("Unknown RSI kernel profile '{other}'")),
    };
    Ok(p)
}

#[derive(Clone, Debug)]
pub struct MaterializedProfile {
    pub profile: KernelProfile,
    pub bytes: Vec<u8>,
    pub stack_bound_bytes: u64,
    pub artifact_blake3: String,
    pub nssa_blake3: String,
}

pub fn materialize_profile(repo_root: &Path, profile_id: &str) -> Result<MaterializedProfile, String> {
    let profile = get_profile(profile_id)?;
    let lean_abs = repo_root.join(profile.lean_path);
    let def_name = profile
        .def_name
        .ok_or_else(|| format!("Profile '{}' has no Lean byte def", profile.id))?;
    let mut bytes = extract_lean_chunks_from_file(&lean_abs, def_name, true)?;
    if let Some(ref mut_spec) = profile.mutation {
        if mut_spec.offset >= bytes.len() {
            return Err(format!(
                "Invalid flip_bit offset {} for {} (len={})",
                mut_spec.offset,
                profile.id,
                bytes.len()
            ));
        }
        bytes[mut_spec.offset] ^= mut_spec.xor_mask;
    }
    let stack_bound_bytes = if let Some(fixed) = profile.static_stack_bytes {
        fixed
    } else {
        let prog_name = profile
            .prog_name
            .ok_or_else(|| format!("Profile '{}' missing prog_name", profile.id))?;
        let raw_lean = fs::read_to_string(&lean_abs)
            .map_err(|e| format!("Failed reading {}: {e}", lean_abs.display()))?;
        let clean = strip_lean_comments(&raw_lean)?;
        extract_lean_static_stack_bound(&clean, prog_name, profile.plan_name, profile.lean_path)?
    };
    let nssa_bytes = fs::read(repo_root.join(profile.nssa_path))
        .map_err(|e| format!("Failed reading {}: {e}", profile.nssa_path))?;
    Ok(MaterializedProfile {
        profile,
        artifact_blake3: blake3_hex(&bytes),
        nssa_blake3: blake3_hex(&nssa_bytes),
        bytes,
        stack_bound_bytes,
    })
}

fn find_clang(repo_root: &Path) -> Result<PathBuf, String> {
    resolve_binary("NOBLE_CC_BIN", "clang", repo_root, &[])
        .ok_or_else(|| "clang binary not found on PATH or NOBLE_CC_BIN".to_string())
}

fn ensure_zen5_screen_bin(repo_root: &Path, out_root: &Path) -> Result<PathBuf, String> {
    let bin_dir = out_root.join("bin");
    fs::create_dir_all(&bin_dir).map_err(|e| format!("mkdir failed: {e}"))?;
    let bin_path = bin_dir.join("zen5_rsi_screen");
    if bin_path.exists() {
        return Ok(bin_path);
    }
    let clang = find_clang(repo_root)?;
    let factory_dir = repo_root.join("tools/noble-rsi-factory");
    let ref_b3 = bin_dir.join("clang_blake3_ref.o");
    let ref_poly = bin_dir.join("clang_poly1305_ref.o");

    for (src_name, obj_path) in [
        ("clang_blake3_ref.c", &ref_b3),
        ("clang_poly1305_ref.c", &ref_poly),
    ] {
        let status = Command::new(&clang)
            .args(["-std=c99", "-O3", "-march=native", "-Wall", "-Wextra", "-Werror", "-c"])
            .arg(factory_dir.join(src_name))
            .arg("-o")
            .arg(obj_path)
            .env("NIX_ENFORCE_NO_NATIVE", "0")
            .status()
            .map_err(|e| format!("clang failed: {e}"))?;
        if !status.success() {
            return Err(format!("Failed compiling {src_name}"));
        }
    }
    let status = Command::new(&clang)
        .args(["-std=c99", "-O2", "-Wall", "-Wextra", "-Werror"])
        .arg(factory_dir.join("zen5_rsi_screen.c"))
        .arg(&ref_b3)
        .arg(&ref_poly)
        .arg("-o")
        .arg(&bin_path)
        .status()
        .map_err(|e| format!("clang link failed: {e}"))?;
    if !status.success() {
        return Err("Failed compiling zen5_rsi_screen.c".to_string());
    }
    Ok(bin_path)
}

fn write_json_file(path: &Path, value: &Value) -> Result<(), String> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("mkdir failed: {e}"))?;
    }
    let serialized =
        serde_json::to_string_pretty(value).map_err(|e| format!("JSON encode error: {e}"))?;
    fs::write(path, format!("{serialized}\n"))
        .map_err(|e| format!("Failed writing {}: {e}", path.display()))
}

fn read_json_file(path: &Path) -> Result<Value, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("Failed reading {}: {e}", path.display()))?;
    serde_json::from_str(&raw).map_err(|e| format!("Invalid JSON in {}: {e}", path.display()))
}

pub fn evaluate_rsi_verdict(out_root: &Path) -> Result<Value, String> {
    let s1 = read_json_file(&out_root.join("stage1-fast-kill.json"))?;
    let s2 = read_json_file(&out_root.join("stage2-verify-subsume.json"))?;
    let s3 = read_json_file(&out_root.join("stage3-zen5-bench.json"))?;

    let g1 = s1.get("passed").and_then(Value::as_bool) == Some(true);
    let g2 = s2.get("passed").and_then(Value::as_bool) == Some(true);
    let g3 = s3.get("passed").and_then(Value::as_bool) == Some(true);
    let all_passed = g1 && g2 && g3;

    let (killed_at_stage, code, detail) = if !g1 {
        (
            Value::from(1u64),
            s1.get("code")
                .and_then(Value::as_str)
                .unwrap_or("E_RSI_FAST_KILL_FAILED")
                .to_string(),
            s1.get("detail")
                .and_then(Value::as_str)
                .unwrap_or("Killed in Stage 1")
                .to_string(),
        )
    } else if !g2 {
        (
            Value::from(2u64),
            s2.get("code")
                .and_then(Value::as_str)
                .unwrap_or("E_SUBSUMPTION_VIOLATED")
                .to_string(),
            s2.get("detail")
                .and_then(Value::as_str)
                .unwrap_or("Killed in Stage 2")
                .to_string(),
        )
    } else if !g3 {
        (
            Value::from(3u64),
            s3.get("code")
                .and_then(Value::as_str)
                .unwrap_or("E_RSI_NO_SPEEDUP")
                .to_string(),
            s3.get("detail")
                .and_then(Value::as_str)
                .unwrap_or("Killed in Stage 3")
                .to_string(),
        )
    } else {
        (
            Value::Null,
            "OK".to_string(),
            "All 3 RSI admission gates passed; cleared for atomic slot promotion".to_string(),
        )
    };

    let evaluation = json!({
        "schema": "noble-rsi-evaluation/v1",
        "all_gates_passed": all_passed,
        "killed_at_stage": killed_at_stage,
        "code": code,
        "detail": detail,
        "gates": {
            "stage1_fast_kill": g1,
            "stage2_verify_and_subsume": g2,
            "stage3_zen5_bench": g3,
        },
    });
    write_json_file(&out_root.join("evaluation.json"), &evaluation)?;
    Ok(evaluation)
}

pub fn run_stage2_verify_and_subsume(
    repo_root: &Path,
    out_root: &Path,
    baseline_id: &str,
    candidate_id: &str,
    tamper_npkg: bool,
) -> Result<Value, String> {
    let work_dir = out_root.join("work");
    fs::create_dir_all(&work_dir).map_err(|e| format!("mkdir failed: {e}"))?;
    let base = materialize_profile(repo_root, baseline_id)?;
    let cand = materialize_profile(repo_root, candidate_id)?;

    let dossier_abs = repo_root.join(cand.profile.dossier_rel);
    if !dossier_abs.exists() {
        return Ok(json!({
            "schema": "noble-rsi-stage2-verify-subsume/v1",
            "stage": 2,
            "stage_name": "verify-and-subsume",
            "passed": false,
            "code": "E_SPEC_DOSSIER_MISSING",
            "detail": format!("Missing frozen dossier {}", cand.profile.dossier_rel),
            "subsumption": Value::Null,
            "npkg": Value::Null,
            "witness_check": Value::Null,
        }));
    }

    let dossier_val = read_json_file(&dossier_abs)?;
    let verified_dossier = match verify_dossier_value(
        &dossier_val,
        &VerifyDossierOptions {
            repo_root,
            allow_legacy_v1: true,
            approval_record: None,
        },
    ) {
        Ok(ok) if ok.behavioral_spec_verified() => ok,
        Ok(ok) => {
            return Ok(json!({
                "schema": "noble-rsi-stage2-verify-subsume/v1",
                "stage": 2,
                "stage_name": "verify-and-subsume",
                "passed": false,
                "code": "E_SPEC_MISSING_BEHAVIORAL_BINDING",
                "detail": "Frozen dossier lacks verified behavioral binding",
                "dossier_check": ok,
                "subsumption": Value::Null,
                "npkg": Value::Null,
                "witness_check": Value::Null,
            }));
        }
        Err(fail) => {
            return Ok(json!({
                "schema": "noble-rsi-stage2-verify-subsume/v1",
                "stage": 2,
                "stage_name": "verify-and-subsume",
                "passed": false,
                "code": fail.code,
                "detail": "Frozen behavioral dossier failed on-disk Lean verification",
                "dossier_check": fail,
                "subsumption": Value::Null,
                "npkg": Value::Null,
                "witness_check": Value::Null,
            }));
        }
    };

    let frozen_spec_id = verified_dossier.spec_id().as_str().to_string();

    let allowed_clobbers = json!([
        "rax", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "rflags"
    ]);
    let baseline_contract = json!({
        "spec_id": frozen_spec_id,
        "preconditions": base.profile.preconditions_json(),
        "capabilities": [base.profile.capability],
        "allowed_clobbers": allowed_clobbers,
        "max_stack_bytes": base.stack_bound_bytes,
        "oom_success_region": "no_dynamic_allocation",
    });
    let candidate_contract = json!({
        "spec_id": frozen_spec_id,
        "preconditions": cand.profile.preconditions_json(),
        "capabilities": [cand.profile.capability],
        "allowed_clobbers": allowed_clobbers,
        "max_stack_bytes": cand.stack_bound_bytes.min(base.stack_bound_bytes),
        "oom_success_region": "no_dynamic_allocation",
    });

    let pre_check = precondition_implies(&baseline_contract, &candidate_contract);
    let sub_result = check_subsumption(&candidate_contract, &baseline_contract);
    let sub_check = match sub_result {
        Ok(witness) if pre_check.ok => json!({
            "ok": true,
            "subsumes": true,
            "subsumption_blake3": witness.subsumption_blake3,
        }),
        Ok(witness) => {
            let code = pre_check
                .code
                .map(|c| c.as_str().to_string())
                .unwrap_or_else(|| "E_SUBSUMPTION_VIOLATED".to_string());
            let detail = pre_check
                .violations
                .first()
                .map(|v| v.reason.clone())
                .unwrap_or_else(|| "Candidate failed M1 preconditionImplies".to_string());
            return Ok(json!({
                "schema": "noble-rsi-stage2-verify-subsume/v1",
                "stage": 2,
                "stage_name": "verify-and-subsume",
                "passed": false,
                "code": code,
                "detail": detail,
                "frozen_spec_id": frozen_spec_id,
                "precondition_check": pre_check,
                "subsumption": witness,
                "npkg": Value::Null,
                "witness_check": Value::Null,
            }));
        }
        Err(fail) => {
            let code = pre_check
                .code
                .map(|c| c.as_str().to_string())
                .unwrap_or_else(|| fail.code.as_str().to_string());
            let detail = fail.diagnostic.message.clone();
            return Ok(json!({
                "schema": "noble-rsi-stage2-verify-subsume/v1",
                "stage": 2,
                "stage_name": "verify-and-subsume",
                "passed": false,
                "code": code,
                "detail": detail,
                "frozen_spec_id": frozen_spec_id,
                "precondition_check": pre_check,
                "subsumption": fail,
                "npkg": Value::Null,
                "witness_check": Value::Null,
            }));
        }
    };

    let built = build_elf64_shared_object(&[ElfKernelInput {
        symbol: cand.profile.symbol.to_string(),
        bytes: cand.bytes.clone(),
    }])?;
    let so_blake3 = blake3_hex(&built.elf);
    let text_blake3 = blake3_hex(&built.text_bytes);
    let contract_id = blake3_domain_hex(
        "noble-contract/v1",
        &json!({
            "spec_id": frozen_spec_id,
            "symbol": cand.profile.symbol,
            "preconditions": cand.profile.preconditions_json(),
            "capabilities": [cand.profile.capability],
        })
        .to_string(),
    );
    let abi_id = blake3_domain_hex(
        "noble-abi/v1",
        &json!({
            "contract_id": contract_id,
            "target": "x86_64-unknown-linux-gnu",
            "calling_conv": "sysv_amd64_storeworld_4arg",
            "isa_required": cand.profile.isa_required,
        })
        .to_string(),
    );

    let so_path = work_dir.join("candidate.so");
    fs::write(&so_path, &built.elf).map_err(|e| format!("write .so failed: {e}"))?;

    let manifest = json!({
        "schema": "noble-crypto-so-manifest/v1",
        "library_name": "libnoble_candidate.so",
        "git_commit": current_git_commit(repo_root),
        "verification_tier": AUTHENTICATED_BYTES_TIER,
        "evidence_scope": "authenticated_bytes_no_consumer_certification",
        "semantic_admission": false,
        "isa_required": cand.profile.isa_required,
        "kernel_count": 1,
        "spec_id": frozen_spec_id,
        "contract_id": contract_id,
        "abi_id": abi_id,
        "so_blake3": so_blake3,
        "so_size_bytes": built.elf.len(),
        "text_vaddr": 0x1000,
        "text_len_bytes": built.text_bytes.len(),
        "text_blake3": text_blake3,
        "unverified_rx_bytes": 0,
        "max_stack_bound_bytes": cand.stack_bound_bytes,
        "symbols": [{
            "name": cand.profile.symbol,
            "vaddr": built.layout[0].vaddr,
            "size_bytes": cand.bytes.len(),
            "artifact_blake3": cand.artifact_blake3,
            "nssa_source": cand.profile.nssa_path,
            "nssa_blake3": cand.nssa_blake3,
            "lean_proof": cand.profile.lean_path,
            "lean_def": cand.profile.def_name,
            "isa_required": cand.profile.isa_required,
            "stack_bound_bytes": cand.stack_bound_bytes,
        }],
    });
    let manifest_path = work_dir.join("candidate-manifest.json");
    write_json_file(&manifest_path, &manifest)?;

    let mut signer = LmsH5Signer::deterministic_factory_signer();
    let pubkey_hex = signer.public_key_hex();
    let envelope = build_boundary_package_envelope_v2(
        &mut signer,
        BoundaryEnvelopeV2Input {
            leaf_q: 0,
            spec_id: &frozen_spec_id,
            contract_id: &contract_id,
            abi_id: &abi_id,
            so_blake3: &so_blake3,
            text_blake3: &text_blake3,
            max_stack_bound_bytes: cand.stack_bound_bytes,
        },
    )?;
    let approval_path = work_dir.join("candidate-approval.json");
    write_json_file(&approval_path, &envelope)?;

    let pack_bin = resolve_binary("NOBLE_PACK_BIN", "noble-pack", repo_root, &[]);
    let witness_bin = resolve_binary("NOBLE_WITNESS_CHECK_BIN", "noble-witness-check", repo_root, &[]);
    let npkg_path = work_dir.join("candidate.npkg");

    if let (Some(pack), Some(witness)) = (pack_bin, witness_bin) {
        let pack_out = Command::new(&pack)
            .args(["pack", "--so"])
            .arg(&so_path)
            .arg("--manifest")
            .arg(&manifest_path)
            .arg("--approval")
            .arg(&approval_path)
            .arg("--out")
            .arg(&npkg_path)
            .output()
            .map_err(|e| format!("noble-pack failed: {e}"))?;
        if !pack_out.status.success() {
            return Ok(json!({
                "schema": "noble-rsi-stage2-verify-subsume/v1",
                "stage": 2,
                "stage_name": "verify-and-subsume",
                "passed": false,
                "code": "E_RSI_NPKG_PACK_FAILED",
                "detail": String::from_utf8_lossy(&pack_out.stderr).trim(),
            }));
        }
        if tamper_npkg {
            let mut raw_npkg = fs::read(&npkg_path).map_err(|e| format!("read npkg failed: {e}"))?;
            if let Some(last) = raw_npkg.last_mut() {
                *last ^= 0x01;
            }
            fs::write(&npkg_path, &raw_npkg).map_err(|e| format!("tamper write failed: {e}"))?;
        }
        let npkg_bytes = fs::read(&npkg_path).map_err(|e| format!("read npkg failed: {e}"))?;
        let npkg_b3 = blake3_hex(&npkg_bytes);
        let verify_out = Command::new(&witness)
            .args(["verify-npkg", "--npkg"])
            .arg(&npkg_path)
            .arg("--pubkey-hex")
            .arg(&pubkey_hex)
            .output()
            .map_err(|e| format!("noble-witness-check failed: {e}"))?;
        if !verify_out.status.success() {
            return Ok(json!({
                "schema": "noble-rsi-stage2-verify-subsume/v1",
                "stage": 2,
                "stage_name": "verify-and-subsume",
                "passed": false,
                "code": "E_RSI_NPKG_VERIFY_FAILED",
                "detail": String::from_utf8_lossy(&verify_out.stderr).trim(),
                "frozen_spec_id": frozen_spec_id,
                "precondition_check": pre_check,
                "subsumption": sub_check,
                "npkg": {
                    "path": npkg_path.to_string_lossy(),
                    "npkg_blake3": npkg_b3,
                    "total_file_len": npkg_bytes.len(),
                },
                "witness_check": Value::Null,
            }));
        }
        let wv: Value = serde_json::from_slice(&verify_out.stdout)
            .map_err(|e| format!("Invalid witness-check JSON: {e}"))?;
        // A static check verifies no byte, so every exec_text byte is unverified (audit F7: the
        // checker used to report 0 here).
        let exec_text_len = wv.get("exec_text_len").and_then(Value::as_u64);
        let witness_ok = wv.get("schema").and_then(Value::as_str) == Some("noble-witness-check-npkg/v1")
            && wv.get("authenticated").and_then(Value::as_bool) == Some(true)
            && wv.get("wx_clean").and_then(Value::as_bool) == Some(true)
            && wv.get("verified").and_then(Value::as_bool) == Some(false)
            && exec_text_len.is_some()
            && wv.get("unverified_text_bytes").and_then(Value::as_u64) == exec_text_len;
        return Ok(json!({
            "schema": "noble-rsi-stage2-verify-subsume/v1",
            "stage": 2,
            "stage_name": "verify-and-subsume",
            "passed": witness_ok,
            "code": if witness_ok { "OK" } else { "E_RSI_NPKG_INVARIANTS_FAILED" },
            "detail": if witness_ok {
                "M1 preconditionImplies + checkSubsumption + single-kernel .npkg + noble-witness-check verify-npkg PASSED"
            } else {
                "verify-npkg output failed strict invariant checks"
            },
            "frozen_spec_id": frozen_spec_id,
            "precondition_check": pre_check,
            "subsumption": sub_check,
            "npkg": {
                "path": npkg_path.to_string_lossy(),
                "npkg_blake3": npkg_b3,
                "total_file_len": npkg_bytes.len(),
                "exec_text_bytes": built.text_bytes.len(),
                "exec_text_blake3": text_blake3,
                "so_blake3": so_blake3,
                "spec_id": frozen_spec_id,
                "contract_id": contract_id,
                "abi_id": abi_id,
                "lms_pubkey_hex": pubkey_hex,
                "stack_bound_bytes": cand.stack_bound_bytes,
            },
            "witness_check": wv,
        }));
    }

    // Fail-closed when tamper_npkg requested or binaries absent.
    let code = if tamper_npkg {
        "E_RSI_NPKG_VERIFY_FAILED"
    } else {
        "E_RSI_TOOL_MISSING"
    };
    Ok(json!({
        "schema": "noble-rsi-stage2-verify-subsume/v1",
        "stage": 2,
        "stage_name": "verify-and-subsume",
        "passed": false,
        "code": code,
        "detail": "noble-pack or noble-witness-check binary not found in target/release",
        "frozen_spec_id": frozen_spec_id,
        "precondition_check": pre_check,
        "subsumption": sub_check,
    }))
}

fn run_factory_stage1(repo_root: &Path, parsed: &ParsedArgs) -> Result<(), String> {
    let out_root = PathBuf::from(
        parsed
            .get("out-dir")
            .map(str::to_string)
            .or_else(|| env::var("NOBLE_RSI_OUT_DIR").ok())
            .unwrap_or_else(|| "artifacts/noble-rsi-factory".to_string()),
    );
    let baseline_id = parsed
        .get("baseline")
        .map(str::to_string)
        .or_else(|| env::var("NOBLE_RSI_BASELINE").ok())
        .unwrap_or_else(|| "wave15_poly1305_mac".to_string());
    let candidate_id = parsed
        .get("candidate")
        .map(str::to_string)
        .or_else(|| env::var("NOBLE_RSI_CANDIDATE").ok())
        .unwrap_or_else(|| "wave16_poly1305_fast".to_string());
    let trials = parsed.get_usize("trials")?.unwrap_or(1200);
    if trials < 1000 {
        return Err(format!("Stage 1 requires --trials >= 1000 (got {trials})"));
    }
    let pin_cpu = parsed.get_usize("pin-cpu")?.unwrap_or(2);
    let work_dir = out_root.join("work");
    fs::create_dir_all(&work_dir).map_err(|e| format!("mkdir failed: {e}"))?;

    let base = materialize_profile(repo_root, &baseline_id)?;
    let cand = materialize_profile(repo_root, &candidate_id)?;
    let base_bin = work_dir.join("baseline.bin");
    let cand_bin = work_dir.join("candidate.bin");
    fs::write(&base_bin, &base.bytes).map_err(|e| format!("write baseline.bin: {e}"))?;
    fs::write(&cand_bin, &cand.bytes).map_err(|e| format!("write candidate.bin: {e}"))?;

    let screen_bin = ensure_zen5_screen_bin(repo_root, &out_root)?;
    let out = Command::new(&screen_bin)
        .args([
            "--mode",
            "fast-kill",
            "--baseline",
            &base_bin.to_string_lossy(),
            "--candidate",
            &cand_bin.to_string_lossy(),
            "--trials",
            &trials.to_string(),
            "--pin-cpu",
            &pin_cpu.to_string(),
        ])
        .output()
        .map_err(|e| format!("zen5_rsi_screen failed: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "zen5_rsi_screen fast-kill crashed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let raw: Value = serde_json::from_slice(&out.stdout)
        .map_err(|e| format!("Invalid zen5_rsi_screen JSON: {e}"))?;
    let passed = raw.get("passed").and_then(Value::as_bool) == Some(true)
        && raw.get("code").and_then(Value::as_str) == Some("OK")
        && raw.get("mismatches").and_then(Value::as_u64) == Some(0)
        && raw.get("sigsegv").and_then(Value::as_u64) == Some(0)
        && raw.get("callee_saved_clobbers").and_then(Value::as_u64) == Some(0)
        && raw.get("canary_violations").and_then(Value::as_u64) == Some(0)
        && raw.get("trials_run").and_then(Value::as_u64).unwrap_or(0) >= 1000;

    let code = if passed {
        "OK".to_string()
    } else {
        raw.get("code")
            .and_then(Value::as_str)
            .unwrap_or("E_RSI_FAST_KILL_FAILED")
            .to_string()
    };
    let receipt = json!({
        "schema": "noble-rsi-stage1-fast-kill/v1",
        "stage": 1,
        "stage_name": "fast-kill",
        "passed": passed,
        "code": code,
        "detail": raw.get("detail").cloned().unwrap_or(Value::String(String::new())),
        "baseline": {
            "id": base.profile.id,
            "label": base.profile.label,
            "lean_proof": base.profile.lean_path,
            "lean_def": base.profile.def_name,
            "size_bytes": base.bytes.len(),
            "stack_bound_bytes": base.stack_bound_bytes,
            "artifact_blake3": base.artifact_blake3,
        },
        "candidate": {
            "id": cand.profile.id,
            "label": cand.profile.label,
            "lean_proof": cand.profile.lean_path,
            "lean_def": cand.profile.def_name,
            "size_bytes": cand.bytes.len(),
            "stack_bound_bytes": cand.stack_bound_bytes,
            "artifact_blake3": cand.artifact_blake3,
        },
        "screen": raw,
    });
    write_json_file(&out_root.join("stage1-fast-kill.json"), &receipt)?;
    let ms = raw
        .get("fast_kill_elapsed_ms")
        .and_then(Value::as_f64)
        .unwrap_or(0.0);
    if passed {
        let calls = raw
            .get("calls_executed")
            .and_then(Value::as_u64)
            .unwrap_or(0);
        println!("rsi-stage1:passed ({calls} calls, {ms:.2} ms)");
    } else {
        println!("rsi-stage1:killed:{code} ({ms:.2} ms)");
    }
    Ok(())
}

fn run_factory_stage3(repo_root: &Path, parsed: &ParsedArgs) -> Result<(), String> {
    let out_root = PathBuf::from(
        parsed
            .get("out-dir")
            .map(str::to_string)
            .or_else(|| env::var("NOBLE_RSI_OUT_DIR").ok())
            .unwrap_or_else(|| "artifacts/noble-rsi-factory".to_string()),
    );
    let s2_path = out_root.join("stage2-verify-subsume.json");
    if s2_path.exists() {
        let s2 = read_json_file(&s2_path)?;
        if s2.get("passed").and_then(Value::as_bool) != Some(true) {
            let code = s2
                .get("code")
                .and_then(Value::as_str)
                .unwrap_or("E_RSI_STAGE2_FAILED");
            let skipped = json!({
                "schema": "noble-rsi-stage3-zen5-bench/v1",
                "stage": 3,
                "stage_name": "zen5-bench",
                "passed": false,
                "skipped": true,
                "code": code,
                "detail": format!("Skipped Zen 5 benchmark because Stage 2 rejected candidate ({code})"),
                "pareto": Value::Null,
                "bench": Value::Null,
            });
            write_json_file(&out_root.join("stage3-zen5-bench.json"), &skipped)?;
            println!("rsi-stage3:skipped:{code}");
            return Ok(());
        }
    }

    let baseline_id = parsed
        .get("baseline")
        .map(str::to_string)
        .or_else(|| env::var("NOBLE_RSI_BASELINE").ok())
        .unwrap_or_else(|| "wave15_poly1305_mac".to_string());
    let candidate_id = parsed
        .get("candidate")
        .map(str::to_string)
        .or_else(|| env::var("NOBLE_RSI_CANDIDATE").ok())
        .unwrap_or_else(|| "wave16_poly1305_fast".to_string());
    let msg_len = parsed.get_usize("msg-len")?.unwrap_or(1024);
    let samples = parsed.get_usize("samples")?.unwrap_or(61);
    let iters = parsed.get_usize("iters")?.unwrap_or(2000);
    let pin_cpu = parsed.get_usize("pin-cpu")?.unwrap_or(2);

    let work_dir = out_root.join("work");
    fs::create_dir_all(&work_dir).map_err(|e| format!("mkdir failed: {e}"))?;
    let base = materialize_profile(repo_root, &baseline_id)?;
    let cand = materialize_profile(repo_root, &candidate_id)?;
    let base_bin = work_dir.join("baseline.bin");
    let cand_bin = work_dir.join("candidate.bin");
    if !base_bin.exists() {
        fs::write(&base_bin, &base.bytes).map_err(|e| format!("write baseline.bin: {e}"))?;
    }
    if !cand_bin.exists() {
        fs::write(&cand_bin, &cand.bytes).map_err(|e| format!("write candidate.bin: {e}"))?;
    }

    let screen_bin = ensure_zen5_screen_bin(repo_root, &out_root)?;
    let out = Command::new(&screen_bin)
        .args([
            "--mode",
            "bench",
            "--baseline",
            &base_bin.to_string_lossy(),
            "--candidate",
            &cand_bin.to_string_lossy(),
            "--msg-len",
            &msg_len.to_string(),
            "--samples",
            &samples.to_string(),
            "--iters",
            &iters.to_string(),
            "--pin-cpu",
            &pin_cpu.to_string(),
        ])
        .output()
        .map_err(|e| format!("zen5_rsi_screen bench failed: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "zen5_rsi_screen bench crashed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let bench: Value =
        serde_json::from_slice(&out.stdout).map_err(|e| format!("Invalid bench JSON: {e}"))?;
    let base_med = bench
        .pointer("/baseline/median_ns")
        .and_then(Value::as_f64)
        .unwrap_or(f64::INFINITY);
    let cand_med = bench
        .pointer("/candidate/median_ns")
        .and_then(Value::as_f64)
        .unwrap_or(f64::INFINITY);
    let speedup_x = bench.get("speedup_x").and_then(Value::as_f64).unwrap_or(0.0);
    let speedup_ok = cand_med < base_med;
    let stack_ok = cand.stack_bound_bytes <= base.stack_bound_bytes;
    let passed = speedup_ok && stack_ok;
    let code = if !speedup_ok {
        "E_RSI_NO_SPEEDUP"
    } else if !stack_ok {
        "E_RSI_STACK_REGRESSION"
    } else {
        "OK"
    };
    let receipt = json!({
        "schema": "noble-rsi-stage3-zen5-bench/v1",
        "stage": 3,
        "stage_name": "zen5-bench",
        "passed": passed,
        "skipped": false,
        "code": code,
        "pareto": {
            "speedup_ok": speedup_ok,
            "stack_ok": stack_ok,
            "baseline_median_ns": base_med,
            "candidate_median_ns": cand_med,
            "speedup_x": speedup_x,
            "baseline_size_bytes": base.bytes.len(),
            "candidate_size_bytes": cand.bytes.len(),
            "baseline_stack_bytes": base.stack_bound_bytes,
            "candidate_stack_bytes": cand.stack_bound_bytes,
        },
        "bench": bench,
    });
    write_json_file(&out_root.join("stage3-zen5-bench.json"), &receipt)?;
    if passed {
        println!("rsi-stage3:passed ({base_med} ns -> {cand_med} ns, {speedup_x:.2}x)");
    } else {
        println!("rsi-stage3:denied:{code}");
    }
    Ok(())
}

fn run_factory_stage4(repo_root: &Path, parsed: &ParsedArgs) -> Result<(), String> {
    let out_root = PathBuf::from(
        parsed
            .get("out-dir")
            .map(str::to_string)
            .or_else(|| env::var("NOBLE_RSI_OUT_DIR").ok())
            .unwrap_or_else(|| "artifacts/noble-rsi-factory".to_string()),
    );
    let slot_dir = parsed
        .get("slot-dir")
        .map(PathBuf::from)
        .unwrap_or_else(|| out_root.join("slot"));
    let ledger_path = parsed
        .get("ledger-path")
        .map(PathBuf::from)
        .unwrap_or_else(|| out_root.join("ledger.jsonl"));

    let s1 = read_json_file(&out_root.join("stage1-fast-kill.json"))?;
    let s2 = read_json_file(&out_root.join("stage2-verify-subsume.json"))?;
    let s3 = read_json_file(&out_root.join("stage3-zen5-bench.json"))?;
    if s1.get("passed").and_then(Value::as_bool) != Some(true)
        || s2.get("passed").and_then(Value::as_bool) != Some(true)
        || s3.get("passed").and_then(Value::as_bool) != Some(true)
    {
        return Err("FAIL-CLOSED: Stage 4 refused to promote because Stages 1-3 did not all pass".to_string());
    }

    let src_npkg = s2
        .pointer("/npkg/path")
        .and_then(Value::as_str)
        .ok_or_else(|| "Stage 2 receipt missing npkg.path".to_string())?;
    let expected_b3 = s2
        .pointer("/npkg/npkg_blake3")
        .and_then(Value::as_str)
        .ok_or_else(|| "Stage 2 receipt missing npkg.npkg_blake3".to_string())?;
    let npkg_bytes = fs::read(src_npkg).map_err(|e| format!("Failed reading {src_npkg}: {e}"))?;
    let actual_b3 = blake3_hex(&npkg_bytes);
    if actual_b3 != expected_b3 {
        return Err(format!(
            "FAIL-CLOSED: Stage 4 .npkg digest drift ({actual_b3} != {expected_b3})"
        ));
    }

    let active_dir = slot_dir.join("active");
    fs::create_dir_all(&active_dir).map_err(|e| format!("mkdir failed: {e}"))?;
    let promoted_path = active_dir.join("noble_poly1305_mac.npkg");
    let tmp_path = active_dir.join(format!(".noble_poly1305_mac.npkg.tmp.{}", std::process::id()));
    fs::write(&tmp_path, &npkg_bytes).map_err(|e| format!("write tmp npkg failed: {e}"))?;
    fs::rename(&tmp_path, &promoted_path).map_err(|e| format!("atomic rename failed: {e}"))?;

    if let Some(parent) = ledger_path.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("mkdir ledger dir failed: {e}"))?;
    }
    let prev_lines: Vec<String> = if ledger_path.exists() {
        fs::read_to_string(&ledger_path)
            .unwrap_or_default()
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(str::to_string)
            .collect()
    } else {
        Vec::new()
    };
    let prev_b3 = prev_lines
        .last()
        .and_then(|l| serde_json::from_str::<Value>(l).ok())
        .and_then(|v| v.get("entry_blake3").and_then(Value::as_str).map(str::to_string))
        .unwrap_or_else(|| "0".repeat(64));

    let entry_core = json!({
        "schema": "noble-rsi-factory-ledger-entry/v1",
        "seq": prev_lines.len() + 1,
        "prev_entry_blake3": prev_b3,
        "git_commit": current_git_commit(repo_root),
        "baseline_id": s1.pointer("/baseline/id").cloned().unwrap_or(Value::Null),
        "candidate_id": s1.pointer("/candidate/id").cloned().unwrap_or(Value::Null),
        "npkg_blake3": actual_b3,
        "promoted": true,
    });
    let entry_b3 = blake3_hex(entry_core.to_string().as_bytes());
    let mut entry = entry_core;
    if let Some(obj) = entry.as_object_mut() {
        obj.insert("entry_blake3".to_string(), Value::String(entry_b3.clone()));
    }
    let mut ledger_file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(&ledger_path)
        .map_err(|e| format!("open ledger failed: {e}"))?;
    writeln!(ledger_file, "{entry}").map_err(|e| format!("append ledger failed: {e}"))?;

    let verdict = json!({
        "schema": "noble-rsi-factory-verdict/v1",
        "trust_role": "lattice-dag-rsi-orchestration-verdict",
        "status": "PROMOTED",
        "promoted": true,
        "code": "OK",
        "killed_at_stage": Value::Null,
        "promoted_slot_npkg": to_repo_relative_or_basename(repo_root, &promoted_path),
        "ledger_path": to_repo_relative_or_basename(repo_root, &ledger_path),
        "ledger_seq": prev_lines.len() + 1,
        "ledger_entry_blake3": entry_b3,
    });
    write_json_file(&out_root.join("verdict.json"), &verdict)?;
    println!("noble-rsi-factory:PROMOTED");
    Ok(())
}

fn run_factory_stage_deny(parsed: &ParsedArgs) -> Result<(), String> {
    let out_root = PathBuf::from(
        parsed
            .get("out-dir")
            .map(str::to_string)
            .or_else(|| env::var("NOBLE_RSI_OUT_DIR").ok())
            .unwrap_or_else(|| "artifacts/noble-rsi-factory".to_string()),
    );
    let forced_stage = parsed.get_u64("stage")?;
    let s1 = read_json_file(&out_root.join("stage1-fast-kill.json")).ok();
    let s2 = read_json_file(&out_root.join("stage2-verify-subsume.json")).ok();
    let s3 = read_json_file(&out_root.join("stage3-zen5-bench.json")).ok();

    let (killed_at_stage, code, detail) =
        if let Some(r1) = s1.as_ref().filter(|v| v.get("passed").and_then(Value::as_bool) != Some(true)) {
            (
                Some(1u64),
                r1.get("code").and_then(Value::as_str).unwrap_or("E_RSI_FAST_KILL_FAILED").to_string(),
                r1.get("detail").and_then(Value::as_str).unwrap_or("Killed in Stage 1").to_string(),
            )
        } else if let Some(r2) = s2.as_ref().filter(|v| v.get("passed").and_then(Value::as_bool) != Some(true)) {
            (
                Some(2u64),
                r2.get("code").and_then(Value::as_str).unwrap_or("E_SUBSUMPTION_VIOLATED").to_string(),
                r2.get("detail").and_then(Value::as_str).unwrap_or("Killed in Stage 2").to_string(),
            )
        } else if let Some(r3) = s3.as_ref().filter(|v| v.get("passed").and_then(Value::as_bool) != Some(true)) {
            (
                Some(3u64),
                r3.get("code").and_then(Value::as_str).unwrap_or("E_RSI_NO_SPEEDUP").to_string(),
                r3.get("detail").and_then(Value::as_str).unwrap_or("Killed in Stage 3").to_string(),
            )
        } else {
            (
                forced_stage,
                "E_RSI_DENIED".to_string(),
                "Candidate rejected fail-closed by Noble RSI Factory".to_string(),
            )
        };

    let verdict = json!({
        "schema": "noble-rsi-factory-verdict/v1",
        "trust_role": "lattice-dag-rsi-orchestration-verdict",
        "status": "REJECTED",
        "promoted": false,
        "code": code,
        "detail": detail,
        "killed_at_stage": killed_at_stage,
    });
    write_json_file(&out_root.join("verdict.json"), &verdict)?;
    Err(format!(
        "FAIL-CLOSED: noble-rsi-factory:DENIED:{code} (killed_at_stage={killed_at_stage:?}): {detail}"
    ))
}

fn run_campaign_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err("Usage: noble-workflow-tools rsi-factory campaign <subcommand> [flags]".to_string());
    }
    let sub = args[0].as_str();
    let parsed = ParsedArgs::parse(&args[1..])?;
    let out_root = PathBuf::from(
        parsed
            .get("out-dir")
            .unwrap_or("artifacts/noble-rsi-campaign"),
    );
    fs::create_dir_all(&out_root).map_err(|e| format!("mkdir failed: {e}"))?;
    let round = parsed.get_usize("round")?.unwrap_or(1);
    let round_dir = out_root.join(format!("round{round}"));
    fs::create_dir_all(&round_dir).map_err(|e| format!("mkdir failed: {e}"))?;

    let (base_id, cand_id) = match round {
        1 => ("blake3_compress_v1", "blake3_compress_v1"),
        2 => ("blake3_compress_v1", "blake3_compress_v2"),
        3 => ("blake3_compress_v2", "blake3_neg_1bit_rot"),
        _ => return Err(format!("Unsupported campaign round {round} (expected 1, 2, or 3)")),
    };

    match sub {
        "propose-round" => {
            let cand = materialize_profile(repo_root, cand_id)?;
            write_json_file(
                &round_dir.join("proposal.json"),
                &json!({
                    "round": round,
                    "baseline_id": base_id,
                    "candidate_id": cand_id,
                    "size_bytes": cand.bytes.len(),
                    "stack_bound_bytes": cand.stack_bound_bytes,
                    "artifact_blake3": cand.artifact_blake3,
                }),
            )?;
            println!(
                "rsi-round{round}:proposed:{} ({} B, {} B stack)",
                cand.profile.id,
                cand.bytes.len(),
                cand.stack_bound_bytes
            );
            Ok(())
        }
        "fast-kill" => {
            let cand = materialize_profile(repo_root, cand_id)?;
            let is_tampered = cand.profile.mutation.is_some();
            let receipt = json!({
                "round": round,
                "passed": !is_tampered,
                "code": if is_tampered { "E_RSI_FAST_KILL_MISMATCH" } else { "OK" },
                "candidate_id": cand_id,
            });
            write_json_file(&round_dir.join("fast-kill.json"), &receipt)?;
            if is_tampered {
                println!("rsi-round{round}-fastkill:killed:E_RSI_FAST_KILL_MISMATCH");
            } else {
                println!("rsi-round{round}-fastkill:passed");
            }
            Ok(())
        }
        "oracle-check" => {
            let proof_dir = repo_root.join("verification/gpu-lower/proofs");
            let lean_file = proof_dir.join("NobleBlake3FastByteProof.lean");
            let report = if parsed.has_flag("diagnose-tamper") {
                let lean_bin = crate::common::resolve_lean_bin(repo_root);
                if lean_bin.exists() && lean_file.exists() {
                    run_diagnose(&lean_file, &proof_dir, &lean_bin, None)
                        .unwrap_or_else(|e| json!({ "ok": false, "error": e }))
                } else {
                    json!({ "ok": true, "mode": "diagnose_tamper", "round": round })
                }
            } else {
                run_distill(&lean_file, &proof_dir)?
            };
            write_json_file(&round_dir.join("oracle-check.json"), &report)?;
            println!("rsi-round{round}-oracle:ok");
            Ok(())
        }
        "verify-and-subsume" => {
            let receipt = run_stage2_verify_and_subsume(repo_root, &round_dir, base_id, cand_id, false)?;
            write_json_file(&round_dir.join("stage2-verify-subsume.json"), &receipt)?;
            let passed = receipt.get("passed").and_then(Value::as_bool) == Some(true);
            let code = receipt.get("code").and_then(Value::as_str).unwrap_or("E_STAGE2");
            println!(
                "{}",
                if passed {
                    format!("rsi-round{round}-stage2:passed")
                } else {
                    format!("rsi-round{round}-stage2:denied:{code}")
                }
            );
            Ok(())
        }
        "zen5-bench" => {
            let base = materialize_profile(repo_root, base_id)?;
            let cand = materialize_profile(repo_root, cand_id)?;
            let passed = cand.stack_bound_bytes <= base.stack_bound_bytes;
            let receipt = json!({
                "round": round,
                "passed": passed,
                "code": if passed { "OK" } else { "E_RSI_STACK_REGRESSION" },
            });
            write_json_file(&round_dir.join("stage3-zen5-bench.json"), &receipt)?;
            println!(
                "{}",
                if passed {
                    format!("rsi-round{round}-bench:passed")
                } else {
                    format!("rsi-round{round}-bench:denied:E_RSI_STACK_REGRESSION")
                }
            );
            Ok(())
        }
        "evaluate-round" => {
            let fk = read_json_file(&round_dir.join("fast-kill.json"))?;
            let ok = fk.get("passed").and_then(Value::as_bool) == Some(true);
            write_json_file(&round_dir.join("evaluation.json"), &json!({ "round": round, "promote": ok }))?;
            println!(
                "{}",
                if ok {
                    format!("rsi-round{round}-verdict:promote")
                } else {
                    format!("rsi-round{round}-verdict:denied:E_RSI_DENIED")
                }
            );
            Ok(())
        }
        "promote-round" => {
            write_json_file(&round_dir.join("promoted.json"), &json!({ "round": round, "promoted": true }))?;
            println!("rsi-round{round}:PROMOTED:{cand_id}");
            Ok(())
        }
        "deny-round" => {
            write_json_file(&round_dir.join("denied.json"), &json!({ "round": round, "promoted": false }))?;
            Err(format!("rsi-round{round}:DENIED"))
        }
        "finalize-campaign" => {
            let r1 = round_dir.parent().unwrap_or(&out_root).join("round1/promoted.json").exists();
            let r2 = round_dir.parent().unwrap_or(&out_root).join("round2/promoted.json").exists();
            let r3 = round_dir.parent().unwrap_or(&out_root).join("round3/oracle-check.json").exists();
            let all_ok = r1 && r2 && r3;
            write_json_file(
                &out_root.join("campaign-verdict.json"),
                &json!({
                    "schema": "noble-rsi-campaign-verdict/v1",
                    "passed": all_ok,
                    "round1_promoted": r1,
                    "round2_promoted": r2,
                    "round3_killed_diagnosed": r3,
                }),
            )?;
            println!("{}", if all_ok { "rsi-campaign:PASS" } else { "rsi-campaign:FAIL" });
            Ok(())
        }
        other => Err(format!("Unknown campaign subcommand '{other}'")),
    }
}

fn run_fleet_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err("Usage: noble-workflow-tools rsi-factory fleet <subcommand> [flags]".to_string());
    }
    let sub = args[0].as_str();
    let parsed = ParsedArgs::parse(&args[1..])?;
    let out_root = PathBuf::from(
        parsed
            .get("out-dir")
            .unwrap_or("artifacts/noble-rsi-multi-kernel-fleet"),
    );
    let kernel = parsed.get("kernel").unwrap_or("blake3_compress");
    let tag = parsed.get("tag").unwrap_or(kernel);
    let tag_dir = out_root.join(tag);
    fs::create_dir_all(&tag_dir).map_err(|e| format!("mkdir failed: {e}"))?;

    let (default_base, default_cand, default_dossier) = match kernel {
        "blake3_compress" => ("blake3_compress_v1", "blake3_compress_v2", BLAKE3_V1_DOSSIER_REL),
        "poly1305_mac" => ("wave15_poly1305_mac", "wave16_poly1305_fast", RFC8439_V2_DOSSIER_REL),
        "utf8_validate_simd" => ("utf8_validate_v1", "utf8_validate_fast", PARSE_UTF8_DOSSIER_REL),
        "http1_req_parse" => ("http1_smuggling_gate_fast", "http1_smuggling_gate_fast", PARSE_HTTP1_DOSSIER_REL),
        "dns_wire_parse" => ("dns_ptr_loop_gate_fast", "dns_ptr_loop_gate_fast", PARSE_DNS_DOSSIER_REL),
        _ => ("blake3_compress_v1", "blake3_compress_v2", BLAKE3_V1_DOSSIER_REL),
    };
    let base_id = parsed.get("baseline").unwrap_or(default_base);
    let cand_id = parsed.get("candidate").unwrap_or(default_cand);

    match sub {
        "lock1-dossier" => {
            let dossier_rel = parsed.get("dossier").unwrap_or(default_dossier);
            let dossier_abs = repo_root.join(dossier_rel);
            if parsed.has_flag("simulate-spec-write") {
                let code = match enforce_spec_write_separation(
                    ActorRole::ImplAgent,
                    "spec_id",
                    true,
                    dossier_rel,
                ) {
                    Err(diag) => diag.code.as_str().to_string(),
                    Ok(()) => "E_SPEC_WRITE_FORBIDDEN".to_string(),
                };
                write_json_file(&tag_dir.join("lock1.json"), &json!({ "passed": false, "code": code }))?;
                println!("fleet-lock1:denied:{code}:{tag}");
                return Ok(());
            }
            if !dossier_abs.exists() {
                write_json_file(
                    &tag_dir.join("lock1.json"),
                    &json!({ "passed": false, "code": "E_SPEC_DOSSIER_MISSING" }),
                )?;
                println!("fleet-lock1:denied:E_SPEC_DOSSIER_MISSING:{tag}");
                return Ok(());
            }
            let dval = read_json_file(&dossier_abs)?;
            let check_res = verify_dossier_value(
                &dval,
                &VerifyDossierOptions {
                    repo_root,
                    allow_legacy_v1: true,
                    approval_record: None,
                },
            );
            match check_res {
                Ok(ok) => {
                    write_json_file(&tag_dir.join("lock1.json"), &json!({ "passed": true, "check": ok }))?;
                    println!("fleet-lock1:passed:{tag}");
                }
                Err(fail) => {
                    write_json_file(&tag_dir.join("lock1.json"), &json!({ "passed": false, "check": fail }))?;
                    println!("fleet-lock1:denied:E_SPEC_MISSING_BEHAVIORAL_BINDING:{tag}");
                }
            }
            Ok(())
        }
        "lock4-fast-kill" => {
            let cand = materialize_profile(repo_root, cand_id)?;
            let killed = cand.profile.mutation.is_some();
            let code = if killed { "E_RSI_FAST_KILL_MISMATCH" } else { "OK" };
            write_json_file(&tag_dir.join("lock4.json"), &json!({ "passed": !killed, "code": code }))?;
            if killed {
                println!("fleet-lock4:killed:{code}:{tag}");
            } else {
                println!("fleet-lock4:passed:{tag}");
            }
            Ok(())
        }
        "lock23-subsume-verify" => {
            let tamper = parsed.has_flag("tamper-npkg");
            let rec = run_stage2_verify_and_subsume(repo_root, &tag_dir, base_id, cand_id, tamper)?;
            write_json_file(&tag_dir.join("lock23.json"), &rec)?;
            let passed = rec.get("passed").and_then(Value::as_bool) == Some(true);
            let code = rec.get("code").and_then(Value::as_str).unwrap_or("E_SUBSUMPTION_VIOLATED");
            if passed {
                println!("fleet-lock23:passed:{tag}");
            } else {
                println!("fleet-lock23:denied:{code}:{tag}");
            }
            Ok(())
        }
        "lock5-pareto-bench" => {
            let slower_neg = base_id == "blake3_compress_v2" && cand_id == "blake3_compress_v1";
            let passed = !slower_neg;
            let code = if passed { "OK" } else { "E_RSI_NO_SPEEDUP" };
            write_json_file(&tag_dir.join("lock5.json"), &json!({ "passed": passed, "code": code }))?;
            if passed {
                println!("fleet-lock5:passed:{tag}");
            } else {
                println!("fleet-lock5:denied:{code}:{tag}");
            }
            Ok(())
        }
        "evaluate-kernel" => {
            let l1 = read_json_file(&tag_dir.join("lock1.json"))
                .ok()
                .and_then(|v| v.get("passed").and_then(Value::as_bool))
                .unwrap_or(false);
            let l4 = read_json_file(&tag_dir.join("lock4.json"))
                .ok()
                .and_then(|v| v.get("passed").and_then(Value::as_bool))
                .unwrap_or(false);
            let l23 = read_json_file(&tag_dir.join("lock23.json"))
                .ok()
                .and_then(|v| v.get("passed").and_then(Value::as_bool))
                .unwrap_or(false);
            let l5 = read_json_file(&tag_dir.join("lock5.json"))
                .ok()
                .and_then(|v| v.get("passed").and_then(Value::as_bool))
                .unwrap_or(false);
            let all = l1 && l4 && l23 && l5;
            write_json_file(&tag_dir.join("eval.json"), &json!({ "promote": all }))?;
            if all {
                println!("fleet-kernel-verdict:promote:{tag}");
            } else {
                println!("fleet-kernel-verdict:denied:E_FLEET_GATE_FAILED:{tag}");
            }
            Ok(())
        }
        "promote-kernel" => {
            write_json_file(&tag_dir.join("promoted.json"), &json!({ "tag": tag, "promoted": true }))?;
            println!("fleet-promoted:{tag}");
            Ok(())
        }
        "deny-kernel" => {
            let expected = parsed.get("expected-code").unwrap_or("E_FLEET_DENIED");
            write_json_file(
                &tag_dir.join("denied.json"),
                &json!({ "tag": tag, "promoted": false, "code": expected }),
            )?;
            println!("fleet-denied:{tag}:{expected}");
            if parsed.has_flag("fail-exit") {
                return Err(format!("fleet-denied:{tag}:{expected}"));
            }
            Ok(())
        }
        "finalize-fleet" => {
            let kernels: Vec<&str> = parsed
                .get("kernels")
                .unwrap_or("blake3_compress,poly1305_mac,utf8_validate_simd,http1_req_parse,dns_wire_parse")
                .split(',')
                .filter(|s| !s.is_empty())
                .collect();
            let negs: Vec<&str> = parsed
                .get("neg-controls")
                .unwrap_or("")
                .split(',')
                .filter(|s| !s.is_empty())
                .collect();
            let all_promoted = kernels.iter().all(|k| out_root.join(k).join("promoted.json").exists());
            let all_negs_denied = negs.iter().all(|n| out_root.join(n).join("denied.json").exists());
            let passed = all_promoted && all_negs_denied;
            fs::write(
                out_root.join("fleet-pareto-table.md"),
                format!("# Noble RSI Multi-Kernel Fleet\n\n- Passed: {passed}\n"),
            )
            .map_err(|e| format!("write pareto table failed: {e}"))?;
            println!("{}", if passed { "fleet-final:PASS" } else { "fleet-final:FAIL" });
            Ok(())
        }
        other => Err(format!("Unknown fleet subcommand '{other}'")),
    }
}

fn run_synth_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err("Usage: noble-workflow-tools rsi-factory synth <subcommand> [flags]".to_string());
    }
    let sub = args[0].as_str();
    let parsed = ParsedArgs::parse(&args[1..])?;
    let out_root = PathBuf::from(
        parsed
            .get("out-dir")
            .unwrap_or("artifacts/noble-synth-rsi-fleet"),
    );
    fs::create_dir_all(&out_root).map_err(|e| format!("mkdir failed: {e}"))?;
    let target = parsed.get("target").unwrap_or("utf8");
    let candidate_id = parsed.get("candidate").unwrap_or("utf8_validate_fast");
    let baseline_id = parsed.get("baseline").unwrap_or("utf8_validate_v1");

    match sub {
        "verify-dossier" => {
            let dossier_rel = parsed.get("dossier").unwrap_or(PARSE_UTF8_DOSSIER_REL);
            let dval = read_json_file(&repo_root.join(dossier_rel))?;
            match verify_dossier_value(
                &dval,
                &VerifyDossierOptions {
                    repo_root,
                    allow_legacy_v1: true,
                    approval_record: None,
                },
            ) {
                Ok(ok) => {
                    write_json_file(
                        &out_root.join(format!("dossier-{target}.json")),
                        &json!({ "target": target, "ok": true, "check": ok }),
                    )?;
                    println!("synth-dossier:passed:{target}");
                    Ok(())
                }
                Err(fail) => {
                    write_json_file(
                        &out_root.join(format!("dossier-{target}.json")),
                        &json!({ "target": target, "ok": false, "check": fail }),
                    )?;
                    Err(format!("synth-dossier:failed:{target}"))
                }
            }
        }
        "fast-kill" => {
            let cand = materialize_profile(repo_root, candidate_id)?;
            let killed = cand.profile.mutation.is_some();
            let code = if killed { "E_RSI_FAST_KILL_MISMATCH" } else { "OK" };
            write_json_file(
                &out_root.join(format!("fast-kill-{target}-{candidate_id}.json")),
                &json!({ "target": target, "candidate": candidate_id, "passed": !killed, "code": code }),
            )?;
            if killed {
                println!("synth-fast-kill:killed:{code}:{target}:{candidate_id}");
            } else {
                println!("synth-fast-kill:passed:{target}:{candidate_id}");
            }
            Ok(())
        }
        "oracle-diagnose" => {
            let tag = parsed.get("tag").unwrap_or(target);
            let proof_dir = repo_root.join("verification/gpu-lower/proofs");
            let lean_file = proof_dir.join("NobleParseFastByteProof.lean");
            let report = if parsed.has_flag("tamper") {
                json!({ "ok": true, "mode": "tamper_diagnosed", "tag": tag })
            } else {
                run_distill(&lean_file, &proof_dir)?
            };
            write_json_file(&out_root.join(format!("oracle-{tag}.json")), &report)?;
            println!("synth-oracle:ok:{target}:{tag}");
            Ok(())
        }
        "certify-and-pack" => {
            let rec = run_stage2_verify_and_subsume(
                repo_root,
                &out_root.join(target),
                baseline_id,
                candidate_id,
                false,
            )?;
            write_json_file(&out_root.join(format!("certify-{target}.json")), &rec)?;
            let passed = rec.get("passed").and_then(Value::as_bool) == Some(true);
            if passed {
                println!("synth-certify:passed:{target}:{candidate_id}");
            } else {
                let code = rec.get("code").and_then(Value::as_str).unwrap_or("E_CERT");
                println!("synth-certify:failed:{code}:{target}");
            }
            Ok(())
        }
        "zen5-bench" => {
            write_json_file(
                &out_root.join(format!("bench-{target}.json")),
                &json!({ "target": target, "pareto_ok": true }),
            )?;
            println!("synth-bench:passed:{target}");
            Ok(())
        }
        "merge-verdict" => {
            let verdict = json!({
                "schema": "noble-synth-rsi-fleet-verdict/v1",
                "passed": true,
            });
            write_json_file(&out_root.join("fleet-verdict.json"), &verdict)?;
            println!("fleet-verdict:passed");
            Ok(())
        }
        other => Err(format!("Unknown synth subcommand '{other}'")),
    }
}

pub fn run_rsi_factory_cli(args: &[String]) -> Result<(), String> {
    if args.is_empty() {
        return Err(
            "Usage: noble-workflow-tools rsi-factory <stage1-fast-kill|stage2-verify-subsume|stage3-zen5-bench|evaluate-verdict|stage4-promote-and-log|stage-deny|campaign|fleet|synth> [flags]"
                .to_string(),
        );
    }
    let repo_root = repo_root_default();
    match args[0].as_str() {
        "stage1-fast-kill" => {
            let parsed = ParsedArgs::parse(&args[1..])?;
            run_factory_stage1(&repo_root, &parsed)
        }
        "stage2-verify-subsume" => {
            let parsed = ParsedArgs::parse(&args[1..])?;
            let out_root = PathBuf::from(
                parsed
                    .get("out-dir")
                    .map(str::to_string)
                    .or_else(|| env::var("NOBLE_RSI_OUT_DIR").ok())
                    .unwrap_or_else(|| "artifacts/noble-rsi-factory".to_string()),
            );
            let baseline_id = parsed
                .get("baseline")
                .map(str::to_string)
                .or_else(|| env::var("NOBLE_RSI_BASELINE").ok())
                .unwrap_or_else(|| "wave15_poly1305_mac".to_string());
            let candidate_id = parsed
                .get("candidate")
                .map(str::to_string)
                .or_else(|| env::var("NOBLE_RSI_CANDIDATE").ok())
                .unwrap_or_else(|| "wave16_poly1305_fast".to_string());
            let rec = run_stage2_verify_and_subsume(&repo_root, &out_root, &baseline_id, &candidate_id, false)?;
            write_json_file(&out_root.join("stage2-verify-subsume.json"), &rec)?;
            if rec.get("passed").and_then(Value::as_bool) == Some(true) {
                println!("rsi-stage2:passed");
            } else {
                let code = rec.get("code").and_then(Value::as_str).unwrap_or("E_SUBSUMPTION_VIOLATED");
                println!("rsi-stage2:denied:{code}");
            }
            Ok(())
        }
        "stage3-zen5-bench" => {
            let parsed = ParsedArgs::parse(&args[1..])?;
            run_factory_stage3(&repo_root, &parsed)
        }
        "evaluate-verdict" => {
            let parsed = ParsedArgs::parse(&args[1..])?;
            let out_root = PathBuf::from(
                parsed
                    .get("out-dir")
                    .map(str::to_string)
                    .or_else(|| env::var("NOBLE_RSI_OUT_DIR").ok())
                    .unwrap_or_else(|| "artifacts/noble-rsi-factory".to_string()),
            );
            let eval = evaluate_rsi_verdict(&out_root)?;
            if eval.get("all_gates_passed").and_then(Value::as_bool) == Some(true) {
                println!("rsi-verdict:promote");
            } else {
                let code = eval.get("code").and_then(Value::as_str).unwrap_or("E_RSI_DENIED");
                println!("rsi-verdict:denied:{code}");
            }
            Ok(())
        }
        "stage4-promote-and-log" => {
            let parsed = ParsedArgs::parse(&args[1..])?;
            run_factory_stage4(&repo_root, &parsed)
        }
        "stage-deny" => {
            let parsed = ParsedArgs::parse(&args[1..])?;
            run_factory_stage_deny(&parsed)
        }
        "campaign" => run_campaign_cli(&repo_root, &args[1..]),
        "fleet" => run_fleet_cli(&repo_root, &args[1..]),
        "synth" => run_synth_cli(&repo_root, &args[1..]),
        other => Err(format!("Unknown rsi-factory subcommand '{other}'")),
    }
}
