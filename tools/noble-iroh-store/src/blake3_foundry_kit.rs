#![forbid(unsafe_code)]
//! Real Production BLAKE3 x86-64 AVX2 (473 B) & AVX-512 EVEX (427 B) Code-Bound Foundry Proof Kit.
//!
//! Bridges `verification/gpu-lower/proofs/NobleBlake3NpkgV3Contract.lean` and
//! `tools/noble-spec-dossier/standards/blake3.standard.json` directly into
//! [`crate::foundry_daemon::run_live_autonomous_foundry_cycle`]:
//! - Compiles (or reuses content-hash-validated `.olean`s in an ephemeral temp cache) the real
//!   16-module Lean 4.35 BLAKE3 proof closure (`NobleStandardsSpecLib` + `NobleBlake3FastByteProof`
//!   + `NobleBlake3NpkgV3Contract`).
//! - Checkpoints the consumer base environment at `NobleBlake3NpkgV3Contract.Blake3Op1RefinesStd`.
//! - Derives consumer `meaning_closure_blake3` pins strictly from neutral consumer placeholder
//!   spec builds (`def ... := []`), NEVER from the candidate proofs being admitted.
//! - Exports the real V1 (473 B AVX2, 468 steps) and Fast (427 B AVX-512 EVEX, 370 steps) `.nld1`
//!   deltas for live `#![no_std]` `NoStdLeanKernel` CIC replay, 4 KiB Bao streaming, 7-attack
//!   adversarial rejection, Pareto W^X hot-swap, and hash-chained audit logging.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::NpkgCoreIsaProfile;
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_ext::encode_delta_from_text_export;

use crate::foundry_daemon::{
    FoundryCandidateProof, FoundryDaemonError, FoundryDaemonErrorKind, FoundryProofKit,
};

pub const BLAKE3_BASE_SPEC_PRED: &str = "NobleBlake3NpkgV3Contract.Blake3Op1RefinesStd";
pub const BLAKE3_V1_ROOT: &str = "NobleBlake3NpkgV3Contract.blake3_v1_avx2_op1_refines_std";
pub const BLAKE3_V1_CODE_DEF: &str = "NobleBlake3FastByteProof.blake3CompressV1Chunks";
pub const BLAKE3_FAST_ROOT: &str = "NobleBlake3NpkgV3Contract.blake3_fast_evex_op1_refines_std";
pub const BLAKE3_FAST_CODE_DEF: &str = "NobleBlake3FastByteProof.blake3CompressFastChunks";
pub const BLAKE3_TRAMPOLINE_PARENT_ROOT: &str =
    "NobleStoreDagCompositionProof.blake3TrampolineParentBytes_len";
pub const BLAKE3_TRAMPOLINE_PARENT_CODE_DEF: &str =
    "NobleStoreDagCompositionProof.blake3TrampolineParentBytes";

/// Exact 473-byte x86-64 AVX2 BLAKE3 7-round compression kernel (`blake3CompressV1Chunks`).
pub const BLAKE3_V1_AVX2_BYTES: [u8; 473] = [
    0x48, 0x83, 0xfa, 0x01, 0x74, 0x0a, 0x48, 0x83, 0xfa, 0x02, 0x0f, 0x85, 0xc1, 0x01, 0x00, 0x00,
    0xc5, 0x7a, 0x6f, 0x07, 0xc5, 0x7a, 0x6f, 0x4f, 0x10, 0xc5, 0x79, 0x7f, 0xc0, 0xc5, 0x79, 0x7f,
    0xc9, 0x48, 0xb8, 0x67, 0xe6, 0x09, 0x6a, 0x85, 0xae, 0x67, 0xbb, 0xc4, 0xe1, 0xf9, 0x6e, 0xd0,
    0x48, 0xb8, 0x72, 0xf3, 0x6e, 0x3c, 0x3a, 0xf5, 0x4f, 0xa5, 0xc4, 0x61, 0xf9, 0x6e, 0xd0, 0xc4,
    0xc1, 0x69, 0x6c, 0xd2, 0xc5, 0xfa, 0x6f, 0x5f, 0x20, 0xc5, 0x7a, 0x6f, 0x16, 0xc5, 0x7a, 0x6f,
    0x5e, 0x10, 0xc5, 0x7a, 0x6f, 0x66, 0x20, 0xc5, 0x7a, 0x6f, 0x6e, 0x30, 0xc4, 0xc1, 0x28, 0xc6,
    0xe3, 0x88, 0xc4, 0xc1, 0x28, 0xc6, 0xeb, 0xdd, 0xc4, 0xc1, 0x18, 0xc6, 0xf5, 0x88, 0xc4, 0xc1,
    0x18, 0xc6, 0xfd, 0xdd, 0xb8, 0x07, 0x00, 0x00, 0x00, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xf9, 0xfe,
    0xc4, 0xc5, 0xe1, 0xef, 0xd8, 0xc5, 0xa9, 0x72, 0xd3, 0x10, 0xc5, 0xe1, 0x72, 0xf3, 0x10, 0xc5,
    0xa9, 0xeb, 0xdb, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xa9, 0x72, 0xd1, 0x0c,
    0xc5, 0xf1, 0x72, 0xf1, 0x14, 0xc5, 0xa9, 0xeb, 0xc9, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xf9, 0xfe,
    0xc5, 0xc5, 0xe1, 0xef, 0xd8, 0xc5, 0xa9, 0x72, 0xd3, 0x08, 0xc5, 0xe1, 0x72, 0xf3, 0x18, 0xc5,
    0xa9, 0xeb, 0xdb, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xa9, 0x72, 0xd1, 0x07,
    0xc5, 0xf1, 0x72, 0xf1, 0x19, 0xc5, 0xa9, 0xeb, 0xc9, 0xc5, 0xf9, 0x70, 0xc9, 0x39, 0xc5, 0xf9,
    0x70, 0xd2, 0x4e, 0xc5, 0xf9, 0x70, 0xdb, 0x93, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xf9, 0xfe, 0xc6,
    0xc5, 0xe1, 0xef, 0xd8, 0xc5, 0xa9, 0x72, 0xd3, 0x10, 0xc5, 0xe1, 0x72, 0xf3, 0x10, 0xc5, 0xa9,
    0xeb, 0xdb, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xa9, 0x72, 0xd1, 0x0c, 0xc5,
    0xf1, 0x72, 0xf1, 0x14, 0xc5, 0xa9, 0xeb, 0xc9, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xf9, 0xfe, 0xc7,
    0xc5, 0xe1, 0xef, 0xd8, 0xc5, 0xa9, 0x72, 0xd3, 0x08, 0xc5, 0xe1, 0x72, 0xf3, 0x18, 0xc5, 0xa9,
    0xeb, 0xdb, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xa9, 0x72, 0xd1, 0x07, 0xc5,
    0xf1, 0x72, 0xf1, 0x19, 0xc5, 0xa9, 0xeb, 0xc9, 0xc5, 0xf9, 0x70, 0xc9, 0x93, 0xc5, 0xf9, 0x70,
    0xd2, 0x4e, 0xc5, 0xf9, 0x70, 0xdb, 0x39, 0xc5, 0x58, 0xc6, 0xd5, 0xd9, 0xc5, 0x48, 0xc6, 0xdf,
    0x69, 0xc5, 0x58, 0xc6, 0xe5, 0x83, 0xc4, 0xc1, 0x79, 0x70, 0xe2, 0x78, 0xc4, 0x41, 0x18, 0xc6,
    0xd3, 0x84, 0xc4, 0x41, 0x18, 0xc6, 0xe3, 0xde, 0xc4, 0xc1, 0x79, 0x70, 0xea, 0xd8, 0xc5, 0x18,
    0xc6, 0xd7, 0xc8, 0xc5, 0x98, 0xc6, 0xfe, 0x37, 0xc5, 0x79, 0x7f, 0xd6, 0x83, 0xe8, 0x01, 0x0f,
    0x85, 0xe4, 0xfe, 0xff, 0xff, 0xc5, 0xf9, 0xef, 0xc2, 0xc5, 0xf1, 0xef, 0xcb, 0xc5, 0xfa, 0x7f,
    0x46, 0x40, 0xc5, 0xfa, 0x7f, 0x4e, 0x50, 0x48, 0x83, 0xfa, 0x01, 0x75, 0x1b, 0xc5, 0xb9, 0xef,
    0xd2, 0xc5, 0xb1, 0xef, 0xdb, 0xc5, 0xfa, 0x7f, 0x56, 0x60, 0xc5, 0xfa, 0x7f, 0x5e, 0x70, 0xc5,
    0xf8, 0x77, 0xb8, 0x40, 0x00, 0x00, 0x00, 0xc3, 0xc5, 0xf8, 0x77, 0xb8, 0x20, 0x00, 0x00, 0x00,
    0xc3, 0x48, 0xc7, 0xc0, 0xd4, 0xff, 0xff, 0xff, 0xc3,
];

/// Exact 427-byte x86-64 AVX-512 EVEX BLAKE3 7-round compression kernel (`blake3CompressFastChunks`).
pub const BLAKE3_FAST_EVEX_BYTES: [u8; 427] = [
    0x48, 0x83, 0xfa, 0x01, 0x74, 0x0a, 0x48, 0x83, 0xfa, 0x02, 0x0f, 0x85, 0x93, 0x01, 0x00, 0x00,
    0xc5, 0x7a, 0x6f, 0x07, 0xc5, 0x7a, 0x6f, 0x4f, 0x10, 0xc5, 0x79, 0x7f, 0xc0, 0xc5, 0x79, 0x7f,
    0xc9, 0x48, 0xb8, 0x67, 0xe6, 0x09, 0x6a, 0x85, 0xae, 0x67, 0xbb, 0xc4, 0xe1, 0xf9, 0x6e, 0xd0,
    0x48, 0xb8, 0x72, 0xf3, 0x6e, 0x3c, 0x3a, 0xf5, 0x4f, 0xa5, 0xc4, 0x61, 0xf9, 0x6e, 0xd0, 0xc4,
    0xc1, 0x69, 0x6c, 0xd2, 0xc5, 0xfa, 0x6f, 0x5f, 0x20, 0xc5, 0x7a, 0x6f, 0x16, 0xc5, 0x7a, 0x6f,
    0x5e, 0x10, 0xc5, 0x7a, 0x6f, 0x66, 0x20, 0xc5, 0x7a, 0x6f, 0x6e, 0x30, 0xc4, 0xc1, 0x28, 0xc6,
    0xe3, 0x88, 0xc4, 0xc1, 0x28, 0xc6, 0xeb, 0xdd, 0xc4, 0xc1, 0x18, 0xc6, 0xf5, 0x88, 0xc4, 0xc1,
    0x18, 0xc6, 0xfd, 0xdd, 0xb8, 0x07, 0x00, 0x00, 0x00, 0xc5, 0xf9, 0xfe, 0xc4, 0xc5, 0xf9, 0xfe,
    0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0x62, 0xf1, 0x65, 0x08, 0x72, 0xc3, 0x10, 0xc5, 0xe9, 0xfe, 0xd3,
    0xc5, 0xf1, 0xef, 0xca, 0xc5, 0xf9, 0xfe, 0xc5, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc1, 0x0c, 0xc5,
    0xf9, 0xfe, 0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0x62, 0xf1, 0x65, 0x08, 0x72, 0xc3, 0x08, 0xc5, 0xf9,
    0x70, 0xc0, 0x93, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf9, 0x70, 0xdb, 0x4e, 0xc5, 0xf1, 0xef, 0xca,
    0xc5, 0xf9, 0x70, 0xd2, 0x39, 0xc5, 0x58, 0xc6, 0xd5, 0xd9, 0xc5, 0x58, 0xc6, 0xe5, 0x83, 0xc5,
    0x79, 0x70, 0xee, 0x93, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc1, 0x07, 0xc5, 0x91, 0xfe, 0xc0, 0xc5,
    0x79, 0x70, 0xf7, 0x93, 0xc5, 0xf9, 0xfe, 0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0x62, 0xf1, 0x65, 0x08,
    0x72, 0xc3, 0x10, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0x48, 0xc6, 0xdf, 0x69, 0xc4, 0xc1, 0x79, 0x70,
    0xe2, 0x78, 0xc5, 0xf1, 0xef, 0xca, 0xc5, 0x89, 0xfe, 0xc0, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc1,
    0x0c, 0xc4, 0x41, 0x18, 0xc6, 0xd3, 0x84, 0xc4, 0x41, 0x18, 0xc6, 0xe3, 0xde, 0xc5, 0xf9, 0xfe,
    0xc1, 0xc5, 0xe1, 0xef, 0xd8, 0x62, 0xf1, 0x65, 0x08, 0x72, 0xc3, 0x08, 0xc4, 0xc1, 0x79, 0x70,
    0xea, 0xd8, 0xc5, 0xf9, 0x70, 0xc0, 0x39, 0xc5, 0x18, 0xc6, 0xd7, 0xc8, 0xc5, 0x98, 0xc6, 0xfe,
    0x37, 0xc5, 0xe9, 0xfe, 0xd3, 0xc5, 0xf9, 0x70, 0xdb, 0x4e, 0xc5, 0x79, 0x7f, 0xd6, 0xc5, 0xf1,
    0xef, 0xca, 0xc5, 0xf9, 0x70, 0xd2, 0x93, 0x62, 0xf1, 0x75, 0x08, 0x72, 0xc1, 0x07, 0x83, 0xe8,
    0x01, 0x0f, 0x85, 0x12, 0xff, 0xff, 0xff, 0xc5, 0xf9, 0xef, 0xc2, 0xc5, 0xf1, 0xef, 0xcb, 0xc5,
    0xfa, 0x7f, 0x46, 0x40, 0xc5, 0xfa, 0x7f, 0x4e, 0x50, 0x48, 0x83, 0xfa, 0x01, 0x75, 0x1b, 0xc5,
    0xb9, 0xef, 0xd2, 0xc5, 0xb1, 0xef, 0xdb, 0xc5, 0xfa, 0x7f, 0x56, 0x60, 0xc5, 0xfa, 0x7f, 0x5e,
    0x70, 0xc5, 0xf8, 0x77, 0xb8, 0x40, 0x00, 0x00, 0x00, 0xc3, 0xc5, 0xf8, 0x77, 0xb8, 0x20, 0x00,
    0x00, 0x00, 0xc3, 0x48, 0xc7, 0xc0, 0xd4, 0xff, 0xff, 0xff, 0xc3,
];

const BLAKE3_LEAN_MODULES: &[&str] = &[
    "NobleMemSem",
    "X86_64MemSem",
    "X86_64LoopInv",
    "X86_64Avx2Sem",
    "X86_64Fnv1aSem",
    "X86_64MemEqSem",
    "X86_64CksumSem",
    "X86_64RespIndexSem",
    "X86_64CallLinkSem",
    "X86_64StoreWorldSem",
    "X86_64RegAllocSem",
    "X86_64RegAllocLinkedSem",
    "X86_64RegAllocSuperoptSem",
    "NobleBlake3FastByteProof",
    "NobleStandardsSpecLib",
    "NobleBlake3NpkgV3Contract",
    "NobleStoreDagCompositionProof",
];

fn lean_bin(tool: &str) -> PathBuf {
    for var in ["NOBLE_TOOLCHAIN_DIR", "NOBLE_LEAN_BIN_DIR"] {
        if let Ok(dir) = std::env::var(var) {
            let p = PathBuf::from(dir.trim()).join(tool);
            if p.is_file() {
                return p;
            }
        }
    }
    PathBuf::from(tool)
}

fn err_spec(msg: impl Into<String>) -> FoundryDaemonError {
    FoundryDaemonError::new(FoundryDaemonErrorKind::SpecInvalid, msg)
}

fn ensure_blake3_oleans_cached(proofs_dir: &Path) -> Result<PathBuf, FoundryDaemonError> {
    let mut h = blake3::Hasher::new();
    h.update(b"noble-blake3-foundry-olean-cache/v1\0");
    for m in BLAKE3_LEAN_MODULES {
        let src = proofs_dir.join(format!("{m}.lean"));
        let raw = fs::read(&src).map_err(|e| err_spec(format!("read `{}`: {e}", src.display())))?;
        h.update(m.as_bytes());
        h.update(&[0u8]);
        h.update(&raw);
    }
    let key = &h.finalize().to_hex()[..16];
    let cache_dir = std::env::temp_dir().join(format!("noble-blake3-foundry-oleans-{key}"));
    fs::create_dir_all(&cache_dir)
        .map_err(|e| err_spec(format!("mkdir `{}`: {e}", cache_dir.display())))?;

    let lean = lean_bin("lean");
    for m in BLAKE3_LEAN_MODULES {
        let olean = cache_dir.join(format!("{m}.olean"));
        if olean.is_file() {
            continue;
        }
        let src = proofs_dir.join(format!("{m}.lean"));
        let out = Command::new(&lean)
            .env("LEAN_PATH", &cache_dir)
            .arg("-R")
            .arg(proofs_dir)
            .arg("-o")
            .arg(&olean)
            .arg(&src)
            .output()
            .map_err(|e| err_spec(format!("spawn lean for `{m}`: {e}")))?;
        if !out.status.success() {
            return Err(err_spec(format!(
                "Lean 4.35 compile failed for `{m}`: {}",
                String::from_utf8_lossy(&out.stderr).trim()
            )));
        }
    }
    Ok(cache_dir)
}

fn run_leanexport(lean_path: &Path, module: &str, roots: &[&str]) -> Result<Vec<u8>, FoundryDaemonError> {
    let mut cmd = Command::new(lean_bin("leanexport"));
    cmd.env("LEAN_PATH", lean_path).arg(module).arg("--");
    for r in roots {
        cmd.arg(r);
    }
    let out = cmd
        .output()
        .map_err(|e| err_spec(format!("spawn leanexport `{module}`: {e}")))?;
    if !out.status.success() {
        return Err(err_spec(format!(
            "leanexport `{module}` failed: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        )));
    }
    Ok(out.stdout)
}

fn derive_placeholder_meaning_pin(
    checkpoint: &BaseEnvCheckpoint,
    cache_dir: &Path,
    namespace: &str,
    short_def_name: &str,
    full_def_name: &str,
    lean_type: &str,
    extra_anchor: Option<(&str, &str)>,
    layout: ByteListLayout,
    stmt: &OptionBNoStdExprAst,
    limits: KernelCheckLimits,
) -> Result<[u8; 32], FoundryDaemonError> {
    let tag = format!("NobleBlake3Pin_{short_def_name}");
    let anchor_line = extra_anchor
        .map(|(aname, expr)| format!("def {aname} : Prop := {expr}\n"))
        .unwrap_or_default();
    let ph_src = format!(
        "namespace {namespace}\ndef {short_def_name} : {lean_type} := []\n{anchor_line}end {namespace}\n"
    );
    let ph_lean = cache_dir.join(format!("{tag}.lean"));
    let ph_olean = cache_dir.join(format!("{tag}.olean"));
    fs::write(&ph_lean, ph_src)
        .map_err(|e| err_spec(format!("write placeholder `{}`: {e}", ph_lean.display())))?;
    let out = Command::new(lean_bin("lean"))
        .env("LEAN_PATH", cache_dir)
        .arg("-R")
        .arg(cache_dir)
        .arg("-o")
        .arg(&ph_olean)
        .arg(&ph_lean)
        .output()
        .map_err(|e| err_spec(format!("spawn lean for placeholder `{tag}`: {e}")))?;
    if !out.status.success() {
        return Err(err_spec(format!(
            "placeholder Lean compile failed for `{tag}`: {}",
            String::from_utf8_lossy(&out.stderr).trim()
        )));
    }
    let anchor_full = extra_anchor.map(|(aname, _)| format!("{namespace}.{aname}"));
    let mut roots: Vec<&str> = vec![full_def_name];
    if let Some(ref af) = anchor_full {
        roots.push(af.as_str());
    }
    let ph_ndjson = run_leanexport(cache_dir, &tag, &roots)?;
    let ph_text = String::from_utf8(ph_ndjson)
        .map_err(|e| err_spec(format!("placeholder `{tag}` non-UTF8: {e}")))?;
    let ph_nld1 = encode_delta_from_text_export(
        &ph_text,
        checkpoint.base_decl_names(),
        checkpoint.closure_blake3(),
    )
    .map_err(|e| err_spec(format!("encode placeholder NLD1 `{tag}`: {e}")))?;
    derive_delta_meaning_closure_blake3(
        checkpoint,
        &ph_nld1,
        stmt,
        full_def_name,
        layout,
        limits,
    )
    .map_err(|e| err_spec(format!("derive meaning closure `{full_def_name}`: {e}")))
}

/// Owned real BLAKE3 Lean 4.35 proof kit (V1 473 B AVX2 baseline + Fast 427 B AVX-512 EVEX winner
/// + 11 B trampoline parent).
pub struct RealBlake3FoundryKit {
    pub checkpoint: BaseEnvCheckpoint,
    pub limits: KernelCheckLimits,
    pub v1_stmt: OptionBNoStdExprAst,
    pub v1_binding: DeltaCodeBinding,
    pub v1_nld1: Vec<u8>,
    pub fast_stmt: OptionBNoStdExprAst,
    pub fast_binding: DeltaCodeBinding,
    pub fast_nld1: Vec<u8>,
    pub parent_stmt: OptionBNoStdExprAst,
    pub parent_binding: DeltaCodeBinding,
    pub parent_nld1: Vec<u8>,
}

impl RealBlake3FoundryKit {
    /// Build or load cached Lean 4.35 exports for `NobleBlake3NpkgV3Contract` and derive
    /// consumer-owned `meaning_closure_blake3` pins strictly from neutral placeholder defs.
    pub fn build(repo_root: &Path) -> Result<Self, FoundryDaemonError> {
        let proofs_dir = repo_root.join("verification/gpu-lower/proofs");
        let cache_dir = ensure_blake3_oleans_cached(&proofs_dir)?;
        let base_ndjson =
            run_leanexport(&cache_dir, "NobleBlake3NpkgV3Contract", &[BLAKE3_BASE_SPEC_PRED])?;
        let v1_ndjson = run_leanexport(
            &cache_dir,
            "NobleBlake3NpkgV3Contract",
            &[BLAKE3_V1_ROOT, BLAKE3_V1_CODE_DEF],
        )?;
        let fast_ndjson = run_leanexport(
            &cache_dir,
            "NobleBlake3NpkgV3Contract",
            &[BLAKE3_FAST_ROOT, BLAKE3_FAST_CODE_DEF],
        )?;
        let parent_ndjson = run_leanexport(
            &cache_dir,
            "NobleStoreDagCompositionProof",
            &[BLAKE3_TRAMPOLINE_PARENT_ROOT, BLAKE3_TRAMPOLINE_PARENT_CODE_DEF],
        )?;

        let limits = KernelCheckLimits {
            max_steps: 250_000_000,
            max_depth: 512,
            max_expr_nodes: 8_000_000,
            max_decls: 100_000,
        };

        let checkpoint = checkpoint_base_env(
            &base_ndjson,
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &limits,
        )
        .map_err(|e| err_spec(format!("checkpoint Blake3Op1RefinesStd base env: {e}")))?;

        let v1_text =
            String::from_utf8(v1_ndjson).map_err(|e| err_spec(format!("V1 export UTF-8: {e}")))?;
        let fast_text = String::from_utf8(fast_ndjson)
            .map_err(|e| err_spec(format!("Fast export UTF-8: {e}")))?;
        let v1_nld1 = encode_delta_from_text_export(
            &v1_text,
            checkpoint.base_decl_names(),
            checkpoint.closure_blake3(),
        )
        .map_err(|e| err_spec(format!("encode V1 NLD1: {e}")))?;
        let fast_nld1 = encode_delta_from_text_export(
            &fast_text,
            checkpoint.base_decl_names(),
            checkpoint.closure_blake3(),
        )
        .map_err(|e| err_spec(format!("encode Fast NLD1: {e}")))?;
        let parent_text = String::from_utf8(parent_ndjson)
            .map_err(|e| err_spec(format!("Parent export UTF-8: {e}")))?;
        let parent_nld1 = encode_delta_from_text_export(
            &parent_text,
            checkpoint.base_decl_names(),
            checkpoint.closure_blake3(),
        )
        .map_err(|e| err_spec(format!("encode Parent NLD1: {e}")))?;

        let v1_stmt = OptionBNoStdExprAst::app(
            OptionBNoStdExprAst::Const(BLAKE3_BASE_SPEC_PRED.to_string()),
            OptionBNoStdExprAst::Const(BLAKE3_V1_CODE_DEF.to_string()),
        );
        let fast_stmt = OptionBNoStdExprAst::app(
            OptionBNoStdExprAst::Const(BLAKE3_BASE_SPEC_PRED.to_string()),
            OptionBNoStdExprAst::Const(BLAKE3_FAST_CODE_DEF.to_string()),
        );
        let n11 = OptionBNoStdExprAst::NatVal("11".to_string());
        let parent_stmt = OptionBNoStdExprAst::app(
            OptionBNoStdExprAst::app(
                OptionBNoStdExprAst::app(
                    OptionBNoStdExprAst::Const("Eq".to_string()),
                    OptionBNoStdExprAst::Const("Nat".to_string()),
                ),
                OptionBNoStdExprAst::app(
                    OptionBNoStdExprAst::app(
                        OptionBNoStdExprAst::Const("List.length".to_string()),
                        OptionBNoStdExprAst::Const("UInt8".to_string()),
                    ),
                    OptionBNoStdExprAst::Const(BLAKE3_TRAMPOLINE_PARENT_CODE_DEF.to_string()),
                ),
            ),
            OptionBNoStdExprAst::app(
                OptionBNoStdExprAst::app(
                    OptionBNoStdExprAst::app(
                        OptionBNoStdExprAst::Const("OfNat.ofNat".to_string()),
                        OptionBNoStdExprAst::Const("Nat".to_string()),
                    ),
                    n11.clone(),
                ),
                OptionBNoStdExprAst::app(OptionBNoStdExprAst::Const("instOfNatNat".to_string()), n11),
            ),
        );

        let v1_pin = derive_placeholder_meaning_pin(
            &checkpoint,
            &cache_dir,
            "NobleBlake3FastByteProof",
            "blake3CompressV1Chunks",
            BLAKE3_V1_CODE_DEF,
            "List (List UInt8)",
            None,
            ByteListLayout::ChunkedListU8,
            &v1_stmt,
            limits,
        )?;
        let fast_pin = derive_placeholder_meaning_pin(
            &checkpoint,
            &cache_dir,
            "NobleBlake3FastByteProof",
            "blake3CompressFastChunks",
            BLAKE3_FAST_CODE_DEF,
            "List (List UInt8)",
            None,
            ByteListLayout::ChunkedListU8,
            &fast_stmt,
            limits,
        )?;
        let parent_pin = derive_placeholder_meaning_pin(
            &checkpoint,
            &cache_dir,
            "NobleStoreDagCompositionProof",
            "blake3TrampolineParentBytes",
            BLAKE3_TRAMPOLINE_PARENT_CODE_DEF,
            "List UInt8",
            Some(("blake3TrampolineParentAnchor", "blake3TrampolineParentBytes.length = 11")),
            ByteListLayout::FlatU8,
            &parent_stmt,
            limits,
        )?;

        Ok(Self {
            checkpoint,
            limits,
            v1_stmt,
            v1_binding: DeltaCodeBinding {
                code_def: BLAKE3_V1_CODE_DEF.to_string(),
                code_layout: ByteListLayout::ChunkedListU8,
                meaning_closure_blake3: v1_pin,
            },
            v1_nld1,
            fast_stmt,
            fast_binding: DeltaCodeBinding {
                code_def: BLAKE3_FAST_CODE_DEF.to_string(),
                code_layout: ByteListLayout::ChunkedListU8,
                meaning_closure_blake3: fast_pin,
            },
            fast_nld1,
            parent_stmt,
            parent_binding: DeltaCodeBinding {
                code_def: BLAKE3_TRAMPOLINE_PARENT_CODE_DEF.to_string(),
                code_layout: ByteListLayout::FlatU8,
                meaning_closure_blake3: parent_pin,
            },
            parent_nld1,
        })
    }

    /// Borrow as a [`FoundryProofKit`] ordered from V1 baseline (473 B AVX2) to Fast winner
    /// (427 B AVX-512 EVEX).
    pub fn as_foundry_proof_kit(&self) -> FoundryProofKit<'_> {
        FoundryProofKit {
            checkpoint: &self.checkpoint,
            limits: self.limits,
            target_root: BLAKE3_V1_ROOT,
            statement: self.v1_stmt.clone(),
            binding: self.v1_binding.clone(),
            extra_isa_policies: vec![(
                NpkgCoreIsaProfile::X86_64Avx512Vl,
                self.fast_stmt.clone(),
                self.fast_binding.clone(),
            )],
            candidates: vec![
                FoundryCandidateProof {
                    code: &BLAKE3_V1_AVX2_BYTES,
                    nld1: &self.v1_nld1,
                    isa_profile_override: Some(NpkgCoreIsaProfile::X86_64Avx2),
                    target_root_override: Some(BLAKE3_V1_ROOT),
                },
                FoundryCandidateProof {
                    code: &BLAKE3_FAST_EVEX_BYTES,
                    nld1: &self.fast_nld1,
                    isa_profile_override: Some(NpkgCoreIsaProfile::X86_64Avx512Vl),
                    target_root_override: Some(BLAKE3_FAST_ROOT),
                },
            ],
        }
    }
}
