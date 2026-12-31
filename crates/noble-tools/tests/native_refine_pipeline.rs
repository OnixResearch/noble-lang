#![forbid(unsafe_code)]
//! Live non-`#[ignore]` end-to-end integration tests for the automated zero-hand-proof
//! `@pre`/`@post`/`@inv` VC + `NobleNativeRefine` + `NobleRegionBridge` Option B
//! certification pipeline (`noble-verify-core::vcgen_refine_pipeline` +
//! `noble-witness-check certify-native-refine`).
//!
//! Exercises:
//! (a) Positive live Lean 4.35 elaboration importing real `NobleNssaVcGen` +
//!     `NobleNative.Refine.validateBound` + `NobleNative.layoutConstants` +
//!     `NobleRegionBridge.BridgeProgramClass` + `NobleNssaVcGen.AllVCs (vcGen ...)`,
//!     exported via `leanexport` and independently typechecked by `#![no_std]`
//!     `NoStdLeanKernel` (~4,062 transitive declarations, 50 compiled-in Merkle base pins)
//!     on real `fixtures/pilot/mem_fill_annotated.nssa` (47 B x86-64 machine code,
//!     `30 * S + 6` inclusive native instructions, `CERTIFIED_BOUND_COMMITMENT_DOMAIN`),
//!     including live `noble-witness-check certify-native-refine` CLI receipt emission.
//! (b) 6 fail-closed negative controls:
//!     1. 1-bit code-byte tamper (`E_VCGEN_TAMPERED_BYTES`),
//!     2. Tampered `@post` condition (`E_VCGEN_POST_UNPROVED` + Lean 4.35 unprovability),
//!     3. Forged/tighter `ProvenBound` & bound commitment mismatch (`E_VCGEN_BOUND_MISMATCH`),
//!     4. Displaced & duplicate fragment location hints (`E_VCGEN_HINT_DISPLACED`),
//!     5. P0 #1 anti-vacuity regressions: forged vacuous `NobleVcGenRefineWitness` export,
//!        forged `NobleNativeRefineVcObligation := True` export, and tampered/omitted
//!        `pinned_base_decls` (`E_VCGEN_SPEC_MISMATCH`),
//!     6. P0 #2 `--pinned-base-json` CLI pin-override flag rejected fail-closed (`E_CLI_UNKNOWN_ARG`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::pcc_elf::{resolve_default_lean_bin, ToolchainSearchEnv, NOBLE_TOOLCHAIN_DIR_ENV};
use noble_pcc::pqc_lms::encode_hex;
use noble_pcc::release::receipt::compute_proven_bound_commitment;
use noble_ssa_ast::parse_store_world_ssa;
use noble_tools::native_refine_cli::{
    build_composed_ext4_validation_report, certify_native_refine_from_inputs,
    count_decoded_scalar_x86_insns, elaborate_and_export_ext5_behavioral_nld1,
    generate_ext5_behavioral_certificate, synth_closed_form_stack_bound,
    synth_closed_form_step_bound, CalleeClosedFormSummary, Ext5BehavioralCertKind,
    NativeRefineCertifyRequest, BOUND_SYNTHESIS_MODE_CLOSED_FORM_EXT4, COMPOSED_EXT4_REPORT_SCHEMA,
    DEFAULT_BOUND_MAX_S, DEFAULT_MAX_EXPORT_BYTES, DEFAULT_MAX_STACK_BYTES,
    EXT5_BEHAVIORAL_CERT_PLAN_SCHEMA, E_CLI_UNKNOWN_ARG, E_EXT5_BASE_PIN_MISMATCH,
    E_SYNTH_CALLEE_CLOBBER, E_SYNTH_CALL_DEPTH_EXCEEDED, E_SYNTH_FRAME_ALIGNMENT,
    E_SYNTH_NONLINEAR_LOOP, E_SYNTH_STACK_BUDGET_EXCEEDED, E_SYNTH_UNBOUNDED_LOOP,
    E_SYNTH_UNCERTIFIED_CALLEE, NATIVE_REFINE_CERTIFIED_STATUS, NATIVE_REFINE_CLI_RECEIPT_SCHEMA,
    NATIVE_REFINE_STATEMENT_ONLY_STATUS, NOBLE_LEAN_OLEAN_DIR_ENV,
    PINNED_EXT5_SCALAR_CERT_MEANING_BLAKE3,
};
use noble_verify_core::option_b_dag::decode_hex32_strict;
use noble_verify_ext::vcgen_refine_pipeline::{
    compiled_in_vcgen_pinned_base_decls, compute_certified_bound_commitment,
    verify_native_refine_export_nostd, AnnotatedNssaSpec, AnnotatedSpecConfig,
    ConsumerNativeRefineStatement, LinearInsnBound, UntrustedLocationHints,
    CALLEE_SAVED_VALID_MASK, E_VCGEN_BOUND_MISMATCH, E_VCGEN_HINT_DISPLACED,
    E_VCGEN_INV_PRESERVATION_FAILED, E_VCGEN_MEASURE_NON_DECREASING, E_VCGEN_POST_UNPROVED,
    E_VCGEN_SPEC_MISMATCH, E_VCGEN_TAMPERED_BYTES, VCGEN_DEF_ABI_ID, VCGEN_DEF_ARTIFACT_BYTES,
    VCGEN_DEF_BOUND_A, VCGEN_DEF_BOUND_B, VCGEN_DEF_CERTIFIED_BOUND_BLAKE3, VCGEN_DEF_CONTRACT_ID,
    VCGEN_DEF_INV_BLAKE3, VCGEN_DEF_LOOP_MEASURE_BLAKE3, VCGEN_DEF_POST_BLAKE3,
    VCGEN_DEF_POST_SPEC, VCGEN_DEF_SOURCE_PROG, VCGEN_DEF_SPEC_ID, VCGEN_OBLIGATION_CONST,
    VCGEN_OBLIGATION_PREAMBLE_LEAN, VCGEN_REFINE_KERNEL_LIMITS,
    VCGEN_STAGE_KERNEL_CHECKED_VC_DISCHARGE, VCGEN_STAGE_STATIC_PREFLIGHT_ONLY,
};

const MEM_FILL_ANNOTATED_NSSA: &str =
    include_str!("../../../fixtures/pilot/mem_fill_annotated.nssa");

/// Verbatim 47-byte x86-64 machine code for `NoblePilot.MemFill` (`NobleMemFillBytes.lean`).
const MEM_FILL_MACHINE_BYTES: [u8; 47] = [
    0x49, 0x89, 0xf3, 0x49, 0x89, 0xd1, 0x49, 0x89, 0xc8, 0x4d, 0x89, 0xc2, 0x49, 0x81, 0xe2, 0xff,
    0x00, 0x00, 0x00, 0x45, 0x31, 0xc0, 0x4d, 0x39, 0xc8, 0x0f, 0x83, 0x0c, 0x00, 0x00, 0x00, 0x47,
    0x88, 0x14, 0x03, 0x49, 0xff, 0xc0, 0xe9, 0xeb, 0xff, 0xff, 0xff, 0x4c, 0x89, 0xc8, 0xc3,
];

/// Topological waves for compiling `NobleNssaVcGen`'s full 30-module dependency closure
/// into a private `$TMPDIR` cache (NEVER writing `.olean`s into `verification/gpu-lower/proofs/`).
const VCGEN_LEAN_WAVES: &[&[&str]] = &[
    // Base StoreWorld 10 (copied directly from NOBLE_LEAN_OLEAN_DIR / NOBLE_PCC_BASE_OLEANS_DIR when present)
    &["NobleMemSem"],
    &["X86_64MemSem"],
    &["X86_64LoopInv"],
    &["X86_64Avx2Sem", "X86_64Fnv1aSem", "X86_64CksumSem"],
    &["X86_64MemEqSem", "X86_64RespIndexSem"],
    &["X86_64CallLinkSem"],
    &["X86_64StoreWorldSem"],
    // NativeRefine + RegionBridge + VcGen closure (20 modules)
    &["X86_64RegAllocSem"],
    &["X86_64ScalarSuperoptSem", "X86_64RegAllocLinkedSem"],
    &[
        "NobleNativeMachine",
        "NobleBoundedBreakSem",
        "X86_64FlagSafety",
    ],
    &["NobleNativeMemory", "NobleMemFillBytes"],
    &["NobleRegionMachine"],
    &["NobleNativeSym"],
    &["NobleNativeRefine"],
    &["NobleNativeRefineSound", "NobleMemFillSource"],
    &["NobleNativeRefineMem"],
    &["NobleNativeRefinePath"],
    &["NobleNativeRefineWalk"],
    &["NobleNativeSrc"],
    &["NobleMemFillComplete"],
    &["NobleRegionBridge"],
    &["NobleNssaVcGen"],
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);
static VCGEN_OLEAN_DIR: OnceLock<PathBuf> = OnceLock::new();
static POSITIVE_MEM_FILL_NDJSON: OnceLock<Vec<u8>> = OnceLock::new();

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn create(tag: &str) -> Self {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .expect("system clock")
            .as_nanos();
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "noble-vcgen-pipe-{tag}-{}-{nanos}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).expect("create temp dir");
        Self { path: dir }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

fn repo_proofs_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../verification/gpu-lower/proofs")
        .canonicalize()
        .expect("canonicalize verification/gpu-lower/proofs")
}

fn resolve_lean_and_leanexport() -> (PathBuf, PathBuf) {
    let toolchain_dir = std::env::var_os(NOBLE_TOOLCHAIN_DIR_ENV)
        .filter(|v| !v.is_empty())
        .map(|v| v.to_string_lossy().into_owned());
    let path_dirs = std::env::var_os("PATH")
        .map(|v| {
            std::env::split_paths(&v)
                .filter(|d| !d.as_os_str().is_empty())
                .map(|d| d.to_string_lossy().into_owned())
                .collect()
        })
        .unwrap_or_default();
    let lean_bin = PathBuf::from(resolve_default_lean_bin(
        &noble_os_port::StdHostIoPort::new(),
        &ToolchainSearchEnv {
            toolchain_dir,
            path_dirs,
        },
    ));
    let bin_dir = lean_bin
        .parent()
        .expect("lean binary has parent bin directory");
    let leanexport_bin = bin_dir.join("leanexport");
    assert!(
        lean_bin.is_file(),
        "pinned lean binary missing at {}",
        lean_bin.display()
    );
    assert!(
        leanexport_bin.is_file(),
        "pinned leanexport binary missing at {}",
        leanexport_bin.display()
    );
    (lean_bin, leanexport_bin)
}

fn seed_prebuilt_base_oleans(stage_dir: &Path) {
    let mut candidate_dirs: Vec<PathBuf> = Vec::new();
    if let Some(dir) = std::env::var_os("NOBLE_LEAN_OLEAN_DIR").filter(|v| !v.is_empty()) {
        candidate_dirs.push(PathBuf::from(dir));
    }
    if let Some(root) = std::env::var_os("NOBLE_PCC_BASE_OLEANS_DIR").filter(|v| !v.is_empty()) {
        let root_path = PathBuf::from(root);
        if let Ok(entries) = fs::read_dir(&root_path) {
            let mut subdirs: Vec<PathBuf> = entries
                .filter_map(Result::ok)
                .map(|e| e.path())
                .filter(|p| p.is_dir())
                .collect();
            subdirs.sort();
            candidate_dirs.extend(subdirs);
        }
        candidate_dirs.push(root_path);
    }
    for dir in candidate_dirs {
        if let Ok(entries) = fs::read_dir(&dir) {
            for entry in entries.filter_map(Result::ok) {
                let path = entry.path();
                if path.extension().and_then(|e| e.to_str()) == Some("olean") {
                    if let Some(fname) = path.file_name() {
                        let dst = stage_dir.join(fname);
                        if !dst.exists() {
                            let _ = fs::copy(&path, &dst);
                        }
                    }
                }
            }
        }
    }
}

/// Ensures `NobleNssaVcGen.olean` and its transitive base closure are compiled into a
/// content-addressed `$TMPDIR` cache (ZERO `.olean` files ever written to `verification/gpu-lower/proofs/`).
fn ensure_vcgen_olean_dir() -> &'static PathBuf {
    VCGEN_OLEAN_DIR.get_or_init(|| {
        let (lean_bin, _) = resolve_lean_and_leanexport();
        let proofs_dir = repo_proofs_dir();

        let mut h = blake3::Hasher::new();
        h.update(b"noble-vcgen-olean-cache/v1\0");
        h.update(lean_bin.to_string_lossy().as_bytes());
        h.update(&[0u8]);
        for wave in VCGEN_LEAN_WAVES {
            for &m in *wave {
                let p = proofs_dir.join(format!("{m}.lean"));
                let bytes = fs::read(&p)
                    .unwrap_or_else(|e| panic!("read proof source {}: {e}", p.display()));
                h.update(m.as_bytes());
                h.update(&[0u8]);
                h.update(&bytes);
                h.update(&[0u8]);
            }
        }
        let cache_key = encode_hex(h.finalize().as_bytes());
        let cache_dir =
            std::env::temp_dir().join(format!("noble-vcgen-oleans-{}", &cache_key[..16]));
        if cache_dir.join("NobleNssaVcGen.olean").is_file() {
            return cache_dir;
        }

        let stage = TempDirGuard::create("olean-stage");
        seed_prebuilt_base_oleans(stage.path());

        let bin_dir = lean_bin.parent().expect("lean bin dir");
        let existing_path = std::env::var("PATH").unwrap_or_default();
        let merged_path = format!("{}:{existing_path}", bin_dir.display());

        for wave in VCGEN_LEAN_WAVES {
            let to_build: Vec<&str> = wave
                .iter()
                .copied()
                .filter(|m| !stage.path().join(format!("{m}.olean")).is_file())
                .collect();
            if to_build.is_empty() {
                continue;
            }
            std::thread::scope(|scope| {
                let mut handles = Vec::with_capacity(to_build.len());
                for m in to_build {
                    let lean_bin_ref = &lean_bin;
                    let merged_path_ref = &merged_path;
                    let proofs_dir_ref = &proofs_dir;
                    let stage_path = stage.path();
                    handles.push(scope.spawn(move || {
                        let out = Command::new(lean_bin_ref)
                            .env("PATH", merged_path_ref)
                            .env("LEAN_PATH", stage_path)
                            .arg("-R")
                            .arg(proofs_dir_ref)
                            .arg("-o")
                            .arg(stage_path.join(format!("{m}.olean")))
                            .arg(proofs_dir_ref.join(format!("{m}.lean")))
                            .output()
                            .unwrap_or_else(|e| panic!("spawn lean for {m}: {e}"));
                        assert!(
                            out.status.success(),
                            "failed compiling {m}.lean:\nstdout: {}\nstderr: {}",
                            String::from_utf8_lossy(&out.stdout),
                            String::from_utf8_lossy(&out.stderr),
                        );
                    }));
                }
                for handle in handles {
                    handle.join().expect("lean worker thread panicked");
                }
            });
        }

        if fs::rename(stage.path(), &cache_dir).is_err()
            && !cache_dir.join("NobleNssaVcGen.olean").is_file()
        {
            fs::create_dir_all(&cache_dir).expect("create cache_dir");
            for entry in fs::read_dir(stage.path())
                .expect("read stage")
                .filter_map(Result::ok)
            {
                let src = entry.path();
                if let Some(fname) = src.file_name() {
                    let _ = fs::copy(&src, cache_dir.join(fname));
                }
            }
        }
        assert!(
            cache_dir.join("NobleNssaVcGen.olean").is_file(),
            "NobleNssaVcGen.olean missing after stage build"
        );
        cache_dir
    })
}

fn mem_fill_hints_json(bytes: &[u8]) -> String {
    let exec_nssa = AnnotatedNssaSpec::extract_executable_nssa(MEM_FILL_ANNOTATED_NSSA);
    let parsed = parse_store_world_ssa(&exec_nssa).expect("parse mem_fill nssa");
    let text_b3 = encode_hex(blake3::hash(bytes).as_bytes());
    serde_json::json!({
        "schema": "noble-store-world-locations/v2",
        "trust_role": "untrusted_compiler_zero_lean_emission",
        "fn_name": "noble_mem_fill",
        "ssa_blake3": parsed.ssa_blake3(),
        "raw_text_blake3": text_b3,
        "text_bytes": bytes.len(),
        "epilogue_offset": 43,
        "spill_frame_bytes": 0,
        "saved_callee_regs": [],
        "fragment_offsets": [
            { "offset": 0,  "len": 22, "bytes_hex": encode_hex(&bytes[0..22]),  "jump_targets": [] },
            { "offset": 22, "len": 9,  "bytes_hex": encode_hex(&bytes[22..31]), "jump_targets": [43] },
            { "offset": 31, "len": 4,  "bytes_hex": encode_hex(&bytes[31..35]), "jump_targets": [] },
            { "offset": 35, "len": 8,  "bytes_hex": encode_hex(&bytes[35..43]), "jump_targets": [22] },
            { "offset": 43, "len": 4,  "bytes_hex": encode_hex(&bytes[43..47]), "jump_targets": [] }
        ]
    })
    .to_string()
}

fn build_mem_fill_statement(
    nssa: &str,
    bytes: &[u8],
    bound_a: u64,
    bound_b: u64,
) -> ConsumerNativeRefineStatement {
    let exec_nssa = AnnotatedNssaSpec::extract_executable_nssa(nssa);
    let parsed = parse_store_world_ssa(&exec_nssa).expect("parse nssa");
    let auth_ssa = decode_hex32_strict(parsed.ssa_blake3()).expect("decode ssa_blake3");
    let bound = LinearInsnBound::new(bound_a, bound_b, DEFAULT_BOUND_MAX_S).expect("valid bound");
    let spec = AnnotatedNssaSpec::parse_with_config(
        nssa,
        &AnnotatedSpecConfig {
            linear_bound: bound,
            target_abi: "x86_64-sysv",
            max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
            callee_saved_mask: CALLEE_SAVED_VALID_MASK,
            authoritative_ssa_blake3: Some(auth_ssa),
        },
    )
    .expect("parse AnnotatedNssaSpec");
    let hints = UntrustedLocationHints::parse_strict_json(&mem_fill_hints_json(bytes))
        .expect("parse hints");
    ConsumerNativeRefineStatement::build(spec, &hints, bytes).expect("build statement")
}

/// Real Lean 4.35 proof body discharging `NobleNativeRefineVcObligation` for `mem_fill`
/// directly via `NoblePilot.MemFill.validated`, `NoblePilot.MemFill.layout_constants_eq`,
/// `NobleRegionBridge.mem_fill_in_bridge_class`, `NobleNssaVcGen.mem_fill_vcs_hold`, and
/// `NoblePilot.MemFill.probeCall_valid`.
fn real_mem_fill_proof_body(thm_name: &str) -> String {
    format!(
        "theorem {thm_name} :\n\
         \x20 {VCGEN_OBLIGATION_CONST}\n\
         \x20   {VCGEN_DEF_SOURCE_PROG} {VCGEN_DEF_POST_SPEC}\n\
         \x20   {VCGEN_DEF_BOUND_A} {VCGEN_DEF_BOUND_B} {VCGEN_DEF_ARTIFACT_BYTES} := by\n\
         \x20 refine ⟨NoblePilot.MemFill.layout, NoblePilot.MemFill.hints,\n\
         \x20   NobleNssaVcGen.memFillAnnProg, 100000, fun _ => 0,\n\
         \x20   rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩\n\
         \x20 · exact NoblePilot.MemFill.validated\n\
         \x20 · exact congrArg NobleNative.LayoutConstants.insnPerSeg NoblePilot.MemFill.layout_constants_eq\n\
         \x20 · exact congrArg NobleNative.LayoutConstants.insnOverhead NoblePilot.MemFill.layout_constants_eq\n\
         \x20 · exact NobleRegionBridge.mem_fill_in_bridge_class.1\n\
         \x20 · intro regs stk ro out0 a hv hlen\n\
         \x20   have hbase := NobleNssaVcGen.mem_fill_vcs_hold hv hlen (NobleNative.Refine.memOf a)\n\
         \x20   simp only [NobleNssaVcGen.vcGen, NobleNssaVcGen.memFillAnnProg, NobleNssaVcGen.hasLoop,\n\
         \x20     Bool.false_eq_true, ↓reduceIte, NobleNssaVcGen.wpStmt, NobleNssaVcGen.vcStmt,\n\
         \x20     List.nil_append, NobleNssaVcGen.AllVCs, and_true] at hbase ⊢\n\
         \x20   refine ⟨hbase.1, hbase.2.1, ?_⟩\n\
         \x20   intro e mw g hinv\n\
         \x20   obtain ⟨hok, hret, hdone, htail⟩ := hbase.2.2 e mw g hinv\n\
         \x20   exact ⟨hok, hret, fun i hi => (hdone i hi).1, fun i hi => (hdone i hi).2, htail⟩\n\
         \x20 · exact ⟨NoblePilot.MemFill.probeRegs 4#64, fun _ => 0x55,\n\
         \x20     NoblePilot.MemFill.probeRo, NoblePilot.MemFill.probeOut,\n\
         \x20     NoblePilot.MemFill.probeCall_valid, by decide, by decide⟩\n"
    )
}

/// Elaborates a live Lean 4.35 proof in a private `$TMPDIR` directory and exports its full
/// Option B NDJSON DAG via `leanexport`.
fn compile_and_export_lean_module(
    tag: &str,
    full_src: &str,
    lean_paths: &[&Path],
    export_roots: &[&str],
) -> Vec<u8> {
    let (lean_bin, leanexport_bin) = resolve_lean_and_leanexport();
    let bin_dir = lean_bin.parent().expect("lean bin dir");
    let tmp = TempDirGuard::create(tag);
    let mod_name = "LiveVcGenNativeRefineProof";
    let lean_path = tmp.path().join(format!("{mod_name}.lean"));
    let olean_path = tmp.path().join(format!("{mod_name}.olean"));
    fs::write(&lean_path, full_src).expect("write live lean proof");

    let existing_path = std::env::var("PATH").unwrap_or_default();
    let merged_path = format!("{}:{existing_path}", bin_dir.display());
    let mut all_paths: Vec<PathBuf> = vec![tmp.path().to_path_buf()];
    all_paths.extend(lean_paths.iter().map(|p| p.to_path_buf()));
    let joined_lean_path = std::env::join_paths(&all_paths).expect("join LEAN_PATH");

    let lean_out = Command::new(&lean_bin)
        .env("PATH", &merged_path)
        .env("LEAN_PATH", &joined_lean_path)
        .arg("-R")
        .arg(tmp.path())
        .arg("-o")
        .arg(&olean_path)
        .arg(&lean_path)
        .output()
        .expect("spawn pinned lean");
    assert!(
        lean_out.status.success(),
        "pinned lean elaboration failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&lean_out.stdout),
        String::from_utf8_lossy(&lean_out.stderr),
    );

    let mut cmd = Command::new(&leanexport_bin);
    cmd.env("PATH", &merged_path)
        .env("LEAN_PATH", &joined_lean_path)
        .arg(mod_name)
        .arg("--");
    for root in export_roots {
        cmd.arg(root);
    }
    let export_out = cmd.output().expect("spawn pinned leanexport");
    assert!(
        export_out.status.success(),
        "pinned leanexport failed:\nstderr: {}",
        String::from_utf8_lossy(&export_out.stderr),
    );
    assert!(
        !export_out.stdout.is_empty(),
        "leanexport produced empty NDJSON"
    );
    export_out.stdout
}

fn positive_mem_fill_ndjson() -> &'static [u8] {
    POSITIVE_MEM_FILL_NDJSON.get_or_init(|| {
        let olean_dir = ensure_vcgen_olean_dir();
        let stmt =
            build_mem_fill_statement(MEM_FILL_ANNOTATED_NSSA, &MEM_FILL_MACHINE_BYTES, 30, 6);
        let thm_name = stmt.theorem_name();
        let full_src = format!(
            "{VCGEN_OBLIGATION_PREAMBLE_LEAN}\n{}\n{}",
            stmt.lean_statement_source(),
            real_mem_fill_proof_body(thm_name)
        );
        compile_and_export_lean_module(
            "positive-real-vcgen",
            &full_src,
            &[olean_dir.as_path()],
            &[
                thm_name,
                VCGEN_OBLIGATION_CONST,
                VCGEN_DEF_SOURCE_PROG,
                VCGEN_DEF_POST_SPEC,
                VCGEN_DEF_SPEC_ID,
                VCGEN_DEF_CONTRACT_ID,
                VCGEN_DEF_ABI_ID,
                VCGEN_DEF_POST_BLAKE3,
                VCGEN_DEF_INV_BLAKE3,
                VCGEN_DEF_LOOP_MEASURE_BLAKE3,
                VCGEN_DEF_BOUND_A,
                VCGEN_DEF_BOUND_B,
                VCGEN_DEF_CERTIFIED_BOUND_BLAKE3,
                VCGEN_DEF_ARTIFACT_BYTES,
            ],
        )
    })
}

#[test]
fn live_lean435_vcgen_native_refine_positive_and_cli_roundtrip() {
    let stmt = build_mem_fill_statement(MEM_FILL_ANNOTATED_NSSA, &MEM_FILL_MACHINE_BYTES, 30, 6);

    // Cross-check CERTIFIED_BOUND_COMMITMENT_DOMAIN bit-exactness against noble-pcc::release::receipt!
    let core_commit = compute_certified_bound_commitment(
        &stmt.claim_id(),
        &stmt.artifact_blake3(),
        stmt.spec().proven_bound(),
    );
    let pcc_commit = compute_proven_bound_commitment(
        &stmt.claim_id(),
        &stmt.artifact_blake3(),
        stmt.spec().proven_bound(),
    );
    assert_eq!(
        core_commit, pcc_commit,
        "certified_bound_blake3 MUST be bit-exact with noble-pcc"
    );
    assert_eq!(core_commit, stmt.certified_bound_blake3());

    // Live Lean 4.35 elaboration + leanexport against REAL NobleNssaVcGen + NobleNativeRefine + NobleRegionBridge
    let ndjson = positive_mem_fill_ndjson();

    // 1. Direct #![no_std] verification through verify_native_refine_export_nostd (NoStdLeanKernel)
    let receipt = verify_native_refine_export_nostd(
        &stmt,
        ndjson,
        compiled_in_vcgen_pinned_base_decls(),
        &stmt.certified_bound_blake3(),
        &VCGEN_REFINE_KERNEL_LIMITS,
        DEFAULT_MAX_EXPORT_BYTES,
    )
    .expect("real live Lean 4.35 NobleNssaVcGen+Refine+Bridge export MUST pass #![no_std] C1 + NoStdLeanKernel");

    assert_eq!(receipt.fn_name(), "noble_mem_fill");
    assert_eq!(receipt.spec_id(), stmt.spec().spec_id());
    assert_eq!(receipt.contract_id(), stmt.spec().contract_id());
    assert_eq!(receipt.abi_id(), stmt.spec().abi_id());
    assert_eq!(
        receipt.certified_bound_blake3(),
        stmt.certified_bound_blake3()
    );
    assert!(
        receipt.checked_export().checked_decls() >= 3500,
        "expected full real NobleNssaVcGen+Refine+Bridge closure (>=3500 decls), got {}",
        receipt.checked_export().checked_decls()
    );
    for ax in receipt.checked_export().axioms() {
        assert!(
            matches!(ax.as_str(), "propext" | "Classical.choice" | "Quot.sound"),
            "unexpected axiom `{ax}`"
        );
    }
    assert_ne!(
        receipt.admission_capability().capability_blake3(),
        [0u8; 32]
    );
    assert_ne!(receipt.receipt_blake3(), [0u8; 32]);

    // 2. End-to-end live CLI execution: `noble-witness-check certify-native-refine`
    let cli_tmp = TempDirGuard::create("cli-pos");
    let nssa_file = cli_tmp.path().join("mem_fill_annotated.nssa");
    let hints_file = cli_tmp.path().join("mem_fill.hints.json");
    let ndjson_file = cli_tmp.path().join("mem_fill.ndjson");
    let out_receipt = cli_tmp.path().join("mem_fill.receipt.json");
    let bytes_hex = encode_hex(&MEM_FILL_MACHINE_BYTES);

    fs::write(&nssa_file, MEM_FILL_ANNOTATED_NSSA).expect("write nssa");
    fs::write(&hints_file, mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES)).expect("write hints");
    fs::write(&ndjson_file, ndjson).expect("write ndjson");

    let bin = env!("CARGO_BIN_EXE_noble-tools");
    let output = Command::new(bin)
        .args([
            "certify-native-refine",
            "--nssa",
            nssa_file.to_str().expect("utf8 path"),
            "--bytes-hex",
            &bytes_hex,
            "--hints-json",
            hints_file.to_str().expect("utf8 path"),
            "--bound-a",
            "30",
            "--bound-b",
            "6",
            "--export-ndjson",
            ndjson_file.to_str().expect("utf8 path"),
            "--out-receipt",
            out_receipt.to_str().expect("utf8 path"),
        ])
        .output()
        .expect("run noble-witness-check certify-native-refine");

    assert!(
        output.status.success(),
        "CLI certify-native-refine failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );

    let parsed_stdout: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("parse CLI JSON stdout");
    let parsed_file: serde_json::Value =
        serde_json::from_str(&fs::read_to_string(&out_receipt).expect("read out receipt"))
            .expect("parse --out-receipt JSON");
    assert_eq!(parsed_stdout, parsed_file);
    assert_eq!(parsed_stdout["schema"], NATIVE_REFINE_CLI_RECEIPT_SCHEMA);
    assert_eq!(parsed_stdout["status"], NATIVE_REFINE_CERTIFIED_STATUS);
    assert_eq!(
        parsed_stdout["verification_stage"],
        VCGEN_STAGE_KERNEL_CHECKED_VC_DISCHARGE
    );
    assert_eq!(parsed_stdout["admitted"], true);
    assert_eq!(parsed_stdout["execution_admitted"], true);
    assert_eq!(parsed_stdout["nostd_kernel_verified"], true);
    assert_eq!(parsed_stdout["bounded_loop_count"], 1);
    assert_eq!(parsed_stdout["generated_vc_count"], 4);
    assert_eq!(parsed_stdout["bound_a"], 30);
    assert_eq!(parsed_stdout["bound_b"], 6);
    assert!(
        parsed_stdout["checked_decls"].as_u64().unwrap_or(0) >= 3500,
        "CLI receipt must reflect real >=3500-decl NoStdLeanKernel check"
    );
    assert_eq!(
        parsed_stdout["certified_bound_blake3"],
        encode_hex(&stmt.certified_bound_blake3())
    );
    assert_eq!(
        parsed_stdout["receipt_blake3"],
        encode_hex(&receipt.receipt_blake3())
    );

    // 3. Statement-only mode (without --export-ndjson) MUST enforce static_preflight_only (execution_admitted=false)!
    let stmt_only = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: MEM_FILL_ANNOTATED_NSSA,
        bytes_hex: &bytes_hex,
        hints_json: &mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES),
        export_ndjson: None,
        bound_a: Some(30),
        bound_b: Some(6),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
    })
    .expect("statement-only mode succeeds honestly");
    assert_eq!(stmt_only.status(), NATIVE_REFINE_STATEMENT_ONLY_STATUS);
    assert_eq!(
        stmt_only.verification_stage(),
        VCGEN_STAGE_STATIC_PREFLIGHT_ONLY
    );
    assert!(!stmt_only.admitted());
    assert!(!stmt_only.execution_admitted());
    assert!(!stmt_only.nostd_kernel_verified());
    assert_eq!(stmt_only.bounded_loop_count(), 1);
    assert_eq!(stmt_only.generated_vc_count(), 4);
    assert_eq!(stmt_only.termination_measures(), &["%len - %i".to_string()]);
    assert_eq!(
        stmt_only.bound_synthesis_mode(),
        BOUND_SYNTHESIS_MODE_CLOSED_FORM_EXT4
    );
    assert_eq!(stmt_only.synth_step_bound_a(), 4);
    assert_eq!(stmt_only.synth_step_bound_b(), 7);
    assert_eq!(stmt_only.synth_peak_stack_bytes(), 0);
    assert!(stmt_only.call_sw_callees().is_empty());
    assert_eq!(stmt_only.load_be_count(), 0);
    assert_eq!(stmt_only.store_be_count(), 0);
    assert_eq!(stmt_only.bswap_count(), 0);
}

#[test]
fn neg_control_1bit_code_byte_tamper_rejected() {
    let ndjson = positive_mem_fill_ndjson();

    // Attack 1A: 1-bit flip in submitted --bytes-hex vs hints -> E_VCGEN_TAMPERED_BYTES
    let mut flipped = MEM_FILL_MACHINE_BYTES;
    flipped[15] ^= 0x01;
    let err_a = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: MEM_FILL_ANNOTATED_NSSA,
        bytes_hex: &encode_hex(&flipped),
        hints_json: &mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES),
        export_ndjson: Some(ndjson),
        bound_a: Some(30),
        bound_b: Some(6),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
    })
    .expect_err("1-bit byte tamper vs hints MUST fail closed");
    assert_eq!(err_a.code, E_VCGEN_TAMPERED_BYTES);

    // Attack 1B: attacker updates hints to match flipped bytes, but replays original export ->
    // #![no_std] ByteListMatchingBlake3 rejects fail-closed with E_VCGEN_TAMPERED_BYTES!
    let err_b = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: MEM_FILL_ANNOTATED_NSSA,
        bytes_hex: &encode_hex(&flipped),
        hints_json: &mem_fill_hints_json(&flipped),
        export_ndjson: Some(ndjson),
        bound_a: Some(30),
        bound_b: Some(6),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
    })
    .expect_err("1-bit byte tamper vs Option B export MUST fail closed");
    assert_eq!(err_b.code, E_VCGEN_TAMPERED_BYTES);
}

#[test]
fn neg_control_tampered_post_condition_rejected() {
    let ndjson = positive_mem_fill_ndjson();

    // Tamper `@post ret == %len` -> `@post ret == 0` (same executable NSSA body & ssa_blake3!)
    let tampered_nssa = MEM_FILL_ANNOTATED_NSSA.replace("@post ret == %len", "@post ret == 0");
    assert_ne!(tampered_nssa, MEM_FILL_ANNOTATED_NSSA);

    // Attack 2A: replaying valid export against tampered `@post` fails closed with E_VCGEN_POST_UNPROVED
    let err = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: &tampered_nssa,
        bytes_hex: &encode_hex(&MEM_FILL_MACHINE_BYTES),
        hints_json: &mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES),
        export_ndjson: Some(ndjson),
        bound_a: Some(30),
        bound_b: Some(6),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
    })
    .expect_err("tampered @post condition MUST fail closed");
    assert_eq!(err.code, E_VCGEN_POST_UNPROVED);

    // Attack 2B: live Lean 4.35 MUST reject elaborating the proof for false `@post ret == 0`
    // (because `noble_optb_post_spec` directly encodes `Eq retVal (BitVec.ofNat 64 0)` inside the
    // real `NobleNssaVcGen.vcGen` obligation!).
    let olean_dir = ensure_vcgen_olean_dir();
    let bad_stmt = build_mem_fill_statement(&tampered_nssa, &MEM_FILL_MACHINE_BYTES, 30, 6);
    let full_src = format!(
        "{VCGEN_OBLIGATION_PREAMBLE_LEAN}\n{}\n{}",
        bad_stmt.lean_statement_source(),
        real_mem_fill_proof_body(bad_stmt.theorem_name())
    );
    let (lean_bin, _) = resolve_lean_and_leanexport();
    let bin_dir = lean_bin.parent().expect("lean bin dir");
    let tmp = TempDirGuard::create("neg-post-lean");
    let lean_path = tmp.path().join("BadPost.lean");
    fs::write(&lean_path, &full_src).expect("write bad post lean");
    let existing_path = std::env::var("PATH").unwrap_or_default();
    let merged_path = format!("{}:{existing_path}", bin_dir.display());
    let joined_lean_path =
        std::env::join_paths([tmp.path(), olean_dir.as_path()]).expect("LEAN_PATH");
    let out = Command::new(&lean_bin)
        .env("PATH", &merged_path)
        .env("LEAN_PATH", &joined_lean_path)
        .arg("-R")
        .arg(tmp.path())
        .arg(&lean_path)
        .output()
        .expect("run lean on false @post");
    assert!(
        !out.status.success(),
        "Lean 4.35 MUST refuse to typecheck proof for false `@post ret == 0`"
    );
}

#[test]
fn neg_control_forged_tighter_proven_bound_rejected() {
    let ndjson = positive_mem_fill_ndjson();

    // Attack 3A: forge tighter linear bound `10 * S + 2` against proof of `30 * S + 6`
    let err_tighter = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: MEM_FILL_ANNOTATED_NSSA,
        bytes_hex: &encode_hex(&MEM_FILL_MACHINE_BYTES),
        hints_json: &mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES),
        export_ndjson: Some(ndjson),
        bound_a: Some(10),
        bound_b: Some(2),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
    })
    .expect_err("forged tighter ProvenBound MUST fail closed");
    assert_eq!(err_tighter.code, E_VCGEN_BOUND_MISMATCH);

    // Attack 3B: mismatched expected_certified_bound_blake3 pin
    let forged_pin = "11".repeat(32);
    let err_pin = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: MEM_FILL_ANNOTATED_NSSA,
        bytes_hex: &encode_hex(&MEM_FILL_MACHINE_BYTES),
        hints_json: &mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES),
        export_ndjson: Some(ndjson),
        bound_a: Some(30),
        bound_b: Some(6),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: Some(&forged_pin),
    })
    .expect_err("mismatched certified_bound_blake3 pin MUST fail closed");
    assert_eq!(err_pin.code, E_VCGEN_BOUND_MISMATCH);
}

#[test]
fn neg_control_displaced_and_duplicate_fragment_hints_rejected() {
    let bytes_hex = encode_hex(&MEM_FILL_MACHINE_BYTES);
    let base_hints: serde_json::Value =
        serde_json::from_str(&mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES)).expect("parse hints");

    // Attack 4A: displaced / out-of-order fragment offsets (swap fragments 1 and 2)
    let mut displaced = base_hints.clone();
    let arr = displaced["fragment_offsets"]
        .as_array_mut()
        .expect("fragment_offsets array");
    arr.swap(1, 2);
    let err_disp = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: MEM_FILL_ANNOTATED_NSSA,
        bytes_hex: &bytes_hex,
        hints_json: &displaced.to_string(),
        export_ndjson: None,
        bound_a: Some(30),
        bound_b: Some(6),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
    })
    .expect_err("displaced fragment offset MUST fail closed");
    assert_eq!(err_disp.code, E_VCGEN_HINT_DISPLACED);

    // Attack 4B: duplicate fragment offset (fragment 2 claims fragment 1's offset 22)
    let mut duplicate = base_hints;
    duplicate["fragment_offsets"][2]["offset"] = serde_json::json!(22);
    let err_dup = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: MEM_FILL_ANNOTATED_NSSA,
        bytes_hex: &bytes_hex,
        hints_json: &duplicate.to_string(),
        export_ndjson: None,
        bound_a: Some(30),
        bound_b: Some(6),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
    })
    .expect_err("duplicate fragment offset MUST fail closed");
    assert_eq!(err_dup.code, E_VCGEN_HINT_DISPLACED);

    // Attack 4C: live CLI rejects displaced hint with exit 1 & JSON error_code E_VCGEN_HINT_DISPLACED
    let cli_tmp = TempDirGuard::create("cli-neg-hint");
    let nssa_file = cli_tmp.path().join("mem_fill_annotated.nssa");
    let hints_file = cli_tmp.path().join("displaced.hints.json");
    fs::write(&nssa_file, MEM_FILL_ANNOTATED_NSSA).expect("write nssa");
    fs::write(&hints_file, displaced.to_string()).expect("write displaced hints");

    let bin = env!("CARGO_BIN_EXE_noble-tools");
    let out = Command::new(bin)
        .args([
            "certify-native-refine",
            "--nssa",
            nssa_file.to_str().expect("utf8 path"),
            "--bytes-hex",
            &bytes_hex,
            "--hints-json",
            hints_file.to_str().expect("utf8 path"),
            "--bound-a",
            "30",
            "--bound-b",
            "6",
        ])
        .output()
        .expect("run CLI on displaced hint");
    assert!(!out.status.success(), "CLI must reject displaced hint");
    let err_json: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse CLI JSON error");
    assert_eq!(err_json["error_code"], E_VCGEN_HINT_DISPLACED);
}

#[test]
fn neg_control_p0_anti_vacuity_and_pin_override_rejected() {
    let stmt = build_mem_fill_statement(MEM_FILL_ANNOTATED_NSSA, &MEM_FILL_MACHINE_BYTES, 30, 6);
    let thm_name = stmt.theorem_name();

    // Attack 5A (P0 #1 regression): Forged vacuous `NobleVcGenRefineWitness.mk true rfl True trivial ...`
    // export omitting real `NobleNssaVcGen` / `NobleNative.Refine` / `NobleRegionBridge` semantics
    // MUST be rejected fail-closed!
    let vacuous_src = format!(
        "inductive NobleVcGenRefineWitness (boundA boundB : Nat) (artifactBytes : List UInt8) : Prop where\n\
         \x20 | mk (validateOk : Bool) (h1 : validateOk = true) (vcAllHold : Prop) (h2 : vcAllHold)\n\
         \x20      (bridgeOk : Bool) (h3 : bridgeOk = true) (insnCost : Nat → Nat)\n\
         \x20      (h4 : ∀ s : Nat, insnCost s ≤ boundA * s + boundB) (h5 : 0 < artifactBytes.length) :\n\
         \x20      NobleVcGenRefineWitness boundA boundB artifactBytes\n\
         def {VCGEN_OBLIGATION_CONST} (_s _p : Unit) (boundA boundB : Nat) (artifactBytes : List UInt8) : Prop :=\n\
         \x20 NobleVcGenRefineWitness boundA boundB artifactBytes\n\
         def {VCGEN_DEF_SOURCE_PROG} : Unit := ()\n\
         def {VCGEN_DEF_POST_SPEC} : Unit := ()\n\
         def {VCGEN_DEF_BOUND_A} : Nat := 30\n\
         def {VCGEN_DEF_BOUND_B} : Nat := 6\n\
         def {VCGEN_DEF_ARTIFACT_BYTES} : List UInt8 := [0x01]\n\
         theorem {thm_name} :\n\
         \x20 {VCGEN_OBLIGATION_CONST} {VCGEN_DEF_SOURCE_PROG} {VCGEN_DEF_POST_SPEC} {VCGEN_DEF_BOUND_A} {VCGEN_DEF_BOUND_B} {VCGEN_DEF_ARTIFACT_BYTES} :=\n\
         \x20 NobleVcGenRefineWitness.mk true rfl True trivial true rfl (fun s => 30 * s + 6) (fun s => Nat.le_refl _) (Nat.zero_lt_succ 0)\n"
    );
    let vacuous_ndjson = compile_and_export_lean_module(
        "neg-vacuous-witness",
        &vacuous_src,
        &[],
        &[
            thm_name,
            VCGEN_OBLIGATION_CONST,
            VCGEN_DEF_SOURCE_PROG,
            VCGEN_DEF_POST_SPEC,
            VCGEN_DEF_BOUND_A,
            VCGEN_DEF_BOUND_B,
            VCGEN_DEF_ARTIFACT_BYTES,
        ],
    );
    let err_vac = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: MEM_FILL_ANNOTATED_NSSA,
        bytes_hex: &encode_hex(&MEM_FILL_MACHINE_BYTES),
        hints_json: &mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES),
        export_ndjson: Some(&vacuous_ndjson),
        bound_a: Some(30),
        bound_b: Some(6),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
    })
    .expect_err("forged vacuous NobleVcGenRefineWitness export MUST fail closed");
    assert_eq!(err_vac.code, E_VCGEN_SPEC_MISMATCH);

    // Attack 5B: Forged `NobleNativeRefineVcObligation := True` even while importing real `NobleNssaVcGen`
    // MUST be rejected fail-closed by compiled-in `NobleNativeRefineVcObligation` Merkle pin!
    let olean_dir = ensure_vcgen_olean_dir();
    let forged_true_src = format!(
        "import NobleNssaVcGen\n\
         def {VCGEN_OBLIGATION_CONST}\n\
         \x20   (_sourceProg : NobleBoundedBreakSem.SWBreakProg)\n\
         \x20   (_postSpec : X86_64RegAllocSem.RegFile → Nat → X86_64ScalarSuperoptSem.W → NobleNssaVcGen.StatePred)\n\
         \x20   (_boundA _boundB : Nat)\n\
         \x20   (_artifactBytes : List UInt8) : Prop := True\n\
         {}\n\
         theorem {thm_name} :\n\
         \x20 {VCGEN_OBLIGATION_CONST} {VCGEN_DEF_SOURCE_PROG} {VCGEN_DEF_POST_SPEC}\n\
         \x20   {VCGEN_DEF_BOUND_A} {VCGEN_DEF_BOUND_B} {VCGEN_DEF_ARTIFACT_BYTES} := trivial\n",
        stmt.lean_statement_source()
    );
    let forged_true_ndjson = compile_and_export_lean_module(
        "neg-forged-true",
        &forged_true_src,
        &[olean_dir.as_path()],
        &[
            thm_name,
            VCGEN_OBLIGATION_CONST,
            VCGEN_DEF_SOURCE_PROG,
            VCGEN_DEF_POST_SPEC,
            VCGEN_DEF_SPEC_ID,
            VCGEN_DEF_CONTRACT_ID,
            VCGEN_DEF_ABI_ID,
            VCGEN_DEF_POST_BLAKE3,
            VCGEN_DEF_BOUND_A,
            VCGEN_DEF_BOUND_B,
            VCGEN_DEF_CERTIFIED_BOUND_BLAKE3,
            VCGEN_DEF_ARTIFACT_BYTES,
        ],
    );
    let err_true = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: MEM_FILL_ANNOTATED_NSSA,
        bytes_hex: &encode_hex(&MEM_FILL_MACHINE_BYTES),
        hints_json: &mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES),
        export_ndjson: Some(&forged_true_ndjson),
        bound_a: Some(30),
        bound_b: Some(6),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
    })
    .expect_err("forged NobleNativeRefineVcObligation := True MUST be rejected by Merkle pin");
    assert_eq!(err_true.code, E_VCGEN_SPEC_MISMATCH);

    // Attack 5C: Direct library caller attempting to omit `NobleNssaVcGen.vcGen` or override
    // `NobleNativeRefineVcObligation` in `pinned_base_decls` MUST fail closed in `verify_native_refine_export_nostd`!
    let mut omitted_pins = compiled_in_vcgen_pinned_base_decls();
    omitted_pins.remove("NobleNssaVcGen.vcGen");
    let err_omit = verify_native_refine_export_nostd(
        &stmt,
        &forged_true_ndjson,
        omitted_pins,
        &stmt.certified_bound_blake3(),
        &VCGEN_REFINE_KERNEL_LIMITS,
        DEFAULT_MAX_EXPORT_BYTES,
    )
    .expect_err("omitting NobleNssaVcGen.vcGen pin MUST fail closed");
    assert_eq!(err_omit.code, E_VCGEN_SPEC_MISMATCH);

    let mut overridden_pins = compiled_in_vcgen_pinned_base_decls();
    overridden_pins.insert(VCGEN_OBLIGATION_CONST.to_string(), [0xABu8; 32]);
    let err_override = verify_native_refine_export_nostd(
        &stmt,
        &forged_true_ndjson,
        overridden_pins,
        &stmt.certified_bound_blake3(),
        &VCGEN_REFINE_KERNEL_LIMITS,
        DEFAULT_MAX_EXPORT_BYTES,
    )
    .expect_err("overriding NobleNativeRefineVcObligation pin MUST fail closed");
    assert_eq!(err_override.code, E_VCGEN_SPEC_MISMATCH);
}

#[test]
fn neg_control_p0_pinned_base_json_cli_flag_rejected() {
    let cli_tmp = TempDirGuard::create("cli-neg-pin-flag");
    let nssa_file = cli_tmp.path().join("mem_fill_annotated.nssa");
    let hints_file = cli_tmp.path().join("mem_fill.hints.json");
    let fake_pins_file = cli_tmp.path().join("evil_pins.json");
    let bytes_hex = encode_hex(&MEM_FILL_MACHINE_BYTES);

    fs::write(&nssa_file, MEM_FILL_ANNOTATED_NSSA).expect("write nssa");
    fs::write(&hints_file, mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES)).expect("write hints");
    fs::write(
        &fake_pins_file,
        format!(
            r#"{{"NobleNativeRefineVcObligation": "{}"}}"#,
            "aa".repeat(32)
        ),
    )
    .expect("write evil pins");

    let bin = env!("CARGO_BIN_EXE_noble-tools");
    let out = Command::new(bin)
        .args([
            "certify-native-refine",
            "--nssa",
            nssa_file.to_str().expect("utf8 path"),
            "--bytes-hex",
            &bytes_hex,
            "--hints-json",
            hints_file.to_str().expect("utf8 path"),
            "--bound-a",
            "30",
            "--bound-b",
            "6",
            "--pinned-base-json",
            fake_pins_file.to_str().expect("utf8 path"),
        ])
        .output()
        .expect("run CLI with removed --pinned-base-json flag");
    assert!(
        !out.status.success(),
        "removed --pinned-base-json bypass flag MUST be rejected fail-closed"
    );
    let err_json: serde_json::Value =
        serde_json::from_slice(&out.stdout).expect("parse CLI JSON error");
    assert_eq!(err_json["error_code"], E_CLI_UNKNOWN_ARG);
}

/// Unseen annotated bounded-loop `.nssa` kernel (`noble_mem_zero`, NEVER in `NobleNssaVcGen.lean`!)
/// carrying `@pre`, `@post`, `@inv`, and explicit decreasing termination measure `@decreases %len - %i`.
const UNSEEN_MEM_ZERO_ANNOTATED_NSSA: &str = "\
@pre readable_const 0 8\n\
@post ret == %len\n\
@post forall %j in 0..%len: mem.u8[%out + %j] == 0\n\
@post writes_only %out[0..%len)\n\
fn noble_mem_zero(buf.u8 %ro, buf.u8 %out, %len: i64, %unused: i64) -> i64 {\n\
  %zero = const 0\n\
  @inv %i <= %len\n\
  @inv forall %j in 0..%i: mem.u8[%out + %j] == %zero\n\
  @inv writes_only %out[0..%i)\n\
  @decreases %len - %i\n\
  for %i in 0..%len {\n\
    buf.store.u8 %out, %i, %zero\n\
  }\n\
  ret %len\n\
}\n";

/// Real 37-byte x86-64 machine code for `noble_mem_zero` (5 fragments, verified with `llvm-mc 21.1.8`).
const UNSEEN_MEM_ZERO_MACHINE_BYTES: [u8; 37] = [
    0x49, 0x89, 0xf3, 0x49, 0x89, 0xd1, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0, 0x4d, 0x39, 0xc8, 0x0f,
    0x83, 0x0c, 0x00, 0x00, 0x00, 0x47, 0x88, 0x14, 0x03, 0x49, 0xff, 0xc0, 0xe9, 0xeb, 0xff, 0xff,
    0xff, 0x4c, 0x89, 0xc8, 0xc3,
];

fn mem_zero_hints_json(bytes: &[u8]) -> String {
    let exec_nssa = AnnotatedNssaSpec::extract_executable_nssa(UNSEEN_MEM_ZERO_ANNOTATED_NSSA);
    let parsed = parse_store_world_ssa(&exec_nssa).expect("parse mem_zero nssa");
    let text_b3 = encode_hex(blake3::hash(bytes).as_bytes());
    serde_json::json!({
        "schema": "noble-store-world-locations/v2",
        "trust_role": "untrusted_compiler_zero_lean_emission",
        "fn_name": "noble_mem_zero",
        "ssa_blake3": parsed.ssa_blake3(),
        "raw_text_blake3": text_b3,
        "text_bytes": bytes.len(),
        "epilogue_offset": 33,
        "spill_frame_bytes": 0,
        "saved_callee_regs": [],
        "fragment_offsets": [
            { "offset": 0,  "len": 12, "bytes_hex": encode_hex(&bytes[0..12]),  "jump_targets": [] },
            { "offset": 12, "len": 9,  "bytes_hex": encode_hex(&bytes[12..21]), "jump_targets": [33] },
            { "offset": 21, "len": 4,  "bytes_hex": encode_hex(&bytes[21..25]), "jump_targets": [] },
            { "offset": 25, "len": 8,  "bytes_hex": encode_hex(&bytes[25..33]), "jump_targets": [12] },
            { "offset": 33, "len": 4,  "bytes_hex": encode_hex(&bytes[33..37]), "jump_targets": [] }
        ]
    })
    .to_string()
}

fn build_mem_zero_statement(
    nssa: &str,
    bytes: &[u8],
    bound_a: u64,
    bound_b: u64,
) -> ConsumerNativeRefineStatement {
    let exec_nssa = AnnotatedNssaSpec::extract_executable_nssa(nssa);
    let parsed = parse_store_world_ssa(&exec_nssa).expect("parse mem_zero nssa");
    let auth_ssa = decode_hex32_strict(parsed.ssa_blake3()).expect("decode ssa_blake3");
    let bound = LinearInsnBound::new(bound_a, bound_b, DEFAULT_BOUND_MAX_S).expect("valid bound");
    let spec = AnnotatedNssaSpec::parse_with_config(
        nssa,
        &AnnotatedSpecConfig {
            linear_bound: bound,
            target_abi: "x86_64-sysv",
            max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
            callee_saved_mask: CALLEE_SAVED_VALID_MASK,
            authoritative_ssa_blake3: Some(auth_ssa),
        },
    )
    .expect("parse mem_zero AnnotatedNssaSpec");
    let hints = UntrustedLocationHints::parse_strict_json(&mem_zero_hints_json(bytes))
        .expect("parse mem_zero hints");
    ConsumerNativeRefineStatement::build(spec, &hints, bytes).expect("build mem_zero statement")
}

fn unseen_mem_zero_proof_body(thm_name: &str) -> String {
    format!(
        "private def mzImage : List X86_64ScalarSuperoptSem.Fragment := [\n\
         \x20 ⟨0x00, [0x49, 0x89, 0xf3, 0x49, 0x89, 0xd1, 0x45, 0x31, 0xd2, 0x45, 0x31, 0xc0]⟩,\n\
         \x20 ⟨0x0c, [0x4d, 0x39, 0xc8, 0x0f, 0x83, 0x0c, 0x00, 0x00, 0x00]⟩,\n\
         \x20 ⟨0x15, [0x47, 0x88, 0x14, 0x03]⟩,\n\
         \x20 ⟨0x19, [0x49, 0xff, 0xc0, 0xe9, 0xeb, 0xff, 0xff, 0xff]⟩,\n\
         \x20 ⟨0x21, [0x4c, 0x89, 0xc8, 0xc3]⟩]\n\
         private def mzLayout : NobleNative.Layout := ⟨mzImage, [], 0⟩\n\
         private def mzHints : NobleNative.Refine.Hints := ⟨[\n\
         \x20 .dead, .reg .r11, .reg .r9, .dead, .reg .r10, .reg .r8],\n\
         \x20 [⟨0x0c, 0x21, [1, 2, 4, 5], [2]⟩], 0x21⟩\n\
         private def mzInv (regs : X86_64RegAllocSem.RegFile) (roSize : Nat) : NobleNssaVcGen.LoopInv := fun k e mw g =>\n\
         \x20 e 1 = regs .rsi ∧ e 2 = regs .rdx ∧ e 4 = 0#64 ∧ e 5 = BitVec.ofNat 64 k ∧ g.ok = true ∧\n\
         \x20 (∀ i, i < k → mw.mem (regs .rsi + NobleNative.w i) = 0 ∧ g.init (roSize + i) = true) ∧\n\
         \x20 (∀ i, k ≤ i → g.init (roSize + i) = false)\n\
         private def mzAnnProg (regs : X86_64RegAllocSem.RegFile) (roSize : Nat) : NobleNssaVcGen.AnnProg :=\n\
         \x20 ⟨6, 0, 2, .pair (.setConst 4 0#64) (.forLoop 2 5 (mzInv regs roSize) (.store .ram .u8 1 5 4))⟩\n\
         private theorem mzValidated : NobleNative.Refine.validateBound mzLayout {VCGEN_DEF_ARTIFACT_BYTES} mzHints {VCGEN_DEF_SOURCE_PROG} 64 = true := by\n\
         \x20 decide +kernel\n\
         private theorem mzBridge : NobleRegionBridge.BridgeProgramClass mzLayout {VCGEN_DEF_ARTIFACT_BYTES} (fun _ => 0) := by\n\
         \x20 unfold NobleRegionBridge.BridgeProgramClass; decide +kernel\n\
         private theorem mzInsnPerSeg : (NobleNative.layoutConstants mzLayout).insnPerSeg = 20 := by\n\
         \x20 decide +kernel\n\
         private theorem mzInsnOverhead : (NobleNative.layoutConstants mzLayout).insnOverhead = 4 := by\n\
         \x20 decide +kernel\n\
         private theorem mzVcsHold (regs : X86_64RegAllocSem.RegFile) (stk : NobleMemSem.Mem)\n\
         \x20   (ro : Array UInt8) (out0 : NobleNative.Buf)\n\
         \x20   (hv : NobleNative.valid mzLayout ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩], ro.map some ++ out0⟩ = true)\n\
         \x20   (hlen : (regs .rdx).toNat ≤ out0.size) :\n\
         \x20   let a : NobleNative.Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩], ro.map some ++ out0⟩\n\
         \x20   NobleNssaVcGen.AllVCs (NobleNssaVcGen.vcGen a (mzAnnProg regs ro.size)\n\
         \x20     (fun e mw g => e = X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) ∧\n\
         \x20       mw = ⟨NobleNative.Refine.memOf a⟩ ∧ g = ⟨fun _ => false, true⟩)\n\
         \x20     ({VCGEN_DEF_POST_SPEC} regs ro.size)) := by\n\
         \x20 intro a\n\
         \x20 obtain ⟨-, h2, -⟩ := NobleNssaVcGen.roOutCall_parts (L := mzLayout) hv\n\
         \x20 simp only [NobleNssaVcGen.vcGen, mzAnnProg, NobleNssaVcGen.hasLoop,\n\
         \x20   Bool.false_eq_true, ↓reduceIte, NobleNssaVcGen.wpStmt, NobleNssaVcGen.vcStmt,\n\
         \x20   List.nil_append, NobleNssaVcGen.AllVCs, and_true]\n\
         \x20 refine ⟨?_, ?_, ?_⟩\n\
         \x20 · intro e mw g ⟨he, hmw, hg⟩\n\
         \x20   subst he hmw hg\n\
         \x20   refine ⟨by decide, by simp [X86_64CallLinkSem.initSlotEnv],\n\
         \x20     by simp [X86_64CallLinkSem.initSlotEnv], rfl, by simp, rfl,\n\
         \x20     fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩\n\
         \x20 · intro k e mw g hk ⟨h1, h2e, h4, h5, hok, hdone, htail⟩\n\
         \x20   have hkLen : k < (regs .rdx).toNat := by rw [← h2e]; exact hk\n\
         \x20   have hsf : NobleNative.Refine.storeFits a (regs .rsi + NobleNative.w k) 1 = true ∧\n\
         \x20     NobleNative.Refine.heapOff a (regs .rsi + NobleNative.w k) 1 = ro.size + k :=\n\
         \x20     NobleNssaVcGen.roOutCall_storeFits_out (L := mzLayout) hv (i := k) (by omega)\n\
         \x20   have hwk : BitVec.ofNat 64 k = NobleNative.w k := rfl\n\
         \x20   refine ⟨trivial, by simp [h1], by simp [h2e], by simp [h4], ?_, ?_, ?_, ?_⟩\n\
         \x20   · simp only [NobleNative.Refine.upd_apply, beq_self_eq_true, ↓reduceIte]\n\
         \x20     apply BitVec.eq_of_toNat_eq\n\
         \x20     simp only [BitVec.toNat_add, BitVec.toNat_ofNat]\n\
         \x20     omega\n\
         \x20   · simp only [NobleNative.Refine.Gh.store, X86_64StoreWorldSem.StoreWidth.byteWidth,\n\
         \x20       h1, h5, hwk, hsf.1, hok, beq_self_eq_true, Bool.and_self]\n\
         \x20   · intro i hi\n\
         \x20     by_cases hik : i = k\n\
         \x20     · subst hik\n\
         \x20       simp only [h1, h4, h5, hwk, NobleNative.Refine.Gh.store,\n\
         \x20         X86_64StoreWorldSem.StoreWidth.byteWidth, hsf.2,\n\
         \x20         NobleNssaVcGen.store_u8_byte_at, Nat.le_refl, Nat.lt_add_one,\n\
         \x20         decide_true, Bool.and_true, Bool.or_true]\n\
         \x20       exact ⟨rfl, trivial⟩\n\
         \x20     · have hilt : i < k := by omega\n\
         \x20       have hne := NobleNssaVcGen.add_w_ne_of_ne h2 (i := i) (k := k) (by omega) (by omega) hik\n\
         \x20       simp only [h1, h4, h5, hwk, NobleNative.Refine.Gh.store,\n\
         \x20         X86_64StoreWorldSem.StoreWidth.byteWidth,\n\
         \x20         NobleNssaVcGen.store_u8_byte_other _ _ _ _ hne, (hdone i hilt).1, (hdone i hilt).2,\n\
         \x20         Bool.true_or, and_self]\n\
         \x20   · intro i hi\n\
         \x20     have hprev := htail i (by omega)\n\
         \x20     simp only [h1, h5, hwk, NobleNative.Refine.Gh.store,\n\
         \x20       X86_64StoreWorldSem.StoreWidth.byteWidth, hsf.2, hprev, Bool.false_or,\n\
         \x20       Bool.and_eq_false_iff, decide_eq_false_iff_not]\n\
         \x20     omega\n\
         \x20 · intro e mw g ⟨_, h2e, _, _, hok, hdone, htail⟩\n\
         \x20   refine ⟨hok, h2e, ?_, ?_, ?_⟩\n\
         \x20   · intro i hi; exact (hdone i (by rw [h2e]; exact hi)).1\n\
         \x20   · intro i hi; exact (hdone i (by rw [h2e]; exact hi)).2\n\
         \x20   · intro i hi; exact htail i (by rw [h2e]; exact hi)\n\
         private theorem mzProbeValid :\n\
         \x20 NobleNative.valid mzLayout\n\
         \x20   ⟨NoblePilot.MemFill.probeRegs 4#64, fun _ => 0x55,\n\
         \x20     [⟨(NoblePilot.MemFill.probeRegs 4#64) .rdi, NoblePilot.MemFill.probeRo.size, false⟩,\n\
         \x20      ⟨(NoblePilot.MemFill.probeRegs 4#64) .rsi, NoblePilot.MemFill.probeOut.size, true⟩],\n\
         \x20     NoblePilot.MemFill.probeRo.map some ++ NoblePilot.MemFill.probeOut⟩ = true := by\n\
         \x20 have h := NoblePilot.MemFill.probeCall_valid\n\
         \x20 simp only [NobleNative.valid, NoblePilot.MemFill.memFillCall, NoblePilot.MemFill.layout,\n\
         \x20   mzLayout, NobleNative.Layout.frame, NobleNative.Layout.top, NobleNative.Layout.pushes] at h ⊢\n\
         \x20 exact h\n\
         theorem {thm_name} :\n\
         \x20 {VCGEN_OBLIGATION_CONST}\n\
         \x20   {VCGEN_DEF_SOURCE_PROG} {VCGEN_DEF_POST_SPEC}\n\
         \x20   {VCGEN_DEF_BOUND_A} {VCGEN_DEF_BOUND_B} {VCGEN_DEF_ARTIFACT_BYTES} := by\n\
         \x20 refine ⟨mzLayout, mzHints, mzAnnProg, 64, fun _ => 0,\n\
         \x20   rfl, fun _ _ => rfl, mzValidated, mzInsnPerSeg, mzInsnOverhead,\n\
         \x20   mzBridge, fun regs stk ro out0 hv hlen => mzVcsHold regs stk ro out0 hv hlen, ?_⟩\n\
         \x20 exact ⟨NoblePilot.MemFill.probeRegs 4#64, fun _ => 0x55,\n\
         \x20   NoblePilot.MemFill.probeRo, NoblePilot.MemFill.probeOut,\n\
         \x20   mzProbeValid, by decide, by decide⟩\n"
    )
}

#[test]
fn live_lean435_unseen_bounded_loop_mem_zero_certified_end_to_end() {
    let bytes_hex = encode_hex(&UNSEEN_MEM_ZERO_MACHINE_BYTES);
    let hints_json = mem_zero_hints_json(&UNSEEN_MEM_ZERO_MACHINE_BYTES);

    // 1. Static preflight mode (without --export-ndjson) MUST enforce static_preflight_only (execution_admitted: false)
    let preflight = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: UNSEEN_MEM_ZERO_ANNOTATED_NSSA,
        bytes_hex: &bytes_hex,
        hints_json: &hints_json,
        export_ndjson: None,
        bound_a: Some(20),
        bound_b: Some(4),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
    })
    .expect("unseen noble_mem_zero static preflight succeeds");
    assert_eq!(preflight.status(), NATIVE_REFINE_STATEMENT_ONLY_STATUS);
    assert_eq!(
        preflight.verification_stage(),
        VCGEN_STAGE_STATIC_PREFLIGHT_ONLY
    );
    assert!(!preflight.admitted());
    assert!(!preflight.execution_admitted());
    assert!(!preflight.nostd_kernel_verified());
    assert_eq!(preflight.bounded_loop_count(), 1);
    assert_eq!(preflight.generated_vc_count(), 4);
    assert_eq!(preflight.termination_measures(), &["%len - %i".to_string()]);

    // 2. Live Lean 4.35 elaboration + leanexport + #![no_std] NoStdLeanKernel discharge for unseen noble_mem_zero!
    let olean_dir = ensure_vcgen_olean_dir();
    let stmt = build_mem_zero_statement(
        UNSEEN_MEM_ZERO_ANNOTATED_NSSA,
        &UNSEEN_MEM_ZERO_MACHINE_BYTES,
        20,
        4,
    );
    let thm_name = stmt.theorem_name();
    let full_src = format!(
        "{VCGEN_OBLIGATION_PREAMBLE_LEAN}\n{}\n{}",
        stmt.lean_statement_source(),
        unseen_mem_zero_proof_body(thm_name)
    );
    let ndjson = compile_and_export_lean_module(
        "positive-unseen-mem-zero",
        &full_src,
        &[olean_dir.as_path()],
        &[
            thm_name,
            VCGEN_OBLIGATION_CONST,
            VCGEN_DEF_SOURCE_PROG,
            VCGEN_DEF_POST_SPEC,
            VCGEN_DEF_SPEC_ID,
            VCGEN_DEF_CONTRACT_ID,
            VCGEN_DEF_ABI_ID,
            VCGEN_DEF_POST_BLAKE3,
            VCGEN_DEF_INV_BLAKE3,
            VCGEN_DEF_LOOP_MEASURE_BLAKE3,
            VCGEN_DEF_BOUND_A,
            VCGEN_DEF_BOUND_B,
            VCGEN_DEF_CERTIFIED_BOUND_BLAKE3,
            VCGEN_DEF_ARTIFACT_BYTES,
        ],
    );

    let verdict = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: UNSEEN_MEM_ZERO_ANNOTATED_NSSA,
        bytes_hex: &bytes_hex,
        hints_json: &hints_json,
        export_ndjson: Some(&ndjson),
        bound_a: Some(20),
        bound_b: Some(4),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
    })
    .expect(
        "unseen annotated bounded-loop noble_mem_zero MUST certify via #![no_std] NoStdLeanKernel",
    );

    assert_eq!(verdict.fn_name(), "noble_mem_zero");
    assert_eq!(verdict.status(), NATIVE_REFINE_CERTIFIED_STATUS);
    assert_eq!(
        verdict.verification_stage(),
        VCGEN_STAGE_KERNEL_CHECKED_VC_DISCHARGE
    );
    assert!(verdict.admitted());
    assert!(verdict.execution_admitted());
    assert!(verdict.nostd_kernel_verified());
    assert!(
        verdict.checked_decls().unwrap_or(0) >= 3500,
        "expected >=3500 real transitive decls checked, got {:?}",
        verdict.checked_decls()
    );
    assert!(verdict.admission_capability_blake3().is_some());
    assert!(verdict.receipt_blake3().is_some());
}

#[test]
fn neg_control_mutated_inv_violating_loop_preservation_rejected() {
    let bytes_hex = encode_hex(&UNSEEN_MEM_ZERO_MACHINE_BYTES);
    let hints_json = mem_zero_hints_json(&UNSEEN_MEM_ZERO_MACHINE_BYTES);

    // 1. Mutate `@inv` to claim `mem.u8[%out + %j] == 1` while the loop stores `%zero = 0`!
    //    Consumer VCGen MUST reject fail-closed with E_VCGEN_INV_PRESERVATION_FAILED!
    let mutated_inv = UNSEEN_MEM_ZERO_ANNOTATED_NSSA.replace(
        "@inv forall %j in 0..%i: mem.u8[%out + %j] == %zero",
        "@inv forall %j in 0..%i: mem.u8[%out + %j] == 1",
    );
    let err_inv = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: &mutated_inv,
        bytes_hex: &bytes_hex,
        hints_json: &hints_json,
        export_ndjson: None,
        bound_a: Some(20),
        bound_b: Some(4),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
    })
    .expect_err("mutated @inv violating loop preservation MUST fail closed");
    assert_eq!(err_inv.code, E_VCGEN_INV_PRESERVATION_FAILED);

    // 2. Mutate `@decreases %len - %i` to non-decreasing `@decreases %i`!
    let bad_measure =
        UNSEEN_MEM_ZERO_ANNOTATED_NSSA.replace("@decreases %len - %i", "@decreases %i");
    let err_dec = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: &bad_measure,
        bytes_hex: &bytes_hex,
        hints_json: &hints_json,
        export_ndjson: None,
        bound_a: Some(20),
        bound_b: Some(4),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
    })
    .expect_err("non-decreasing @decreases MUST fail closed");
    assert_eq!(err_dec.code, E_VCGEN_MEASURE_NON_DECREASING);

    // 3. Live Lean 4.35 kernel check: prove that mutating `mzInv` to claim `mw.mem ... = 1`
    //    makes the generated `NobleNssaVcGen.vcGen` preservation VC unprovable (Lean rejects)!
    let olean_dir = ensure_vcgen_olean_dir();
    let stmt = build_mem_zero_statement(
        UNSEEN_MEM_ZERO_ANNOTATED_NSSA,
        &UNSEEN_MEM_ZERO_MACHINE_BYTES,
        20,
        4,
    );
    let bad_lean_src = format!(
        "{VCGEN_OBLIGATION_PREAMBLE_LEAN}\n{}\n{}",
        stmt.lean_statement_source(),
        unseen_mem_zero_proof_body(stmt.theorem_name()).replace(
            "mw.mem (regs .rsi + NobleNative.w i) = 0",
            "mw.mem (regs .rsi + NobleNative.w i) = 1"
        )
    );
    let (lean_bin, _) = resolve_lean_and_leanexport();
    let bin_dir = lean_bin.parent().expect("lean bin dir");
    let tmp = TempDirGuard::create("neg-inv-pres-lean");
    let lean_path = tmp.path().join("BadInvPreservation.lean");
    fs::write(&lean_path, &bad_lean_src).expect("write bad inv lean");
    let existing_path = std::env::var("PATH").unwrap_or_default();
    let merged_path = format!("{}:{existing_path}", bin_dir.display());
    let joined_lean_path =
        std::env::join_paths([tmp.path(), olean_dir.as_path()]).expect("LEAN_PATH");
    let out = Command::new(&lean_bin)
        .env("PATH", &merged_path)
        .env("LEAN_PATH", &joined_lean_path)
        .arg("-R")
        .arg(tmp.path())
        .arg(&lean_path)
        .output()
        .expect("run lean on mutated loop invariant");
    assert!(
        !out.status.success(),
        "Lean 4.35 MUST reject mutated @inv violating loop preservation"
    );
}

#[test]
fn ext4_non_leaf_call_sw_big_endian_closed_form_synthesis_e2e() {
    // Stratified depth-2 call graph matching `NobleNativeRefineExt4.lean` (`synthDepth2_closed_form_exact`):
    //   leaf_wire_hash (depth 0, frame 0, body=6, peak_stack=0)
    //   mid_wire_frame (depth 1, frame 24, body=16, peak_stack=32)
    //   top_wire_batch (depth 2, frame 24, closed-form = 25*S + 9, peak_stack = 64)
    let leaf_summary = CalleeClosedFormSummary {
        name: "leaf_wire_hash".to_string(),
        call_depth: 0,
        frame_bytes: 0,
        step_bound_a: 0,
        step_bound_b: 6,
        peak_stack_bytes: 0,
        callee_saved_preserved: true,
        frame_preserved: true,
    };

    let mid_nssa = "\
fn mid_wire_frame(buf.u8 %in, buf.u8 %out) -> i64 {
  %hdr = buf.load_be.u64 %in, %z
  %h = call_sw @leaf_wire_hash#0123456789abcdef(%hdr)
  %v = simd.vpaddq %h, %hdr
  buf.store_be.u64 %out, %z, %v
  ret %v
}
";
    let mid_synth = synth_closed_form_step_bound(mid_nssa, &[leaf_summary.clone()], 1024)
        .expect("mid_wire_frame closed-form synthesis succeeds");
    assert_eq!(mid_synth.slope_a(), 0);
    assert_eq!(mid_synth.offset_b(), 19); // body 16 + 3 prologue/epilogue/ret
    assert_eq!(mid_synth.call_sw_callees(), &["leaf_wire_hash".to_string()]);
    assert_eq!(mid_synth.call_sw_count(), 1);
    assert_eq!(mid_synth.load_be_count(), 1);
    assert_eq!(mid_synth.store_be_count(), 1);
    assert_eq!(mid_synth.simd_op_count(), 1);
    assert_eq!(mid_synth.max_call_depth(), 1);
    let mid_stack =
        synth_closed_form_stack_bound(24, &[leaf_summary.clone()], mid_synth.call_sw_callees())
            .expect("mid_wire_frame stack bound succeeds");
    assert_eq!(mid_stack, 32); // 24 caller frame + 8 ret slot + 0 leaf stack

    let mid_summary = CalleeClosedFormSummary {
        name: "mid_wire_frame".to_string(),
        call_depth: 1,
        frame_bytes: 24,
        step_bound_a: 0,
        step_bound_b: 16,
        peak_stack_bytes: mid_stack,
        callee_saved_preserved: true,
        frame_preserved: true,
    };

    let top_nssa = "\
@bound 25 * S + 9
fn top_wire_batch(buf.u8 %in, buf.u8 %out, %len: i64) -> i64 {
  %hdr = buf.load_be.u64 %in, %z
  for %i in 0..%len {
    %pkt = buf.load_be.u64 %in, %i
    %res = call_sw @mid_wire_frame#fedcba9876543210(%pkt, %out)
    buf.store_be.u64 %out, %i, %res
  }
  buf.store_be.u64 %out, %z, %hdr
  ret %len
}
";
    let callees = [leaf_summary.clone(), mid_summary];
    let report = build_composed_ext4_validation_report(
        top_nssa,
        24,
        &callees,
        None,
        None,
        DEFAULT_BOUND_MAX_S,
        64,
    )
    .expect("depth-2 non-leaf big-endian wire batch report succeeds");

    assert_eq!(report.schema(), COMPOSED_EXT4_REPORT_SCHEMA);
    assert_eq!(
        report.verification_stage(),
        VCGEN_STAGE_STATIC_PREFLIGHT_ONLY
    );
    assert!(
        !report.admitted(),
        "static report must never claim admitted=true"
    );
    assert!(
        !report.execution_admitted(),
        "static report must honestly set execution_admitted=false"
    );
    assert_eq!(
        report.bound_synthesis_mode(),
        BOUND_SYNTHESIS_MODE_CLOSED_FORM_EXT4
    );
    assert_eq!(report.fn_name(), "top_wire_batch");
    assert_eq!(report.max_call_depth(), 2);
    assert_eq!(report.call_sw_callees(), &["mid_wire_frame".to_string()]);
    assert_eq!(report.call_sw_count(), 1);
    assert_eq!(report.load_be_count(), 2);
    assert_eq!(report.store_be_count(), 2);
    assert_eq!(report.bswap_count(), 0);
    assert_eq!(report.bounded_loop_count(), 1);
    assert_eq!(report.synth_step_bound_a(), 25);
    assert_eq!(report.synth_step_bound_b(), 9);
    assert_eq!(report.synth_peak_stack_bytes(), 64);
    assert!(report.bound_budget_satisfied());
    assert!(report.stack_budget_satisfied());

    let serialized: serde_json::Value =
        serde_json::to_value(&report).expect("serialize composed ext4 report");
    assert_eq!(serialized["execution_admitted"], false);
    assert_eq!(serialized["bound_synthesis_mode"], "closed_form_ext4");
    assert_eq!(serialized["synth_step_bound_a"], 25);
    assert_eq!(serialized["synth_step_bound_b"], 9);
    assert_eq!(serialized["synth_peak_stack_bytes"], 64);

    // Also exercise explicit `bswap.u64` + `load_be`/`store_be` + `call_sw` straight-line caller
    let bswap_caller = "\
fn wire_frame_bswap_caller(buf.u8 %in, buf.u8 %out) -> i64 {
  %raw = buf.load_be.u64 %in, %z
  %swapped = bswap.u64 %raw
  %tag = call_sw @leaf_wire_hash(%swapped)
  %wire = bswap.u64 %tag
  buf.store_be.u64 %out, %z, %wire
  ret %wire
}
";
    let bswap_report = build_composed_ext4_validation_report(
        bswap_caller,
        24,
        &[leaf_summary],
        Some(0),
        Some(17),
        DEFAULT_BOUND_MAX_S,
        64,
    )
    .expect("bswap + load_be + store_be + call_sw caller report succeeds");
    assert_eq!(bswap_report.load_be_count(), 1);
    assert_eq!(bswap_report.store_be_count(), 1);
    assert_eq!(bswap_report.bswap_count(), 2);
    assert_eq!(
        bswap_report.call_sw_callees(),
        &["leaf_wire_hash".to_string()]
    );
    assert_eq!(bswap_report.synth_step_bound_a(), 0);
    assert_eq!(bswap_report.synth_step_bound_b(), 17); // 2 + 1 + 8 + 1 + 2 + 3
    assert_eq!(bswap_report.synth_peak_stack_bytes(), 32);
    assert!(!bswap_report.execution_admitted());
}

#[test]
fn neg_control_ext4_unbounded_underbudgeted_and_clobber_rejected() {
    let certified_mid = CalleeClosedFormSummary {
        name: "mid_wire_frame".to_string(),
        call_depth: 1,
        frame_bytes: 24,
        step_bound_a: 0,
        step_bound_b: 16,
        peak_stack_bytes: 32,
        callee_saved_preserved: true,
        frame_preserved: true,
    };

    // 1. Unbounded `while` loop rejected fail-closed
    let unbounded_while = "\
fn bad_while(%n: i64) -> i64 {
  while %n {
    %n = sub %n, 1
  }
  ret %n
}
";
    let err_while = synth_closed_form_step_bound(unbounded_while, &[], DEFAULT_BOUND_MAX_S)
        .expect_err("unbounded while loop MUST fail closed");
    assert_eq!(err_while.code, E_SYNTH_UNBOUNDED_LOOP);

    // 2. Non-linear nested parameterized `for` loop (`S * S`) rejected fail-closed
    let nested_quad = "\
fn bad_quad(%len: i64) -> i64 {
  for %i in 0..%len {
    for %j in 0..%len {
      %x = add %i, %j
    }
  }
  ret %len
}
";
    let err_quad = synth_closed_form_step_bound(nested_quad, &[], DEFAULT_BOUND_MAX_S)
        .expect_err("quadratic nested for loop MUST fail closed");
    assert_eq!(err_quad.code, E_SYNTH_NONLINEAR_LOOP);

    // 3. Under-reported step bound (25*S + 8 < 25*S + 9, mirroring Lean negA 58 < 59 at S=2) rejected!
    let top_nssa = "\
fn top_under_budget(buf.u8 %in, buf.u8 %out, %len: i64) -> i64 {
  %hdr = buf.load_be.u64 %in, %z
  for %i in 0..%len {
    %pkt = buf.load_be.u64 %in, %i
    %res = call_sw @mid_wire_frame(%pkt, %out)
    buf.store_be.u64 %out, %i, %res
  }
  buf.store_be.u64 %out, %z, %hdr
  ret %len
}
";
    let err_under_step = build_composed_ext4_validation_report(
        top_nssa,
        24,
        &[certified_mid.clone()],
        Some(25),
        Some(8),
        DEFAULT_BOUND_MAX_S,
        64,
    )
    .expect_err("under-reported step bound MUST fail closed");
    assert_eq!(err_under_step.code, E_VCGEN_BOUND_MISMATCH);

    // 4. Under-budgeted stack (56 B < synthesized 64 B) rejected!
    let err_under_stack = build_composed_ext4_validation_report(
        top_nssa,
        24,
        &[certified_mid.clone()],
        Some(25),
        Some(9),
        DEFAULT_BOUND_MAX_S,
        56,
    )
    .expect_err("under-budgeted stack MUST fail closed");
    assert_eq!(err_under_stack.code, E_SYNTH_STACK_BUDGET_EXCEEDED);

    // 5. Uncertified / unknown callee rejected!
    let err_unknown = build_composed_ext4_validation_report(
        top_nssa,
        24,
        &[],
        Some(25),
        Some(9),
        DEFAULT_BOUND_MAX_S,
        64,
    )
    .expect_err("unknown call_sw callee MUST fail closed");
    assert_eq!(err_unknown.code, E_SYNTH_UNCERTIFIED_CALLEE);

    // 6. Clobbering callee (callee_saved_preserved = false, mirroring Lean negB) rejected!
    let mut clobbering = certified_mid.clone();
    clobbering.callee_saved_preserved = false;
    let err_clobber = build_composed_ext4_validation_report(
        top_nssa,
        24,
        &[clobbering],
        Some(25),
        Some(9),
        DEFAULT_BOUND_MAX_S,
        64,
    )
    .expect_err("callee violating callee-saved preservation MUST fail closed");
    assert_eq!(err_clobber.code, E_SYNTH_CALLEE_CLOBBER);

    // 7. Call depth > 2 rejected!
    let mut too_deep = certified_mid;
    too_deep.call_depth = 2;
    let err_depth = build_composed_ext4_validation_report(
        top_nssa,
        24,
        &[too_deep],
        Some(25),
        Some(9),
        DEFAULT_BOUND_MAX_S,
        64,
    )
    .expect_err("call chain exceeding depth 2 MUST fail closed");
    assert_eq!(err_depth.code, E_SYNTH_CALL_DEPTH_EXCEEDED);

    // 8. Misaligned non-leaf caller frame (16 % 16 == 0 != 8) rejected!
    let err_align = synth_closed_form_stack_bound(16, &[], &["mid_wire_frame".to_string()])
        .expect_err("non-leaf frame violating System V 16B alignment MUST fail closed");
    assert_eq!(err_align.code, E_SYNTH_FRAME_ALIGNMENT);
}

#[test]
fn ext5_behavioral_cert_planner_and_live_lean_nld1_export() {
    let scalar_nssa = "\
fn ext5_add_xor(%a: i64, %b: i64) -> i64 {
  %s = i64.add %a, %b
  %x = i64.xor %s, %b
  ret %x
}
";
    let compiled_scalar = noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc(
        scalar_nssa,
        Some("ext5_add_xor"),
    )
    .expect("compile scalar");
    let scalar_plan =
        generate_ext5_behavioral_certificate(scalar_nssa, &compiled_scalar.text_bytes, None)
            .expect("plan scalar")
            .expect("straight-line scalar must produce Ext5 plan");
    assert_eq!(scalar_plan.schema(), EXT5_BEHAVIORAL_CERT_PLAN_SCHEMA);
    assert!(!scalar_plan.admitted());
    assert!(!scalar_plan.execution_admitted());
    assert!(scalar_plan.refines_exact_machine_bytes());
    let decoded_insns = count_decoded_scalar_x86_insns(&compiled_scalar.text_bytes)
        .expect("compiled scalar bytes must decode cleanly");
    assert_eq!(scalar_plan.step_bound(), decoded_insns);
    assert!(
        scalar_plan.step_bound() > 0
            && scalar_plan.step_bound() < compiled_scalar.text_bytes.len() as u64,
        "scalar step_bound must equal exact decoded instruction count, not byte length"
    );
    // Audit2-LOW-1 parity: trailing bytes after `ret` (`0xC3`) MUST be rejected by decoder.
    assert_eq!(
        count_decoded_scalar_x86_insns(&[0x48, 0x89, 0xF8, 0xC3]),
        Some(2)
    );
    assert_eq!(
        count_decoded_scalar_x86_insns(&[0x48, 0x89, 0xF8, 0xC3, 0x90]),
        None
    );
    assert_eq!(
        count_decoded_scalar_x86_insns(&[0x48, 0x89, 0xF8, 0xC3, 0x0F, 0x0B]),
        None
    );
    assert!(matches!(
        scalar_plan.cert_kind(),
        Ext5BehavioralCertKind::StraightLineExt5 { .. }
    ));

    let loop_nssa = "\
fn ext5_loop_sum(%unused: i64) -> i64 {
  %n = const 8
  %step = const 7
  %acc = const 10
  for %i in 0..%n {
    %acc = i64.add %acc, %step
  }
  ret %acc
}
";
    let compiled_loop = noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc(
        loop_nssa,
        Some("ext5_loop_sum"),
    )
    .expect("compile loop");
    let loop_plan =
        generate_ext5_behavioral_certificate(loop_nssa, &compiled_loop.text_bytes, None)
            .expect("plan loop")
            .expect("bounded linear loop must produce Z3-guided Ext5 plan");
    assert!(!loop_plan.admitted());
    assert!(!loop_plan.execution_admitted());
    assert!(
        !loop_plan.refines_exact_machine_bytes(),
        "Audit2-CRITICAL-1: BehavioralHintLoopCert MUST NOT claim machine-code refinement"
    );
    assert_eq!(
        loop_plan.step_bound(),
        u64::MAX,
        "Audit2-CRITICAL-1: BehavioralHintLoopCert MUST NOT fabricate finite machine step_bound"
    );
    assert!(matches!(
        loop_plan.cert_kind(),
        Ext5BehavioralCertKind::HintGuidedBoundedLoop {
            trip_count: 8,
            step_const: 7,
            post_target: 66,
            ..
        }
    ));

    let mem_nssa = "\
fn ext5_mem_load(buf.u8 %ptr) -> i64 {
  %i = const 0
  %v = buf.load.u8 %ptr, %i
  ret %v
}
";
    let compiled_mem = noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc(
        mem_nssa,
        Some("ext5_mem_load"),
    )
    .expect("compile mem");
    assert!(
        generate_ext5_behavioral_certificate(mem_nssa, &compiled_mem.text_bytes, None)
            .expect("mem plan")
            .is_none(),
        "unsupported memory-load fragment must honestly return Ok(None)"
    );

    if let Some(olean_dir) = std::env::var_os("NOBLE_EXT5_TEST_OLEAN_DIR")
        .or_else(|| std::env::var_os(NOBLE_LEAN_OLEAN_DIR_ENV))
        .map(PathBuf::from)
        .filter(|p| p.join("NobleNativeRefineExt5.olean").is_file())
    {
        let scalar_bundle =
            elaborate_and_export_ext5_behavioral_nld1(&scalar_plan, Some(&olean_dir))
                .expect("live Lean 4.35 NLD1 export for StraightLineExt5");
        assert!(!scalar_bundle.nld1_bytes().is_empty());
        assert_eq!(scalar_bundle.step_bound(), scalar_plan.step_bound());
        assert!(scalar_bundle.refines_exact_machine_bytes());
        assert_eq!(
            encode_hex(&scalar_bundle.base_checkpoint().closure_blake3()),
            PINNED_EXT5_SCALAR_CERT_MEANING_BLAKE3
        );
        assert_eq!(scalar_bundle.lean_binary_blake3().len(), 64);
        assert_eq!(scalar_bundle.leanexport_binary_blake3().len(), 64);

        let loop_bundle = elaborate_and_export_ext5_behavioral_nld1(&loop_plan, Some(&olean_dir))
            .expect("live Lean 4.35 NLD1 export for HintGuidedBoundedLoop");
        assert!(!loop_bundle.nld1_bytes().is_empty());
        assert_eq!(loop_bundle.step_bound(), u64::MAX);
        assert!(!loop_bundle.refines_exact_machine_bytes());
    }
    let _ = E_EXT5_BASE_PIN_MISMATCH;
}
