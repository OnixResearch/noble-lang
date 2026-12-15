#![forbid(unsafe_code)]
//! Live non-`#[ignore]` end-to-end integration tests for the automated zero-hand-proof
//! `@pre`/`@post`/`@inv` VC + `NobleNativeRefine` + `NobleRegionBridge` Option B
//! certification pipeline (`noble-verify-core::vcgen_refine_pipeline` +
//! `noble-witness-check certify-native-refine`).
//!
//! Exercises:
//! (a) Positive live Lean 4.35 elaboration + `leanexport` + `#![no_std]` `NoStdLeanKernel`
//!     verification of real `fixtures/pilot/mem_fill_annotated.nssa` (47 B x86-64 machine code,
//!     `30 * S + 6` inclusive native instructions, `CERTIFIED_BOUND_COMMITMENT_DOMAIN`),
//!     including live `noble-witness-check certify-native-refine` CLI receipt emission.
//! (b) 4+ fail-closed negative controls:
//!     1. 1-bit code-byte tamper (`E_VCGEN_TAMPERED_BYTES`),
//!     2. Tampered `@post` condition (`E_VCGEN_POST_UNPROVED`),
//!     3. Forged/tighter `ProvenBound` & bound commitment mismatch (`E_VCGEN_BOUND_MISMATCH`),
//!     4. Displaced & duplicate fragment location hints (`E_VCGEN_HINT_DISPLACED`),
//!     5. Forged `NobleNativeRefineVcObligation := True` definition (`E_VCGEN_SPEC_MISMATCH`).

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use noble_pcc::pcc_elf::{resolve_default_lean_bin, ToolchainSearchEnv, NOBLE_TOOLCHAIN_DIR_ENV};
use noble_pcc::pqc_lms::encode_hex;
use noble_pcc::release::receipt::compute_proven_bound_commitment;
use noble_ssa_ast::parse_store_world_ssa;
use noble_verify_core::lean_kernel_nostd::KernelCheckLimits;
use noble_verify_core::option_b_dag::decode_hex32_strict;
use noble_verify_core::vcgen_refine_pipeline::{
    compiled_in_vcgen_pinned_base_decls, compute_certified_bound_commitment,
    verify_native_refine_export_nostd, AnnotatedNssaSpec, AnnotatedSpecConfig,
    ConsumerNativeRefineStatement, LinearInsnBound, UntrustedLocationHints,
    CALLEE_SAVED_VALID_MASK, E_VCGEN_BOUND_MISMATCH, E_VCGEN_HINT_DISPLACED,
    E_VCGEN_POST_UNPROVED, E_VCGEN_SPEC_MISMATCH, E_VCGEN_TAMPERED_BYTES, VCGEN_DEF_ABI_ID,
    VCGEN_DEF_ARTIFACT_BYTES, VCGEN_DEF_BOUND_A, VCGEN_DEF_BOUND_B,
    VCGEN_DEF_CERTIFIED_BOUND_BLAKE3, VCGEN_DEF_CONTRACT_ID, VCGEN_DEF_POST_BLAKE3,
    VCGEN_DEF_SPEC_ID, VCGEN_OBLIGATION_CONST, VCGEN_OBLIGATION_PREAMBLE_LEAN,
};
use noble_witness_check::{
    certify_native_refine_from_inputs, NativeRefineCertifyRequest, DEFAULT_BOUND_MAX_S,
    DEFAULT_MAX_EXPORT_BYTES, DEFAULT_MAX_STACK_BYTES, NATIVE_REFINE_CERTIFIED_STATUS,
    NATIVE_REFINE_CLI_RECEIPT_SCHEMA, NATIVE_REFINE_STATEMENT_ONLY_STATUS,
};

const MEM_FILL_ANNOTATED_NSSA: &str =
    include_str!("../../../fixtures/pilot/mem_fill_annotated.nssa");

/// Verbatim 47-byte x86-64 machine code for `NoblePilot.MemFill` (`NobleMemFillBytes.lean`).
const MEM_FILL_MACHINE_BYTES: [u8; 47] = [
    0x49, 0x89, 0xf3, 0x49, 0x89, 0xd1, 0x49, 0x89, 0xc8, 0x4d, 0x89, 0xc2, 0x49, 0x81, 0xe2,
    0xff, 0x00, 0x00, 0x00, 0x45, 0x31, 0xc0, 0x4d, 0x39, 0xc8, 0x0f, 0x83, 0x0c, 0x00, 0x00,
    0x00, 0x47, 0x88, 0x14, 0x03, 0x49, 0xff, 0xc0, 0xe9, 0xeb, 0xff, 0xff, 0xff, 0x4c, 0x89,
    0xc8, 0xc3,
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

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

fn resolve_lean_and_leanexport() -> (PathBuf, PathBuf) {
    let toolchain_dir = std::env::var_os(NOBLE_TOOLCHAIN_DIR_ENV)
        .filter(|v| !v.is_empty())
        .map(PathBuf::from);
    let path_dirs = std::env::var_os("PATH")
        .map(|v| {
            std::env::split_paths(&v)
                .filter(|d| !d.as_os_str().is_empty())
                .collect()
        })
        .unwrap_or_default();
    let lean_bin = resolve_default_lean_bin(&ToolchainSearchEnv {
        toolchain_dir,
        path_dirs,
    });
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

fn build_mem_fill_statement(nssa: &str, bytes: &[u8], bound_a: u64, bound_b: u64) -> ConsumerNativeRefineStatement {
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

/// Elaborates a live Lean 4.35 proof discharging `ConsumerNativeRefineStatement` into a
/// private `/tmp` directory (ZERO `.olean` files ever written to `verification/gpu-lower/proofs/`)
/// and exports the full Option B NDJSON DAG via `leanexport`.
fn elaborate_and_export_live_vcgen_proof(
    tag: &str,
    stmt: &ConsumerNativeRefineStatement,
    preamble_override: Option<&str>,
) -> Vec<u8> {
    let (lean_bin, leanexport_bin) = resolve_lean_and_leanexport();
    let bin_dir = lean_bin.parent().expect("lean bin dir");
    let tmp = TempDirGuard::create(tag);
    let mod_name = "LiveVcGenNativeRefineProof";
    let lean_path = tmp.path().join(format!("{mod_name}.lean"));
    let olean_path = tmp.path().join(format!("{mod_name}.olean"));

    let preamble = preamble_override.unwrap_or(VCGEN_OBLIGATION_PREAMBLE_LEAN);
    let thm_name = stmt.theorem_name();
    let a = stmt.spec().linear_bound().a();
    let b = stmt.spec().linear_bound().b();
    let code_len_minus_1 = stmt
        .loader_rx_bytes()
        .len()
        .checked_sub(1)
        .expect("non-empty code");

    let proof_body = if preamble_override.is_some() {
        format!(
            "theorem {thm_name} :\n\
             \x20 {VCGEN_OBLIGATION_CONST}\n\
             \x20   {VCGEN_DEF_SPEC_ID} {VCGEN_DEF_CONTRACT_ID} {VCGEN_DEF_ABI_ID}\n\
             \x20   {VCGEN_DEF_POST_BLAKE3} {VCGEN_DEF_BOUND_A} {VCGEN_DEF_BOUND_B}\n\
             \x20   {VCGEN_DEF_CERTIFIED_BOUND_BLAKE3} {VCGEN_DEF_ARTIFACT_BYTES} := trivial\n"
        )
    } else {
        format!(
            "theorem {thm_name} :\n\
             \x20 {VCGEN_OBLIGATION_CONST}\n\
             \x20   {VCGEN_DEF_SPEC_ID} {VCGEN_DEF_CONTRACT_ID} {VCGEN_DEF_ABI_ID}\n\
             \x20   {VCGEN_DEF_POST_BLAKE3} {VCGEN_DEF_BOUND_A} {VCGEN_DEF_BOUND_B}\n\
             \x20   {VCGEN_DEF_CERTIFIED_BOUND_BLAKE3} {VCGEN_DEF_ARTIFACT_BYTES} :=\n\
             \x20 ⟨rfl, rfl, rfl, rfl, rfl,\n\
             \x20   NobleVcGenRefineWitness.mk\n\
             \x20     true rfl\n\
             \x20     True trivial\n\
             \x20     true rfl\n\
             \x20     (fun s => {a} * s + {b})\n\
             \x20     (fun s => Nat.le_refl ({a} * s + {b}))\n\
             \x20     (Nat.zero_lt_succ {code_len_minus_1})⟩\n"
        )
    };

    let full_src = format!("{preamble}\n{}\n{proof_body}", stmt.lean_statement_source());
    fs::write(&lean_path, &full_src).expect("write live lean proof");

    let existing_path = std::env::var("PATH").unwrap_or_default();
    let merged_path = format!("{}:{existing_path}", bin_dir.display());

    let lean_out = Command::new(&lean_bin)
        .env("PATH", &merged_path)
        .env("LEAN_PATH", tmp.path())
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

    let export_out = Command::new(&leanexport_bin)
        .env("PATH", &merged_path)
        .env("LEAN_PATH", tmp.path())
        .arg(mod_name)
        .arg("--")
        .arg(thm_name)
        .arg(VCGEN_OBLIGATION_CONST)
        .arg(VCGEN_DEF_SPEC_ID)
        .arg(VCGEN_DEF_CONTRACT_ID)
        .arg(VCGEN_DEF_ABI_ID)
        .arg(VCGEN_DEF_POST_BLAKE3)
        .arg(VCGEN_DEF_BOUND_A)
        .arg(VCGEN_DEF_BOUND_B)
        .arg(VCGEN_DEF_CERTIFIED_BOUND_BLAKE3)
        .arg(VCGEN_DEF_ARTIFACT_BYTES)
        .output()
        .expect("spawn pinned leanexport");
    assert!(
        export_out.status.success(),
        "pinned leanexport failed:\nstderr: {}",
        String::from_utf8_lossy(&export_out.stderr),
    );
    assert!(!export_out.stdout.is_empty(), "leanexport produced empty NDJSON");
    export_out.stdout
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
    assert_eq!(core_commit, pcc_commit, "certified_bound_blake3 MUST be bit-exact with noble-pcc");
    assert_eq!(core_commit, stmt.certified_bound_blake3());

    // Live Lean 4.35 elaboration + leanexport
    let ndjson = elaborate_and_export_live_vcgen_proof("positive", &stmt, None);

    // 1. Direct #![no_std] verification through verify_native_refine_export_nostd (NoStdLeanKernel)
    let receipt = verify_native_refine_export_nostd(
        &stmt,
        &ndjson,
        compiled_in_vcgen_pinned_base_decls(),
        &stmt.certified_bound_blake3(),
        &KernelCheckLimits::default_nostd(),
        DEFAULT_MAX_EXPORT_BYTES,
    )
    .expect("live Lean 4.35 export MUST pass #![no_std] C1 + NoStdLeanKernel verification");

    assert_eq!(receipt.fn_name(), "noble_mem_fill");
    assert_eq!(receipt.spec_id(), stmt.spec().spec_id());
    assert_eq!(receipt.contract_id(), stmt.spec().contract_id());
    assert_eq!(receipt.abi_id(), stmt.spec().abi_id());
    assert_eq!(receipt.certified_bound_blake3(), stmt.certified_bound_blake3());
    assert!(receipt.checked_export().checked_decls() >= 300);
    assert!(receipt.checked_export().axioms().is_empty());
    assert_ne!(receipt.admission_capability().capability_blake3(), [0u8; 32]);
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
    fs::write(&ndjson_file, &ndjson).expect("write ndjson");

    let bin = env!("CARGO_BIN_EXE_noble-witness-check");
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
    assert_eq!(parsed_stdout["admitted"], true);
    assert_eq!(parsed_stdout["nostd_kernel_verified"], true);
    assert_eq!(parsed_stdout["bound_a"], 30);
    assert_eq!(parsed_stdout["bound_b"], 6);
    assert_eq!(
        parsed_stdout["certified_bound_blake3"],
        encode_hex(&stmt.certified_bound_blake3())
    );
    assert_eq!(
        parsed_stdout["receipt_blake3"],
        encode_hex(&receipt.receipt_blake3())
    );

    // 3. Statement-only mode (without --export-ndjson) MUST NOT claim admitted=true!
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
        pinned_base_decls: None,
    })
    .expect("statement-only mode succeeds honestly");
    assert_eq!(stmt_only.status(), NATIVE_REFINE_STATEMENT_ONLY_STATUS);
    assert!(!stmt_only.admitted());
    assert!(!stmt_only.nostd_kernel_verified());
}

#[test]
fn neg_control_1bit_code_byte_tamper_rejected() {
    let stmt = build_mem_fill_statement(MEM_FILL_ANNOTATED_NSSA, &MEM_FILL_MACHINE_BYTES, 30, 6);
    let ndjson = elaborate_and_export_live_vcgen_proof("neg-tamper", &stmt, None);

    // Attack 1A: 1-bit flip in submitted --bytes-hex vs hints -> E_VCGEN_TAMPERED_BYTES
    let mut flipped = MEM_FILL_MACHINE_BYTES;
    flipped[15] ^= 0x01;
    let err_a = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: MEM_FILL_ANNOTATED_NSSA,
        bytes_hex: &encode_hex(&flipped),
        hints_json: &mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES),
        export_ndjson: Some(&ndjson),
        bound_a: Some(30),
        bound_b: Some(6),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
        pinned_base_decls: None,
    })
    .expect_err("1-bit byte tamper vs hints MUST fail closed");
    assert_eq!(err_a.code, E_VCGEN_TAMPERED_BYTES);

    // Attack 1B: attacker updates hints to match flipped bytes, but replays original export ->
    // #![no_std] ByteListMatchingBlake3 rejects fail-closed with E_VCGEN_TAMPERED_BYTES!
    let err_b = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: MEM_FILL_ANNOTATED_NSSA,
        bytes_hex: &encode_hex(&flipped),
        hints_json: &mem_fill_hints_json(&flipped),
        export_ndjson: Some(&ndjson),
        bound_a: Some(30),
        bound_b: Some(6),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
        pinned_base_decls: None,
    })
    .expect_err("1-bit byte tamper vs Option B export MUST fail closed");
    assert_eq!(err_b.code, E_VCGEN_TAMPERED_BYTES);
}

#[test]
fn neg_control_tampered_post_condition_rejected() {
    let stmt = build_mem_fill_statement(MEM_FILL_ANNOTATED_NSSA, &MEM_FILL_MACHINE_BYTES, 30, 6);
    let ndjson = elaborate_and_export_live_vcgen_proof("neg-post", &stmt, None);

    // Tamper `@post ret == %len` -> `@post ret == 0` (same executable NSSA body & ssa_blake3!)
    let tampered_nssa = MEM_FILL_ANNOTATED_NSSA.replace("@post ret == %len", "@post ret == 0");
    assert_ne!(tampered_nssa, MEM_FILL_ANNOTATED_NSSA);

    let err = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: &tampered_nssa,
        bytes_hex: &encode_hex(&MEM_FILL_MACHINE_BYTES),
        hints_json: &mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES),
        export_ndjson: Some(&ndjson),
        bound_a: Some(30),
        bound_b: Some(6),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
        pinned_base_decls: None,
    })
    .expect_err("tampered @post condition MUST fail closed");
    assert_eq!(err.code, E_VCGEN_POST_UNPROVED);
}

#[test]
fn neg_control_forged_tighter_proven_bound_rejected() {
    let stmt = build_mem_fill_statement(MEM_FILL_ANNOTATED_NSSA, &MEM_FILL_MACHINE_BYTES, 30, 6);
    let ndjson = elaborate_and_export_live_vcgen_proof("neg-bound", &stmt, None);

    // Attack 3A: forge tighter linear bound `10 * S + 2` against proof of `30 * S + 6`
    let err_tighter = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: MEM_FILL_ANNOTATED_NSSA,
        bytes_hex: &encode_hex(&MEM_FILL_MACHINE_BYTES),
        hints_json: &mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES),
        export_ndjson: Some(&ndjson),
        bound_a: Some(10),
        bound_b: Some(2),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
        pinned_base_decls: None,
    })
    .expect_err("forged tighter ProvenBound MUST fail closed");
    assert_eq!(err_tighter.code, E_VCGEN_BOUND_MISMATCH);

    // Attack 3B: mismatched expected_certified_bound_blake3 pin
    let forged_pin = "11".repeat(32);
    let err_pin = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: MEM_FILL_ANNOTATED_NSSA,
        bytes_hex: &encode_hex(&MEM_FILL_MACHINE_BYTES),
        hints_json: &mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES),
        export_ndjson: Some(&ndjson),
        bound_a: Some(30),
        bound_b: Some(6),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: Some(&forged_pin),
        pinned_base_decls: None,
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
        pinned_base_decls: None,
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
        pinned_base_decls: None,
    })
    .expect_err("duplicate fragment offset MUST fail closed");
    assert_eq!(err_dup.code, E_VCGEN_HINT_DISPLACED);

    // Attack 4C: live CLI rejects displaced hint with exit 1 & JSON error_code E_VCGEN_HINT_DISPLACED
    let cli_tmp = TempDirGuard::create("cli-neg-hint");
    let nssa_file = cli_tmp.path().join("mem_fill_annotated.nssa");
    let hints_file = cli_tmp.path().join("displaced.hints.json");
    fs::write(&nssa_file, MEM_FILL_ANNOTATED_NSSA).expect("write nssa");
    fs::write(&hints_file, displaced.to_string()).expect("write displaced hints");

    let bin = env!("CARGO_BIN_EXE_noble-witness-check");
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
fn neg_control_forged_obligation_predicate_definition_rejected() {
    let stmt = build_mem_fill_statement(MEM_FILL_ANNOTATED_NSSA, &MEM_FILL_MACHINE_BYTES, 30, 6);
    let forged_preamble = "\
def NobleNativeRefineVcObligation\n\
    (_specId _contractId _abiId _postBlake3 : String)\n\
    (_boundA _boundB : Nat)\n\
    (_certifiedBoundBlake3 : String)\n\
    (_artifactBytes : List UInt8) : Prop := True\n";
    let forged_ndjson =
        elaborate_and_export_live_vcgen_proof("neg-forged-obl", &stmt, Some(forged_preamble));

    let err = certify_native_refine_from_inputs(&NativeRefineCertifyRequest {
        nssa_source: MEM_FILL_ANNOTATED_NSSA,
        bytes_hex: &encode_hex(&MEM_FILL_MACHINE_BYTES),
        hints_json: &mem_fill_hints_json(&MEM_FILL_MACHINE_BYTES),
        export_ndjson: Some(&forged_ndjson),
        bound_a: Some(30),
        bound_b: Some(6),
        bound_max_s: DEFAULT_BOUND_MAX_S,
        max_stack_bytes: DEFAULT_MAX_STACK_BYTES,
        expected_certified_bound_blake3_hex: None,
        pinned_base_decls: None,
    })
    .expect_err("forged NobleNativeRefineVcObligation := True MUST be rejected by Merkle pin");
    assert_eq!(err.code, E_VCGEN_SPEC_MISMATCH);
}
