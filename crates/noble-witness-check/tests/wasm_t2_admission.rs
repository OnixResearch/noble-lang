#![forbid(unsafe_code)]
//! Standalone Consumer `T2_PORTABLE_BYTECODE` WebAssembly PCC Admission & Negative Control Tests
//! (`r[WASMCT-PCC-01]`, `r[METAAUD-WASM-01]`).
//!
//! Zero dependency on `noble-lower` — exercises the standalone TCB admission path strictly via
//! `noble-witness-check::option_b::wasm_t2` + `noble-pcc` + Verus-verified `wasm_interp_core`.

use noble_verify_core::pqc_lms::{
    shake256_32, LmsPublicKey, LmsSignature, LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
};
use noble_witness_check::option_b::wasm_t2::{
    build_wasm_t2_optb_ast, build_wasm_t2_statement, compute_wasm_t2_receipt_blake3,
    execute_verified_wasm_t2, verify_wasm_t2_receipt_standalone,
    verify_wasm_t2_receipt_with_lms_proof, wasm_t2_lms_signing_message, ConsumerWasmT2Spec,
    ResidualAssumption, UntrustedWasmT2ReceiptInput, WasmCoreVal, WasmImportAllowlistPolicy,
    WasmT2ExecutionMode, E_WASM_T2_BINDING_MISMATCH, E_WASM_T2_EXPORT_NOT_FOUND,
    E_WASM_T2_FORBIDDEN_AXIOM, E_WASM_T2_INVALID_EXPORT_NAME, E_WASM_T2_KERNEL_GATE_FAILED,
    E_WASM_T2_LMS_AUTH_FAILED, E_WASM_T2_MISSING_HOST_JIT_RESIDUAL,
    E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL, E_WASM_T2_RECEIPT_DIGEST_MISMATCH,
    E_WASM_T2_RESIDUAL_MISMATCH, E_WASM_T2_ROGUE_IMPORT, E_WASM_T2_SEMANTICS_MISMATCH,
    E_WASM_T2_TIER_FORBIDDEN, E_WASM_T2_ULEB128_OVERFLOW, E_WASM_T2_UNGUARDED_WRAP,
    E_WASM_T2_UNSUPPORTED_EXEC_MODE, E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN, WASM_CORE_PAGE_SIZE,
    WASM_T2_LIVE_REPLAYED_MODE, WASM_T2_NANODA_STACK_BYTES, WASM_T2_PERMITTED_AXIOMS,
    WASM_T2_RECEIPT_SCHEMA, WASM_T2_SEMANTICS_MODULE, WASM_T2_SOUNDNESS_THEOREM,
    WASM_T2_STRUCTURAL_ONLY_MODE, WASM_T2_TIER_CANONICAL,
};

struct TestLmsH5 {
    tree_i: [u8; 16],
    seed: [u8; 32],
    nodes: [[u8; 32]; 64],
}

impl TestLmsH5 {
    fn ots_secret(seed: &[u8; 32], tree_i: &[u8; 16], q: u32, i: u16) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(&q.to_be_bytes());
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = 0xff;
        buf[23..55].copy_from_slice(seed);
        shake256_32(&buf)
    }

    fn chain_step(tree_i: &[u8; 16], q_be: &[u8; 4], i: u16, j: u8, tmp: &[u8; 32]) -> [u8; 32] {
        let mut buf = [0u8; 55];
        buf[0..16].copy_from_slice(tree_i);
        buf[16..20].copy_from_slice(q_be);
        buf[20..22].copy_from_slice(&i.to_be_bytes());
        buf[22] = j;
        buf[23..55].copy_from_slice(tmp);
        shake256_32(&buf)
    }

    fn from_seed(tree_i: [u8; 16], seed: [u8; 32]) -> Self {
        let mut nodes = [[0u8; 32]; 64];
        for q in 0u32..32 {
            let q_be = q.to_be_bytes();
            let mut kc = [0u8; 22 + LMOTS_P * 32];
            kc[0..16].copy_from_slice(&tree_i);
            kc[16..20].copy_from_slice(&q_be);
            kc[20..22].copy_from_slice(&[0x80, 0x80]);
            for i in 0..LMOTS_P {
                let mut tmp = Self::ots_secret(&seed, &tree_i, q, i as u16);
                for j in 0u8..255u8 {
                    tmp = Self::chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                }
                kc[22 + i * 32..22 + (i + 1) * 32].copy_from_slice(&tmp);
            }
            let k_pub = shake256_32(&kc);
            let mut leaf_in = [0u8; 54];
            let r = 32 + q;
            leaf_in[0..16].copy_from_slice(&tree_i);
            leaf_in[16..20].copy_from_slice(&r.to_be_bytes());
            leaf_in[20..22].copy_from_slice(&[0x82, 0x82]);
            leaf_in[22..54].copy_from_slice(&k_pub);
            nodes[r as usize] = shake256_32(&leaf_in);
        }
        for r in (1..32).rev() {
            let mut buf = [0u8; 86];
            buf[0..16].copy_from_slice(&tree_i);
            buf[16..20].copy_from_slice(&(r as u32).to_be_bytes());
            buf[20..22].copy_from_slice(&[0x83, 0x83]);
            buf[22..54].copy_from_slice(&nodes[2 * r]);
            buf[54..86].copy_from_slice(&nodes[2 * r + 1]);
            nodes[r] = shake256_32(&buf);
        }
        Self {
            tree_i,
            seed,
            nodes,
        }
    }

    fn public_key(&self) -> LmsPublicKey {
        let mut raw = [0u8; 56];
        raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        raw[8..24].copy_from_slice(&self.tree_i);
        raw[24..56].copy_from_slice(&self.nodes[1]);
        LmsPublicKey::from_bytes(&raw).expect("valid LMS pk")
    }

    fn sign(&self, q: u32, c: [u8; 32], msg: &[u8]) -> LmsSignature {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&self.tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&[0x81, 0x81]);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let mut sum: u16 = 0;
        for &b in &q_hash {
            sum += 255 - u16::from(b);
        }
        let mut q_cksm = [0u8; LMOTS_P];
        q_cksm[0..32].copy_from_slice(&q_hash);
        q_cksm[32..34].copy_from_slice(&sum.to_be_bytes());

        let mut sig = Vec::with_capacity(1292);
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for (i, &a) in q_cksm.iter().enumerate() {
            let mut tmp = Self::ots_secret(&self.seed, &self.tree_i, q, i as u16);
            for j in 0..a {
                tmp = Self::chain_step(&self.tree_i, &q_be, i as u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut r = (32 + q) as usize;
        for _ in 0..5 {
            sig.extend_from_slice(&self.nodes[r ^ 1]);
            r >>= 1;
        }
        LmsSignature::from_bytes(&sig).expect("valid LMS sig")
    }
}

/// Build a valid self-contained WASM 1.0 binary (`(func (export "add_i64") (param i64 i64) (result i64) local.get 0; local.get 1; i64.add)`
/// with bounded 1..4 page defined memory and ZERO imports).
fn build_pure_add_wasm_bytes() -> Vec<u8> {
    vec![
        0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, // magic + version 1
        0x01, 0x07, 0x01, 0x60, 0x02, 0x7e, 0x7e, 0x01, 0x7e, // Type: (i64, i64) -> i64
        0x03, 0x02, 0x01, 0x00, // Function: func 0 -> type 0
        0x05, 0x04, 0x01, 0x01, 0x01, 0x04, // Memory: 1..4 pages
        0x07, 0x0b, 0x01, 0x07, b'a', b'd', b'd', b'_', b'i', b'6', b'4', 0x00, 0x00, // Export "add_i64"
        0x0a, 0x09, 0x01, 0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x7c, 0x0b, // Code: local.get 0; local.get 1; i64.add; end
    ]
}

/// Build a valid WASM 1.0 binary importing `env.memory` (min 1 page) and exporting `add_i64`.
fn build_env_memory_add_wasm_bytes() -> Vec<u8> {
    vec![
        0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, // magic + version 1
        0x01, 0x07, 0x01, 0x60, 0x02, 0x7e, 0x7e, 0x01, 0x7e, // Type: (i64, i64) -> i64
        0x02, 0x0f, 0x01, // Import section (1 entry)
        0x03, b'e', b'n', b'v', // module "env"
        0x06, b'm', b'e', b'm', b'o', b'r', b'y', // field "memory"
        0x02, 0x00, 0x01, // memory, min=1
        0x03, 0x02, 0x01, 0x00, // Function: func 0 -> type 0
        0x07, 0x0b, 0x01, 0x07, b'a', b'd', b'd', b'_', b'i', b'6', b'4', 0x00, 0x00, // Export "add_i64"
        0x0a, 0x09, 0x01, 0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x7c, 0x0b, // Code
    ]
}

/// Build a malicious WASM 1.0 binary importing a rogue host function `env.host_exec_shell`.
fn build_rogue_host_import_wasm_bytes() -> Vec<u8> {
    vec![
        0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
        0x01, 0x07, 0x01, 0x60, 0x02, 0x7e, 0x7e, 0x01, 0x7e,
        0x02, 0x17, 0x01,
        0x03, b'e', b'n', b'v',
        0x0f, b'h', b'o', b's', b't', b'_', b'e', b'x', b'e', b'c', b'_', b's', b'h', b'e', b'l', b'l',
        0x00, 0x00, // func import type 0!
        0x03, 0x02, 0x01, 0x00,
        0x07, 0x0b, 0x01, 0x07, b'a', b'd', b'd', b'_', b'i', b'6', b'4', 0x00, 0x01,
        0x0a, 0x09, 0x01, 0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x7c, 0x0b,
    ]
}

/// Build a WASM 1.0 binary containing an UNGUARDED `i32.wrap_i64` (`0xA7`) in an unexported helper!
fn build_unguarded_wrap_wasm_bytes() -> Vec<u8> {
    vec![
        0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
        0x01, 0x0c, 0x02,
        0x60, 0x01, 0x7e, 0x01, 0x7f, // type 0: (i64) -> i32
        0x60, 0x02, 0x7e, 0x7e, 0x01, 0x7e, // type 1: (i64, i64) -> i64
        0x03, 0x03, 0x02, 0x00, 0x01, // func 0 -> type 0, func 1 -> type 1
        0x07, 0x0b, 0x01, 0x07, b'a', b'd', b'd', b'_', b'i', b'6', b'4', 0x00, 0x01,
        0x0a, 0x0f, 0x02,
        0x05, 0x00, 0x20, 0x00, 0xa7, 0x0b, // func 0: UNGUARDED local.get 0; i32.wrap_i64; end
        0x07, 0x00, 0x20, 0x00, 0x20, 0x01, 0x7c, 0x0b, // func 1: add_i64
    ]
}

fn sample_ids() -> ([u8; 32], [u8; 32], [u8; 32], [u8; 32]) {
    ([0x11u8; 32], [0x22u8; 32], [0x33u8; 32], [0x44u8; 32])
}

#[test]
fn positive_t2_admission_host_jit_and_verified_interp_zero_jit_execution() {
    let (spec_id, contract_id, abi_id, ssa_blake3) = sample_ids();
    let wasm = build_pure_add_wasm_bytes();
    let host_jit_residuals = ResidualAssumption::mandatory_for_host_jit();

    // 1. HostWasmJit mode (default browser/Bun T2_PORTABLE_BYTECODE)
    let spec = ConsumerWasmT2Spec {
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        export_name: "add_i64",
        wasm_bytes: &wasm,
        import_policy: WasmImportAllowlistPolicy::DenyAll,
        execution_mode: WasmT2ExecutionMode::HostWasmJit,
        declared_residuals: &host_jit_residuals,
    };
    let stmt = build_wasm_t2_statement(&spec).expect("build consumer T2 statement");
    let optb_ast = build_wasm_t2_optb_ast(&stmt, "wasmArtifactBytes", "wasmCoreExpr");
    assert!(stmt
        .lean_statement_signature()
        .contains("NobleCoreWasmModuleSem.validateWasmModule"));
    assert!(stmt
        .lean_statement_signature()
        .contains("NobleCoreWasmModuleSem.canonicalWasmT2Boundary"));
    assert!(format!("{optb_ast:?}").contains("NobleCoreWasmModuleSem.validateWasmModule"));

    let expected_receipt_b3 = compute_wasm_t2_receipt_blake3(&stmt, true);
    let untrusted = UntrustedWasmT2ReceiptInput {
        schema: WASM_T2_RECEIPT_SCHEMA,
        verification_tier: WASM_T2_TIER_CANONICAL,
        semantics_module: WASM_T2_SEMANTICS_MODULE,
        soundness_theorem: WASM_T2_SOUNDNESS_THEOREM,
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        wasm_raw_blake3: *stmt.wasm_raw_blake3(),
        artifact_blake3: *stmt.artifact_blake3(),
        statement_blake3: *stmt.statement_blake3(),
        export_name: "add_i64",
        residual_assumptions: &host_jit_residuals,
        axioms: &WASM_T2_PERMITTED_AXIOMS,
        nanoda_passed: true,
        nanoda_stack_size_bytes: WASM_T2_NANODA_STACK_BYTES,
        con_ron_passed: true,
        leanchecker_paranoid_passed: true,
        live_replayed: true,
        receipt_blake3: Some(expected_receipt_b3),
    };
    let (witness, _structural) =
        verify_wasm_t2_receipt_standalone(&spec, &untrusted).expect("structural check valid T2 HostWasmJit");
    assert_eq!(witness.verification_tier(), "T2_PORTABLE_BYTECODE");
    assert_eq!(witness.verification_mode(), WASM_T2_STRUCTURAL_ONLY_MODE);
    assert_eq!(witness.semantics_module(), "NobleCoreWasmModuleSem");
    assert_eq!(
        witness.soundness_theorem(),
        "NobleCoreWasmModuleSem.validateWasmModule_sound"
    );
    assert!(witness.host_wasm_jit_outside_lean_tcb());
    assert!(witness
        .residual_assumptions()
        .contains(&"host_wasm_jit_outside_lean_tcb"));
    // P0-1: untrusted caller booleans (all true!) MUST NEVER mint admitted/independent_kernel_verified!
    assert!(!witness.admitted());
    assert!(!witness.live_replayed());
    assert!(!witness.independent_kernel_verified());

    // Real SP 800-208 LMS authentication over consumer statement mints independent_kernel_verified: true!
    let signer = TestLmsH5::from_seed([0x21u8; 16], [0x55u8; 32]);
    let pk = signer.public_key();
    let host_sig = signer.sign(0, [0x77u8; 32], &wasm_t2_lms_signing_message(&stmt));
    let (host_auth_witness, host_auth_admitted) =
        verify_wasm_t2_receipt_with_lms_proof(&spec, &pk, &host_sig)
            .expect("LMS-authenticated HostWasmJit admission");
    assert_eq!(host_auth_witness.verification_mode(), WASM_T2_LIVE_REPLAYED_MODE);
    assert!(host_auth_witness.admitted());
    assert!(host_auth_witness.live_replayed());
    assert!(host_auth_witness.independent_kernel_verified());

    // P1-2: HostWasmJit admitted receipt MUST be refused by execute_verified_wasm_t2!
    let mut mem_jit = vec![0u8; WASM_CORE_PAGE_SIZE as usize];
    let err_jit_mode = execute_verified_wasm_t2(
        &host_auth_admitted,
        &wasm,
        &[WasmCoreVal::I64(1), WasmCoreVal::I64(2)],
        &mut mem_jit,
        1,
        10_000,
    )
    .expect_err("HostWasmJit mode MUST be rejected by VerifiedWasmInterpCore executor");
    assert_eq!(err_jit_mode.code, E_WASM_T2_UNSUPPORTED_EXEC_MODE);

    // 2. Zero-JIT VerifiedWasmInterpCore mode: structural check is NOT executable;
    //    LMS-authenticated receipt IS admitted and executes cleanly inside Verus wasm_interp_core!
    let interp_residuals = ResidualAssumption::mandatory_for_verified_interp();
    let interp_spec = ConsumerWasmT2Spec {
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        export_name: "add_i64",
        wasm_bytes: &wasm,
        import_policy: WasmImportAllowlistPolicy::DenyAll,
        execution_mode: WasmT2ExecutionMode::VerifiedWasmInterpCore,
        declared_residuals: &interp_residuals,
    };
    let interp_stmt = build_wasm_t2_statement(&interp_spec).expect("build VerifiedWasmInterpCore stmt");
    assert!(
        interp_stmt
            .lean_statement_signature()
            .contains("hostWasmJitOutsideLeanTcb = false"),
        "VerifiedWasmInterpCore statement must reflect hostWasmJitOutsideLeanTcb = false"
    );
    let interp_untrusted = UntrustedWasmT2ReceiptInput {
        schema: WASM_T2_RECEIPT_SCHEMA,
        verification_tier: WASM_T2_TIER_CANONICAL,
        semantics_module: WASM_T2_SEMANTICS_MODULE,
        soundness_theorem: WASM_T2_SOUNDNESS_THEOREM,
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        wasm_raw_blake3: *interp_stmt.wasm_raw_blake3(),
        artifact_blake3: *interp_stmt.artifact_blake3(),
        statement_blake3: *interp_stmt.statement_blake3(),
        export_name: "add_i64",
        residual_assumptions: &interp_residuals,
        axioms: &WASM_T2_PERMITTED_AXIOMS,
        nanoda_passed: true,
        nanoda_stack_size_bytes: WASM_T2_NANODA_STACK_BYTES,
        con_ron_passed: true,
        leanchecker_paranoid_passed: true,
        live_replayed: true, // Even with all-true booleans, untrusted receipt cannot execute!
        receipt_blake3: None,
    };
    let (interp_witness, interp_structural) =
        verify_wasm_t2_receipt_standalone(&interp_spec, &interp_untrusted)
            .expect("structural check VerifiedWasmInterpCore");
    assert!(!interp_witness.host_wasm_jit_outside_lean_tcb());
    assert!(interp_witness
        .residual_assumptions()
        .contains(&"wasm_verified_interpreter"));
    assert_eq!(interp_witness.verification_mode(), WASM_T2_STRUCTURAL_ONLY_MODE);
    assert!(!interp_witness.admitted());
    assert!(!interp_witness.live_replayed());
    assert!(!interp_witness.independent_kernel_verified());

    // P1-2: Unverified structural receipt MUST be rejected by execute_verified_wasm_t2!
    let mut mem = vec![0u8; WASM_CORE_PAGE_SIZE as usize];
    let err_unverified_exec = execute_verified_wasm_t2(
        &interp_structural,
        &wasm,
        &[WasmCoreVal::I64(40), WasmCoreVal::I64(2)],
        &mut mem,
        1,
        10_000,
    )
    .expect_err("structural-only unverified receipt MUST NOT execute");
    assert_eq!(err_unverified_exec.code, E_WASM_T2_UNVERIFIED_EXEC_FORBIDDEN);

    // Authenticated via real SP 800-208 LMS signature -> executes cleanly!
    let interp_sig = signer.sign(1, [0x88u8; 32], &wasm_t2_lms_signing_message(&interp_stmt));
    let (interp_auth_witness, interp_admitted) =
        verify_wasm_t2_receipt_with_lms_proof(&interp_spec, &pk, &interp_sig)
            .expect("LMS-authenticated VerifiedWasmInterpCore admission");
    assert!(interp_auth_witness.admitted());
    assert!(interp_auth_witness.independent_kernel_verified());
    assert_eq!(interp_auth_witness.verification_mode(), WASM_T2_LIVE_REPLAYED_MODE);

    let exec = execute_verified_wasm_t2(
        &interp_admitted,
        &wasm,
        &[WasmCoreVal::I64(40), WasmCoreVal::I64(2)],
        &mut mem,
        1,
        10_000,
    )
    .expect("execute admitted WASM inside Verus wasm_interp_core");
    assert_eq!(exec.result, WasmCoreVal::I64(42));
}

#[test]
fn negative_controls_rogue_imports_missing_wasm_host_jit_tier_spoof_and_tampering() {
    let (spec_id, contract_id, abi_id, ssa_blake3) = sample_ids();
    let pure_wasm = build_pure_add_wasm_bytes();
    let env_mem_wasm = build_env_memory_add_wasm_bytes();
    let rogue_wasm = build_rogue_host_import_wasm_bytes();
    let unguarded_wasm = build_unguarded_wrap_wasm_bytes();
    let host_jit_residuals = ResidualAssumption::mandatory_for_host_jit();

    // 1. Rogue host function import (`env.host_exec_shell`) MUST fail closed under BOTH policies!
    for policy in [
        WasmImportAllowlistPolicy::DenyAll,
        WasmImportAllowlistPolicy::EnvMemoryOnly,
    ] {
        let rogue_spec = ConsumerWasmT2Spec {
            spec_id,
            contract_id,
            abi_id,
            ssa_blake3,
            export_name: "add_i64",
            wasm_bytes: &rogue_wasm,
            import_policy: policy,
            execution_mode: WasmT2ExecutionMode::HostWasmJit,
            declared_residuals: &host_jit_residuals,
        };
        let err = build_wasm_t2_statement(&rogue_spec)
            .expect_err("rogue host import MUST fail closed");
        assert_eq!(err.code, E_WASM_T2_ROGUE_IMPORT);
    }

    // 2. `env.memory` import under `DenyAll` policy MUST fail closed with E_WASM_T2_ROGUE_IMPORT!
    let env_under_deny = ConsumerWasmT2Spec {
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        export_name: "add_i64",
        wasm_bytes: &env_mem_wasm,
        import_policy: WasmImportAllowlistPolicy::DenyAll,
        execution_mode: WasmT2ExecutionMode::HostWasmJit,
        declared_residuals: &host_jit_residuals,
    };
    assert_eq!(
        build_wasm_t2_statement(&env_under_deny)
            .expect_err("env.memory under DenyAll must fail")
            .code,
        E_WASM_T2_ROGUE_IMPORT
    );

    // 3. Missing ResidualAssumption::WasmHostJit in HostWasmJit mode MUST fail closed!
    let missing_jit_residuals = [
        ResidualAssumption::PhysicalCpuSilicon,
        ResidualAssumption::MicroarchitecturalSideChannels,
        ResidualAssumption::PinnedExternalVerifierBinaries,
    ];
    let missing_jit_spec = ConsumerWasmT2Spec {
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        export_name: "add_i64",
        wasm_bytes: &pure_wasm,
        import_policy: WasmImportAllowlistPolicy::DenyAll,
        execution_mode: WasmT2ExecutionMode::HostWasmJit,
        declared_residuals: &missing_jit_residuals,
    };
    assert_eq!(
        build_wasm_t2_statement(&missing_jit_spec)
            .expect_err("missing WasmHostJit must fail closed")
            .code,
        E_WASM_T2_MISSING_HOST_JIT_RESIDUAL
    );

    // 4. Missing WasmVerifiedInterpreter in VerifiedWasmInterpCore mode MUST fail closed!
    let missing_interp_spec = ConsumerWasmT2Spec {
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        export_name: "add_i64",
        wasm_bytes: &pure_wasm,
        import_policy: WasmImportAllowlistPolicy::DenyAll,
        execution_mode: WasmT2ExecutionMode::VerifiedWasmInterpCore,
        declared_residuals: &host_jit_residuals, // has WasmHostJit, NOT WasmVerifiedInterpreter!
    };
    assert_eq!(
        build_wasm_t2_statement(&missing_interp_spec)
            .expect_err("missing WasmVerifiedInterpreter must fail closed")
            .code,
        E_WASM_T2_MISSING_VERIFIED_INTERP_RESIDUAL
    );

    // 5. Unguarded i32.wrap_i64 in an unexported helper function MUST fail closed!
    let unguarded_spec = ConsumerWasmT2Spec {
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        export_name: "add_i64",
        wasm_bytes: &unguarded_wasm,
        import_policy: WasmImportAllowlistPolicy::DenyAll,
        execution_mode: WasmT2ExecutionMode::HostWasmJit,
        declared_residuals: &host_jit_residuals,
    };
    assert_eq!(
        build_wasm_t2_statement(&unguarded_spec)
            .expect_err("unguarded i32.wrap_i64 must fail closed")
            .code,
        E_WASM_T2_UNGUARDED_WRAP
    );

    // 6. 5th-byte ULEB128 overflow (`80 80 80 80 10`) in binary MUST fail closed!
    let bad_uleb_wasm: Vec<u8> = vec![
        0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00,
        0x01, 0x80, 0x80, 0x80, 0x80, 0x10, 0x0b,
    ];
    let bad_uleb_spec = ConsumerWasmT2Spec {
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        export_name: "add_i64",
        wasm_bytes: &bad_uleb_wasm,
        import_policy: WasmImportAllowlistPolicy::DenyAll,
        execution_mode: WasmT2ExecutionMode::HostWasmJit,
        declared_residuals: &host_jit_residuals,
    };
    assert_eq!(
        build_wasm_t2_statement(&bad_uleb_spec)
            .expect_err("5th-byte ULEB128 overflow must fail closed")
            .code,
        E_WASM_T2_ULEB128_OVERFLOW
    );

    // 7. Missing export MUST fail closed!
    let missing_exp_spec = ConsumerWasmT2Spec {
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        export_name: "nonexistent_fn",
        wasm_bytes: &pure_wasm,
        import_policy: WasmImportAllowlistPolicy::DenyAll,
        execution_mode: WasmT2ExecutionMode::HostWasmJit,
        declared_residuals: &host_jit_residuals,
    };
    assert_eq!(
        build_wasm_t2_statement(&missing_exp_spec)
            .expect_err("missing export must fail closed")
            .code,
        E_WASM_T2_EXPORT_NOT_FOUND
    );

    // Build a valid baseline spec/statement to test receipt-layer negative controls:
    let good_spec = ConsumerWasmT2Spec {
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        export_name: "add_i64",
        wasm_bytes: &pure_wasm,
        import_policy: WasmImportAllowlistPolicy::DenyAll,
        execution_mode: WasmT2ExecutionMode::HostWasmJit,
        declared_residuals: &host_jit_residuals,
    };
    let good_stmt = build_wasm_t2_statement(&good_spec).expect("valid baseline stmt");
    let make_good_untrusted = || UntrustedWasmT2ReceiptInput {
        schema: WASM_T2_RECEIPT_SCHEMA,
        verification_tier: WASM_T2_TIER_CANONICAL,
        semantics_module: WASM_T2_SEMANTICS_MODULE,
        soundness_theorem: WASM_T2_SOUNDNESS_THEOREM,
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        wasm_raw_blake3: *good_stmt.wasm_raw_blake3(),
        artifact_blake3: *good_stmt.artifact_blake3(),
        statement_blake3: *good_stmt.statement_blake3(),
        export_name: "add_i64",
        residual_assumptions: &host_jit_residuals,
        axioms: &WASM_T2_PERMITTED_AXIOMS,
        nanoda_passed: true,
        nanoda_stack_size_bytes: WASM_T2_NANODA_STACK_BYTES,
        con_ron_passed: true,
        leanchecker_paranoid_passed: true,
        live_replayed: true,
        receipt_blake3: Some(compute_wasm_t2_receipt_blake3(&good_stmt, true)),
    };

    // 8. Tier spoofing (`T1_NATIVE_BYTES` claimed for WASM) MUST fail closed!
    let mut spoof_tier = make_good_untrusted();
    spoof_tier.verification_tier = "T1_NATIVE_BYTES";
    assert_eq!(
        verify_wasm_t2_receipt_standalone(&good_spec, &spoof_tier)
            .expect_err("T1_NATIVE_BYTES tier spoof must fail closed")
            .code,
        E_WASM_T2_TIER_FORBIDDEN
    );

    // 9. Receipt omitting WasmHostJit MUST fail closed even when consumer spec included it!
    let mut drop_jit_receipt = make_good_untrusted();
    drop_jit_receipt.residual_assumptions = &missing_jit_residuals;
    assert_eq!(
        verify_wasm_t2_receipt_standalone(&good_spec, &drop_jit_receipt)
            .expect_err("receipt dropping WasmHostJit must fail closed")
            .code,
        E_WASM_T2_MISSING_HOST_JIT_RESIDUAL
    );

    // 10. Wrong Lean semantics module MUST fail closed!
    let mut bad_sem = make_good_untrusted();
    bad_sem.semantics_module = "FakeWasmSem";
    assert_eq!(
        verify_wasm_t2_receipt_standalone(&good_spec, &bad_sem)
            .expect_err("wrong semantics module must fail closed")
            .code,
        E_WASM_T2_SEMANTICS_MISMATCH
    );

    // 11. Unpermitted axiom (`sorryAx` / `Lean.ofReduceBool`) MUST fail closed!
    let mut bad_ax = make_good_untrusted();
    bad_ax.axioms = &["propext", "sorryAx"];
    assert_eq!(
        verify_wasm_t2_receipt_standalone(&good_spec, &bad_ax)
            .expect_err("sorryAx must fail closed")
            .code,
        E_WASM_T2_FORBIDDEN_AXIOM
    );

    // 12. Wrong nanoda_stack_size_bytes MUST fail closed!
    let mut bad_stack = make_good_untrusted();
    bad_stack.nanoda_stack_size_bytes = 16 * 1024 * 1024;
    assert_eq!(
        verify_wasm_t2_receipt_standalone(&good_spec, &bad_stack)
            .expect_err("non-8MiB nanoda stack must fail closed")
            .code,
        E_WASM_T2_KERNEL_GATE_FAILED
    );

    // 13. Tampered receipt digest MUST fail closed!
    let mut bad_digest = make_good_untrusted();
    bad_digest.receipt_blake3 = Some([0xffu8; 32]);
    assert_eq!(
        verify_wasm_t2_receipt_standalone(&good_spec, &bad_digest)
            .expect_err("tampered receipt digest must fail closed")
            .code,
        E_WASM_T2_RECEIPT_DIGEST_MISMATCH
    );

    // 14. Tampered artifact_blake3 MUST fail closed!
    let mut bad_art = make_good_untrusted();
    bad_art.artifact_blake3 = [0x99u8; 32];
    assert_eq!(
        verify_wasm_t2_receipt_standalone(&good_spec, &bad_art)
            .expect_err("tampered artifact_blake3 must fail closed")
            .code,
        E_WASM_T2_BINDING_MISMATCH
    );

    // 15. P0-1 Exploit: Raw untrusted receipt with ALL-TRUE booleans MUST NEVER mint
    //     `independent_kernel_verified: true` or `admitted: true`!
    let all_true_exploit = make_good_untrusted();
    assert!(all_true_exploit.nanoda_passed);
    assert!(all_true_exploit.con_ron_passed);
    assert!(all_true_exploit.leanchecker_paranoid_passed);
    assert!(all_true_exploit.live_replayed);
    let (exploit_witness, exploit_receipt) =
        verify_wasm_t2_receipt_standalone(&good_spec, &all_true_exploit)
            .expect("structural check succeeds as unverified only");
    assert_eq!(exploit_witness.verification_mode(), WASM_T2_STRUCTURAL_ONLY_MODE);
    assert!(!exploit_witness.admitted());
    assert!(!exploit_witness.live_replayed());
    assert!(!exploit_witness.independent_kernel_verified());
    assert!(!exploit_receipt.admitted());
    assert!(!exploit_receipt.independent_kernel_verified());

    // 16. P1-2 Exploit: Extra/mismatched residual assumptions MUST fail closed with E_WASM_T2_RESIDUAL_MISMATCH!
    let extra_residuals = [
        ResidualAssumption::PhysicalCpuSilicon,
        ResidualAssumption::MicroarchitecturalSideChannels,
        ResidualAssumption::PinnedExternalVerifierBinaries,
        ResidualAssumption::WasmHostJit,
        ResidualAssumption::WasmVerifiedInterpreter,
    ];
    let mut mismatch_res = make_good_untrusted();
    mismatch_res.residual_assumptions = &extra_residuals;
    assert_eq!(
        verify_wasm_t2_receipt_standalone(&good_spec, &mismatch_res)
            .expect_err("residual set mismatch MUST fail closed")
            .code,
        E_WASM_T2_RESIDUAL_MISMATCH
    );

    // 17. P1-2 Exploit: Export name Lean syntax injection MUST fail closed with E_WASM_T2_INVALID_EXPORT_NAME!
    let injected_spec = ConsumerWasmT2Spec {
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        export_name: "add_i64\" : True := by sorry --",
        wasm_bytes: &pure_wasm,
        import_policy: WasmImportAllowlistPolicy::DenyAll,
        execution_mode: WasmT2ExecutionMode::HostWasmJit,
        declared_residuals: &host_jit_residuals,
    };
    assert_eq!(
        build_wasm_t2_statement(&injected_spec)
            .expect_err("Lean syntax injection in export_name MUST fail closed")
            .code,
        E_WASM_T2_INVALID_EXPORT_NAME
    );

    // 18. P0-1 Exploit: Tampered/wrong-key LMS signature MUST fail closed with E_WASM_T2_LMS_AUTH_FAILED!
    let signer_a = TestLmsH5::from_seed([0x01u8; 16], [0x02u8; 32]);
    let signer_b = TestLmsH5::from_seed([0x03u8; 16], [0x04u8; 32]);
    let bad_sig = signer_b.sign(0, [0x99u8; 32], &wasm_t2_lms_signing_message(&good_stmt));
    assert_eq!(
        verify_wasm_t2_receipt_with_lms_proof(&good_spec, &signer_a.public_key(), &bad_sig)
            .expect_err("wrong-key LMS signature MUST fail closed")
            .code,
        E_WASM_T2_LMS_AUTH_FAILED
    );
}
