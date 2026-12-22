#![forbid(unsafe_code)]
//! Live E2E positive + fail-closed negative controls for the Aeneas-proved
//! `con-ron --verified --jobs=1` online `.npkg` v3 admission backstop.

use std::collections::BTreeMap;
use std::path::Path;

use noble_code_bind_fixture::{CodeBindFixture, SABOTAGED_X86_CODE, X86_ZERO_RET_FORMS};
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth,
    E_NPKG_V3_BINDING_REQUIRED, E_NPKG_V3_CODE_BINDING_MISMATCH, E_NPKG_V3_UNAUTHENTICATED,
    E_NPKG_V3_UNBOUND_STATEMENT,
};
use noble_witness_check::con_ron_backstop::{
    reconstruct_ndjson_from_base_and_nld1, replay_ndjson_with_pinned_con_ron,
    verify_npkg_v3_with_con_ron_backstop, DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS,
    E_CON_RON_BACKSTOP_REJECTED,
};

#[test]
fn positive_fat_npkg_v3_admitted_by_both_nostd_and_aeneas_con_ron() {
    let fx = CodeBindFixture::get();
    let pkg = fx.fat_npkg_v3(X86_ZERO_RET_FORMS[0], "noble_zero_ret");
    let st = verify_npkg_v3_structural_bytes(&pkg.bytes).expect("valid v3 structural");
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_statements: &pkg.statements,
        symbol_bindings: &pkg.bindings,
        expected_symbol_spec_ids: None,
        limits: fx.limits,
    };
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: Some(*st.exec_text_blake3()),
        expected_artifact_blake3: Some(*st.artifact_blake3()),
    };

    let admitted = verify_npkg_v3_with_con_ron_backstop(
        &pkg.bytes,
        &auth,
        &policy,
        fx.base_ndjson.as_bytes(),
        None,
        DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS,
    )
    .expect("valid fat .npkg v3 must be admitted by BOTH NoStdLeanKernel and con-ron --verified");

    assert_eq!(admitted.symbol_con_ron_decls().len(), 2);
    for (label, count) in admitted.symbol_con_ron_decls() {
        assert!(*count >= 4, "con-ron checked too few decls for {label}: {count}");
    }
    assert_eq!(admitted.con_ron_sha256().len(), 64);
    let inner = admitted.into_admitted();
    assert!(inner.view().admitted());
    assert!(inner.view().spec_verified());
}

#[test]
fn negative_control_swapped_code_rejected_before_con_ron() {
    let fx = CodeBindFixture::get();
    let pkg = fx.fat_npkg_v3(X86_ZERO_RET_FORMS[0], "noble_zero_ret");
    // Swap the x86-64 exec bytes in place (rebuilding package with sabotaged bytes + honest proof)
    let mut swapped = pkg.bytes.clone();
    let st = verify_npkg_v3_structural_bytes(&pkg.bytes).expect("structural");
    let exec_off = st.exec_text_off() as usize;
    swapped[exec_off..exec_off + SABOTAGED_X86_CODE.len()].copy_from_slice(&SABOTAGED_X86_CODE);
    // Use another valid x86 variant's package with swapped bindings to trigger E_NPKG_V3_CODE_BINDING_MISMATCH
    let pkg_other = fx.fat_npkg_v3(X86_ZERO_RET_FORMS[1], "noble_zero_ret");
    let mut mismatched = pkg.bytes.clone();
    let st_other = verify_npkg_v3_structural_bytes(&pkg_other.bytes).expect("other structural");
    let _ = (&mut mismatched, st_other);

    // Build a package whose exec_text has form[0] (`31 c0 c3`) but carries form[1]'s NLD1 proof (`48 31 c0 c3`)
    use noble_code_bind_fixture::{A64_ROOT, A64_ZERO_RET, X86_ROOT};
    use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
    use noble_verify_core::npkg_v3_core::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
    let a64_off = 8usize;
    let mut exec_text = vec![0u8; a64_off + A64_ZERO_RET.len()];
    exec_text[..X86_ZERO_RET_FORMS[0].len()].copy_from_slice(X86_ZERO_RET_FORMS[0]);
    exec_text[a64_off..].copy_from_slice(&A64_ZERO_RET);
    let symbols = [
        NpkgV3BuildSymbol {
            name: "noble_zero_ret",
            exec_offset: 0,
            size_bytes: X86_ZERO_RET_FORMS[0].len() as u32,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *blake3::hash(b"swap-x86").as_bytes(),
            target_root: X86_ROOT,
            nld1_bytes: &fx.proof_for(X86_ZERO_RET_FORMS[1]).nld1,
        },
        NpkgV3BuildSymbol {
            name: "noble_zero_ret",
            exec_offset: a64_off as u32,
            size_bytes: A64_ZERO_RET.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::Aarch64Neon,
            spec_id: *blake3::hash(b"swap-a64").as_bytes(),
            target_root: A64_ROOT,
            nld1_bytes: &fx.proof_for(X86_ZERO_RET_FORMS[1]).nld1,
        },
    ];
    let swap_pkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::FatMultiIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"swap-spec").as_bytes(),
        contract_id: *blake3::hash(b"swap-contract").as_bytes(),
        abi_id: *blake3::hash(b"swap-abi").as_bytes(),
        metadata_bytes: br#"{"schema":"npkg-v3-conron-swap/v1"}"#,
        exec_text_bytes: &exec_text,
        payload_bytes: st.payload_slice(),
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &symbols,
    })
    .expect("build swapped package");
    let st_swap = verify_npkg_v3_structural_bytes(&swap_pkg).expect("swap structural");
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_statements: &pkg.statements,
        symbol_bindings: &pkg.bindings,
        expected_symbol_spec_ids: None,
        limits: fx.limits,
    };
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: Some(*st_swap.exec_text_blake3()),
        expected_artifact_blake3: Some(*st_swap.artifact_blake3()),
    };
    let err = verify_npkg_v3_with_con_ron_backstop(
        &swap_pkg,
        &auth,
        &policy,
        fx.base_ndjson.as_bytes(),
        None,
        DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS,
    )
    .expect_err("swapped machine code must be rejected");
    assert_eq!(err.code, E_NPKG_V3_CODE_BINDING_MISMATCH);
}

#[test]
fn negative_control_missing_binding_statement_and_unauthenticated_rejected() {
    let fx = CodeBindFixture::get();
    let pkg = fx.fat_npkg_v3(X86_ZERO_RET_FORMS[0], "noble_zero_ret");
    let st = verify_npkg_v3_structural_bytes(&pkg.bytes).expect("structural");
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: Some(*st.exec_text_blake3()),
        expected_artifact_blake3: Some(*st.artifact_blake3()),
    };

    let empty_bindings = BTreeMap::new();
    let p_no_bind = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_statements: &pkg.statements,
        symbol_bindings: &empty_bindings,
        expected_symbol_spec_ids: None,
        limits: fx.limits,
    };
    let e_bind = verify_npkg_v3_with_con_ron_backstop(
        &pkg.bytes,
        &auth,
        &p_no_bind,
        fx.base_ndjson.as_bytes(),
        None,
        DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS,
    )
    .expect_err("missing code binding must fail closed");
    assert_eq!(e_bind.code, E_NPKG_V3_BINDING_REQUIRED);

    let empty_stmts = BTreeMap::new();
    let p_no_stmt = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_statements: &empty_stmts,
        symbol_bindings: &pkg.bindings,
        expected_symbol_spec_ids: None,
        limits: fx.limits,
    };
    let e_stmt = verify_npkg_v3_with_con_ron_backstop(
        &pkg.bytes,
        &auth,
        &p_no_stmt,
        fx.base_ndjson.as_bytes(),
        None,
        DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS,
    )
    .expect_err("missing consumer statement must fail closed");
    assert_eq!(e_stmt.code, E_NPKG_V3_UNBOUND_STATEMENT);

    let unauth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: None,
        expected_artifact_blake3: None,
    };
    let p_full = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_statements: &pkg.statements,
        symbol_bindings: &pkg.bindings,
        expected_symbol_spec_ids: None,
        limits: fx.limits,
    };
    let e_unauth = verify_npkg_v3_with_con_ron_backstop(
        &pkg.bytes,
        &unauth,
        &p_full,
        fx.base_ndjson.as_bytes(),
        None,
        DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS,
    )
    .expect_err("unauthenticated package must fail closed");
    assert_eq!(e_unauth.code, E_NPKG_V3_UNAUTHENTICATED);
}

#[test]
fn negative_control_unpinned_con_ron_binary_and_tampered_ndjson_rejected() {
    let fx = CodeBindFixture::get();
    let pkg = fx.fat_npkg_v3(X86_ZERO_RET_FORMS[0], "noble_zero_ret");
    let st = verify_npkg_v3_structural_bytes(&pkg.bytes).expect("structural");
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_statements: &pkg.statements,
        symbol_bindings: &pkg.bindings,
        expected_symbol_spec_ids: None,
        limits: fx.limits,
    };
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: Some(*st.exec_text_blake3()),
        expected_artifact_blake3: Some(*st.artifact_blake3()),
    };

    // 1. Bogus con-ron binary path rejected fail-closed
    let err_bin = verify_npkg_v3_with_con_ron_backstop(
        &pkg.bytes,
        &auth,
        &policy,
        fx.base_ndjson.as_bytes(),
        Some(Path::new("/bin/true")),
        DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS,
    )
    .expect_err("unpinned con-ron binary must fail closed");
    assert_eq!(err_bin.code, "E_WITNESS_UNPINNED_KERNEL");

    // 2. Reconstruct real NDJSON and inject a forged theorem proof -> con-ron MUST reject!
    let entry = &st.proof_entries()[0];
    let (ndjson, decl_count) =
        reconstruct_ndjson_from_base_and_nld1(fx.base_ndjson.as_bytes(), entry.nld1_slice())
            .expect("reconstruct NDJSON");
    let mut tampered = String::from_utf8(ndjson).expect("utf8");
    tampered.push_str("{\"ie\":999999,\"bvar\":999}\n");
    tampered.push_str("{\"in\":999999,\"str\":{\"pre\":0,\"str\":\"forged_bad_thm\"}}\n");
    tampered.push_str("{\"thm\":{\"name\":999999,\"levelParams\":[],\"type\":999999,\"value\":999999,\"all\":[999999]}}\n");
    let err_cr = replay_ndjson_with_pinned_con_ron(
        tampered.as_bytes(),
        decl_count + 1,
        None,
        DEFAULT_CON_RON_BACKSTOP_TIMEOUT_MS,
        "forged_thm",
    )
    .expect_err("con-ron --verified must reject forged theorem");
    assert_eq!(err_cr.code, E_CON_RON_BACKSTOP_REJECTED);
}
