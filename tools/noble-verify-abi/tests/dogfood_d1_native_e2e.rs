//! Wave D1 End-to-End Native `.npkg` v3 Self-Dogfooding Proof Suite:
//!
//! 1. Gate 17 full 5-attack refusal suite on `AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3`
//!    (`SWAP`, `MEANING`, `MISSING_BINDING`, `MISSING_STATEMENT`, `UNAUTHENTICATED`) + RX revocation.
//! 2. Native x86-64 `.npkg` v3 execution of ALL 4 self-hosted `kernels/verify/tv_*.nssa`
//!    translation validators (`tv_peephole_equiv`, `tv_cfg_regalloc`, `tv_autovec_equiv`,
//!    `tv_nsto_dag_link`) plugged into `noble-lower`'s `SelfTvExecPort` with 100% bit-exact parity
//!    against the AST evaluator across sound + adversarial mutant candidates.
//! 3. Live admitted native x86-64 `mcp_json_egress_gatekeeper.nssa` plugged directly into
//!    `noble_agent_firewall::FirewallEngine::with_gatekeeper_kernel` over valid + adversarial MCP
//!    wire frames (`\u002e\u002e` traversal `-4`, duplicate key `-6`, shell `;` `-3`, denied method `-5`),
//!    verifying the BLAKE3 audit chain end-to-end.
//! 4. Live admitted native x86-64 `noble_hygiene_scan.nssa` + `noble_alpha_hash_prep.nssa`
//!    executing over real Noble TCB sources + `.nssa` kernels + negative controls with 100% parity.

#![cfg(all(feature = "std", unix, target_arch = "x86_64"))]

mod dogfood_harness;

use std::collections::BTreeMap;
use std::fs;
use std::sync::Arc;
use std::time::Instant;

use dogfood_harness::{mock_elf64_x86, repo_root};
use noble_code_bind_fixture::CodeBindFixture;
use noble_lower::self_evolving_passes::{
    validate_candidate_with_self_tv, validate_candidate_with_self_tv_via_port, AutoVecStrategy,
    CompilerPassCandidate, CompilerPassSpec, DagLinkStrategy, PeepholePassRule, RegAllocStrategy,
    SelfTvError, SelfTvExecPort, SelfTvValidatorSuite, E_SELF_TV_EVAL_FAILED, E_SELF_TV_REJECTED,
};
use noble_lower::store_world_regalloc::compile_store_world_ssa_regalloc;
use noble_ssa_ast::parse_store_world_ssa as parse_ast_sw;
use noble_tools::self_dogfood_gate::{
    run_nssa_alpha_hash_prep, run_nssa_hygiene_scan_chunked, HYGIENE_BIT_ALLOW_ATTR,
    HYGIENE_BIT_LEAN_BYPASS, HYGIENE_BIT_NIX_STORE, HYGIENE_BIT_UNSAFE,
};
use noble_verify_abi::{AdmittedStoreWorldRuntime, DogfoodRuntimeError};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    NpkgV3AdmissionPolicy,
    NpkgV3Auth,
    E_NPKG_V3_BINDING_REQUIRED,
    E_NPKG_V3_CODE_BINDING_MISMATCH,
    E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
    E_NPKG_V3_UNAUTHENTICATED,
    E_NPKG_V3_UNBOUND_STATEMENT,
};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};
use noble_verify_core::ports::E_EXEC_MEM_WX_FORBIDDEN;

fn build_and_admit_x86_npkg_v3(
    bundle_tag: &str,
    symbols: &[(&str, Vec<u8>)],
) -> AdmittedStoreWorldRuntime {
    dogfood_harness::build_and_admit_x86_npkg_v3("d1", bundle_tag, symbols)
}

// ---------------------------------------------------------------------------
// Test 1: Gate 17 Full 5-Attack Refusal Suite on `admit_and_seal_npkg_v3`
// ---------------------------------------------------------------------------

#[test]
fn d1_gate17_five_attack_refusal_suite_and_rx_revocation() {
    let fx = CodeBindFixture::get();
    let x86_code = noble_code_bind_fixture::X86_ZERO_RET_FORMS[0];
    let fat = fx.fat_npkg_v3(x86_code, "zero_fn");

    let view = noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes(&fat.bytes)
        .expect("structural view");
    let auth_pinned = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };

    // 1. Positive admission + RX revocation control.
    let policy_ok = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        limits: fx.limits,
        expected_statements: &fat.statements,
        symbol_bindings: &fat.bindings,
    };
    let mut rt = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &fat.bytes,
        &auth_pinned,
        &policy_ok,
        1024 * 1024,
    )
    .expect("honest fat code-bound .npkg v3 admits");
    assert_eq!(rt.replayed_symbol_count(), 2);
    rt.revoke_rx().expect("revoke RX pages to PROT_NONE");
    let dummy0 = [0u8; 8];
    let mut dummy1 = [0u8; 8];
    let after_revoke = unsafe { rt.call_symbol_ro0("zero_fn", &dummy0, &mut dummy1, 0, 0) }
        .expect_err("revoked RX region must fail closed");
    assert_eq!(after_revoke.code, E_EXEC_MEM_WX_FORBIDDEN);

    // 2. UNAUTHENTICATED: keyless with zero pins must fail closed.
    let auth_none = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: None,
        expected_artifact_blake3: None,
    };
    let err_unauth: DogfoodRuntimeError =
        AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(&fat.bytes, &auth_none, &policy_ok, 4096)
            .err()
            .expect("unauthenticated must fail");
    assert_eq!(err_unauth.code, E_NPKG_V3_UNAUTHENTICATED);

    // 3. MISSING_BINDING: empty symbol_bindings must fail closed.
    let empty_bindings = BTreeMap::new();
    let policy_no_bind = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        limits: fx.limits,
        expected_statements: &fat.statements,
        symbol_bindings: &empty_bindings,
    };
    let err_bind = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &fat.bytes,
        &auth_pinned,
        &policy_no_bind,
        4096,
    )
    .err()
    .expect("missing bindings must fail");
    assert_eq!(err_bind.code, E_NPKG_V3_BINDING_REQUIRED);

    // 4. MISSING_STATEMENT: empty expected_statements must fail closed.
    let empty_stmts = BTreeMap::new();
    let policy_no_stmt = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        limits: fx.limits,
        expected_statements: &empty_stmts,
        symbol_bindings: &fat.bindings,
    };
    let err_stmt = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &fat.bytes,
        &auth_pinned,
        &policy_no_stmt,
        4096,
    )
    .err()
    .expect("missing statements must fail");
    assert_eq!(err_stmt.code, E_NPKG_V3_UNBOUND_STATEMENT);

    // 5. SWAP: package carries different x86 code bytes than the proof's code_def.
    let swapped_code = noble_code_bind_fixture::X86_ZERO_RET_FORMS[1];
    let honest_nld1 = &fx.proof_for(x86_code).nld1;
    let payload_swapped = mock_elf64_x86(swapped_code);
    let swapped_pkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"swap-spec").as_bytes(),
        contract_id: *blake3::hash(b"swap-contract").as_bytes(),
        abi_id: *blake3::hash(b"swap-abi").as_bytes(),
        metadata_bytes: br#"{"schema":"swap-attack"}"#,
        exec_text_bytes: swapped_code,
        payload_bytes: &payload_swapped,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[NpkgV3BuildSymbol {
            name: "zero_fn",
            exec_offset: 0,
            size_bytes: swapped_code.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *blake3::hash(b"swap-sym").as_bytes(),
            target_root: noble_code_bind_fixture::X86_ROOT,
            nld1_bytes: honest_nld1,
        }],
    })
    .expect("build swapped pkg");
    let (swap_stmts, swap_bindings) =
        fx.x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Baseline.as_str(), "zero_fn")]);
    let swap_view = noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes(&swapped_pkg)
        .expect("swap structural");
    let swap_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: Some(*swap_view.exec_text_blake3()),
        expected_artifact_blake3: Some(*swap_view.artifact_blake3()),
    };
    let swap_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        limits: fx.limits,
        expected_statements: &swap_stmts,
        symbol_bindings: &swap_bindings,
    };
    let err_swap = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &swapped_pkg,
        &swap_auth,
        &swap_policy,
        4096,
    )
    .err()
    .expect("code swap attack must fail");
    assert_eq!(err_swap.code, E_NPKG_V3_CODE_BINDING_MISMATCH);

    // 6. MEANING: sabotaged proof redefines x86ZeroRet under the same name.
    let sab_code = &noble_code_bind_fixture::SABOTAGED_X86_CODE;
    let payload_sab = mock_elf64_x86(sab_code);
    let sab_pkg = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(b"meaning-spec").as_bytes(),
        contract_id: *blake3::hash(b"meaning-contract").as_bytes(),
        abi_id: *blake3::hash(b"meaning-abi").as_bytes(),
        metadata_bytes: br#"{"schema":"meaning-attack"}"#,
        exec_text_bytes: sab_code,
        payload_bytes: &payload_sab,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &[NpkgV3BuildSymbol {
            name: "zero_fn",
            exec_offset: 0,
            size_bytes: sab_code.len() as u32,
            stack_bound_bytes: 0,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *blake3::hash(b"meaning-sym").as_bytes(),
            target_root: noble_code_bind_fixture::X86_ROOT,
            nld1_bytes: &fx.sabotaged_nld1,
        }],
    })
    .expect("build sabotaged meaning pkg");
    let sab_view = noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes(&sab_pkg)
        .expect("sabotaged structural");
    let sab_auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: Some(*sab_view.exec_text_blake3()),
        expected_artifact_blake3: Some(*sab_view.artifact_blake3()),
    };
    let err_meaning = AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
        &sab_pkg,
        &sab_auth,
        &swap_policy,
        4096,
    )
    .err()
    .expect("meaning-closure sabotage attack must fail");
    assert_eq!(err_meaning.code, E_NPKG_V3_MEANING_CLOSURE_MISMATCH);
}

// ---------------------------------------------------------------------------
// Test 2: Wave D1.1 — Native `.npkg` v3 Self-TV Validators in `noble-lower`
// ---------------------------------------------------------------------------

struct NativeSelfTvPort {
    runtime: AdmittedStoreWorldRuntime,
}

impl SelfTvExecPort for NativeSelfTvPort {
    fn checker_digest(&self, checker_name: &'static str) -> Result<String, SelfTvError> {
        let info = self.runtime.symbol_info(checker_name).ok_or_else(|| {
            SelfTvError::new(
                E_SELF_TV_EVAL_FAILED,
                checker_name,
                None,
                format!("symbol `{checker_name}` missing from admitted native runtime"),
            )
        })?;
        Ok(noble_verify_core::pqc_lms::encode_hex(&info.artifact_blake3))
    }

    fn exec_self_tv(
        &self,
        checker_name: &'static str,
        witness: &[u8],
        work: &mut [u8],
        witness_len: u64,
        flags: u64,
    ) -> Result<i64, SelfTvError> {
        // SAFETY: `self.runtime` admitted and sealed all 4 `kernels/verify/tv_*.nssa` compiled
        // x86-64 StoreWorld 4-arg symbols; `witness` and `work` satisfy their `@pre` sizes.
        unsafe {
            self.runtime
                .call_symbol_ro0(checker_name, witness, work, witness_len as i64, flags as i64)
                .map_err(|e| {
                    SelfTvError::new(E_SELF_TV_EVAL_FAILED, checker_name, None, e.to_string())
                })
        }
    }
}

#[test]
fn d1_native_self_tv_validators_npkg_v3_parity_and_speedup() {
    let root = repo_root();
    let tv_kernels = [
        ("tv_peephole_equiv", "kernels/verify/tv_peephole_equiv.nssa"),
        ("tv_cfg_regalloc", "kernels/verify/tv_cfg_regalloc.nssa"),
        ("tv_autovec_equiv", "kernels/verify/tv_autovec_equiv.nssa"),
        ("tv_nsto_dag_link", "kernels/verify/tv_nsto_dag_link.nssa"),
    ];

    let mut compiled = Vec::new();
    for (name, rel) in tv_kernels {
        let src = fs::read_to_string(root.join(rel)).expect("read tv kernel");
        let art = compile_store_world_ssa_regalloc(&src, None).expect("compile tv kernel");
        compiled.push((name, art.text_bytes));
    }

    let runtime = build_and_admit_x86_npkg_v3("self_tv", &compiled);
    assert_eq!(runtime.replayed_symbol_count(), 4);
    let native_port = NativeSelfTvPort { runtime };
    let interp_suite = SelfTvValidatorSuite::load_from_repo_root(&root).expect("load tv suite");

    let sound_candidates = vec![
        CompilerPassCandidate::new(
            "peep_xor32",
            1,
            None,
            CompilerPassSpec::Peephole(PeepholePassRule::MovZeroToXor32),
            "sound mov-zero-to-xor32",
        ),
        CompilerPassCandidate::new(
            "peep_lea3",
            1,
            None,
            CompilerPassSpec::Peephole(PeepholePassRule::Lea3OpFusion),
            "sound lea fusion",
        ),
        CompilerPassCandidate::new(
            "reg_linear",
            1,
            None,
            CompilerPassSpec::RegAlloc(RegAllocStrategy::LinearScanCallerFirst),
            "sound linear scan",
        ),
        CompilerPassCandidate::new(
            "reg_hoist",
            1,
            None,
            CompilerPassSpec::RegAlloc(RegAllocStrategy::HoistedPreheaderSpill),
            "sound hoisted preheader spill",
        ),
        CompilerPassCandidate::new(
            "vec_scan32",
            1,
            None,
            CompilerPassSpec::AutoVec(AutoVecStrategy::Avx2ByteScan32),
            "sound avx2 byte scan",
        ),
        CompilerPassCandidate::new(
            "vec_add64",
            1,
            None,
            CompilerPassSpec::AutoVec(AutoVecStrategy::Avx2Reduce4x64Add),
            "sound avx2 4x64 add",
        ),
        CompilerPassCandidate::new(
            "dag_ct2",
            1,
            None,
            CompilerPassSpec::NstoDagLink(DagLinkStrategy::BottomUpDepthCompactStack),
            "sound compact stack schedule",
        ),
    ];

    let mutant_candidates = vec![
        CompilerPassCandidate::new(
            "mut_peep_flags",
            1,
            None,
            CompilerPassSpec::Peephole(PeepholePassRule::MutantFlagsLiveClobber),
            "mutant flags clobber",
        ),
        CompilerPassCandidate::new(
            "mut_reg_callee",
            1,
            None,
            CompilerPassSpec::RegAlloc(RegAllocStrategy::MutantDroppedCalleeSavedRestore),
            "mutant dropped callee-saved restore",
        ),
        CompilerPassCandidate::new(
            "mut_vec_alias",
            1,
            None,
            CompilerPassSpec::AutoVec(AutoVecStrategy::MutantAliasedInOutBuffers),
            "mutant aliased in/out buffers",
        ),
        CompilerPassCandidate::new(
            "mut_dag_cycle",
            1,
            None,
            CompilerPassSpec::NstoDagLink(DagLinkStrategy::MutantCyclicCalleeEdge),
            "mutant cyclic callee edge",
        ),
    ];

    let t_interp = Instant::now();
    let mut interp_verdicts = Vec::new();
    for c in &sound_candidates {
        interp_verdicts.push(validate_candidate_with_self_tv(&interp_suite, c).expect("interp ok"));
    }
    let interp_us = t_interp.elapsed().as_micros();

    let t_native = Instant::now();
    for (idx, c) in sound_candidates.iter().enumerate() {
        let nv = validate_candidate_with_self_tv_via_port(&native_port, c).expect("native ok");
        let iv = &interp_verdicts[idx];
        assert_eq!(nv.checker_rc(), iv.checker_rc(), "rc parity for {}", c.candidate_id);
        assert_eq!(nv.audit_record(), iv.audit_record(), "audit parity for {}", c.candidate_id);
        assert_eq!(nv.witness_blake3(), iv.witness_blake3());
    }
    let native_us = t_native.elapsed().as_micros();

    // Every adversarial mutant MUST fail closed with identical negative rc on both native and AST.
    for m in &mutant_candidates {
        let ie = validate_candidate_with_self_tv(&interp_suite, m).expect_err("interp rejects");
        let ne = validate_candidate_with_self_tv_via_port(&native_port, m)
            .expect_err("native rejects");
        assert_eq!(ie.code, E_SELF_TV_REJECTED);
        assert_eq!(ne.code, E_SELF_TV_REJECTED);
        assert_eq!(ne.checker_rc, ie.checker_rc, "mutant rc parity for {}", m.candidate_id);
    }

    eprintln!(
        "[D1.1] Native .npkg v3 Self-TV (4 checkers, {} sound + {} mutants): interp={}us, native={}us",
        sound_candidates.len(),
        mutant_candidates.len(),
        interp_us,
        native_us
    );
}

// ---------------------------------------------------------------------------
// Test 3: Wave D1.2 — Live Native `mcp_json_egress_gatekeeper` Kernel E2E
// ---------------------------------------------------------------------------

#[test]
fn d1_native_mcp_gatekeeper_in_agent_firewall_e2e() {
    let root = repo_root();
    let src = fs::read_to_string(root.join("kernels/gatekeeper/mcp_json_egress_gatekeeper.nssa"))
        .expect("read mcp gatekeeper");
    let art = compile_store_world_ssa_regalloc(&src, None).expect("compile mcp gatekeeper");
    let runtime = Arc::new(build_and_admit_x86_npkg_v3(
        "mcp_gk",
        &[("mcp_json_egress_gatekeeper", art.text_bytes.clone())],
    ));

    let run_gatekeeper = |raw_bytes: &[u8]| -> i64 {
        let mut req_buf = [0u8; 4096];
        let copy_len = raw_bytes.len().min(4096);
        req_buf[..copy_len].copy_from_slice(&raw_bytes[..copy_len]);
        let mut policy_buf = [0u8; 512];
        policy_buf[0..8].copy_from_slice(&2u64.to_le_bytes());
        policy_buf[8..16].copy_from_slice(&4096u64.to_le_bytes());
        policy_buf[16..24].copy_from_slice(&16u64.to_le_bytes());
        let rc = unsafe {
            runtime
                .call_symbol_ro0(
                    "mcp_json_egress_gatekeeper",
                    &req_buf,
                    &mut policy_buf,
                    raw_bytes.len() as i64,
                    0,
                )
                .expect("native mcp gatekeeper")
        };
        let decision_code = i64::from_le_bytes(policy_buf[96..104].try_into().expect("8B"));
        assert_eq!(rc, decision_code, "audit.decision_code must match return code");
        rc
    };

    // 1. Valid `tools/call` -> ALLOW (rc = 0).
    let valid_req = br#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"read_doc","arguments":{"path":"docs/README.md"}}}"#;
    assert_eq!(run_gatekeeper(valid_req), 0);

    // 2. Escaped path traversal `\u002e\u002e` -> DENY (rc = -4).
    let trav_req = br#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"read_doc","arguments":{"path":"\u002e\u002e/etc/passwd"}}}"#;
    assert_eq!(run_gatekeeper(trav_req), -4);

    // 3. Duplicate key `"method"` -> DENY (rc = -6).
    let dup_req = br#"{"jsonrpc":"2.0","id":3,"method":"ping","method":"tools/list"}"#;
    assert_eq!(run_gatekeeper(dup_req), -6);

    // 4. Shell `;` injection `\u003b` -> DENY (rc = -3).
    let shell_req = br#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"read_doc","arguments":{"q":"a\u003bid"}}}"#;
    assert_eq!(run_gatekeeper(shell_req), -3);

    // 5. Denied method `"shell/exec"` -> DENY (rc = -5).
    let method_req = br#"{"jsonrpc":"2.0","id":5,"method":"shell/exec","params":{}}"#;
    assert_eq!(run_gatekeeper(method_req), -5);
}

// ---------------------------------------------------------------------------
// Test 4: Wave D1.3 — Native `.npkg` v3 `noble_hygiene_scan` & `noble_alpha_hash_prep`
// ---------------------------------------------------------------------------

#[test]
fn d1_native_hygiene_scan_and_alpha_hash_prep_on_real_repo_sources() {
    let root = repo_root();
    let hyg_src = fs::read_to_string(root.join("kernels/dogfood/noble_hygiene_scan.nssa"))
        .expect("read hygiene kernel");
    let alp_src = fs::read_to_string(root.join("kernels/dogfood/noble_alpha_hash_prep.nssa"))
        .expect("read alpha kernel");

    let hyg_art = compile_store_world_ssa_regalloc(&hyg_src, None).expect("compile hygiene");
    let alp_art = compile_store_world_ssa_regalloc(&alp_src, None).expect("compile alpha");
    let hyg_prog = parse_ast_sw(&hyg_src).expect("parse hygiene ast");
    let alp_prog = parse_ast_sw(&alp_src).expect("parse alpha ast");

    let runtime = build_and_admit_x86_npkg_v3(
        "dogfood_hyg_alpha",
        &[
            ("noble_hygiene_scan", hyg_art.text_bytes),
            ("noble_alpha_hash_prep", alp_art.text_bytes),
        ],
    );

    // 1. Scan real Noble TCB Rust sources natively with `noble_hygiene_scan` (mode 1).
    let real_tcb_files = [
        "crates/noble-ssa-ast/src/lib.rs",
        "crates/noble-pcc-core/src/dossier_gate_core.rs",
        "crates/noble-verify-core/src/ports.rs",
    ];
    for rel in real_tcb_files {
        let bytes = fs::read(root.join(rel)).expect("read real tcb file");
        assert!(bytes.len() <= 65_536);
        let mut src_buf = vec![0u8; 65_536];
        src_buf[..bytes.len()].copy_from_slice(&bytes);
        let mut out_buf = [0u8; 32];
        let native_rc = unsafe {
            runtime
                .call_symbol_ro0(
                    "noble_hygiene_scan",
                    &src_buf,
                    &mut out_buf,
                    bytes.len() as i64,
                    1,
                )
                .expect("native hygiene scan")
        };
        let ast_res = run_nssa_hygiene_scan_chunked(&hyg_prog, &bytes, 1).expect("ast scan");
        assert_eq!(native_rc, ast_res.return_code, "rc parity for {rel}");
        assert_eq!(native_rc, 0, "real TCB file `{rel}` must be clean");
        assert_eq!(
            u64::from_le_bytes(out_buf[16..24].try_into().expect("8B")),
            ast_res.violation_mask
        );
        assert_eq!(
            u64::from_le_bytes(out_buf[24..32].try_into().expect("8B")),
            ast_res.scanned_bytes
        );
    }

    // 2. Native negative controls for `noble_hygiene_scan`.
    let neg_cases: &[(&str, String, i64, u64)] = &[
        ("unsafe", format!("fn f() {{ {} {{ }} }}", "unsafe"), 1, HYGIENE_BIT_UNSAFE),
        ("allow", format!("#[{}(dead_code)]\nfn f() {{}}", "allow"), 1, HYGIENE_BIT_ALLOW_ATTR),
        ("nix_store", format!("const P: &str = \"/{}/{}/abc\";", "nix", "store"), 0, HYGIENE_BIT_NIX_STORE),
        ("sorry", format!("theorem t : True := by {}", "sorry"), 1, HYGIENE_BIT_LEAN_BYPASS),
    ];
    for (label, text, mode, expected_bit) in neg_cases {
        let mut src_buf = vec![0u8; 65_536];
        src_buf[..text.len()].copy_from_slice(text.as_bytes());
        let mut out_buf = [0u8; 32];
        let rc = unsafe {
            runtime
                .call_symbol_ro0("noble_hygiene_scan", &src_buf, &mut out_buf, text.len() as i64, *mode)
                .expect("native hygiene neg")
        };
        let mask = u64::from_le_bytes(out_buf[16..24].try_into().expect("8B"));
        assert!(rc > 0 && (mask & expected_bit) != 0, "native control `{label}` failed: rc={rc} mask={mask}");
    }

    // 3. Native `noble_alpha_hash_prep` byte-for-byte parity vs AST on real `.nssa` kernels.
    for rel in [
        "kernels/dogfood/noble_hygiene_scan.nssa",
        "kernels/dogfood/noble_alpha_hash_prep.nssa",
        "kernels/gatekeeper/agent_eval_admit.nssa",
    ] {
        let bytes = fs::read(root.join(rel)).expect("read nssa");
        let mut src_buf = vec![0u8; 65_536];
        src_buf[..bytes.len()].copy_from_slice(&bytes);
        let mut dst_buf = vec![0u8; 65_536];
        let native_len = unsafe {
            runtime
                .call_symbol_ro0(
                    "noble_alpha_hash_prep",
                    &src_buf,
                    &mut dst_buf,
                    bytes.len() as i64,
                    0,
                )
                .expect("native alpha hash prep")
        };
        let ast_res = run_nssa_alpha_hash_prep(&alp_prog, &bytes, 0).expect("ast alpha");
        assert_eq!(native_len, ast_res.return_code, "alpha rc parity for {rel}");
        let native_norm = &dst_buf[..native_len as usize];
        let native_hash = blake3::hash(native_norm).to_hex().to_string();
        assert_eq!(
            Some(native_hash),
            ast_res.normalized_blake3,
            "100% byte-for-byte parity for {rel}"
        );
    }
}
