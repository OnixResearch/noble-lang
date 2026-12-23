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

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Arc, OnceLock};
use std::time::Instant;

use noble_agent_firewall::{
    error::{E_ARG_DENIED, E_DUPLICATE_JSON_KEY, E_METHOD_DENIED},
    parse_firewall_policy_json, verify_audit_chain, FirewallEngine, FirewallError,
    GatekeeperKernelPort, GatekeeperKernelVerdict, PolicyAuthMode,
};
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
use noble_verify_core::binary_delta_export::encode_delta_from_text_export;
use noble_verify_core::lean_kernel_nostd::{
    checkpoint_base_env, derive_delta_meaning_closure_blake3, BaseCheckpointRoots,
    BaseEnvCheckpoint, DeltaCodeBinding, KernelCheckLimits,
};
use noble_verify_core::npkg_core::{NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_core::npkg_v3_core::{
    build_npkg_v3_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth, NpkgV3BuildInputs, NpkgV3BuildSymbol,
    E_NPKG_V3_BINDING_REQUIRED, E_NPKG_V3_CODE_BINDING_MISMATCH,
    E_NPKG_V3_MEANING_CLOSURE_MISMATCH, E_NPKG_V3_UNAUTHENTICATED, E_NPKG_V3_UNBOUND_STATEMENT,
};
use noble_verify_core::option_b_dag::{ByteListLayout, OptionBNoStdExprAst};
use noble_verify_core::ports::E_EXEC_MEM_WX_FORBIDDEN;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("tools/")
        .parent()
        .expect("repo root")
        .to_path_buf()
}

// ---------------------------------------------------------------------------
// Real Lean 4.35 Code-Bound `.npkg` v3 Builder for Compiled `.nssa` Kernels
// ---------------------------------------------------------------------------

struct DogfoodLeanBase {
    tmp_dir: PathBuf,
    lean_bin: PathBuf,
    leanexport_bin: PathBuf,
    checkpoint: BaseEnvCheckpoint,
    limits: KernelCheckLimits,
    meaning_pin: [u8; 32],
}

const DOGFOOD_BASE_SRC: &str = r#"
def dogfoodBaseAnchor : List (List UInt8) → Bool
  | [] => false
  | c :: _ =>
    match c with
    | [] => false
    | _ :: _ => true

theorem dogfood_base_anchor_thm : dogfoodBaseAnchor [[0xC3]] = true := by rfl
"#;

const DOGFOOD_SEM_SRC: &str = r#"
def dogfoodCodeNonEmpty : List (List UInt8) → Bool
  | [] => false
  | c :: _ =>
    match c with
    | [] => false
    | _ :: _ => true
"#;

fn find_lean_tools() -> (PathBuf, PathBuf) {
    if let Ok(dir) = std::env::var("NOBLE_LEAN_BIN_DIR") {
        let p = PathBuf::from(dir);
        let lean = p.join("lean");
        let exp = p.join("leanexport");
        if lean.is_file() && exp.is_file() {
            return (lean, exp);
        }
    }
    let path_env = std::env::var("PATH").unwrap_or_default();
    for entry in std::env::split_paths(&path_env) {
        let lean = entry.join("lean");
        let exp = entry.join("leanexport");
        if lean.is_file() && exp.is_file() {
            return (lean, exp);
        }
    }
    panic!("lean and leanexport must be on PATH or NOBLE_LEAN_BIN_DIR");
}

fn compile_and_export_lean(
    lean_bin: &Path,
    leanexport_bin: &Path,
    work_dir: &Path,
    module_name: &str,
    src: &str,
    roots: &[&str],
) -> String {
    let lean_path = work_dir.join(format!("{module_name}.lean"));
    let olean_path = work_dir.join(format!("{module_name}.olean"));
    fs::write(&lean_path, src).expect("write lean module");

    let lean_dir = lean_bin.parent().expect("lean bin dir");
    let orig_path = std::env::var("PATH").unwrap_or_default();
    let combined_path = format!("{}:{orig_path}", lean_dir.display());

    let out = Command::new(lean_bin)
        .arg("-R")
        .arg(work_dir)
        .arg("-o")
        .arg(&olean_path)
        .arg(&lean_path)
        .env("LEAN_PATH", work_dir)
        .env("PATH", &combined_path)
        .output()
        .expect("spawn lean");
    assert!(
        out.status.success(),
        "lean failed for {module_name}:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );

    let mut cmd = Command::new(leanexport_bin);
    cmd.arg(module_name)
        .arg("--")
        .env("LEAN_PATH", work_dir)
        .env("PATH", &combined_path);
    for r in roots {
        cmd.arg(r);
    }
    let exp = cmd.output().expect("spawn leanexport");
    assert!(
        exp.status.success(),
        "leanexport failed for {module_name}:\nstderr:\n{}",
        String::from_utf8_lossy(&exp.stderr)
    );
    String::from_utf8(exp.stdout).expect("leanexport utf8")
}

fn dogfood_expected_stmt(code_def: &str) -> OptionBNoStdExprAst {
    let app = |f: OptionBNoStdExprAst, a: OptionBNoStdExprAst| {
        OptionBNoStdExprAst::App(Box::new(f), Box::new(a))
    };
    let eq_c = OptionBNoStdExprAst::Const("Eq".to_string());
    let bool_c = OptionBNoStdExprAst::Const("Bool".to_string());
    let pred_c = OptionBNoStdExprAst::Const("dogfoodCodeNonEmpty".to_string());
    let code_c = OptionBNoStdExprAst::Const(code_def.to_string());
    let true_c = OptionBNoStdExprAst::Const("Bool.true".to_string());
    app(app(app(eq_c, bool_c), app(pred_c, code_c)), true_c)
}

fn dogfood_lean_base() -> &'static DogfoodLeanBase {
    static BASE: OnceLock<DogfoodLeanBase> = OnceLock::new();
    BASE.get_or_init(|| {
        let (lean_bin, leanexport_bin) = find_lean_tools();
        let tmp_dir = std::env::temp_dir().join(format!(
            "noble-dogfood-d1-lean-{}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&tmp_dir);
        fs::create_dir_all(&tmp_dir).expect("create dogfood lean tmp dir");

        let base_ndjson = compile_and_export_lean(
            &lean_bin,
            &leanexport_bin,
            &tmp_dir,
            "DogfoodBase",
            DOGFOOD_BASE_SRC,
            &["dogfoodBaseAnchor", "dogfood_base_anchor_thm"],
        );
        let limits = KernelCheckLimits {
            max_steps: 50_000_000,
            max_depth: 4096,
            max_expr_nodes: 4_000_000,
            max_decls: 100_000,
        };
        let checkpoint = checkpoint_base_env(
            base_ndjson.as_bytes(),
            BaseCheckpointRoots::AllDeclsInDag,
            64 * 1024 * 1024,
            &limits,
        )
        .expect("checkpoint dogfood lean base");

        let spec_src = format!(
            "import DogfoodBase\n{DOGFOOD_SEM_SRC}\ndef dogfoodCode : List (List UInt8) := []\n"
        );
        let spec_ndjson = compile_and_export_lean(
            &lean_bin,
            &leanexport_bin,
            &tmp_dir,
            "DogfoodSpec",
            &spec_src,
            &["dogfoodCodeNonEmpty", "dogfoodCode"],
        );
        let spec_nld1 = encode_delta_from_text_export(
            &spec_ndjson,
            checkpoint.base_decl_names(),
            checkpoint.closure_blake3(),
        )
        .expect("encode dogfood spec nld1");

        let meaning_pin = derive_delta_meaning_closure_blake3(
            &checkpoint,
            &spec_nld1,
            &dogfood_expected_stmt("dogfoodCode"),
            "dogfoodCode",
            ByteListLayout::ChunkedListU8,
            limits,
        )
        .expect("derive dogfood meaning closure pin");

        DogfoodLeanBase {
            tmp_dir,
            lean_bin,
            leanexport_bin,
            checkpoint,
            limits,
            meaning_pin,
        }
    })
}

fn format_chunked_u8_lean(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 6 + 32);
    out.push('[');
    for (ci, chunk) in bytes.chunks(128).enumerate() {
        if ci > 0 {
            out.push_str(",\n  ");
        }
        out.push('[');
        for (bi, b) in chunk.iter().enumerate() {
            if bi > 0 {
                out.push_str(", ");
            }
            out.push_str(&format!("0x{b:02X}"));
        }
        out.push(']');
    }
    out.push(']');
    out
}

fn mock_elf64_x86(code: &[u8]) -> Vec<u8> {
    const EHDR: usize = 64;
    const PHENT: usize = 56;
    const PT_LOAD: u32 = 1;
    const PF_X: u32 = 1;
    const PF_R: u32 = 4;
    const EM_X86_64: u16 = 62;
    let text_off = 4096usize;
    let mut buf = vec![0u8; text_off + code.len()];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&3u16.to_le_bytes());
    buf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[32..40].copy_from_slice(&(EHDR as u64).to_le_bytes());
    buf[52..54].copy_from_slice(&(EHDR as u16).to_le_bytes());
    buf[54..56].copy_from_slice(&(PHENT as u16).to_le_bytes());
    buf[56..58].copy_from_slice(&2u16.to_le_bytes());

    let ro_sz = (EHDR + 2 * PHENT) as u64;
    let p0 = EHDR;
    buf[p0..p0 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    buf[p0 + 4..p0 + 8].copy_from_slice(&PF_R.to_le_bytes());
    buf[p0 + 32..p0 + 40].copy_from_slice(&ro_sz.to_le_bytes());
    buf[p0 + 40..p0 + 48].copy_from_slice(&ro_sz.to_le_bytes());
    buf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    let p1 = EHDR + PHENT;
    let code_sz = code.len() as u64;
    buf[p1..p1 + 4].copy_from_slice(&PT_LOAD.to_le_bytes());
    buf[p1 + 4..p1 + 8].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
    buf[p1 + 8..p1 + 16].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 16..p1 + 24].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 24..p1 + 32].copy_from_slice(&(text_off as u64).to_le_bytes());
    buf[p1 + 32..p1 + 40].copy_from_slice(&code_sz.to_le_bytes());
    buf[p1 + 40..p1 + 48].copy_from_slice(&code_sz.to_le_bytes());
    buf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes());
    buf[text_off..text_off + code.len()].copy_from_slice(code);
    buf
}

fn build_and_admit_x86_npkg_v3(
    bundle_tag: &str,
    symbols: &[(&str, Vec<u8>)],
) -> AdmittedStoreWorldRuntime {
    let base = dogfood_lean_base();
    let mut exec_text = Vec::new();
    let mut sym_offsets: Vec<(String, u32, u32, Vec<u8>, String, String, Vec<u8>)> = Vec::new();

    for (idx, (name, code)) in symbols.iter().enumerate() {
        assert!(!code.is_empty(), "compiled symbol `{name}` must be non-empty");
        while exec_text.len() % 16 != 0 {
            exec_text.push(0x90);
        }
        let off = u32::try_from(exec_text.len()).expect("exec_offset u32");
        let len = u32::try_from(code.len()).expect("size_bytes u32");
        exec_text.extend_from_slice(code);

        let mod_name = format!("DogfoodProof_{bundle_tag}_{idx}");
        let code_def = "dogfoodCode".to_string();
        let thm_name = "dogfood_thm".to_string();
        let lean_src = format!(
            "import DogfoodBase\nset_option maxRecDepth 32768\n{DOGFOOD_SEM_SRC}\ndef {code_def} : List (List UInt8) :=\n  {}\n\ntheorem {thm_name} : dogfoodCodeNonEmpty {code_def} = true := by rfl\n",
            format_chunked_u8_lean(code)
        );
        let ndjson = compile_and_export_lean(
            &base.lean_bin,
            &base.leanexport_bin,
            &base.tmp_dir,
            &mod_name,
            &lean_src,
            &[&thm_name],
        );
        let nld1 = encode_delta_from_text_export(
            &ndjson,
            base.checkpoint.base_decl_names(),
            base.checkpoint.closure_blake3(),
        )
        .expect("encode dogfood symbol nld1");
        sym_offsets.push((
            (*name).to_string(),
            off,
            len,
            code.clone(),
            code_def,
            thm_name,
            nld1,
        ));
    }

    let payload = mock_elf64_x86(&exec_text);
    let build_syms: Vec<NpkgV3BuildSymbol<'_>> = sym_offsets
        .iter()
        .map(|(name, off, len, _, _, thm, nld1)| NpkgV3BuildSymbol {
            name: name.as_str(),
            exec_offset: *off,
            size_bytes: *len,
            stack_bound_bytes: 1024,
            isa_profile: NpkgCoreIsaProfile::X86_64Baseline,
            spec_id: *blake3::hash(format!("noble-dogfood-d1-spec/{name}").as_bytes()).as_bytes(),
            target_root: thm.as_str(),
            nld1_bytes: nld1.as_slice(),
        })
        .collect();

    let npkg_bytes = build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: *blake3::hash(format!("noble-dogfood-d1/{bundle_tag}/spec").as_bytes()).as_bytes(),
        contract_id: *blake3::hash(format!("noble-dogfood-d1/{bundle_tag}/contract").as_bytes())
            .as_bytes(),
        abi_id: *blake3::hash(format!("noble-dogfood-d1/{bundle_tag}/abi").as_bytes()).as_bytes(),
        metadata_bytes: br#"{"schema":"noble-dogfood-d1-npkg-v3/v1"}"#,
        exec_text_bytes: &exec_text,
        payload_bytes: &payload,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &build_syms,
    })
    .expect("build dogfood .npkg v3");

    let mut stmts = BTreeMap::new();
    let mut bindings = BTreeMap::new();
    let isa = NpkgCoreIsaProfile::X86_64Baseline.as_str().to_string();
    for (name, _, _, _, code_def, _, _) in &sym_offsets {
        let key = (isa.clone(), name.clone());
        stmts.insert(key.clone(), dogfood_expected_stmt(code_def));
        bindings.insert(
            key,
            DeltaCodeBinding {
                code_def: code_def.clone(),
                code_layout: ByteListLayout::ChunkedListU8,
                meaning_closure_blake3: base.meaning_pin,
            },
        );
    }

    let view = noble_verify_core::npkg_v3_core::verify_npkg_v3_structural_bytes(&npkg_bytes)
        .expect("verify dogfood structural view");
    let auth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: Some(*view.exec_text_blake3()),
        expected_artifact_blake3: Some(*view.artifact_blake3()),
    };
    let policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &base.checkpoint,
        expected_symbol_spec_ids: None,
        limits: base.limits,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
    };

    AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(&npkg_bytes, &auth, &policy, 4 * 1024 * 1024)
        .expect("admit and seal real compiled .nssa .npkg v3")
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
// Test 3: Wave D1.2 — Live Native `mcp_json_egress_gatekeeper` in `FirewallEngine`
// ---------------------------------------------------------------------------

struct NativeMcpGatekeeperPort {
    runtime: Arc<AdmittedStoreWorldRuntime>,
}

impl GatekeeperKernelPort for NativeMcpGatekeeperPort {
    fn inspect_mcp_wire(
        &self,
        raw_bytes: &[u8],
        min_len: u64,
        max_len: u64,
        max_depth: u64,
        flags: u64,
    ) -> Result<GatekeeperKernelVerdict, FirewallError> {
        let mut req_buf = [0u8; 4096];
        let copy_len = raw_bytes.len().min(4096);
        req_buf[..copy_len].copy_from_slice(&raw_bytes[..copy_len]);

        let mut policy_buf = [0u8; 512];
        policy_buf[0..8].copy_from_slice(&min_len.to_le_bytes());
        policy_buf[8..16].copy_from_slice(&max_len.to_le_bytes());
        policy_buf[16..24].copy_from_slice(&max_depth.to_le_bytes());

        // SAFETY: `mcp_json_egress_gatekeeper` takes `@pre readable_const 0 4096`,
        // `@pre writable_const 1 512`.
        let rc = unsafe {
            self.runtime
                .call_symbol_ro0(
                    "mcp_json_egress_gatekeeper",
                    &req_buf,
                    &mut policy_buf,
                    raw_bytes.len() as i64,
                    flags as i64,
                )
                .map_err(|e| FirewallError::new("E_FW_GATEKEEPER_DENIED", e.to_string()))?
        };
        let decision_code = i64::from_le_bytes(policy_buf[96..104].try_into().expect("8B"));
        let offending_offset = u64::from_le_bytes(policy_buf[104..112].try_into().expect("8B"));
        let matched_method = i64::from_le_bytes(policy_buf[112..120].try_into().expect("8B"));
        let scanned_bytes = u64::from_le_bytes(policy_buf[120..128].try_into().expect("8B"));
        assert_eq!(rc, decision_code, "audit.decision_code must match return code");

        Ok(GatekeeperKernelVerdict {
            decision_code,
            offending_offset,
            matched_method,
            scanned_bytes,
        })
    }
}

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

    // Authenticate a real firewall policy bundle backed by a keyless pinned `.npkg` container.
    let policy_json = br#"{
        "schema": "noble-agent-firewall-policy/v1",
        "policy_name": "dogfood-d1-mcp",
        "max_payload_bytes": 4096,
        "max_json_depth": 16,
        "allowed_methods": ["initialize", "tools/list", "tools/call", "ping"],
        "allowed_tools": ["read_doc", "list_files"],
        "blocked_ingress_patterns": ["rm -rf"],
        "extra_blocked_egress_substrings": [],
        "block_host_paths": true
    }"#;
    let policy = parse_firewall_policy_json(policy_json).expect("parse policy");
    let sym_name = "mcp_json_egress_gatekeeper";
    let code_bytes = &art.text_bytes;
    let payload_bytes = mock_elf64_x86(code_bytes);
    let spec_id = *blake3::hash(b"dogfood-d1-policy-spec").as_bytes();
    let contract_id = *blake3::hash(b"dogfood-d1-policy-contract").as_bytes();
    let abi_id = *blake3::hash(b"dogfood-d1-policy-abi").as_bytes();
    let artifact_b3 = *blake3::hash(&payload_bytes).as_bytes();
    let exec_text_b3 = *blake3::hash(code_bytes).as_bytes();
    let mut symtab_bytes = [0u8; noble_verify_core::npkg_core::NPKG_SYMTAB_ENTRY_SIZE];
    symtab_bytes[..sym_name.len()].copy_from_slice(sym_name.as_bytes());
    symtab_bytes[68..72].copy_from_slice(&(code_bytes.len() as u32).to_le_bytes());
    symtab_bytes[72..76].copy_from_slice(&512u32.to_le_bytes());
    symtab_bytes[80..95].copy_from_slice(b"x86_64-baseline");
    let metadata_bytes = br#"{"schema":"npkg-metadata/v1","package_name":"dogfood_d1_mcp.npkg"}"#;
    let align_up = |v: usize, a: usize| (v + a - 1) / a * a;
    let page_sz = noble_verify_core::npkg_core::NPKG_PAGE_SIZE as usize;
    let mut policy_npkg = vec![0u8; noble_verify_core::npkg_core::NPKG_HEADER_SIZE];
    let symtab_off = policy_npkg.len();
    policy_npkg.extend_from_slice(&symtab_bytes);
    let meta_off = align_up(policy_npkg.len(), 8);
    policy_npkg.resize(meta_off, 0);
    policy_npkg.extend_from_slice(metadata_bytes);
    let exec_off = align_up(policy_npkg.len(), page_sz);
    policy_npkg.resize(exec_off, 0);
    policy_npkg.extend_from_slice(code_bytes);
    let pay_off = align_up(policy_npkg.len(), page_sz);
    policy_npkg.resize(pay_off, 0);
    policy_npkg.extend_from_slice(&payload_bytes);
    let flags = noble_verify_core::npkg_core::NPKG_FLAG_HAS_EXEC_TEXT
        | noble_verify_core::npkg_core::NPKG_FLAG_ELF_DYN;
    policy_npkg[0..8].copy_from_slice(&noble_verify_core::npkg_core::NPKG_MAGIC);
    policy_npkg[8..12].copy_from_slice(&noble_verify_core::npkg_core::NPKG_VERSION.to_le_bytes());
    policy_npkg[12..16].copy_from_slice(&flags.to_le_bytes());
    policy_npkg[16..48].copy_from_slice(&spec_id);
    policy_npkg[48..80].copy_from_slice(&contract_id);
    policy_npkg[80..112].copy_from_slice(&abi_id);
    policy_npkg[112..144].copy_from_slice(&artifact_b3);
    policy_npkg[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
    policy_npkg[152..156].copy_from_slice(&1u32.to_le_bytes());
    policy_npkg[156..160]
        .copy_from_slice(&(noble_verify_core::npkg_core::NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    policy_npkg[160..168].copy_from_slice(&(meta_off as u64).to_le_bytes());
    policy_npkg[168..176].copy_from_slice(&(metadata_bytes.len() as u64).to_le_bytes());
    policy_npkg[176..184].copy_from_slice(&(pay_off as u64).to_le_bytes());
    policy_npkg[184..192].copy_from_slice(&(payload_bytes.len() as u64).to_le_bytes());
    policy_npkg[192..200].copy_from_slice(&(exec_off as u64).to_le_bytes());
    policy_npkg[200..208].copy_from_slice(&(code_bytes.len() as u64).to_le_bytes());
    let total = policy_npkg.len() as u64;
    policy_npkg[240..248].copy_from_slice(&total.to_le_bytes());
    policy_npkg[256..288].copy_from_slice(blake3::hash(&symtab_bytes).as_bytes());
    policy_npkg[288..320].copy_from_slice(blake3::hash(metadata_bytes).as_bytes());
    policy_npkg[320..352].copy_from_slice(&artifact_b3);
    policy_npkg[352..384].copy_from_slice(&exec_text_b3);
    policy_npkg[384..416].copy_from_slice(blake3::hash(b"").as_bytes());
    policy_npkg[416..448].copy_from_slice(blake3::hash(b"").as_bytes());
    let hdr_h = blake3::hash(&policy_npkg[0..noble_verify_core::npkg_core::NPKG_HEADER_HASH_COVERED]);
    policy_npkg[480..512].copy_from_slice(hdr_h.as_bytes());

    let bundle = noble_agent_firewall::authenticate_policy_bundle_bytes(
        &policy_npkg,
        policy,
        &PolicyAuthMode::KeylessBlake3Pin {
            expected_spec_id: spec_id,
            expected_exec_text_blake3: exec_text_b3,
            expected_artifact_blake3: Some(artifact_b3),
        },
    )
    .expect("authenticate policy bundle");
    let expected_policy_hash = bundle.policy_blake3().to_string();
    let expected_npkg_hash = bundle.npkg_blake3().to_string();

    let mut engine = FirewallEngine::new_in_memory(bundle, 64).with_gatekeeper_kernel(Box::new(
        NativeMcpGatekeeperPort {
            runtime: Arc::clone(&runtime),
        },
    ));
    assert!(engine.has_gatekeeper_kernel());

    // 1. Valid `tools/call` -> ALLOW.
    let valid_req = br#"{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"read_doc","arguments":{"path":"docs/README.md"}}}"#;
    let (dec_ok, res_ok) = engine
        .inspect_ingress_request(valid_req)
        .expect("inspect valid req");
    assert!(dec_ok.is_allowed(), "expected allow: {:?}", dec_ok);
    assert!(res_ok.is_ok());

    // 2. Escaped path traversal `\u002e\u002e` -> DENY by native `.npkg` v3 kernel (rc = -4).
    let trav_req = br#"{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"read_doc","arguments":{"path":"\u002e\u002e/etc/passwd"}}}"#;
    let (dec_trav, res_trav) = engine
        .inspect_ingress_request(trav_req)
        .expect("inspect traversal");
    assert!(!dec_trav.is_allowed());
    assert_eq!(dec_trav.error_code(), E_ARG_DENIED);
    assert!(dec_trav.reason().contains("rc=-4"), "reason={}", dec_trav.reason());
    assert!(res_trav.is_err());

    // 3. Duplicate key `"method"` -> DENY by native kernel (rc = -6).
    let dup_req = br#"{"jsonrpc":"2.0","id":3,"method":"ping","method":"tools/list"}"#;
    let (dec_dup, _) = engine.inspect_ingress_request(dup_req).expect("inspect dup");
    assert!(!dec_dup.is_allowed());
    assert_eq!(dec_dup.error_code(), E_DUPLICATE_JSON_KEY);
    assert!(dec_dup.reason().contains("rc=-6"), "reason={}", dec_dup.reason());

    // 4. Shell `;` injection `\u003b` -> DENY by native kernel (rc = -3).
    let shell_req = br#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"read_doc","arguments":{"q":"a\u003bid"}}}"#;
    let (dec_shell, _) = engine
        .inspect_ingress_request(shell_req)
        .expect("inspect shell");
    assert!(!dec_shell.is_allowed());
    assert_eq!(dec_shell.error_code(), E_ARG_DENIED);
    assert!(dec_shell.reason().contains("rc=-3"), "reason={}", dec_shell.reason());

    // 5. Denied method `"shell/exec"` -> DENY by native kernel (rc = -5).
    let method_req = br#"{"jsonrpc":"2.0","id":5,"method":"shell/exec","params":{}}"#;
    let (dec_meth, _) = engine
        .inspect_ingress_request(method_req)
        .expect("inspect denied method");
    assert!(!dec_meth.is_allowed());
    assert_eq!(dec_meth.error_code(), E_METHOD_DENIED);
    assert!(dec_meth.reason().contains("rc=-5"), "reason={}", dec_meth.reason());

    // 6. Verify entire BLAKE3 audit chain cryptographically!
    let verified_chain = verify_audit_chain(
        engine.audit_entries(),
        &expected_policy_hash,
        Some(&expected_npkg_hash),
    )
    .expect("audit chain verifies");
    assert_eq!(verified_chain.entries_verified(), 5);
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
