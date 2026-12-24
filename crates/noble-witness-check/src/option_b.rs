#![forbid(unsafe_code)]
//! Standalone Out-of-Tree Option B NDJSON Export Checker (`verify-option-b-export`).
use std::{collections::BTreeSet, fs, path::PathBuf};
use noble_pcc::{
    cli::{cli_arg_val_checked, cli_has_flag, parse_opt_u64_checked},
    pcc_elf::{resolve_default_lean_bin, LeanTrustOptions, ToolchainSearchEnv, DEFAULT_LEAN_BIN},
    pqc_lms::{encode_hex, LmsPublicKey},
    release::{
        custody::{PinnedToolchain, DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS, RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL},
        option_b_sandbox::{replay_option_b_export_triple_kernel, verify_option_b_export, OptionBExpectedDef, OptionBExpectedDefValue, OptionBExprAst, OptionBPinnedBaseClosure, OptionBTargetBinding, E_OPTB_SPEC_VERIFICATION_REQUIRED},
        option_b_stmt_builder::{store_world_entry_pre_to_optb_ast, store_world_prog_to_optb_ast},
        receipt::VerificationDepth, spec_manifest::verify_spec_profile_manifest_json,
    },
};
use noble_ssa_ast::{parse_store_world_ssa_with_resolver, BuiltinCalleeResolver, SwImportId};
use noble_verify_core::option_b_dag::{ExportDag, ExportDeclKind, ExportExpr, ExportLit};
use serde::Serialize;
use crate::{decode_strict_hex_32, req_wc, wc_getters, werr, CertifiedExecutionBound, WitnessCheckError, EXPORT_DAG_UNREPLAYED_MODE, OFFLINE_FORMAT_VALIDATED_STATUS, TRIPLE_KERNEL_LIVE_REPLAYED_MODE};

mod certification; pub use certification::certify_store_world_export;
const MAX_EXPORT_BYTES: usize = 128 << 20; const MAX_AST_MATERIALIZE_DEPTH: usize = 512;

#[derive(Clone, Debug, PartialEq, Eq)] pub struct LiveReplayConfig { pub lean_bin: PathBuf, pub timeout_ms: u64 }
impl LiveReplayConfig { pub fn pinned_default(timeout_ms: u64) -> Self { Self { lean_bin: PathBuf::from(DEFAULT_LEAN_BIN), timeout_ms } } }

#[derive(Clone, Debug)]
pub struct OptionBStandaloneRequest<'a> {
    pub raw_ndjson: &'a [u8], pub manifest_json: &'a str, pub pubkey: &'a LmsPublicKey, pub resolved_sw_imports: &'a [SwImportId], pub target_theorem: &'a str, pub artifact_def_name: &'a str,
    pub artifact_len: usize, pub artifact_chunked: bool, pub expected_candidate_ssa_blake3: &'a str, pub expected_artifact_blake3: &'a str, pub expected_prop_merkle_blake3: Option<&'a str>,
    pub ssa_source: Option<&'a str>, pub prog_def_name: Option<&'a str>, pub entry_pre_def_name: Option<&'a str>, pub spec_def_name: Option<&'a str>, pub spec_ast_blake3: Option<&'a str>,
    pub require_spec_verified: bool, pub live_replay: Option<&'a LiveReplayConfig>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedOptionBExportWitness {
    status: &'static str, admitted: bool, verified: bool, verification_mode: &'static str, verification_depth: VerificationDepth, live_replayed: bool, independent_kernel_verified: bool,
    trust_model: Option<&'static str>, target_theorem: String, spec_id: String, contract_id: String, abi_id: String, candidate_ssa_blake3: String, artifact_blake3: String, manifest_blake3: String,
    export_blake3: String, base_closure_id: &'static str, base_closure_blake3: String, target_theorem_ast_blake3: String, export_format_version: String, dag_decl_count: usize, dag_top_level_decl_count: usize,
    axioms: Vec<String>, lms_leaf_index_q: u32, nanoda_stack_size_bytes: Option<u64>, nanoda_declarations_checked: Option<usize>, con_ron_declarations_checked: Option<usize>, leanchecker_paranoid_passed: Option<bool>, proven_execution_bound: Option<CertifiedExecutionBound>,
}
impl VerifiedOptionBExportWitness { wc_getters!(copy status: &'static str; copy admitted: bool; copy verification_mode: &'static str; copy verification_depth: VerificationDepth; copy live_replayed: bool; copy independent_kernel_verified: bool; str target_theorem: &str; str export_blake3: &str; str target_theorem_ast_blake3: &str; opt_ref proven_execution_bound: CertifiedExecutionBound;); }

fn collect_ast_const_names(expr: &OptionBExprAst) -> BTreeSet<String> {
    let (mut out, mut stack) = (BTreeSet::new(), vec![expr]);
    while let Some(cur) = stack.pop() {
        match cur {
            OptionBExprAst::Const(n) => { out.insert(n.clone()); }
            OptionBExprAst::App(f, a) => { stack.extend([f.as_ref(), a.as_ref()]); }
            OptionBExprAst::Lam { ty, body } | OptionBExprAst::ForallE { ty, body } => { stack.extend([ty.as_ref(), body.as_ref()]); }
            OptionBExprAst::LetE { ty, val, body } => { stack.extend([ty.as_ref(), val.as_ref(), body.as_ref()]); }
            OptionBExprAst::Proj { type_name, idx: _, struct_expr } => { out.insert(type_name.clone()); stack.push(struct_expr); }
            OptionBExprAst::BVar(_) | OptionBExprAst::Sort(_) | OptionBExprAst::NatVal(_) | OptionBExprAst::StrVal(_) => {}
        }
    }
    out
}

pub fn compute_optb_theorem_ast_blake3_from_ndjson(raw_ndjson: &[u8], target_theorem: &str) -> Result<[u8; 32], WitnessCheckError> {
    let dag = ExportDag::parse_ndjson(raw_ndjson, MAX_EXPORT_BYTES).map_err(|e| werr("E_OPTB_EXPORT_INVALID", format!("Option B ExportDag parse failed ({}): {}", e.code, e.message)))?;
    let thm = dag.get_decl_by_str(target_theorem).filter(|d| d.kind == ExportDeclKind::Thm).ok_or_else(|| werr("E_OPTB_THEOREM_MISSING", format!("theorem `{target_theorem}` missing from NDJSON")))?;
    dag.expr_merkle_digest(thm.type_expr).map_err(|e| werr("E_OPTB_EXPORT_INVALID", format!("dangling theorem type expr ({}): {}", e.code, e.message)))
}

fn materialize_dag_ast(dag: &ExportDag, id: u64, depth: usize) -> Option<OptionBExprAst> {
    if depth > MAX_AST_MATERIALIZE_DEPTH { return None; }
    let (clean, next_d) = (dag.strip_mdata_id(id).ok()?, depth.saturating_add(1));
    let sub = |x: u64| materialize_dag_ast(dag, x, next_d);
    match dag.get_expr(clean)? {
        ExportExpr::BVar(i) => Some(OptionBExprAst::BVar(*i)), ExportExpr::Sort(l) => Some(OptionBExprAst::Sort(dag.level_nat_val(*l)?)),
        ExportExpr::Const { name, us: _ } => Some(OptionBExprAst::Const(dag.names().display(*name))),
        ExportExpr::App { fn_expr, arg_expr } => Some(OptionBExprAst::app(sub(*fn_expr)?, sub(*arg_expr)?)),
        ExportExpr::Lam { binder_name: _, binder_info: _, ty, body } => Some(OptionBExprAst::Lam { ty: Box::new(sub(*ty)?), body: Box::new(sub(*body)?) }),
        ExportExpr::ForallE { binder_name: _, binder_info: _, ty, body } => Some(OptionBExprAst::ForallE { ty: Box::new(sub(*ty)?), body: Box::new(sub(*body)?) }),
        ExportExpr::LetE { decl_name: _, ty, val, body, nondep: _ } => Some(OptionBExprAst::LetE { ty: Box::new(sub(*ty)?), val: Box::new(sub(*val)?), body: Box::new(sub(*body)?) }),
        ExportExpr::Proj { type_name, idx, struct_expr } => Some(OptionBExprAst::Proj { type_name: dag.names().display(*type_name), idx: *idx, struct_expr: Box::new(sub(*struct_expr)?) }),
        ExportExpr::Lit(ExportLit::NatVal(s)) => Some(OptionBExprAst::NatVal(s.clone())), ExportExpr::Lit(ExportLit::StrVal(s)) => Some(OptionBExprAst::StrVal(s.clone())),
        ExportExpr::MData { inner } => sub(*inner),
    }
}

fn dag_def_has_const_type(dag: &ExportDag, def_name: &str, type_const: &str) -> bool {
    dag.get_decl_by_str(def_name).filter(|d| d.kind == ExportDeclKind::Def).and_then(|d| dag.strip_mdata_id(d.type_expr).ok())
        .is_some_and(|c| matches!(dag.get_expr(c), Some(ExportExpr::Const { name, us: _ }) if dag.names().matches_dotted_str(*name, type_const)))
}

/// Replay a signed statement. Only `certify_store_world_export` can issue a consumer receipt.
pub fn verify_option_b_export_with_binding(raw_ndjson: &[u8], manifest_json: &str, pubkey: &LmsPublicKey, resolved_sw_imports: &[SwImportId], binding: &OptionBTargetBinding, expected_prop: &OptionBExprAst, live_replay: Option<&LiveReplayConfig>) -> Result<VerifiedOptionBExportWitness, WitnessCheckError> {
    let manifest = verify_spec_profile_manifest_json(manifest_json, pubkey, resolved_sw_imports).map_err(WitnessCheckError::from_denial)?;
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    let OptionBTargetBinding { spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3, ref theorem_name, ref expected_defs } = *binding;
    req_wc!(manifest.spec_id() == &spec_id && manifest.contract_id() == &contract_id && manifest.abi_id() == &abi_id && manifest.semantics_closure_blake3() == &pinned_base.closure_blake3(), "E_RELEASE_OPTB_MANIFEST_MISMATCH", "LMS manifest identity or semantics_closure_blake3 disagrees with compiled_in_store_world() / binding");
    let (prop_consts, mut matched_art) = (collect_ast_const_names(expected_prop), false);
    for OptionBExpectedDef { name, expected } in expected_defs {
        if let OptionBExpectedDefValue::ByteListMatchingBlake3 { is_chunked_list: _, expected_blake3, expected_len: _ } = *expected {
            req_wc!(prop_consts.contains(name), "E_OPTB_ARTIFACT_DEF_UNREFERENCED", format!("target theorem `{theorem_name}` type AST does not reference artifact byte-list def `{name}`"));
            if expected_blake3 == artifact_blake3 { matched_art = true; }
        }
    }
    req_wc!(matched_art, "E_OPTB_MISSING_ARTIFACT_BYTE_DEF", "OptionBTargetBinding must include a referenced ByteListMatchingBlake3 expected_def matching artifact_blake3");
    let ve = verify_option_b_export(raw_ndjson, binding, expected_prop, &pinned_base).map_err(WitnessCheckError::from_denial)?;
    req_wc!(manifest.target_theorem_ast_blake3() == &ve.target_theorem_ast_blake3() && manifest.semantics_closure_blake3() == &ve.base_closure_blake3(), "E_RELEASE_OPTB_MANIFEST_MISMATCH", "LMS manifest target_theorem_ast_blake3 disagrees with exported DAG");
    let verdict = match live_replay {
        Some(&LiveReplayConfig { ref lean_bin, timeout_ms }) => {
            let tc = PinnedToolchain::verify(lean_bin, &LeanTrustOptions::default()).map_err(WitnessCheckError::from_denial)?;
            let v = replay_option_b_export_triple_kernel(&ve, &tc, timeout_ms).map_err(WitnessCheckError::from_denial)?;
            req_wc!(v.trust_model() == RELEASE_TRUST_MODEL && v.nanoda_stack_size_bytes() == RELEASE_NANODA_STACK_BYTES && v.leanchecker_paranoid_passed(), "E_OPTB_REPLAY_POLICY", "triple-kernel replay verdict violated pinned policy");
            Some(v)
        }
        None => None,
    };
    let (status, verification_mode, live_replayed, trust_model, nanoda_stack_size_bytes, nanoda_declarations_checked, con_ron_declarations_checked, leanchecker_paranoid_passed) = match verdict {
        Some(v) => ("statement_replayed", TRIPLE_KERNEL_LIVE_REPLAYED_MODE, true, Some(v.trust_model()), Some(v.nanoda_stack_size_bytes()), Some(v.nanoda_declarations_checked()), Some(v.con_ron_declarations_checked()), Some(v.leanchecker_paranoid_passed())),
        None => (OFFLINE_FORMAT_VALIDATED_STATUS, EXPORT_DAG_UNREPLAYED_MODE, false, None, None, None, None, None),
    };
    Ok(VerifiedOptionBExportWitness {
        status, admitted: false, verified: false, verification_mode, verification_depth: ve.verification_depth(), live_replayed, independent_kernel_verified: live_replayed, trust_model,
        target_theorem: theorem_name.clone(), spec_id: encode_hex(&spec_id), contract_id: encode_hex(&contract_id), abi_id: encode_hex(&abi_id), candidate_ssa_blake3: encode_hex(&candidate_ssa_blake3),
        artifact_blake3: encode_hex(&artifact_blake3), manifest_blake3: manifest.manifest_blake3_hex().into(), export_blake3: encode_hex(&ve.export_blake3()), base_closure_id: pinned_base.closure_id(),
        base_closure_blake3: encode_hex(&ve.base_closure_blake3()), target_theorem_ast_blake3: encode_hex(&ve.target_theorem_ast_blake3()), export_format_version: ve.format_version().into(),
        dag_decl_count: ve.dag_decl_count(), dag_top_level_decl_count: ve.dag_top_level_decl_count(), axioms: ve.axioms().to_vec(), lms_leaf_index_q: manifest.lms_signature().leaf_index_q(),
        nanoda_stack_size_bytes, nanoda_declarations_checked, con_ron_declarations_checked, leanchecker_paranoid_passed, proven_execution_bound: None,
    })
}

fn bind_ssa_def(dag: &ExportDag, refs: &BTreeSet<String>, explicit: Option<&str>, type_const: &str, flag_lbl: &str, thm: &str, ast: OptionBExprAst, defs: &mut Vec<OptionBExpectedDef>) -> Result<(), WitnessCheckError> {
    if let Some(name) = explicit {
        req_wc!(refs.contains(name), "E_OPTB_BINDING_MISMATCH", format!("target theorem `{thm}` does not reference consumer-pinned {flag_lbl} `{name}`"));
        defs.push(OptionBExpectedDef { name: name.into(), expected: OptionBExpectedDefValue::ExactDefValueAst(ast) }); return Ok(());
    }
    let mut matches = 0usize;
    for cn in refs.iter().filter(|cn| dag_def_has_const_type(dag, cn, type_const)) { defs.push(OptionBExpectedDef { name: cn.clone(), expected: OptionBExpectedDefValue::ExactDefValueAst(ast.clone()) }); matches = matches.saturating_add(1); }
    req_wc!(matches > 0, "E_OPTB_BINDING_MISMATCH", format!("--ssa supplied but `{thm}` references zero `{type_const}` defs")); Ok(())
}

pub fn verify_option_b_export_standalone(req: &OptionBStandaloneRequest<'_>) -> Result<VerifiedOptionBExportWitness, WitnessCheckError> {
    let OptionBStandaloneRequest { raw_ndjson, manifest_json, pubkey, resolved_sw_imports, target_theorem, artifact_def_name, artifact_len, artifact_chunked, expected_candidate_ssa_blake3, expected_artifact_blake3, expected_prop_merkle_blake3, ssa_source, prog_def_name, entry_pre_def_name, spec_def_name, spec_ast_blake3, require_spec_verified, live_replay } = *req;
    let manifest = verify_spec_profile_manifest_json(manifest_json, pubkey, resolved_sw_imports).map_err(WitnessCheckError::from_denial)?;
    req_wc!(manifest.semantics_closure_blake3() == &OptionBPinnedBaseClosure::compiled_in_store_world().closure_blake3(), "E_RELEASE_OPTB_MANIFEST_MISMATCH", "manifest semantics_closure_blake3 disagrees with compiled_in_store_world()");
    req_wc!(!target_theorem.trim().is_empty() && !artifact_def_name.trim().is_empty(), "E_OPTB_BINDING_MISMATCH", "target_theorem and artifact_def_name must be non-empty");
    let (candidate_ssa_blake3, artifact_blake3) = (decode_strict_hex_32(expected_candidate_ssa_blake3, "candidate_ssa_blake3")?, decode_strict_hex_32(expected_artifact_blake3, "artifact_blake3")?);
    if let Some(hex) = expected_prop_merkle_blake3 { req_wc!(&decode_strict_hex_32(hex, "expected_prop_merkle")? == manifest.target_theorem_ast_blake3(), "E_RELEASE_OPTB_MANIFEST_MISMATCH", "expected_prop_merkle disagrees with manifest target_theorem_ast_blake3"); }
    req_wc!(!((prog_def_name.is_some() || entry_pre_def_name.is_some()) && ssa_source.is_none()), "E_OPTB_BINDING_MISMATCH", "--prog-def and --entry-pre-def require --ssa <FILE.nssa>");
    let spec_binding = match (spec_def_name, spec_ast_blake3) {
        (Some(n), Some(h)) => { req_wc!(!n.trim().is_empty(), "E_OPTB_BINDING_MISMATCH", "--spec-def must be non-empty"); Some((n.to_string(), decode_strict_hex_32(h, "spec_ast_blake3")?)) }
        (Some(_), None) | (None, Some(_)) => return Err(werr("E_OPTB_BINDING_MISMATCH", "--spec-def and --spec-ast-blake3 must be supplied together")),
        (None, None) => None,
    };
    req_wc!(!raw_ndjson.is_empty(), "E_OPTB_EXPORT_INVALID", "Option B export NDJSON is empty");
    let dag = ExportDag::parse_ndjson(raw_ndjson, MAX_EXPORT_BYTES).map_err(|e| werr("E_OPTB_EXPORT_INVALID", format!("Option B ExportDag parse failed ({}): {}", e.code, e.message)))?;
    let thm = dag.get_decl_by_str(target_theorem).filter(|d| d.kind == ExportDeclKind::Thm).ok_or_else(|| werr("E_OPTB_THEOREM_MISSING", format!("target theorem `{target_theorem}` missing from Option B export NDJSON")))?;
    let expected_prop = materialize_dag_ast(&dag, thm.type_expr, 0).ok_or_else(|| werr("E_OPTB_EXPORT_INVALID", format!("failed to materialize type AST for `{target_theorem}`")))?;
    let refs = collect_ast_const_names(&expected_prop);
    req_wc!(refs.contains(artifact_def_name), "E_OPTB_ARTIFACT_DEF_UNREFERENCED", format!("target theorem `{target_theorem}` does not reference artifact def `{artifact_def_name}`"));
    let mut expected_defs = Vec::with_capacity(refs.len().saturating_add(4));
    expected_defs.push(OptionBExpectedDef { name: artifact_def_name.into(), expected: OptionBExpectedDefValue::ByteListMatchingBlake3 { is_chunked_list: artifact_chunked, expected_blake3: artifact_blake3, expected_len: artifact_len } });
    if let Some(ssa_src) = ssa_source {
        let parsed = parse_store_world_ssa_with_resolver(ssa_src, &BuiltinCalleeResolver::with_builtin_proved_kernels()).map_err(|e| werr("E_OPTB_SSA_PARSE_FAILED", format!("failed parsing --ssa source: {e:?}")))?;
        req_wc!(decode_strict_hex_32(parsed.ssa_blake3(), "parsed_ssa_blake3")? == candidate_ssa_blake3, "E_OPTB_BINDING_MISMATCH", format!("parsed --ssa BLAKE3 `{}` != `{expected_candidate_ssa_blake3}`", parsed.ssa_blake3()));
        bind_ssa_def(&dag, &refs, prog_def_name, "X86_64StoreWorldSem.StoreWorldProg", "--prog-def", target_theorem, store_world_prog_to_optb_ast(&parsed).map_err(WitnessCheckError::from_denial)?, &mut expected_defs)?;
        bind_ssa_def(&dag, &refs, entry_pre_def_name, "X86_64StoreWorldSem.StoreWorldEntryPre", "--entry-pre-def", target_theorem, store_world_entry_pre_to_optb_ast(parsed.entry_pre()).map_err(WitnessCheckError::from_denial)?, &mut expected_defs)?;
    }
    if let Some((name, expected_ast_blake3)) = spec_binding { expected_defs.push(OptionBExpectedDef { name, expected: OptionBExpectedDefValue::BehavioralSpecAstDigest { expected_ast_blake3 } }); }
    let binding = OptionBTargetBinding { spec_id: *manifest.spec_id(), contract_id: *manifest.contract_id(), abi_id: *manifest.abi_id(), candidate_ssa_blake3, artifact_blake3, theorem_name: target_theorem.into(), expected_defs };
    let witness = verify_option_b_export_with_binding(raw_ndjson, manifest_json, pubkey, resolved_sw_imports, &binding, &expected_prop, live_replay)?;
    req_wc!(!require_spec_verified, E_OPTB_SPEC_VERIFICATION_REQUIRED, "a signed statement or companion pin is not an execution proof; require a live consumer-built refinement");
    Ok(witness)
}

pub fn run_verify_option_b_export_cli(rest: &[String], tc_env: &ToolchainSearchEnv) -> Result<serde_json::Value, WitnessCheckError> {
    crate::check_flag_allowlist(rest, "verify-option-b-export", &["--ndjson", "--manifest", "--lms-pubkey-hex", "--target-theorem", "--artifact-def", "--artifact-len", "--candidate-ssa-blake3", "--artifact-blake3", "--expected-prop-merkle", "--ssa", "--prog-def", "--entry-pre-def", "--spec-def", "--spec-ast-blake3", "--lean-bin", "--timeout-ms", "--nonvacuous-theorem"], &["--live-replay", "--artifact-chunked", "--require-spec-verified"])?;
    let opt = |f: &str| cli_arg_val_checked(rest, f).map_err(|e| werr("E_USAGE", e.message));
    let req = |f: &str| opt(f)?.ok_or_else(|| werr("E_USAGE", format!("verify-option-b-export requires {f} <VALUE>")));
    let read_text = |p: &str, lbl: &str| fs::read_to_string(p).map_err(|e| werr("E_IO", format!("failed reading {lbl} `{p}`: {e}")));
    let (raw_ndjson, raw_manifest, pubkey) = (fs::read(req("--ndjson")?).map_err(|e| werr("E_IO", format!("failed reading ndjson: {e}")))?, read_text(&req("--manifest")?, "manifest")?, crate::parse_lms_pubkey_hex(&req("--lms-pubkey-hex")?)?);
    let (target_theorem, artifact_def, candidate_ssa, artifact_b3) = (req("--target-theorem")?, req("--artifact-def")?, req("--candidate-ssa-blake3")?, req("--artifact-blake3")?);
    let artifact_len = usize::try_from(parse_opt_u64_checked(rest, "--artifact-len").map_err(|e| werr("E_USAGE", e.message))?.ok_or_else(|| werr("E_USAGE", "verify-option-b-export requires --artifact-len <VALUE>"))?).map_err(|_| werr("E_USAGE", "--artifact-len exceeds usize"))?;
    let (epm, pdef, epdef, sdef, sab3) = (opt("--expected-prop-merkle")?, opt("--prog-def")?, opt("--entry-pre-def")?, opt("--spec-def")?, opt("--spec-ast-blake3")?);
    let ssa_source = opt("--ssa")?.map(|p| read_text(&p, "ssa")).transpose()?;
    let replay_cfg = cli_has_flag(rest, "--live-replay").then(|| -> Result<_, WitnessCheckError> { Ok(LiveReplayConfig { lean_bin: opt("--lean-bin")?.map(PathBuf::from).unwrap_or_else(|| resolve_default_lean_bin(tc_env)), timeout_ms: parse_opt_u64_checked(rest, "--timeout-ms").map_err(|e| werr("E_USAGE", e.message))?.unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS) }) }).transpose()?;
    let request = OptionBStandaloneRequest { raw_ndjson: &raw_ndjson, manifest_json: &raw_manifest, pubkey: &pubkey, resolved_sw_imports: &[], target_theorem: &target_theorem, artifact_def_name: &artifact_def, artifact_len, artifact_chunked: cli_has_flag(rest, "--artifact-chunked"), expected_candidate_ssa_blake3: &candidate_ssa, expected_artifact_blake3: &artifact_b3, expected_prop_merkle_blake3: epm.as_deref(), ssa_source: ssa_source.as_deref(), prog_def_name: pdef.as_deref(), entry_pre_def_name: epdef.as_deref(), spec_def_name: sdef.as_deref(), spec_ast_blake3: sab3.as_deref(), require_spec_verified: cli_has_flag(rest, "--require-spec-verified"), live_replay: replay_cfg.as_ref() };
    if let Some(name) = opt("--nonvacuous-theorem")? { serde_json::to_value(certify_store_world_export(&request, &name)?) } else { serde_json::to_value(verify_option_b_export_standalone(&request)?) }.map_err(|e| werr("E_INTERNAL", format!("JSON serialize failed: {e}")))
}
