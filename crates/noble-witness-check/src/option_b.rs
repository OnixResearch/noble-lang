#![forbid(unsafe_code)]
//! Standalone Out-of-Tree Option B NDJSON Export Checker (`verify-option-b-export`).
//!
//! Verifies an SP 800-208 LMS-signed `SpecProfileManifest` against a caller-pinned
//! `&LmsPublicKey`, checks `OptionBExportDag` against `OptionBPinnedBaseClosure::compiled_in_store_world()`
//! via `noble-pcc`, enforces exact cryptographic binding of `target_theorem_ast_blake3` and
//! `semantics_closure_blake3`, and optionally replays live across all 3 independent kernels.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::PathBuf;

use noble_pcc::cli::{cli_arg_val_checked, cli_has_flag, parse_opt_u64_checked};
use noble_pcc::pcc_elf::{resolve_default_lean_bin, LeanTrustOptions, ToolchainSearchEnv, DEFAULT_LEAN_BIN};
use noble_pcc::pqc_lms::{encode_hex, LmsPublicKey};
use noble_pcc::release::custody::{
    PinnedToolchain, DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS, RELEASE_NANODA_STACK_BYTES,
    RELEASE_TRUST_MODEL,
};
use noble_pcc::release::option_b_sandbox::{
    replay_option_b_export_triple_kernel, verify_option_b_export, OptionBExpectedDef,
    OptionBExpectedDefValue, OptionBExprAst, OptionBPinnedBaseClosure, OptionBTargetBinding,
    E_OPTB_SPEC_VERIFICATION_REQUIRED,
};
use noble_pcc::release::option_b_stmt_builder::{store_world_entry_pre_to_optb_ast, store_world_prog_to_optb_ast};
use noble_pcc::release::receipt::VerificationDepth;
use noble_pcc::release::spec_manifest::verify_spec_profile_manifest_json;
use noble_ssa_ast::{parse_store_world_ssa_with_resolver, BuiltinCalleeResolver, SwImportId};
use noble_verify_core::option_b_dag::{ExportDag, ExportDeclKind, ExportExpr, ExportLit};
use serde::Serialize;

use crate::{
    decode_strict_hex_32, werr, CertifiedExecutionBound, WitnessCheckError,
    EXPORT_DAG_UNREPLAYED_MODE, OFFLINE_FORMAT_VALIDATED_STATUS, TRIPLE_KERNEL_LIVE_REPLAYED_MODE,
};

mod certification;
pub use certification::certify_store_world_export;

const MAX_EXPORT_BYTES: usize = 128 * 1024 * 1024;
const MAX_AST_MATERIALIZE_DEPTH: usize = 512;

/// Configuration for optional live triple-kernel replay (`--live-replay`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiveReplayConfig {
    pub lean_bin: PathBuf,
    pub timeout_ms: u64,
}

impl LiveReplayConfig {
    pub fn pinned_default(timeout_ms: u64) -> Self {
        Self { lean_bin: PathBuf::from(DEFAULT_LEAN_BIN), timeout_ms }
    }
}

/// Standalone request for [`verify_option_b_export_standalone`].
#[derive(Clone, Debug)]
pub struct OptionBStandaloneRequest<'a> {
    pub raw_ndjson: &'a [u8],
    pub manifest_json: &'a str,
    pub pubkey: &'a LmsPublicKey,
    pub resolved_sw_imports: &'a [SwImportId],
    pub target_theorem: &'a str,
    pub artifact_def_name: &'a str,
    pub artifact_len: usize,
    pub artifact_chunked: bool,
    pub expected_candidate_ssa_blake3: &'a str,
    pub expected_artifact_blake3: &'a str,
    pub expected_prop_merkle_blake3: Option<&'a str>,
    pub ssa_source: Option<&'a str>,
    pub prog_def_name: Option<&'a str>,
    pub entry_pre_def_name: Option<&'a str>,
    pub spec_def_name: Option<&'a str>,
    pub spec_ast_blake3: Option<&'a str>,
    pub require_spec_verified: bool,
    pub live_replay: Option<&'a LiveReplayConfig>,
}

/// Sealed Option B export verification verdict (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedOptionBExportWitness {
    status: &'static str,
    admitted: bool,
    verified: bool,
    verification_mode: &'static str,
    verification_depth: VerificationDepth,
    live_replayed: bool,
    independent_kernel_verified: bool,
    trust_model: Option<&'static str>,
    target_theorem: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    candidate_ssa_blake3: String,
    artifact_blake3: String,
    manifest_blake3: String,
    export_blake3: String,
    base_closure_id: &'static str,
    base_closure_blake3: String,
    target_theorem_ast_blake3: String,
    export_format_version: String,
    dag_decl_count: usize,
    dag_top_level_decl_count: usize,
    axioms: Vec<String>,
    lms_leaf_index_q: u32,
    nanoda_stack_size_bytes: Option<u64>,
    nanoda_declarations_checked: Option<usize>,
    con_ron_declarations_checked: Option<usize>,
    leanchecker_paranoid_passed: Option<bool>,
    proven_execution_bound: Option<CertifiedExecutionBound>,
}

impl VerifiedOptionBExportWitness {
    pub const fn status(&self) -> &'static str { self.status }
    pub const fn admitted(&self) -> bool { self.admitted }
    pub const fn verification_mode(&self) -> &'static str { self.verification_mode }
    pub const fn verification_depth(&self) -> VerificationDepth { self.verification_depth }
    pub const fn live_replayed(&self) -> bool { self.live_replayed }
    pub const fn independent_kernel_verified(&self) -> bool { self.independent_kernel_verified }
    pub fn target_theorem(&self) -> &str { &self.target_theorem }
    pub fn export_blake3(&self) -> &str { &self.export_blake3 }
    pub fn target_theorem_ast_blake3(&self) -> &str { &self.target_theorem_ast_blake3 }
    pub fn proven_execution_bound(&self) -> Option<&CertifiedExecutionBound> { self.proven_execution_bound.as_ref() }
}

fn collect_ast_const_names(expr: &OptionBExprAst) -> BTreeSet<String> {
    let (mut out, mut stack) = (BTreeSet::new(), vec![expr]);
    while let Some(cur) = stack.pop() {
        match cur {
            OptionBExprAst::Const(name) => { out.insert(name.clone()); }
            OptionBExprAst::App(f, a) => { stack.push(f); stack.push(a); }
            OptionBExprAst::Lam { ty, body } | OptionBExprAst::ForallE { ty, body } => { stack.push(ty); stack.push(body); }
            OptionBExprAst::LetE { ty, val, body } => { stack.push(ty); stack.push(val); stack.push(body); }
            OptionBExprAst::Proj { type_name, idx: _, struct_expr } => { out.insert(type_name.clone()); stack.push(struct_expr); }
            OptionBExprAst::BVar(_) | OptionBExprAst::Sort(_) | OptionBExprAst::NatVal(_) | OptionBExprAst::StrVal(_) => {}
        }
    }
    out
}

/// Compute the canonical `noble-pcc-optb-expr/v2` BLAKE3 Merkle digest of `target_theorem`'s
/// type AST directly from raw Option B NDJSON export bytes.
pub fn compute_optb_theorem_ast_blake3_from_ndjson(
    raw_ndjson: &[u8],
    target_theorem: &str,
) -> Result<[u8; 32], WitnessCheckError> {
    let dag = ExportDag::parse_ndjson(raw_ndjson, MAX_EXPORT_BYTES)
        .map_err(|e| werr("E_OPTB_EXPORT_INVALID", format!("Option B ExportDag parse failed ({}): {}", e.code, e.message)))?;
    let thm = dag
        .get_decl_by_str(target_theorem)
        .filter(|d| d.kind == ExportDeclKind::Thm)
        .ok_or_else(|| werr("E_OPTB_THEOREM_MISSING", format!("theorem `{target_theorem}` missing from NDJSON")))?;
    dag.expr_merkle_digest(thm.type_expr)
        .map_err(|e| werr("E_OPTB_EXPORT_INVALID", format!("dangling theorem type expr ({}): {}", e.code, e.message)))
}

fn materialize_dag_ast(dag: &ExportDag, id: u64, depth: usize) -> Option<OptionBExprAst> {
    if depth > MAX_AST_MATERIALIZE_DEPTH { return None; }
    let clean = dag.strip_mdata_id(id).ok()?;
    let next_d = depth.saturating_add(1);
    match dag.get_expr(clean)? {
        ExportExpr::BVar(idx) => Some(OptionBExprAst::BVar(*idx)),
        ExportExpr::Sort(lid) => Some(OptionBExprAst::Sort(dag.level_nat_val(*lid)?)),
        ExportExpr::Const { name, us: _ } => Some(OptionBExprAst::Const(dag.names().display(*name))),
        ExportExpr::App { fn_expr, arg_expr } => Some(OptionBExprAst::app(
            materialize_dag_ast(dag, *fn_expr, next_d)?,
            materialize_dag_ast(dag, *arg_expr, next_d)?,
        )),
        ExportExpr::Lam { binder_name: _, binder_info: _, ty, body } => Some(OptionBExprAst::Lam {
            ty: Box::new(materialize_dag_ast(dag, *ty, next_d)?),
            body: Box::new(materialize_dag_ast(dag, *body, next_d)?),
        }),
        ExportExpr::ForallE { binder_name: _, binder_info: _, ty, body } => Some(OptionBExprAst::ForallE {
            ty: Box::new(materialize_dag_ast(dag, *ty, next_d)?),
            body: Box::new(materialize_dag_ast(dag, *body, next_d)?),
        }),
        ExportExpr::LetE { decl_name: _, ty, val, body, nondep: _ } => Some(OptionBExprAst::LetE {
            ty: Box::new(materialize_dag_ast(dag, *ty, next_d)?),
            val: Box::new(materialize_dag_ast(dag, *val, next_d)?),
            body: Box::new(materialize_dag_ast(dag, *body, next_d)?),
        }),
        ExportExpr::Proj { type_name, idx, struct_expr } => Some(OptionBExprAst::Proj {
            type_name: dag.names().display(*type_name),
            idx: *idx,
            struct_expr: Box::new(materialize_dag_ast(dag, *struct_expr, next_d)?),
        }),
        ExportExpr::Lit(ExportLit::NatVal(s)) => Some(OptionBExprAst::NatVal(s.clone())),
        ExportExpr::Lit(ExportLit::StrVal(s)) => Some(OptionBExprAst::StrVal(s.clone())),
        ExportExpr::MData { inner } => materialize_dag_ast(dag, *inner, next_d),
    }
}

fn dag_def_has_const_type(dag: &ExportDag, def_name: &str, type_const: &str) -> bool {
    let Some(decl) = dag.get_decl_by_str(def_name).filter(|d| d.kind == ExportDeclKind::Def) else { return false; };
    let Ok(clean) = dag.strip_mdata_id(decl.type_expr) else { return false; };
    matches!(dag.get_expr(clean), Some(ExportExpr::Const { name, us: _ }) if dag.names().matches_dotted_str(*name, type_const))
}

/// Replay a signed statement. Only `certify_store_world_export` can issue a consumer receipt.
pub fn verify_option_b_export_with_binding(
    raw_ndjson: &[u8],
    manifest_json: &str,
    pubkey: &LmsPublicKey,
    resolved_sw_imports: &[SwImportId],
    binding: &OptionBTargetBinding,
    expected_prop: &OptionBExprAst,
    live_replay: Option<&LiveReplayConfig>,
) -> Result<VerifiedOptionBExportWitness, WitnessCheckError> {
    let manifest = verify_spec_profile_manifest_json(manifest_json, pubkey, resolved_sw_imports)
        .map_err(WitnessCheckError::from_denial)?;
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    let closure_b3 = pinned_base.closure_blake3();
    let OptionBTargetBinding {
        spec_id, contract_id, abi_id, candidate_ssa_blake3, artifact_blake3,
        ref theorem_name, ref expected_defs,
    } = *binding;

    if manifest.spec_id() != &spec_id || manifest.contract_id() != &contract_id
        || manifest.abi_id() != &abi_id || manifest.semantics_closure_blake3() != &closure_b3
    {
        return Err(werr("E_RELEASE_OPTB_MANIFEST_MISMATCH", "LMS manifest identity or semantics_closure_blake3 disagrees with compiled_in_store_world() / binding"));
    }
    let prop_consts = collect_ast_const_names(expected_prop);
    let mut matched_referenced_artifact = false;
    for OptionBExpectedDef { name, expected } in expected_defs {
        if let OptionBExpectedDefValue::ByteListMatchingBlake3 { is_chunked_list: _, expected_blake3, expected_len: _ } = *expected {
            if !prop_consts.contains(name) {
                return Err(werr("E_OPTB_ARTIFACT_DEF_UNREFERENCED", format!("target theorem `{theorem_name}` type AST does not reference artifact byte-list def `{name}`")));
            }
            if expected_blake3 == artifact_blake3 { matched_referenced_artifact = true; }
        }
    }
    if !matched_referenced_artifact {
        return Err(werr("E_OPTB_MISSING_ARTIFACT_BYTE_DEF", "OptionBTargetBinding must include a referenced ByteListMatchingBlake3 expected_def matching artifact_blake3"));
    }
    let verified_export = verify_option_b_export(raw_ndjson, binding, expected_prop, &pinned_base)
        .map_err(WitnessCheckError::from_denial)?;
    if manifest.target_theorem_ast_blake3() != &verified_export.target_theorem_ast_blake3()
        || manifest.semantics_closure_blake3() != &verified_export.base_closure_blake3()
    {
        return Err(werr("E_RELEASE_OPTB_MANIFEST_MISMATCH", "LMS manifest target_theorem_ast_blake3 disagrees with exported DAG"));
    }
    let replay_verdict = match live_replay {
        Some(cfg) => {
            let LiveReplayConfig { ref lean_bin, timeout_ms } = *cfg;
            let strict_trust = LeanTrustOptions {
                expected_lean_blake3: None, expected_libleanshared_blake3: None,
                expected_lean_sha256: None, expected_libleanshared_sha256: None,
                allow_unpinned_lean: false, allow_unpinned_semantics: false,
                expected_source_closure: None, expected_olean_blake3: BTreeMap::new(),
                require_pinned_oleans: false, allow_unpinned_base_cache: false,
            };
            let toolchain = PinnedToolchain::verify(lean_bin, &strict_trust).map_err(WitnessCheckError::from_denial)?;
            let verdict = replay_option_b_export_triple_kernel(&verified_export, &toolchain, timeout_ms).map_err(WitnessCheckError::from_denial)?;
            if verdict.trust_model() != RELEASE_TRUST_MODEL || verdict.nanoda_stack_size_bytes() != RELEASE_NANODA_STACK_BYTES || !verdict.leanchecker_paranoid_passed() {
                return Err(werr("E_OPTB_REPLAY_POLICY", "triple-kernel replay verdict violated pinned policy"));
            }
            Some(verdict)
        }
        None => None,
    };

    let (status, verification_mode, live_replayed, trust_model, nan_stack, nan_decls, con_decls, par_ok) = match replay_verdict {
        Some(v) => ("statement_replayed", TRIPLE_KERNEL_LIVE_REPLAYED_MODE, true, Some(v.trust_model()), Some(v.nanoda_stack_size_bytes()), Some(v.nanoda_declarations_checked()), Some(v.con_ron_declarations_checked()), Some(v.leanchecker_paranoid_passed())),
        None => (OFFLINE_FORMAT_VALIDATED_STATUS, EXPORT_DAG_UNREPLAYED_MODE, false, None, None, None, None, None),
    };
    Ok(VerifiedOptionBExportWitness {
        status, admitted: false, verified: false, verification_mode,
        verification_depth: verified_export.verification_depth(), live_replayed,
        independent_kernel_verified: live_replayed, trust_model,
        target_theorem: theorem_name.clone(), spec_id: encode_hex(&spec_id),
        contract_id: encode_hex(&contract_id), abi_id: encode_hex(&abi_id),
        candidate_ssa_blake3: encode_hex(&candidate_ssa_blake3),
        artifact_blake3: encode_hex(&artifact_blake3),
        manifest_blake3: manifest.manifest_blake3_hex().to_string(),
        export_blake3: encode_hex(&verified_export.export_blake3()),
        base_closure_id: pinned_base.closure_id(),
        base_closure_blake3: encode_hex(&verified_export.base_closure_blake3()),
        target_theorem_ast_blake3: encode_hex(&verified_export.target_theorem_ast_blake3()),
        export_format_version: verified_export.format_version().to_string(),
        dag_decl_count: verified_export.dag_decl_count(),
        dag_top_level_decl_count: verified_export.dag_top_level_decl_count(),
        axioms: verified_export.axioms().to_vec(),
        lms_leaf_index_q: manifest.lms_signature().leaf_index_q(),
        nanoda_stack_size_bytes: nan_stack, nanoda_declarations_checked: nan_decls,
        con_ron_declarations_checked: con_decls, leanchecker_paranoid_passed: par_ok,
        proven_execution_bound: None,
    })
}

fn bind_ssa_def(
    dag: &ExportDag,
    referenced_consts: &BTreeSet<String>,
    explicit_name: Option<&str>,
    type_const: &str,
    flag_label: &str,
    target_theorem: &str,
    ast: OptionBExprAst,
    expected_defs: &mut Vec<OptionBExpectedDef>,
) -> Result<(), WitnessCheckError> {
    if let Some(name) = explicit_name {
        if !referenced_consts.contains(name) {
            return Err(werr("E_OPTB_BINDING_MISMATCH", format!("target theorem `{target_theorem}` does not reference consumer-pinned {flag_label} `{name}`")));
        }
        expected_defs.push(OptionBExpectedDef { name: name.to_string(), expected: OptionBExpectedDefValue::ExactDefValueAst(ast) });
        return Ok(());
    }
    let mut matches = 0usize;
    for cname in referenced_consts {
        if dag_def_has_const_type(dag, cname, type_const) {
            expected_defs.push(OptionBExpectedDef { name: cname.clone(), expected: OptionBExpectedDefValue::ExactDefValueAst(ast.clone()) });
            matches = matches.saturating_add(1);
        }
    }
    if matches == 0 {
        return Err(werr("E_OPTB_BINDING_MISMATCH", format!("--ssa supplied but `{target_theorem}` references zero `{type_const}` defs")));
    }
    Ok(())
}

/// Standalone CLI/library entrypoint verifying an Option B NDJSON export via LMS manifest +
/// `OptionBPinnedBaseClosure::compiled_in_store_world()` + explicit consumer-pinned expectations.
pub fn verify_option_b_export_standalone(
    req: &OptionBStandaloneRequest<'_>,
) -> Result<VerifiedOptionBExportWitness, WitnessCheckError> {
    let OptionBStandaloneRequest {
        raw_ndjson, manifest_json, pubkey, resolved_sw_imports, target_theorem,
        artifact_def_name, artifact_len, artifact_chunked, expected_candidate_ssa_blake3,
        expected_artifact_blake3, expected_prop_merkle_blake3, ssa_source, prog_def_name,
        entry_pre_def_name, spec_def_name, spec_ast_blake3, require_spec_verified, live_replay,
    } = *req;

    let manifest = verify_spec_profile_manifest_json(manifest_json, pubkey, resolved_sw_imports)
        .map_err(WitnessCheckError::from_denial)?;
    let pinned_base = OptionBPinnedBaseClosure::compiled_in_store_world();
    if manifest.semantics_closure_blake3() != &pinned_base.closure_blake3() {
        return Err(werr("E_RELEASE_OPTB_MANIFEST_MISMATCH", "manifest semantics_closure_blake3 disagrees with compiled_in_store_world()"));
    }
    if target_theorem.trim().is_empty() || artifact_def_name.trim().is_empty() {
        return Err(werr("E_OPTB_BINDING_MISMATCH", "target_theorem and artifact_def_name must be non-empty"));
    }
    let candidate_ssa_blake3 = decode_strict_hex_32(expected_candidate_ssa_blake3, "candidate_ssa_blake3")?;
    let artifact_blake3 = decode_strict_hex_32(expected_artifact_blake3, "artifact_blake3")?;
    if let Some(hex) = expected_prop_merkle_blake3 {
        if &decode_strict_hex_32(hex, "expected_prop_merkle")? != manifest.target_theorem_ast_blake3() {
            return Err(werr("E_RELEASE_OPTB_MANIFEST_MISMATCH", "expected_prop_merkle disagrees with manifest target_theorem_ast_blake3"));
        }
    }
    if (prog_def_name.is_some() || entry_pre_def_name.is_some()) && ssa_source.is_none() {
        return Err(werr("E_OPTB_BINDING_MISMATCH", "--prog-def and --entry-pre-def require --ssa <FILE.nssa>"));
    }
    let spec_binding = match (spec_def_name, spec_ast_blake3) {
        (Some(name), Some(hex)) => {
            if name.trim().is_empty() { return Err(werr("E_OPTB_BINDING_MISMATCH", "--spec-def must be non-empty")); }
            Some((name.to_string(), decode_strict_hex_32(hex, "spec_ast_blake3")?))
        }
        (Some(_), None) | (None, Some(_)) => return Err(werr("E_OPTB_BINDING_MISMATCH", "--spec-def and --spec-ast-blake3 must be supplied together")),
        (None, None) => None,
    };
    if raw_ndjson.is_empty() {
        return Err(werr("E_OPTB_EXPORT_INVALID", "Option B export NDJSON is empty"));
    }

    let dag = ExportDag::parse_ndjson(raw_ndjson, MAX_EXPORT_BYTES)
        .map_err(|e| werr("E_OPTB_EXPORT_INVALID", format!("Option B ExportDag parse failed ({}): {}", e.code, e.message)))?;
    let thm = dag.get_decl_by_str(target_theorem).filter(|d| d.kind == ExportDeclKind::Thm)
        .ok_or_else(|| werr("E_OPTB_THEOREM_MISSING", format!("target theorem `{target_theorem}` missing from Option B export NDJSON")))?;
    let expected_prop = materialize_dag_ast(&dag, thm.type_expr, 0)
        .ok_or_else(|| werr("E_OPTB_EXPORT_INVALID", format!("failed to materialize type AST for `{target_theorem}`")))?;
    let referenced_consts = collect_ast_const_names(&expected_prop);
    if !referenced_consts.contains(artifact_def_name) {
        return Err(werr("E_OPTB_ARTIFACT_DEF_UNREFERENCED", format!("target theorem `{target_theorem}` does not reference artifact def `{artifact_def_name}`")));
    }

    let mut expected_defs = Vec::with_capacity(referenced_consts.len().saturating_add(4));
    expected_defs.push(OptionBExpectedDef {
        name: artifact_def_name.to_string(),
        expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
            is_chunked_list: artifact_chunked, expected_blake3: artifact_blake3, expected_len: artifact_len,
        },
    });
    if let Some(ssa_src) = ssa_source {
        let parsed = parse_store_world_ssa_with_resolver(ssa_src, &BuiltinCalleeResolver::with_builtin_proved_kernels())
            .map_err(|e| werr("E_OPTB_SSA_PARSE_FAILED", format!("failed parsing --ssa source: {e:?}")))?;
        if decode_strict_hex_32(parsed.ssa_blake3(), "parsed_ssa_blake3")? != candidate_ssa_blake3 {
            return Err(werr("E_OPTB_BINDING_MISMATCH", format!("parsed --ssa BLAKE3 `{}` != `{expected_candidate_ssa_blake3}`", parsed.ssa_blake3())));
        }
        let prog_ast = store_world_prog_to_optb_ast(&parsed).map_err(WitnessCheckError::from_denial)?;
        let entry_pre_ast = store_world_entry_pre_to_optb_ast(parsed.entry_pre()).map_err(WitnessCheckError::from_denial)?;
        bind_ssa_def(&dag, &referenced_consts, prog_def_name, "X86_64StoreWorldSem.StoreWorldProg", "--prog-def", target_theorem, prog_ast, &mut expected_defs)?;
        bind_ssa_def(&dag, &referenced_consts, entry_pre_def_name, "X86_64StoreWorldSem.StoreWorldEntryPre", "--entry-pre-def", target_theorem, entry_pre_ast, &mut expected_defs)?;
    }
    if let Some((spec_name, expected_ast_blake3)) = spec_binding {
        expected_defs.push(OptionBExpectedDef {
            name: spec_name, expected: OptionBExpectedDefValue::BehavioralSpecAstDigest { expected_ast_blake3 },
        });
    }

    let binding = OptionBTargetBinding {
        spec_id: *manifest.spec_id(), contract_id: *manifest.contract_id(), abi_id: *manifest.abi_id(),
        candidate_ssa_blake3, artifact_blake3, theorem_name: target_theorem.to_string(), expected_defs,
    };
    let witness = verify_option_b_export_with_binding(raw_ndjson, manifest_json, pubkey, resolved_sw_imports, &binding, &expected_prop, live_replay)?;
    if require_spec_verified {
        return Err(werr(E_OPTB_SPEC_VERIFICATION_REQUIRED, "a signed statement or companion pin is not an execution proof; require a live consumer-built refinement"));
    }
    Ok(witness)
}

/// CLI entrypoint for `noble-witness-check verify-option-b-export`.
pub fn run_verify_option_b_export_cli(
    rest: &[String],
    tc_env: &ToolchainSearchEnv,
) -> Result<serde_json::Value, WitnessCheckError> {
    let value_flags = [
        "--ndjson", "--manifest", "--lms-pubkey-hex", "--target-theorem", "--artifact-def",
        "--artifact-len", "--candidate-ssa-blake3", "--artifact-blake3", "--expected-prop-merkle",
        "--ssa", "--prog-def", "--entry-pre-def", "--spec-def", "--spec-ast-blake3",
        "--lean-bin", "--timeout-ms", "--nonvacuous-theorem",
    ];
    let bool_flags = ["--live-replay", "--artifact-chunked", "--require-spec-verified"];
    crate::check_flag_allowlist(rest, "verify-option-b-export", &value_flags, &bool_flags)?;
    let opt = |f: &str| cli_arg_val_checked(rest, f).map_err(|e| werr("E_USAGE", e.message));
    let req = |f: &str| opt(f)?.ok_or_else(|| werr("E_USAGE", format!("verify-option-b-export requires {f} <VALUE>")));
    let read_text = |p: &str, lbl: &str| fs::read_to_string(p).map_err(|e| werr("E_IO", format!("failed reading {lbl} `{p}`: {e}")));
    let raw_ndjson = fs::read(req("--ndjson")?).map_err(|e| werr("E_IO", format!("failed reading ndjson: {e}")))?;
    let raw_manifest = read_text(&req("--manifest")?, "manifest")?;
    let pubkey = crate::parse_lms_pubkey_hex(&req("--lms-pubkey-hex")?)?;
    let (target_theorem, artifact_def) = (req("--target-theorem")?, req("--artifact-def")?);
    let artifact_len_u64 = parse_opt_u64_checked(rest, "--artifact-len").map_err(|e| werr("E_USAGE", e.message))?
        .ok_or_else(|| werr("E_USAGE", "verify-option-b-export requires --artifact-len <VALUE>"))?;
    let artifact_len = usize::try_from(artifact_len_u64).map_err(|_| werr("E_USAGE", "--artifact-len exceeds usize"))?;
    let (candidate_ssa, artifact_b3) = (req("--candidate-ssa-blake3")?, req("--artifact-blake3")?);
    let expected_prop_merkle = opt("--expected-prop-merkle")?;
    let ssa_source = match opt("--ssa")? { Some(p) => Some(read_text(&p, "ssa")?), None => None };
    let (prog_def, entry_pre_def, spec_def, spec_ast_b3) = (opt("--prog-def")?, opt("--entry-pre-def")?, opt("--spec-def")?, opt("--spec-ast-blake3")?);
    let lean_bin = opt("--lean-bin")?.map(PathBuf::from).unwrap_or_else(|| resolve_default_lean_bin(tc_env));
    let timeout_ms = parse_opt_u64_checked(rest, "--timeout-ms").map_err(|e| werr("E_USAGE", e.message))?.unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS);
    let replay_cfg = cli_has_flag(rest, "--live-replay").then_some(LiveReplayConfig { lean_bin, timeout_ms });
    let request = OptionBStandaloneRequest {
        raw_ndjson: &raw_ndjson, manifest_json: &raw_manifest, pubkey: &pubkey, resolved_sw_imports: &[],
        target_theorem: &target_theorem, artifact_def_name: &artifact_def, artifact_len,
        artifact_chunked: cli_has_flag(rest, "--artifact-chunked"),
        expected_candidate_ssa_blake3: &candidate_ssa, expected_artifact_blake3: &artifact_b3,
        expected_prop_merkle_blake3: expected_prop_merkle.as_deref(), ssa_source: ssa_source.as_deref(),
        prog_def_name: prog_def.as_deref(), entry_pre_def_name: entry_pre_def.as_deref(),
        spec_def_name: spec_def.as_deref(), spec_ast_blake3: spec_ast_b3.as_deref(),
        require_spec_verified: cli_has_flag(rest, "--require-spec-verified"),
        live_replay: replay_cfg.as_ref(),
    };
    if let Some(name) = opt("--nonvacuous-theorem")? {
        serde_json::to_value(certify_store_world_export(&request, &name)?)
    } else {
        serde_json::to_value(verify_option_b_export_standalone(&request)?)
    }
    .map_err(|e| werr("E_INTERNAL", format!("JSON serialize failed: {e}")))
}
