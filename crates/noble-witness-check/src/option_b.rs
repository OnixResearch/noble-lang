use crate::{
    cli_opt, cli_read_bytes, cli_req, cli_timeout_ms, dec32, parse_lms_pubkey_hex, read_text,
    req_wc, uerr, wc_getters, werr, CertifiedExecutionBound, WRes, WitnessCheckError,
    EXPORT_DAG_UNREPLAYED_MODE, OFFLINE_FORMAT_VALIDATED_STATUS, TRIPLE_KERNEL_LIVE_REPLAYED_MODE,
};
use noble_pcc::{
    cli::{cli_has_flag, parse_opt_u64_checked},
    pcc_elf::{resolve_default_lean_bin, LeanTrustOptions, ToolchainSearchEnv},
    pqc_lms::{encode_hex, LmsPublicKey},
    release::{
        custody::{PinnedToolchain, RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL},
        option_b_sandbox::{
            optb_all_consts, replay_option_b_export_triple_kernel, verify_option_b_export,
            OptionBExpectedDef, OptionBExpectedDefValue, OptionBExprAst, OptionBPinnedBaseClosure,
            OptionBTargetBinding, E_OPTB_SPEC_VERIFICATION_REQUIRED,
        },
        option_b_stmt_builder::{store_world_entry_pre_to_optb_ast, store_world_prog_to_optb_ast},
        receipt::VerificationDepth,
        spec_manifest::{verify_spec_profile_manifest_json, VerifiedSpecProfileManifest},
    },
};
use noble_ssa_ast::{
    parse_store_world_ssa_with_resolver, BuiltinCalleeResolver, StoreWorldSsaProgram, SwImportId,
};
use noble_verify_core::option_b_dag::{ExportDag, ExportDeclKind, ExportExpr, ExportLit};
use std::{collections::BTreeSet, path::PathBuf};
mod certification;
pub use certification::certify_store_world_export;
const MAX_EXPORT_BYTES: usize = 128 << 20;
const BM: &str = "E_OPTB_BINDING_MISMATCH";
const MM: &str = "E_RELEASE_OPTB_MANIFEST_MISMATCH";
const EI: &str = "E_OPTB_EXPORT_INVALID";
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiveReplayConfig {
    pub lean_bin: PathBuf,
    pub timeout_ms: u64,
}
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
#[doc = "```compile_fail,E0451\nuse noble_witness_check::{VerifiedOptionBExportWitness, WitnessVerificationDepth}; fn forge() -> VerifiedOptionBExportWitness { VerifiedOptionBExportWitness { status: \"\", admitted: false, verified: false, verification_mode: \"\", verification_depth: WitnessVerificationDepth::SpecVerified, live_replayed: false, independent_kernel_verified: false, trust_model: None, target_theorem: String::new(), spec_id: String::new(), contract_id: String::new(), abi_id: String::new(), candidate_ssa_blake3: String::new(), artifact_blake3: String::new(), manifest_blake3: String::new(), export_blake3: String::new(), base_closure_id: \"\", base_closure_blake3: String::new(), target_theorem_ast_blake3: String::new(), export_format_version: String::new(), dag_decl_count: 0, dag_top_level_decl_count: 0, axioms: Vec::new(), lms_leaf_index_q: 0, nanoda_stack_size_bytes: None, nanoda_declarations_checked: None, con_ron_declarations_checked: None, leanchecker_paranoid_passed: None, proven_execution_bound: None } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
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
    wc_getters!(
        copy [status, verification_mode]: &'static str;
        copy [admitted, live_replayed, independent_kernel_verified]: bool;
        copy [verification_depth]: VerificationDepth;
        str [target_theorem, export_blake3, target_theorem_ast_blake3];
        opt_ref [proven_execution_bound: CertifiedExecutionBound];
    );
}
pub(super) fn parse_ssa_checked(src: &str, exp_hex: &str) -> WRes<StoreWorldSsaProgram> {
    let parsed = parse_store_world_ssa_with_resolver(
        src,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .map_err(|e| werr("E_OPTB_SSA_PARSE_FAILED", format!("parse --ssa: {e:?}")))?;
    req_wc!(
        parsed.ssa_blake3() == exp_hex,
        BM,
        "parsed --ssa BLAKE3 mismatch"
    );
    Ok(parsed)
}
pub(super) fn verify_manifest_and_artifact(
    req: &OptionBStandaloneRequest<'_>,
) -> WRes<(VerifiedSpecProfileManifest, [u8; 32])> {
    let m =
        verify_spec_profile_manifest_json(req.manifest_json, req.pubkey, req.resolved_sw_imports)?;
    let art = dec32!(req.expected_artifact_blake3, "artifact_blake3");
    if let Some(hex) = req.expected_prop_merkle_blake3 {
        req_wc!(
            &dec32!(hex, "expected_prop_merkle") == m.target_theorem_ast_blake3(),
            MM,
            "expected_prop_merkle mismatch"
        );
    }
    Ok((m, art))
}
fn collect_consts(expr: &OptionBExprAst) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    optb_all_consts(expr, |n| {
        out.insert(n.to_owned());
        true
    });
    out
}
fn parse_thm_dag(raw: &[u8], thm: &str) -> WRes<(ExportDag, u64)> {
    let dag = ExportDag::parse_ndjson(raw, MAX_EXPORT_BYTES)
        .map_err(|e| werr(EI, format!("ExportDag: {e}")))?;
    let ty = dag
        .get_decl_by_str(thm)
        .filter(|d| d.kind == ExportDeclKind::Thm)
        .ok_or_else(|| werr("E_OPTB_THEOREM_MISSING", format!("theorem `{thm}` missing")))?
        .type_expr;
    Ok((dag, ty))
}
pub fn compute_optb_theorem_ast_blake3_from_ndjson(
    raw_ndjson: &[u8],
    target_theorem: &str,
) -> Result<[u8; 32], WitnessCheckError> {
    let (dag, ty) = parse_thm_dag(raw_ndjson, target_theorem)?;
    dag.expr_merkle_digest(ty)
        .map_err(|e| werr(EI, format!("theorem type: {e}")))
}
fn materialize_dag_ast(dag: &ExportDag, id: u64, depth: usize) -> Option<OptionBExprAst> {
    use {ExportExpr as E, OptionBExprAst as A};
    if depth > 512 {
        return None;
    }
    let b = |x: u64| materialize_dag_ast(dag, x, depth + 1).map(Box::new);
    match dag.get_expr(dag.strip_mdata_id(id).ok()?)? {
        E::BVar(i) => Some(A::BVar(*i)),
        E::Sort(l) => Some(A::Sort(dag.level_nat_val(*l)?)),
        E::Const { name, us: _ } => Some(A::Const(dag.names().display(*name))),
        E::App { fn_expr, arg_expr } => Some(A::App(b(*fn_expr)?, b(*arg_expr)?)),
        E::Lam {
            binder_name: _,
            binder_info: _,
            ty,
            body,
        } => Some(A::Lam {
            ty: b(*ty)?,
            body: b(*body)?,
        }),
        E::ForallE {
            binder_name: _,
            binder_info: _,
            ty,
            body,
        } => Some(A::ForallE {
            ty: b(*ty)?,
            body: b(*body)?,
        }),
        E::LetE {
            decl_name: _,
            ty,
            val,
            body,
            nondep: _,
        } => Some(A::LetE {
            ty: b(*ty)?,
            val: b(*val)?,
            body: b(*body)?,
        }),
        E::Proj {
            type_name,
            idx,
            struct_expr,
        } => Some(A::Proj {
            type_name: dag.names().display(*type_name),
            idx: *idx,
            struct_expr: b(*struct_expr)?,
        }),
        E::Lit(ExportLit::NatVal(s)) => Some(A::NatVal(s.clone())),
        E::Lit(ExportLit::StrVal(s)) => Some(A::StrVal(s.clone())),
        E::MData { inner } => materialize_dag_ast(dag, *inner, depth + 1),
    }
}
fn verify_optb_with_manifest(
    raw_ndjson: &[u8],
    m: &VerifiedSpecProfileManifest,
    base: &OptionBPinnedBaseClosure,
    binding: &OptionBTargetBinding,
    expected_prop: &OptionBExprAst,
    prop_consts: &BTreeSet<String>,
    live_replay: Option<&LiveReplayConfig>,
) -> WRes<VerifiedOptionBExportWitness> {
    let OptionBTargetBinding {
        spec_id,
        contract_id,
        abi_id,
        candidate_ssa_blake3,
        artifact_blake3,
        ref theorem_name,
        ref expected_defs,
    } = *binding;
    req_wc!(
        m.spec_id() == &spec_id
            && m.contract_id() == &contract_id
            && m.abi_id() == &abi_id
            && m.semantics_closure_blake3() == &base.closure_blake3(),
        MM,
        "LMS manifest disagrees with binding/closure"
    );
    let mut matched_art = false;
    for OptionBExpectedDef { name, expected } in expected_defs {
        if let OptionBExpectedDefValue::ByteListMatchingBlake3 {
            is_chunked_list: _,
            expected_blake3,
            expected_len: _,
        } = *expected
        {
            req_wc!(
                prop_consts.contains(name),
                "E_OPTB_ARTIFACT_DEF_UNREFERENCED",
                format!("`{theorem_name}` does not reference `{name}`")
            );
            matched_art |= expected_blake3 == artifact_blake3;
        }
    }
    req_wc!(
        matched_art,
        "E_OPTB_MISSING_ARTIFACT_BYTE_DEF",
        "missing ByteListMatchingBlake3 expected_def"
    );
    let ve = verify_option_b_export(raw_ndjson, binding, expected_prop, base)?;
    req_wc!(
        m.target_theorem_ast_blake3() == &ve.target_theorem_ast_blake3()
            && m.semantics_closure_blake3() == &ve.base_closure_blake3(),
        MM,
        "manifest target_theorem_ast disagrees with DAG"
    );
    let rep = live_replay
        .map(|cfg| -> WRes<_> {
            let v = replay_option_b_export_triple_kernel(
                &ve,
                &PinnedToolchain::verify(&cfg.lean_bin, &LeanTrustOptions::default())?,
                cfg.timeout_ms,
            )?;
            req_wc!(
                v.trust_model() == RELEASE_TRUST_MODEL
                    && v.nanoda_stack_size_bytes() == RELEASE_NANODA_STACK_BYTES
                    && v.leanchecker_paranoid_passed(),
                "E_OPTB_REPLAY_POLICY",
                "replay violated pinned policy"
            );
            Ok(v)
        })
        .transpose()?;
    let (r, lr) = (rep.as_ref(), rep.is_some());
    let [sp, ct, ab, cs, ar, ex, bc, th] = [
        spec_id,
        contract_id,
        abi_id,
        candidate_ssa_blake3,
        artifact_blake3,
        ve.export_blake3(),
        ve.base_closure_blake3(),
        ve.target_theorem_ast_blake3(),
    ]
    .map(|h| encode_hex(&h));
    Ok(VerifiedOptionBExportWitness {
        status: if lr {
            "statement_replayed"
        } else {
            OFFLINE_FORMAT_VALIDATED_STATUS
        },
        admitted: false,
        verified: false,
        verification_mode: if lr {
            TRIPLE_KERNEL_LIVE_REPLAYED_MODE
        } else {
            EXPORT_DAG_UNREPLAYED_MODE
        },
        verification_depth: ve.verification_depth(),
        live_replayed: lr,
        independent_kernel_verified: lr,
        trust_model: r.map(|v| v.trust_model()),
        target_theorem: theorem_name.clone(),
        spec_id: sp,
        contract_id: ct,
        abi_id: ab,
        candidate_ssa_blake3: cs,
        artifact_blake3: ar,
        manifest_blake3: m.manifest_blake3_hex().into(),
        export_blake3: ex,
        base_closure_id: base.closure_id(),
        base_closure_blake3: bc,
        target_theorem_ast_blake3: th,
        export_format_version: ve.format_version().into(),
        dag_decl_count: ve.dag_decl_count(),
        dag_top_level_decl_count: ve.dag_top_level_decl_count(),
        axioms: ve.axioms().to_vec(),
        lms_leaf_index_q: m.lms_signature().leaf_index_q(),
        nanoda_stack_size_bytes: r.map(|v| v.nanoda_stack_size_bytes()),
        nanoda_declarations_checked: r.map(|v| v.nanoda_declarations_checked()),
        con_ron_declarations_checked: r.map(|v| v.con_ron_declarations_checked()),
        leanchecker_paranoid_passed: r.map(|v| v.leanchecker_paranoid_passed()),
        proven_execution_bound: None,
    })
}
pub fn verify_option_b_export_with_binding(
    raw_ndjson: &[u8],
    manifest_json: &str,
    pubkey: &LmsPublicKey,
    resolved_sw_imports: &[SwImportId],
    binding: &OptionBTargetBinding,
    expected_prop: &OptionBExprAst,
    live_replay: Option<&LiveReplayConfig>,
) -> Result<VerifiedOptionBExportWitness, WitnessCheckError> {
    verify_optb_with_manifest(
        raw_ndjson,
        &verify_spec_profile_manifest_json(manifest_json, pubkey, resolved_sw_imports)?,
        &OptionBPinnedBaseClosure::compiled_in_store_world(),
        binding,
        expected_prop,
        &collect_consts(expected_prop),
        live_replay,
    )
}
fn bind_ssa_def(
    dag: &ExportDag,
    refs: &BTreeSet<String>,
    explicit: Option<&str>,
    type_const: &str,
    thm: &str,
    ast: OptionBExprAst,
    defs: &mut Vec<OptionBExpectedDef>,
) -> WRes {
    if let Some(name) = explicit {
        req_wc!(
            refs.contains(name),
            BM,
            format!("`{thm}` does not reference `{name}`")
        );
        defs.push(OptionBExpectedDef {
            name: name.into(),
            expected: OptionBExpectedDefValue::ExactDefValueAst(ast),
        });
        return Ok(());
    }
    let before = defs.len();
    for cn in refs.iter().filter(|cn| {
        dag.get_decl_by_str(cn)
            .filter(|d| d.kind == ExportDeclKind::Def)
            .and_then(|d| dag.strip_mdata_id(d.type_expr).ok())
            .is_some_and(|c| {
                matches!(
                    dag.get_expr(c),
                    Some(ExportExpr::Const { name, us: _ })
                        if dag.names().matches_dotted_str(*name, type_const)
                )
            })
    }) {
        defs.push(OptionBExpectedDef {
            name: cn.clone(),
            expected: OptionBExpectedDefValue::ExactDefValueAst(ast.clone()),
        });
    }
    req_wc!(
        defs.len() > before,
        BM,
        format!("`{thm}` references zero `{type_const}` defs")
    );
    Ok(())
}
pub fn verify_option_b_export_standalone(
    req: &OptionBStandaloneRequest<'_>,
) -> Result<VerifiedOptionBExportWitness, WitnessCheckError> {
    let OptionBStandaloneRequest {
        raw_ndjson,
        manifest_json: _,
        pubkey: _,
        resolved_sw_imports: _,
        target_theorem,
        artifact_def_name,
        artifact_len,
        artifact_chunked,
        expected_candidate_ssa_blake3,
        expected_artifact_blake3: _,
        expected_prop_merkle_blake3: _,
        ssa_source,
        prog_def_name,
        entry_pre_def_name,
        spec_def_name,
        spec_ast_blake3,
        require_spec_verified,
        live_replay,
    } = *req;
    let ((manifest, artifact_blake3), pinned_base) = (
        verify_manifest_and_artifact(req)?,
        OptionBPinnedBaseClosure::compiled_in_store_world(),
    );
    req_wc!(
        manifest.semantics_closure_blake3() == &pinned_base.closure_blake3(),
        MM,
        "manifest closure mismatch"
    );
    req_wc!(
        !target_theorem.trim().is_empty()
            && !artifact_def_name.trim().is_empty()
            && !((prog_def_name.is_some() || entry_pre_def_name.is_some()) && ssa_source.is_none()),
        BM,
        "bad binding flags"
    );
    let candidate_ssa_blake3 = dec32!(expected_candidate_ssa_blake3, "candidate_ssa_blake3");
    let spec_binding = match (spec_def_name, spec_ast_blake3) {
        (Some(n), Some(h)) => {
            req_wc!(!n.trim().is_empty(), BM, "--spec-def empty");
            Some((n.to_string(), dec32!(h, "spec_ast_blake3")))
        }
        (None, None) => None,
        _ => return Err(werr(BM, "--spec-def and --spec-ast-blake3 must be paired")),
    };
    req_wc!(!raw_ndjson.is_empty(), EI, "export NDJSON empty");
    let (dag, ty) = parse_thm_dag(raw_ndjson, target_theorem)?;
    let expected_prop = materialize_dag_ast(&dag, ty, 0)
        .ok_or_else(|| werr(EI, format!("materialize `{target_theorem}` failed")))?;
    let refs = collect_consts(&expected_prop);
    let mut expected_defs = vec![OptionBExpectedDef {
        name: artifact_def_name.into(),
        expected: OptionBExpectedDefValue::ByteListMatchingBlake3 {
            is_chunked_list: artifact_chunked,
            expected_blake3: artifact_blake3,
            expected_len: artifact_len,
        },
    }];
    if let Some(ssa_src) = ssa_source {
        let parsed = parse_ssa_checked(ssa_src, expected_candidate_ssa_blake3)?;
        for (nm, tc, ast) in [
            (
                prog_def_name,
                "X86_64StoreWorldSem.StoreWorldProg",
                store_world_prog_to_optb_ast(&parsed)?,
            ),
            (
                entry_pre_def_name,
                "X86_64StoreWorldSem.StoreWorldEntryPre",
                store_world_entry_pre_to_optb_ast(parsed.entry_pre())?,
            ),
        ] {
            bind_ssa_def(&dag, &refs, nm, tc, target_theorem, ast, &mut expected_defs)?;
        }
    }
    if let Some((name, expected_ast_blake3)) = spec_binding {
        expected_defs.push(OptionBExpectedDef {
            name,
            expected: OptionBExpectedDefValue::BehavioralSpecAstDigest {
                expected_ast_blake3,
            },
        });
    }
    let witness = verify_optb_with_manifest(
        raw_ndjson,
        &manifest,
        &pinned_base,
        &OptionBTargetBinding {
            spec_id: *manifest.spec_id(),
            contract_id: *manifest.contract_id(),
            abi_id: *manifest.abi_id(),
            candidate_ssa_blake3,
            artifact_blake3,
            theorem_name: target_theorem.into(),
            expected_defs,
        },
        &expected_prop,
        &refs,
        live_replay,
    )?;
    req_wc!(
        !require_spec_verified,
        E_OPTB_SPEC_VERIFICATION_REQUIRED,
        "signed statement is not an execution proof"
    );
    Ok(witness)
}
pub fn run_verify_option_b_export_cli(
    rest: &[String],
    tc_env: &ToolchainSearchEnv,
) -> Result<serde_json::Value, WitnessCheckError> {
    let cmd = "verify-option-b-export";
    crate::check_flag_allowlist(
        rest,
        cmd,
        &[
            "--ndjson",
            "--manifest",
            "--lms-pubkey-hex",
            "--target-theorem",
            "--artifact-def",
            "--artifact-len",
            "--candidate-ssa-blake3",
            "--artifact-blake3",
            "--expected-prop-merkle",
            "--ssa",
            "--prog-def",
            "--entry-pre-def",
            "--spec-def",
            "--spec-ast-blake3",
            "--lean-bin",
            "--timeout-ms",
            "--nonvacuous-theorem",
        ],
        &[
            "--live-replay",
            "--artifact-chunked",
            "--require-spec-verified",
        ],
    )?;
    let (req, opt, has) = (
        |f| cli_req(rest, cmd, f),
        |f| cli_opt(rest, f),
        |f| cli_has_flag(rest, f),
    );
    let raw_ndjson = cli_read_bytes(rest, cmd, "--ndjson", "ndjson")?;
    let raw_manifest = read_text(&req("--manifest")?, "manifest")?;
    let pubkey = parse_lms_pubkey_hex(&req("--lms-pubkey-hex")?)?;
    let artifact_len = usize::try_from(
        parse_opt_u64_checked(rest, "--artifact-len")
            .map_err(uerr)?
            .ok_or_else(|| werr("E_USAGE", "requires --artifact-len"))?,
    )
    .map_err(|_| werr("E_USAGE", "--artifact-len overflow"))?;
    let (epm, pdef, epdef, sdef, sab3, ssa_source) = (
        opt("--expected-prop-merkle")?,
        opt("--prog-def")?,
        opt("--entry-pre-def")?,
        opt("--spec-def")?,
        opt("--spec-ast-blake3")?,
        opt("--ssa")?.map(|p| read_text(&p, "ssa")).transpose()?,
    );
    let replay_cfg = has("--live-replay")
        .then(|| -> WRes<_> {
            Ok(LiveReplayConfig {
                lean_bin: opt("--lean-bin")?
                    .map(PathBuf::from)
                    .unwrap_or_else(|| resolve_default_lean_bin(tc_env)),
                timeout_ms: cli_timeout_ms(rest)?,
            })
        })
        .transpose()?;
    let request = OptionBStandaloneRequest {
        raw_ndjson: &raw_ndjson,
        manifest_json: &raw_manifest,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: &req("--target-theorem")?,
        artifact_def_name: &req("--artifact-def")?,
        artifact_len,
        artifact_chunked: has("--artifact-chunked"),
        expected_candidate_ssa_blake3: &req("--candidate-ssa-blake3")?,
        expected_artifact_blake3: &req("--artifact-blake3")?,
        expected_prop_merkle_blake3: epm.as_deref(),
        ssa_source: ssa_source.as_deref(),
        prog_def_name: pdef.as_deref(),
        entry_pre_def_name: epdef.as_deref(),
        spec_def_name: sdef.as_deref(),
        spec_ast_blake3: sab3.as_deref(),
        require_spec_verified: has("--require-spec-verified"),
        live_replay: replay_cfg.as_ref(),
    };
    if let Some(name) = opt("--nonvacuous-theorem")? {
        serde_json::to_value(certify_store_world_export(&request, &name)?)
    } else {
        serde_json::to_value(verify_option_b_export_standalone(&request)?)
    }
    .map_err(|e| werr("E_INTERNAL", format!("JSON: {e}")))
}
