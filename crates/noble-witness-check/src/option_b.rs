use crate::{
    cli_opt, cli_req, decode_strict_hex_32, read_text, req_wc, wc_getters, werr,
    CertifiedExecutionBound, WitnessCheckError, EXPORT_DAG_UNREPLAYED_MODE,
    OFFLINE_FORMAT_VALIDATED_STATUS, TRIPLE_KERNEL_LIVE_REPLAYED_MODE,
};
use noble_pcc::{
    cli::{cli_has_flag, parse_opt_u64_checked},
    pcc_elf::{resolve_default_lean_bin, LeanTrustOptions, ToolchainSearchEnv},
    pqc_lms::{encode_hex, LmsPublicKey},
    release::{
        custody::{
            PinnedToolchain, DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS,
            RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL,
        },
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
use std::{collections::BTreeSet, fs, path::PathBuf};
mod certification;
pub use certification::certify_store_world_export;
const MAX_EXPORT_BYTES: usize = 128 << 20;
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
        copy status: &'static str;
        copy admitted: bool;
        copy verification_mode: &'static str;
        copy verification_depth: VerificationDepth;
        copy live_replayed: bool;
        copy independent_kernel_verified: bool;
        str target_theorem: &str;
        str export_blake3: &str;
        str target_theorem_ast_blake3: &str;
        opt_ref proven_execution_bound: CertifiedExecutionBound;
    );
}
fn parse_ssa_checked(src: &str, exp_hex: &str) -> Result<StoreWorldSsaProgram, WitnessCheckError> {
    let parsed = parse_store_world_ssa_with_resolver(
        src,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .map_err(|e| werr("E_OPTB_SSA_PARSE_FAILED", format!("parse --ssa: {e:?}")))?;
    req_wc!(
        parsed.ssa_blake3() == exp_hex,
        "E_OPTB_BINDING_MISMATCH",
        "parsed --ssa BLAKE3 mismatch"
    );
    Ok(parsed)
}
fn collect_consts(expr: &OptionBExprAst) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    optb_all_consts(expr, |n| {
        out.insert(n.to_owned());
        true
    });
    out
}
fn parse_thm_dag(raw: &[u8], thm: &str) -> Result<(ExportDag, u64), WitnessCheckError> {
    let dag = ExportDag::parse_ndjson(raw, MAX_EXPORT_BYTES)
        .map_err(|e| werr("E_OPTB_EXPORT_INVALID", format!("ExportDag: {e}")))?;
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
        .map_err(|e| werr("E_OPTB_EXPORT_INVALID", format!("theorem type: {e}")))
}
fn materialize_dag_ast(dag: &ExportDag, id: u64, depth: usize) -> Option<OptionBExprAst> {
    if depth > 512 {
        return None;
    }
    let b = |x: u64| materialize_dag_ast(dag, x, depth + 1).map(Box::new);
    match dag.get_expr(dag.strip_mdata_id(id).ok()?)? {
        ExportExpr::BVar(i) => Some(OptionBExprAst::BVar(*i)),
        ExportExpr::Sort(l) => Some(OptionBExprAst::Sort(dag.level_nat_val(*l)?)),
        ExportExpr::Const { name, us: _ } => {
            Some(OptionBExprAst::Const(dag.names().display(*name)))
        }
        ExportExpr::App { fn_expr, arg_expr } => {
            Some(OptionBExprAst::App(b(*fn_expr)?, b(*arg_expr)?))
        }
        ExportExpr::Lam {
            binder_name: _,
            binder_info: _,
            ty,
            body,
        } => Some(OptionBExprAst::Lam {
            ty: b(*ty)?,
            body: b(*body)?,
        }),
        ExportExpr::ForallE {
            binder_name: _,
            binder_info: _,
            ty,
            body,
        } => Some(OptionBExprAst::ForallE {
            ty: b(*ty)?,
            body: b(*body)?,
        }),
        ExportExpr::LetE {
            decl_name: _,
            ty,
            val,
            body,
            nondep: _,
        } => Some(OptionBExprAst::LetE {
            ty: b(*ty)?,
            val: b(*val)?,
            body: b(*body)?,
        }),
        ExportExpr::Proj {
            type_name,
            idx,
            struct_expr,
        } => Some(OptionBExprAst::Proj {
            type_name: dag.names().display(*type_name),
            idx: *idx,
            struct_expr: b(*struct_expr)?,
        }),
        ExportExpr::Lit(ExportLit::NatVal(s)) => Some(OptionBExprAst::NatVal(s.clone())),
        ExportExpr::Lit(ExportLit::StrVal(s)) => Some(OptionBExprAst::StrVal(s.clone())),
        ExportExpr::MData { inner } => materialize_dag_ast(dag, *inner, depth + 1),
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
) -> Result<VerifiedOptionBExportWitness, WitnessCheckError> {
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
        "E_RELEASE_OPTB_MANIFEST_MISMATCH",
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
        "E_RELEASE_OPTB_MANIFEST_MISMATCH",
        "manifest target_theorem_ast disagrees with DAG"
    );
    let (
        status,
        verification_mode,
        live_replayed,
        trust_model,
        nanoda_stack_size_bytes,
        nanoda_declarations_checked,
        con_ron_declarations_checked,
        leanchecker_paranoid_passed,
    ) = match live_replay
        .map(
            |&LiveReplayConfig {
                 ref lean_bin,
                 timeout_ms,
             }|
             -> Result<_, WitnessCheckError> {
                let v = replay_option_b_export_triple_kernel(
                    &ve,
                    &PinnedToolchain::verify(lean_bin, &LeanTrustOptions::default())?,
                    timeout_ms,
                )?;
                req_wc!(
                    v.trust_model() == RELEASE_TRUST_MODEL
                        && v.nanoda_stack_size_bytes() == RELEASE_NANODA_STACK_BYTES
                        && v.leanchecker_paranoid_passed(),
                    "E_OPTB_REPLAY_POLICY",
                    "replay violated pinned policy"
                );
                Ok(v)
            },
        )
        .transpose()?
    {
        Some(v) => (
            "statement_replayed",
            TRIPLE_KERNEL_LIVE_REPLAYED_MODE,
            true,
            Some(v.trust_model()),
            Some(v.nanoda_stack_size_bytes()),
            Some(v.nanoda_declarations_checked()),
            Some(v.con_ron_declarations_checked()),
            Some(v.leanchecker_paranoid_passed()),
        ),
        None => (
            OFFLINE_FORMAT_VALIDATED_STATUS,
            EXPORT_DAG_UNREPLAYED_MODE,
            false,
            None,
            None,
            None,
            None,
            None,
        ),
    };
    Ok(VerifiedOptionBExportWitness {
        status,
        admitted: false,
        verified: false,
        verification_mode,
        verification_depth: ve.verification_depth(),
        live_replayed,
        independent_kernel_verified: live_replayed,
        trust_model,
        target_theorem: theorem_name.clone(),
        spec_id: encode_hex(&spec_id),
        contract_id: encode_hex(&contract_id),
        abi_id: encode_hex(&abi_id),
        candidate_ssa_blake3: encode_hex(&candidate_ssa_blake3),
        artifact_blake3: encode_hex(&artifact_blake3),
        manifest_blake3: m.manifest_blake3_hex().into(),
        export_blake3: encode_hex(&ve.export_blake3()),
        base_closure_id: base.closure_id(),
        base_closure_blake3: encode_hex(&ve.base_closure_blake3()),
        target_theorem_ast_blake3: encode_hex(&ve.target_theorem_ast_blake3()),
        export_format_version: ve.format_version().into(),
        dag_decl_count: ve.dag_decl_count(),
        dag_top_level_decl_count: ve.dag_top_level_decl_count(),
        axioms: ve.axioms().to_vec(),
        lms_leaf_index_q: m.lms_signature().leaf_index_q(),
        nanoda_stack_size_bytes,
        nanoda_declarations_checked,
        con_ron_declarations_checked,
        leanchecker_paranoid_passed,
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
) -> Result<(), WitnessCheckError> {
    if let Some(name) = explicit {
        req_wc!(
            refs.contains(name),
            "E_OPTB_BINDING_MISMATCH",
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
        "E_OPTB_BINDING_MISMATCH",
        format!("`{thm}` references zero `{type_const}` defs")
    );
    Ok(())
}
pub fn verify_option_b_export_standalone(
    req: &OptionBStandaloneRequest<'_>,
) -> Result<VerifiedOptionBExportWitness, WitnessCheckError> {
    let OptionBStandaloneRequest {
        raw_ndjson,
        manifest_json,
        pubkey,
        resolved_sw_imports,
        target_theorem,
        artifact_def_name,
        artifact_len,
        artifact_chunked,
        expected_candidate_ssa_blake3,
        expected_artifact_blake3,
        expected_prop_merkle_blake3,
        ssa_source,
        prog_def_name,
        entry_pre_def_name,
        spec_def_name,
        spec_ast_blake3,
        require_spec_verified,
        live_replay,
    } = *req;
    let (manifest, pinned_base) = (
        verify_spec_profile_manifest_json(manifest_json, pubkey, resolved_sw_imports)?,
        OptionBPinnedBaseClosure::compiled_in_store_world(),
    );
    req_wc!(
        manifest.semantics_closure_blake3() == &pinned_base.closure_blake3(),
        "E_RELEASE_OPTB_MANIFEST_MISMATCH",
        "manifest closure mismatch"
    );
    req_wc!(
        !target_theorem.trim().is_empty()
            && !artifact_def_name.trim().is_empty()
            && !((prog_def_name.is_some() || entry_pre_def_name.is_some()) && ssa_source.is_none()),
        "E_OPTB_BINDING_MISMATCH",
        "bad binding flags"
    );
    let (candidate_ssa_blake3, artifact_blake3) = (
        decode_strict_hex_32(expected_candidate_ssa_blake3, "candidate_ssa_blake3")?,
        decode_strict_hex_32(expected_artifact_blake3, "artifact_blake3")?,
    );
    if let Some(hex) = expected_prop_merkle_blake3 {
        req_wc!(
            &decode_strict_hex_32(hex, "expected_prop_merkle")?
                == manifest.target_theorem_ast_blake3(),
            "E_RELEASE_OPTB_MANIFEST_MISMATCH",
            "expected_prop_merkle mismatch"
        );
    }
    let spec_binding = match (spec_def_name, spec_ast_blake3) {
        (Some(n), Some(h)) => {
            req_wc!(
                !n.trim().is_empty(),
                "E_OPTB_BINDING_MISMATCH",
                "--spec-def empty"
            );
            Some((n.to_string(), decode_strict_hex_32(h, "spec_ast_blake3")?))
        }
        (None, None) => None,
        _ => {
            return Err(werr(
                "E_OPTB_BINDING_MISMATCH",
                "--spec-def and --spec-ast-blake3 must be paired",
            ))
        }
    };
    req_wc!(
        !raw_ndjson.is_empty(),
        "E_OPTB_EXPORT_INVALID",
        "export NDJSON empty"
    );
    let (dag, ty) = parse_thm_dag(raw_ndjson, target_theorem)?;
    let expected_prop = materialize_dag_ast(&dag, ty, 0).ok_or_else(|| {
        werr(
            "E_OPTB_EXPORT_INVALID",
            format!("materialize `{target_theorem}` failed"),
        )
    })?;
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
        bind_ssa_def(
            &dag,
            &refs,
            prog_def_name,
            "X86_64StoreWorldSem.StoreWorldProg",
            target_theorem,
            store_world_prog_to_optb_ast(&parsed)?,
            &mut expected_defs,
        )?;
        bind_ssa_def(
            &dag,
            &refs,
            entry_pre_def_name,
            "X86_64StoreWorldSem.StoreWorldEntryPre",
            target_theorem,
            store_world_entry_pre_to_optb_ast(parsed.entry_pre())?,
            &mut expected_defs,
        )?;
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
    let (
        raw_ndjson,
        raw_manifest,
        pubkey,
        target_theorem,
        artifact_def,
        candidate_ssa,
        artifact_b3,
    ) = (
        fs::read(cli_req(rest, cmd, "--ndjson")?)
            .map_err(|e| werr("E_IO", format!("read ndjson: {e}")))?,
        read_text(&cli_req(rest, cmd, "--manifest")?, "manifest")?,
        crate::parse_lms_pubkey_hex(&cli_req(rest, cmd, "--lms-pubkey-hex")?)?,
        cli_req(rest, cmd, "--target-theorem")?,
        cli_req(rest, cmd, "--artifact-def")?,
        cli_req(rest, cmd, "--candidate-ssa-blake3")?,
        cli_req(rest, cmd, "--artifact-blake3")?,
    );
    let artifact_len = usize::try_from(
        parse_opt_u64_checked(rest, "--artifact-len")
            .map_err(|e| werr("E_USAGE", e.message))?
            .ok_or_else(|| werr("E_USAGE", "requires --artifact-len"))?,
    )
    .map_err(|_| werr("E_USAGE", "--artifact-len overflow"))?;
    let (epm, pdef, epdef, sdef, sab3, ssa_source) = (
        cli_opt(rest, "--expected-prop-merkle")?,
        cli_opt(rest, "--prog-def")?,
        cli_opt(rest, "--entry-pre-def")?,
        cli_opt(rest, "--spec-def")?,
        cli_opt(rest, "--spec-ast-blake3")?,
        cli_opt(rest, "--ssa")?
            .map(|p| read_text(&p, "ssa"))
            .transpose()?,
    );
    let replay_cfg = cli_has_flag(rest, "--live-replay")
        .then(|| -> Result<_, WitnessCheckError> {
            Ok(LiveReplayConfig {
                lean_bin: cli_opt(rest, "--lean-bin")?
                    .map(PathBuf::from)
                    .unwrap_or_else(|| resolve_default_lean_bin(tc_env)),
                timeout_ms: parse_opt_u64_checked(rest, "--timeout-ms")
                    .map_err(|e| werr("E_USAGE", e.message))?
                    .unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS),
            })
        })
        .transpose()?;
    let request = OptionBStandaloneRequest {
        raw_ndjson: &raw_ndjson,
        manifest_json: &raw_manifest,
        pubkey: &pubkey,
        resolved_sw_imports: &[],
        target_theorem: &target_theorem,
        artifact_def_name: &artifact_def,
        artifact_len,
        artifact_chunked: cli_has_flag(rest, "--artifact-chunked"),
        expected_candidate_ssa_blake3: &candidate_ssa,
        expected_artifact_blake3: &artifact_b3,
        expected_prop_merkle_blake3: epm.as_deref(),
        ssa_source: ssa_source.as_deref(),
        prog_def_name: pdef.as_deref(),
        entry_pre_def_name: epdef.as_deref(),
        spec_def_name: sdef.as_deref(),
        spec_ast_blake3: sab3.as_deref(),
        require_spec_verified: cli_has_flag(rest, "--require-spec-verified"),
        live_replay: replay_cfg.as_ref(),
    };
    if let Some(name) = cli_opt(rest, "--nonvacuous-theorem")? {
        serde_json::to_value(certify_store_world_export(&request, &name)?)
    } else {
        serde_json::to_value(verify_option_b_export_standalone(&request)?)
    }
    .map_err(|e| werr("E_INTERNAL", format!("JSON: {e}")))
}
