use crate::*;
use noble_pcc::{
    cli::{cli_has_flag, parse_opt_u64_checked},
    pcc_elf::{resolve_default_lean_bin, LeanTrustOptions, ToolchainSearchEnv},
    pqc_lms::{encode_hex, LmsPublicKey},
    release::{
        custody::{PinnedToolchain, RELEASE_NANODA_STACK_BYTES, RELEASE_TRUST_MODEL},
        option_b_sandbox::{
            optb_all_consts, replay_option_b_export_triple_kernel, verify_option_b_export,
            OptionBExpectedDef as Def, OptionBExpectedDefValue as Val, OptionBExprAst as Ast,
            OptionBPinnedBaseClosure, OptionBTargetBinding as Bind,
            E_OPTB_SPEC_VERIFICATION_REQUIRED,
        },
        option_b_stmt_builder::{store_world_entry_pre_to_optb_ast, store_world_prog_to_optb_ast},
        receipt::VerificationDepth,
        spec_manifest::{verify_spec_profile_manifest_json, VerifiedSpecProfileManifest as Man},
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
type Base = OptionBPinnedBaseClosure;
type Wit = VerifiedOptionBExportWitness;
type Req<'a> = OptionBStandaloneRequest<'a>;
type Lrc = LiveReplayConfig;
type Err = WitnessCheckError;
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
    pub live_replay: Option<&'a Lrc>,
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
impl Wit {
    wc_getters!(
        copy [status, verification_mode]: &'static str;
        copy [admitted, live_replayed, independent_kernel_verified]: bool;
        copy [verification_depth]: VerificationDepth;
        str [target_theorem, export_blake3, target_theorem_ast_blake3];
        opt_ref [proven_execution_bound: CertifiedExecutionBound];
    );
}
pub(super) fn parse_ssa_checked(src: &str, exp_hex: &str) -> WRes<StoreWorldSsaProgram> {
    let p = parse_store_world_ssa_with_resolver(
        src,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .map_err(|e| werr("E_OPTB_SSA_PARSE_FAILED", format!("{e:?}")))?;
    req_wc!(p.ssa_blake3() == exp_hex, BM, "ssa");
    Ok(p)
}
pub(super) fn verify_manifest_and_artifact(req: &Req<'_>) -> WRes<(Man, [u8; 32])> {
    let m =
        verify_spec_profile_manifest_json(req.manifest_json, req.pubkey, req.resolved_sw_imports)?;
    let art = dec32!(req.expected_artifact_blake3, "artifact_blake3");
    if let Some(hex) = req.expected_prop_merkle_blake3 {
        req_wc!(
            &dec32!(hex, "expected_prop_merkle") == m.target_theorem_ast_blake3(),
            MM,
            "prop"
        );
    }
    Ok((m, art))
}
fn collect_consts(expr: &Ast) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    optb_all_consts(expr, |n| {
        out.insert(n.to_owned());
        true
    });
    out
}
fn parse_thm_dag(raw: &[u8], thm: &str) -> WRes<(ExportDag, u64)> {
    let dag =
        ExportDag::parse_ndjson(raw, MAX_EXPORT_BYTES).map_err(|e| werr(EI, format!("{e}")))?;
    let ty = dag
        .get_decl_by_str(thm)
        .filter(|d| d.kind == ExportDeclKind::Thm)
        .ok_or_else(|| werr("E_OPTB_THEOREM_MISSING", thm))?
        .type_expr;
    Ok((dag, ty))
}
pub fn compute_optb_theorem_ast_blake3_from_ndjson(raw: &[u8], thm: &str) -> Result<[u8; 32], Err> {
    let (dag, ty) = parse_thm_dag(raw, thm)?;
    dag.expr_merkle_digest(ty)
        .map_err(|e| werr(EI, format!("{e}")))
}
fn mat_ast(dag: &ExportDag, id: u64, d: usize) -> Option<Ast> {
    use ExportExpr as E;
    if d > 512 {
        return None;
    }
    let b = |x| mat_ast(dag, x, d + 1).map(Box::new);
    Some(match dag.get_expr(dag.strip_mdata_id(id).ok()?)? {
        E::BVar(i) => Ast::BVar(*i),
        E::Sort(l) => Ast::Sort(dag.level_nat_val(*l)?),
        E::Const { name, us: _ } => Ast::Const(dag.names().display(*name)),
        E::App { fn_expr, arg_expr } => Ast::App(b(*fn_expr)?, b(*arg_expr)?),
        E::Lam {
            binder_name: _,
            binder_info: _,
            ty,
            body,
        } => Ast::Lam {
            ty: b(*ty)?,
            body: b(*body)?,
        },
        E::ForallE {
            binder_name: _,
            binder_info: _,
            ty,
            body,
        } => Ast::ForallE {
            ty: b(*ty)?,
            body: b(*body)?,
        },
        E::LetE {
            decl_name: _,
            ty,
            val,
            body,
            nondep: _,
        } => Ast::LetE {
            ty: b(*ty)?,
            val: b(*val)?,
            body: b(*body)?,
        },
        E::Proj {
            type_name,
            idx,
            struct_expr,
        } => Ast::Proj {
            type_name: dag.names().display(*type_name),
            idx: *idx,
            struct_expr: b(*struct_expr)?,
        },
        E::Lit(ExportLit::NatVal(s)) => Ast::NatVal(s.clone()),
        E::Lit(ExportLit::StrVal(s)) => Ast::StrVal(s.clone()),
        E::MData { inner } => return mat_ast(dag, *inner, d + 1),
    })
}
fn verify_optb_with_manifest(
    raw: &[u8],
    m: &Man,
    base: &Base,
    binding: &Bind,
    prop: &Ast,
    refs: &BTreeSet<String>,
    live: Option<&Lrc>,
) -> WRes<Wit> {
    let Bind {
        spec_id: si,
        contract_id: ci,
        abi_id: ai,
        candidate_ssa_blake3: cs,
        artifact_blake3: ar,
        theorem_name: ref thm,
        expected_defs: ref defs,
    } = *binding;
    req_wc!(
        m.spec_id() == &si
            && m.contract_id() == &ci
            && m.abi_id() == &ai
            && m.semantics_closure_blake3() == &base.closure_blake3(),
        MM,
        "manifest"
    );
    let mut matched = false;
    for Def { name, expected } in defs {
        if let Val::ByteListMatchingBlake3 {
            is_chunked_list: _,
            expected_blake3,
            expected_len: _,
        } = *expected
        {
            req_wc!(
                refs.contains(name),
                "E_OPTB_ARTIFACT_DEF_UNREFERENCED",
                name
            );
            matched |= expected_blake3 == ar;
        }
    }
    req_wc!(matched, "E_OPTB_MISSING_ARTIFACT_BYTE_DEF", "artifact def");
    let ve = verify_option_b_export(raw, binding, prop, base)?;
    req_wc!(
        m.target_theorem_ast_blake3() == &ve.target_theorem_ast_blake3()
            && m.semantics_closure_blake3() == &ve.base_closure_blake3(),
        MM,
        "DAG"
    );
    let rep = live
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
                "policy"
            );
            Ok(v)
        })
        .transpose()?;
    let (r, lr) = (rep.as_ref(), rep.is_some());
    let [sp, ct, ab, csh, arh, ex, bc, th] = [
        si,
        ci,
        ai,
        cs,
        ar,
        ve.export_blake3(),
        ve.base_closure_blake3(),
        ve.target_theorem_ast_blake3(),
    ]
    .map(|h| encode_hex(&h));
    Ok(Wit {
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
        target_theorem: thm.clone(),
        spec_id: sp,
        contract_id: ct,
        abi_id: ab,
        candidate_ssa_blake3: csh,
        artifact_blake3: arh,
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
    raw: &[u8],
    man: &str,
    pk: &LmsPublicKey,
    imps: &[SwImportId],
    bind: &Bind,
    prop: &Ast,
    live: Option<&Lrc>,
) -> Result<Wit, Err> {
    verify_optb_with_manifest(
        raw,
        &verify_spec_profile_manifest_json(man, pk, imps)?,
        &Base::compiled_in_store_world(),
        bind,
        prop,
        &collect_consts(prop),
        live,
    )
}
fn bind_ssa_def(
    dag: &ExportDag,
    refs: &BTreeSet<String>,
    explicit: Option<&str>,
    tc: &str,
    ast: Ast,
    defs: &mut Vec<Def>,
) -> WRes {
    if let Some(nm) = explicit {
        req_wc!(refs.contains(nm), BM, nm);
        defs.push(Def::new(nm, Val::ExactDefValueAst(ast)));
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
                    Some(ExportExpr::Const { name, us: _ }) if dag.names().matches_dotted_str(*name, tc)
                )
            })
    }) {
        defs.push(Def::new(cn.clone(), Val::ExactDefValueAst(ast.clone())));
    }
    req_wc!(defs.len() > before, BM, tc);
    Ok(())
}
pub fn verify_option_b_export_standalone(req: &Req<'_>) -> Result<Wit, Err> {
    let ((m, art), base, thm, raw) = (
        verify_manifest_and_artifact(req)?,
        Base::compiled_in_store_world(),
        req.target_theorem,
        req.raw_ndjson,
    );
    req_wc!(
        m.semantics_closure_blake3() == &base.closure_blake3(),
        MM,
        "closure"
    );
    req_wc!(
        !thm.trim().is_empty()
            && !req.artifact_def_name.trim().is_empty()
            && !((req.prog_def_name.is_some() || req.entry_pre_def_name.is_some())
                && req.ssa_source.is_none()),
        BM,
        "flags"
    );
    let cand = dec32!(req.expected_candidate_ssa_blake3, "candidate_ssa_blake3");
    let sb = match (req.spec_def_name, req.spec_ast_blake3) {
        (Some(n), Some(h)) => {
            req_wc!(!n.trim().is_empty(), BM, "--spec-def");
            Some((n.to_string(), dec32!(h, "spec_ast_blake3")))
        }
        (None, None) => None,
        _ => return Err(werr(BM, "pair spec flags")),
    };
    req_wc!(!raw.is_empty(), EI, "empty");
    let (dag, ty) = parse_thm_dag(raw, thm)?;
    let prop = mat_ast(&dag, ty, 0).ok_or_else(|| werr(EI, thm))?;
    let refs = collect_consts(&prop);
    let mut defs = vec![Def::new(
        req.artifact_def_name,
        Val::ByteListMatchingBlake3 {
            is_chunked_list: req.artifact_chunked,
            expected_blake3: art,
            expected_len: req.artifact_len,
        },
    )];
    if let Some(src) = req.ssa_source {
        let p = parse_ssa_checked(src, req.expected_candidate_ssa_blake3)?;
        for (nm, tc, ast) in [
            (
                req.prog_def_name,
                "X86_64StoreWorldSem.StoreWorldProg",
                store_world_prog_to_optb_ast(&p)?,
            ),
            (
                req.entry_pre_def_name,
                "X86_64StoreWorldSem.StoreWorldEntryPre",
                store_world_entry_pre_to_optb_ast(p.entry_pre())?,
            ),
        ] {
            bind_ssa_def(&dag, &refs, nm, tc, ast, &mut defs)?;
        }
    }
    if let Some((nm, eb3)) = sb {
        defs.push(Def::new(
            nm,
            Val::BehavioralSpecAstDigest {
                expected_ast_blake3: eb3,
            },
        ));
    }
    let w = verify_optb_with_manifest(
        raw,
        &m,
        &base,
        &Bind {
            spec_id: *m.spec_id(),
            contract_id: *m.contract_id(),
            abi_id: *m.abi_id(),
            candidate_ssa_blake3: cand,
            artifact_blake3: art,
            theorem_name: thm.into(),
            expected_defs: defs,
        },
        &prop,
        &refs,
        req.live_replay,
    )?;
    req_wc!(
        !req.require_spec_verified,
        E_OPTB_SPEC_VERIFICATION_REQUIRED,
        "not execution proof"
    );
    Ok(w)
}
pub fn run_verify_option_b_export_cli(
    rest: &[String],
    tc_env: &ToolchainSearchEnv,
) -> Result<serde_json::Value, Err> {
    let cmd = "verify-option-b-export";
    let vf: Vec<_> = "--ndjson --manifest --lms-pubkey-hex --target-theorem --artifact-def \
--artifact-len --candidate-ssa-blake3 --artifact-blake3 --expected-prop-merkle --ssa \
--prog-def --entry-pre-def --spec-def --spec-ast-blake3 --lean-bin --timeout-ms \
--nonvacuous-theorem"
        .split(' ')
        .collect();
    let bf: Vec<_> = "--live-replay --artifact-chunked --require-spec-verified"
        .split(' ')
        .collect();
    crate::check_flag_allowlist(rest, cmd, &vf, &bf)?;
    let (req, opt, has) = (
        |f| cli_req(rest, cmd, f),
        |f| cli_opt(rest, f),
        |f| cli_has_flag(rest, f),
    );
    let ndj = cli_read_bytes(rest, cmd, vf[0], "ndjson")?;
    let man = read_text(&req(vf[1])?, "manifest")?;
    let pk = parse_lms_pubkey_hex(&req(vf[2])?)?;
    let alen = usize::try_from(
        parse_opt_u64_checked(rest, vf[5])
            .map_err(uerr)?
            .ok_or_else(|| werr("E_USAGE", vf[5]))?,
    )
    .map_err(|_| werr("E_USAGE", "ovf"))?;
    let (epm, ssa, pd, epd, sd, sb) = (
        opt(vf[8])?,
        opt(vf[9])?.map(|p| read_text(&p, "ssa")).transpose()?,
        opt(vf[10])?,
        opt(vf[11])?,
        opt(vf[12])?,
        opt(vf[13])?,
    );
    let rep = has(bf[0])
        .then(|| -> WRes<_> {
            Ok(Lrc {
                lean_bin: opt(vf[14])?
                    .map(PathBuf::from)
                    .unwrap_or_else(|| resolve_default_lean_bin(tc_env)),
                timeout_ms: cli_timeout_ms(rest)?,
            })
        })
        .transpose()?;
    let rq = Req {
        raw_ndjson: &ndj,
        manifest_json: &man,
        pubkey: &pk,
        resolved_sw_imports: &[],
        target_theorem: &req(vf[3])?,
        artifact_def_name: &req(vf[4])?,
        artifact_len: alen,
        artifact_chunked: has(bf[1]),
        expected_candidate_ssa_blake3: &req(vf[6])?,
        expected_artifact_blake3: &req(vf[7])?,
        expected_prop_merkle_blake3: epm.as_deref(),
        ssa_source: ssa.as_deref(),
        prog_def_name: pd.as_deref(),
        entry_pre_def_name: epd.as_deref(),
        spec_def_name: sd.as_deref(),
        spec_ast_blake3: sb.as_deref(),
        require_spec_verified: has(bf[2]),
        live_replay: rep.as_ref(),
    };
    if let Some(nm) = opt(vf[16])? {
        serde_json::to_value(certify_store_world_export(&rq, &nm)?)
    } else {
        serde_json::to_value(verify_option_b_export_standalone(&rq)?)
    }
    .map_err(|e| werr("E_INTERNAL", format!("JSON: {e}")))
}
