use crate::*;
use noble_pcc::{
    cli::*,
    pcc_elf::*,
    pqc_lms::*,
    release::{option_b_sandbox::*, spec_manifest::*, *},
};
use noble_ssa_ast::*;
use noble_verify_core::option_b_dag::*;
use std::{collections::BTreeSet, path::PathBuf};
mod certification;
pub use certification::certify_store_world_export;
const BM: SS = "E_OPTB_BINDING_MISMATCH";
const MM: SS = "E_RELEASE_OPTB_MANIFEST_MISMATCH";
const EI: SS = "E_OPTB_EXPORT_INVALID";
type S = String;
type SS = &'static str;
type O<T> = Option<T>;
type Wit = VerifiedOptionBExportWitness;
type Req<'a> = OptionBStandaloneRequest<'a>;
type Lrc = LiveReplayConfig;
type Rv = OptionBReplayVerdict;
type Ast = OptionBExprAst;
type Bind = OptionBTargetBinding;
type Def = OptionBExpectedDef;
type Val = OptionBExpectedDefValue;
type Man = VerifiedSpecProfileManifest;
macro_rules! pstruct {
    ($(#[$m:meta])* $n:ident $(<$l:lifetime>)? { $($($f:ident),+ : $t:ty;)+ }) => {
        $(#[$m])* pub struct $n $(<$l>)? { $($(pub $f: $t,)+)+ }
    };
}
pstruct!(#[derive(Clone, Debug, PartialEq, Eq)] LiveReplayConfig {
    lean_bin: PathBuf;
    timeout_ms: u64;
});
pstruct!(#[derive(Clone, Debug)] OptionBStandaloneRequest<'a> {
    raw_ndjson: &'a [u8];
    manifest_json, target_theorem, artifact_def_name, expected_candidate_ssa_blake3, expected_artifact_blake3: &'a str;
    pubkey: &'a LmsPublicKey;
    resolved_sw_imports: &'a [SwImportId];
    artifact_len: usize;
    artifact_chunked, require_spec_verified: bool;
    expected_prop_merkle_blake3, ssa_source, prog_def_name, entry_pre_def_name, spec_def_name, spec_ast_blake3: O<&'a str>;
    live_replay: O<&'a Lrc>;
});
#[doc = "```compile_fail,E0451\nuse noble_witness_check::{VerifiedOptionBExportWitness, WitnessVerificationDepth}; fn forge() -> VerifiedOptionBExportWitness { VerifiedOptionBExportWitness { status: \"\", admitted: false, verified: false, verification_mode: \"\", verification_depth: WitnessVerificationDepth::SpecVerified, live_replayed: false, independent_kernel_verified: false, trust_model: None, target_theorem: String::new(), spec_id: String::new(), contract_id: String::new(), abi_id: String::new(), candidate_ssa_blake3: String::new(), artifact_blake3: String::new(), manifest_blake3: String::new(), export_blake3: String::new(), base_closure_id: \"\", base_closure_blake3: String::new(), target_theorem_ast_blake3: String::new(), export_format_version: String::new(), dag_decl_count: 0, dag_top_level_decl_count: 0, axioms: Vec::new(), lms_leaf_index_q: 0, nanoda_stack_size_bytes: None, nanoda_declarations_checked: None, con_ron_declarations_checked: None, leanchecker_paranoid_passed: None, proven_execution_bound: None } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct VerifiedOptionBExportWitness {
    status: SS,
    admitted: bool,
    verified: bool,
    verification_mode: SS,
    verification_depth: VerificationDepth,
    live_replayed: bool,
    independent_kernel_verified: bool,
    trust_model: O<SS>,
    target_theorem: S,
    spec_id: S,
    contract_id: S,
    abi_id: S,
    candidate_ssa_blake3: S,
    artifact_blake3: S,
    manifest_blake3: S,
    export_blake3: String,
    base_closure_id: SS,
    base_closure_blake3: S,
    target_theorem_ast_blake3: S,
    export_format_version: S,
    dag_decl_count: usize,
    dag_top_level_decl_count: usize,
    axioms: Vec<S>,
    lms_leaf_index_q: u32,
    nanoda_stack_size_bytes: O<u64>,
    nanoda_declarations_checked: O<usize>,
    con_ron_declarations_checked: O<usize>,
    leanchecker_paranoid_passed: O<bool>,
    proven_execution_bound: O<CertifiedExecutionBound>,
}
impl Wit {
    wc_getters!(
        copy [status, verification_mode]: SS;
        copy [admitted, live_replayed, independent_kernel_verified]: bool;
        copy [verification_depth]: VerificationDepth;
        str [target_theorem, export_blake3, target_theorem_ast_blake3];
        opt_ref [proven_execution_bound: CertifiedExecutionBound];
    );
}
fn base_sw() -> OptionBPinnedBaseClosure {
    OptionBPinnedBaseClosure::compiled_in_store_world()
}
pub(super) fn parse_ssa_checked(s: &str, exp: &str) -> WRes<StoreWorldSsaProgram> {
    let p = parse_store_world_ssa_with_resolver(
        s,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .map_err(|e| werr("E_OPTB_SSA_PARSE_FAILED", format!("{e:?}")))?;
    chk(p.ssa_blake3() == exp, BM)?;
    Ok(p)
}
pub(super) fn verify_manifest_and_artifact(q: &Req<'_>) -> WRes<(Man, [u8; 32])> {
    let m = verify_spec_profile_manifest_json(q.manifest_json, q.pubkey, q.resolved_sw_imports)?;
    let a = h32(q.expected_artifact_blake3)?;
    if let Some(h) = q.expected_prop_merkle_blake3 {
        chk(&h32(h)? == m.target_theorem_ast_blake3(), MM)?;
    }
    Ok((m, a))
}
fn collect_consts(e: &Ast) -> BTreeSet<S> {
    let mut o = BTreeSet::new();
    optb_all_consts(e, |n| {
        o.insert(n.into());
        true
    });
    o
}
fn ei(e: impl std::fmt::Display) -> WitnessCheckError {
    werr(EI, format!("{e}"))
}
fn parse_thm_dag(raw: &[u8], thm: &str) -> WRes<(ExportDag, u64)> {
    let d = ExportDag::parse_ndjson(raw, 128 << 20).map_err(ei)?;
    let t = need(
        d.get_decl_by_str(thm)
            .filter(|x| x.kind == ExportDeclKind::Thm),
        "E_OPTB_THEOREM_MISSING",
    )?
    .type_expr;
    Ok((d, t))
}
pub fn compute_optb_theorem_ast_blake3_from_ndjson(raw: &[u8], thm: &str) -> WRes<[u8; 32]> {
    let (d, t) = parse_thm_dag(raw, thm)?;
    d.expr_merkle_digest(t).map_err(ei)
}
fn mat_ast(d: &ExportDag, id: u64, k: usize) -> O<Ast> {
    use {Ast as A, ExportExpr as E, ExportLit as L};
    (k <= 512).then_some(())?;
    let (b, n) = (
        |x| mat_ast(d, x, k + 1).map(Box::new),
        |x| d.names().display(x),
    );
    Some(match d.get_expr(d.strip_mdata_id(id).ok()?)? {
        E::BVar(i) => A::BVar(*i),
        E::Sort(l) => A::Sort(d.level_nat_val(*l)?),
        E::Const { name, us: _ } => A::Const(n(*name)),
        E::App {
            fn_expr: f,
            arg_expr: a,
        } => A::App(b(*f)?, b(*a)?),
        E::Lam {
            binder_name: _,
            binder_info: _,
            ty,
            body,
        } => A::Lam {
            ty: b(*ty)?,
            body: b(*body)?,
        },
        E::ForallE {
            binder_name: _,
            binder_info: _,
            ty,
            body,
        } => A::ForallE {
            ty: b(*ty)?,
            body: b(*body)?,
        },
        E::LetE {
            decl_name: _,
            ty,
            val,
            body,
            nondep: _,
        } => A::LetE {
            ty: b(*ty)?,
            val: b(*val)?,
            body: b(*body)?,
        },
        E::Proj {
            type_name: t,
            idx,
            struct_expr: s,
        } => A::Proj {
            type_name: n(*t),
            idx: *idx,
            struct_expr: b(*s)?,
        },
        E::Lit(L::NatVal(s)) => A::NatVal(s.clone()),
        E::Lit(L::StrVal(s)) => A::StrVal(s.clone()),
        E::MData { inner } => return mat_ast(d, *inner, k + 1),
    })
}
fn verify_optb_with_manifest(
    raw: &[u8],
    m: &Man,
    base: &OptionBPinnedBaseClosure,
    b: &Bind,
    pr: &Ast,
    refs: &BTreeSet<S>,
    live: O<&Lrc>,
) -> WRes<Wit> {
    chk(
        *m.spec_id() == b.spec_id
            && *m.contract_id() == b.contract_id
            && *m.abi_id() == b.abi_id
            && *m.semantics_closure_blake3() == base.closure_blake3(),
        MM,
    )?;
    let mut ok = false;
    for d in &b.expected_defs {
        if let Val::ByteListMatchingBlake3 {
            is_chunked_list: _,
            expected_blake3: e,
            expected_len: _,
        } = d.expected
        {
            chk(refs.contains(&d.name), "E_OPTB_ARTIFACT_DEF_UNREFERENCED")?;
            ok |= e == b.artifact_blake3;
        }
    }
    chk(ok, "E_OPTB_MISSING_ARTIFACT_BYTE_DEF")?;
    let ve = verify_option_b_export(raw, b, pr, base)?;
    chk(
        *m.target_theorem_ast_blake3() == ve.target_theorem_ast_blake3()
            && *m.semantics_closure_blake3() == ve.base_closure_blake3(),
        MM,
    )?;
    let rep = live
        .map(|c| -> WRes<_> {
            let v = replay_option_b_export_triple_kernel(
                &ve,
                &PinnedToolchain::verify(&c.lean_bin, &Default::default())?,
                c.timeout_ms,
            )?;
            chk(
                v.trust_model() == RELEASE_TRUST_MODEL
                    && v.nanoda_stack_size_bytes() == RELEASE_NANODA_STACK_BYTES
                    && v.leanchecker_paranoid_passed(),
                "E_OPTB_REPLAY_POLICY",
            )?;
            Ok(v)
        })
        .transpose()?;
    let (r, lr, h) = (rep.as_ref(), rep.is_some(), |x: [u8; 32]| hex32(&x));
    let (status, verification_mode) = if lr {
        ("statement_replayed", TRIPLE_KERNEL_LIVE_REPLAYED_MODE)
    } else {
        (OFFLINE_FORMAT_VALIDATED_STATUS, EXPORT_DAG_UNREPLAYED_MODE)
    };
    Ok(Wit {
        status,
        admitted: false,
        verified: false,
        verification_mode,
        verification_depth: ve.verification_depth(),
        live_replayed: lr,
        independent_kernel_verified: lr,
        trust_model: r.map(Rv::trust_model),
        target_theorem: b.theorem_name.clone(),
        spec_id: h(b.spec_id),
        contract_id: h(b.contract_id),
        abi_id: h(b.abi_id),
        candidate_ssa_blake3: h(b.candidate_ssa_blake3),
        artifact_blake3: h(b.artifact_blake3),
        manifest_blake3: m.manifest_blake3_hex().into(),
        export_blake3: h(ve.export_blake3()),
        base_closure_id: base.closure_id(),
        base_closure_blake3: h(ve.base_closure_blake3()),
        target_theorem_ast_blake3: h(ve.target_theorem_ast_blake3()),
        export_format_version: ve.format_version().into(),
        dag_decl_count: ve.dag_decl_count(),
        dag_top_level_decl_count: ve.dag_top_level_decl_count(),
        axioms: ve.axioms().to_vec(),
        lms_leaf_index_q: m.lms_signature().leaf_index_q(),
        nanoda_stack_size_bytes: r.map(Rv::nanoda_stack_size_bytes),
        nanoda_declarations_checked: r.map(Rv::nanoda_declarations_checked),
        con_ron_declarations_checked: r.map(Rv::con_ron_declarations_checked),
        leanchecker_paranoid_passed: r.map(Rv::leanchecker_paranoid_passed),
        proven_execution_bound: None,
    })
}
pub fn verify_option_b_export_with_binding(
    raw: &[u8],
    man: &str,
    pk: &LmsPublicKey,
    imps: &[SwImportId],
    b: &Bind,
    pr: &Ast,
    live: O<&Lrc>,
) -> WRes<Wit> {
    verify_optb_with_manifest(
        raw,
        &verify_spec_profile_manifest_json(man, pk, imps)?,
        &base_sw(),
        b,
        pr,
        &collect_consts(pr),
        live,
    )
}
pub fn verify_option_b_export_standalone(q: &Req<'_>) -> WRes<Wit> {
    let ((m, ar), base, thm, raw, ad, cs) = (
        verify_manifest_and_artifact(q)?,
        base_sw(),
        q.target_theorem,
        q.raw_ndjson,
        q.artifact_def_name,
        q.expected_candidate_ssa_blake3,
    );
    req_all(&[
        (*m.semantics_closure_blake3() == base.closure_blake3(), MM),
        (
            !thm.trim().is_empty()
                && !ad.trim().is_empty()
                && !((q.prog_def_name.is_some() || q.entry_pre_def_name.is_some())
                    && q.ssa_source.is_none()),
            BM,
        ),
        (!raw.is_empty(), EI),
    ])?;
    let cand = h32(cs)?;
    let sb = match (q.spec_def_name, q.spec_ast_blake3) {
        (Some(n), Some(h)) => {
            chk(!n.trim().is_empty(), BM)?;
            Some((n, h32(h)?))
        }
        (None, None) => None,
        _ => return Err(werr(BM, BM)),
    };
    let (dag, ty) = parse_thm_dag(raw, thm)?;
    let pr = need(mat_ast(&dag, ty, 0), EI)?;
    let refs = collect_consts(&pr);
    let mut defs = vec![Def::new(
        ad,
        Val::ByteListMatchingBlake3 {
            is_chunked_list: q.artifact_chunked,
            expected_blake3: ar,
            expected_len: q.artifact_len,
        },
    )];
    if let Some(src) = q.ssa_source {
        let p = parse_ssa_checked(src, cs)?;
        for (exp, tc, ast) in [
            (q.prog_def_name, "Prog", store_world_prog_to_optb_ast(&p)?),
            (
                q.entry_pre_def_name,
                "EntryPre",
                store_world_entry_pre_to_optb_ast(p.entry_pre())?,
            ),
        ] {
            if let Some(n) = exp {
                chk(refs.contains(n), BM)?;
                defs.push(Def::new(n, Val::ExactDefValueAst(ast)));
                continue;
            }
            let (n0, fq) = (defs.len(), format!("X86_64StoreWorldSem.StoreWorld{tc}"));
            for cn in refs.iter().filter(|cn| {
                dag.get_decl_by_str(cn)
                    .filter(|x| x.kind == ExportDeclKind::Def)
                    .and_then(|x| dag.strip_mdata_id(x.type_expr).ok())
                    .is_some_and(|c| {
                        matches!(dag.get_expr(c), Some(ExportExpr::Const { name, us: _ }) if dag.names().matches_dotted_str(*name, &fq))
                    })
            }) {
                defs.push(Def::new(cn.clone(), Val::ExactDefValueAst(ast.clone())));
            }
            chk(defs.len() > n0, BM)?;
        }
    }
    defs.extend(sb.map(|(nm, expected_ast_blake3)| {
        Def::new(
            nm,
            Val::BehavioralSpecAstDigest {
                expected_ast_blake3,
            },
        )
    }));
    let w = verify_optb_with_manifest(
        raw,
        &m,
        &base,
        &Bind {
            spec_id: *m.spec_id(),
            contract_id: *m.contract_id(),
            abi_id: *m.abi_id(),
            candidate_ssa_blake3: cand,
            artifact_blake3: ar,
            theorem_name: thm.into(),
            expected_defs: defs,
        },
        &pr,
        &refs,
        q.live_replay,
    )?;
    chk(!q.require_spec_verified, E_OPTB_SPEC_VERIFICATION_REQUIRED)?;
    Ok(w)
}
pub fn run_verify_option_b_export_cli(
    rest: &[S],
    tc: &ToolchainSearchEnv,
) -> WRes<serde_json::Value> {
    let (c, eu) = ("verify-option-b-export", "E_USAGE");
    let vf: Vec<_> = "--ndjson --manifest --lms-pubkey-hex --target-theorem --artifact-def \
--artifact-len --candidate-ssa-blake3 --artifact-blake3 --expected-prop-merkle --ssa \
--prog-def --entry-pre-def --spec-def --spec-ast-blake3 --lean-bin --timeout-ms \
--nonvacuous-theorem"
        .split(' ')
        .collect();
    let bf: Vec<_> = "--live-replay --artifact-chunked --require-spec-verified"
        .split(' ')
        .collect();
    crate::check_flag_allowlist(rest, c, &vf, &bf)?;
    let (r, o, h, d) = (
        |i| cli_req(rest, c, vf[i]),
        |i| cli_opt(rest, vf[i]),
        |i| cli_has_flag(rest, bf[i]),
        Option::as_deref,
    );
    let (ndj, man, pk) = (
        cli_read_bytes(rest, c, vf[0], "n")?,
        read_text(&r(1)?, "m")?,
        parse_lms_pubkey_hex(&r(2)?)?,
    );
    let alen = usize::try_from(need(parse_opt_u64_checked(rest, vf[5]).map_err(uerr)?, eu)?)
        .map_err(|_| werr(eu, "o"))?;
    let (epm, ssa, pd, epd, sd, sb) = (
        o(8)?,
        o(9)?.map(|p| read_text(&p, "s")).transpose()?,
        o(10)?,
        o(11)?,
        o(12)?,
        o(13)?,
    );
    let rep = h(0)
        .then(|| -> WRes<_> {
            Ok(Lrc {
                lean_bin: o(14)?
                    .map(PathBuf::from)
                    .unwrap_or_else(|| resolve_default_lean_bin(tc)),
                timeout_ms: cli_timeout_ms(rest)?,
            })
        })
        .transpose()?;
    let rq = Req {
        raw_ndjson: &ndj,
        manifest_json: &man,
        pubkey: &pk,
        resolved_sw_imports: &[],
        target_theorem: &r(3)?,
        artifact_def_name: &r(4)?,
        artifact_len: alen,
        artifact_chunked: h(1),
        expected_candidate_ssa_blake3: &r(6)?,
        expected_artifact_blake3: &r(7)?,
        expected_prop_merkle_blake3: d(&epm),
        ssa_source: d(&ssa),
        prog_def_name: d(&pd),
        entry_pre_def_name: d(&epd),
        spec_def_name: d(&sd),
        spec_ast_blake3: d(&sb),
        require_spec_verified: h(2),
        live_replay: rep.as_ref(),
    };
    use serde_json::to_value as tv;
    if let Some(nm) = o(16)? {
        tv(certify_store_world_export(&rq, &nm)?)
    } else {
        tv(verify_option_b_export_standalone(&rq)?)
    }
    .map_err(|e| werr("E_INTERNAL", format!("{e}")))
}
