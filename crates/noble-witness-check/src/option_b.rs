use crate::{npkg::*, *};
use noble_pcc::{
    pcc_elf::*,
    pqc_lms::*,
    release::{option_b_sandbox::*, spec_manifest::*, *},
};
use noble_pcc_elf_core::tcb_parsers::{cic_ev_wc_core::*, roles_ast_wc_core as rac};
use noble_ssa_ast::*;
use noble_verify_core::option_b_dag::*;
use serde::{Serialize, Serializer};
use std::{collections::BTreeSet as Bs, path::PathBuf as Pb};
mod certification;
pub use certification::certify_store_world_export;
const BM: SS = ec(E::OptbBindingMismatch);
pub type LiveReplayConfig = CoreLiveReplayConfig<Pb>;
pub type OptionBStandaloneRequest<'a> =
    CoreOptionBStandaloneRequest<'a, LmsPublicKey, SwImportId, LiveReplayConfig>;
type Wit = VerifiedOptionBExportWitness;
type Req<'a> = OptionBStandaloneRequest<'a>;
type Lrc = LiveReplayConfig;
type Ast = OptionBExprAst;
type Bind = OptionBTargetBinding;
type Def = OptionBExpectedDef;
type Val = OptionBExpectedDefValue;
type Man = VerifiedSpecProfileManifest;
type Bc = OptionBPinnedBaseClosure;
/// ```compile_fail,E0451
/// use noble_witness_check::{VerifiedOptionBExportWitness as W, WitnessVerificationDepth as D};
/// fn forge() -> W {
///     W { admitted: false, independent_kernel_verified: false, export_blake3: String::new(),
///         m: todo!(), verification_depth: D::SpecVerified, target_theorem: String::new(),
///         target_theorem_ast_blake3: String::new(), j: String::new() }
/// }
/// ```
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedOptionBExportWitness {
    admitted: bool,
    independent_kernel_verified: bool,
    export_blake3: String,
    m: rac::CoreOptbMetaCopy,
    verification_depth: VerificationDepth,
    target_theorem: S,
    target_theorem_ast_blake3: S,
    j: S,
}
ser_j!(Wit, j);
impl Wit {
    g!(
        v [proven_execution_bound: O<&CertifiedExecutionBound> = None];
        c [admitted, independent_kernel_verified]: bool;
        c [verification_depth]: VerificationDepth;
        s [export_blake3, target_theorem, target_theorem_ast_blake3];
        m m [status, verification_mode]: SS;
        m m [live_replayed]: bool;
    );
}
fn base_sw() -> Bc {
    Bc::compiled_in_store_world()
}
pub(super) fn parse_ssa_checked(s: &str, exp: &str) -> WRes<StoreWorldSsaProgram> {
    let p = parse_store_world_ssa_with_resolver(
        s,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    )
    .map_err(|e| werr(E_OPTB_SSA, format!("{e:?}")))?;
    chk(p.ssa_blake3() == exp, BM)?;
    Ok(p)
}
pub(super) fn verify_manifest_and_artifact(q: &Req<'_>) -> WRes<(Man, B3)> {
    let mn = verify_spec_profile_manifest_json(q.manifest_json, q.pubkey, q.resolved_sw_imports)?;
    Ok((
        mn.clone(),
        m(q.verify_manifest_pins(mn.target_theorem_ast_blake3()))?,
    ))
}
fn cconsts(e: &Ast) -> Bs<S> {
    let mut o = Bs::new();
    optb_all_consts(e, |n| {
        o.insert(n.into());
        true
    });
    o
}
fn ei(e: impl std::fmt::Display) -> WitnessCheckError {
    werr(ec(E::OptbExportInvalid), format!("{e}"))
}
fn pthm(raw: &[u8], thm: &str) -> WRes<(ExportDag, u64)> {
    let d = ExportDag::parse_ndjson(raw, MAX_OPTB_EXP).map_err(ei)?;
    let t = need(
        d.get_decl_by_str(thm)
            .filter(|x| cic_optb_is_thm_decl(x.kind)),
        E_OPTB_TM,
    )?
    .type_expr;
    Ok((d, t))
}
pub fn compute_optb_theorem_ast_blake3_from_ndjson(r: &[u8], t: &str) -> WRes<B3> {
    let (d, x) = pthm(r, t)?;
    d.expr_merkle_digest(x).map_err(ei)
}
fn mat_ast(d: &ExportDag, id: u64, k: U) -> O<Ast> {
    use {Ast as A, ExportExpr::*, ExportLit as L};
    let nk = rac::optb_mat_next_depth_core(k)?;
    let (b, n) = (
        |x| mat_ast(d, x, nk).map(Box::new),
        |x| d.names().display(x),
    );
    Some(match d.get_expr(d.strip_mdata_id(id).ok()?)? {
        BVar(i) => A::BVar(*i),
        Sort(l) => A::Sort(d.level_nat_val(*l)?),
        Const { name, us: _ } => A::Const(n(*name)),
        App {
            fn_expr: f,
            arg_expr: a,
        } => A::App(b(*f)?, b(*a)?),
        Lam {
            ty: t,
            body: y,
            binder_name: _,
            binder_info: _,
        } => A::Lam {
            ty: b(*t)?,
            body: b(*y)?,
        },
        ForallE {
            ty: t,
            body: y,
            binder_name: _,
            binder_info: _,
        } => A::ForallE {
            ty: b(*t)?,
            body: b(*y)?,
        },
        LetE {
            ty: t,
            val: v,
            body: y,
            decl_name: _,
            nondep: _,
        } => A::LetE {
            ty: b(*t)?,
            val: b(*v)?,
            body: b(*y)?,
        },
        Proj {
            type_name: t,
            idx,
            struct_expr: s,
        } => A::Proj {
            type_name: n(*t),
            idx: *idx,
            struct_expr: b(*s)?,
        },
        Lit(L::NatVal(s)) => A::NatVal(s.clone()),
        Lit(L::StrVal(s)) => A::StrVal(s.clone()),
        MData { inner } => return mat_ast(d, *inner, nk),
    })
}
fn vom(
    raw: &[u8],
    mn: &Man,
    base: &Bc,
    b: &Bind,
    pr: &Ast,
    refs: &Bs<S>,
    live: O<&Lrc>,
    rs: bool,
) -> WRes<Wit> {
    let (bb, mt, ms) = (
        base.closure_blake3(),
        mn.target_theorem_ast_blake3(),
        mn.semantics_closure_blake3(),
    );
    let (mut rh, mut eq) = (vec![], vec![]);
    for d in &b.expected_defs {
        if let Val::ByteListMatchingBlake3 {
            expected_blake3: e,
            is_chunked_list: _,
            expected_len: _,
        } = d.expected
        {
            rh.push(refs.contains(&d.name));
            eq.push(e == b.artifact_blake3);
        }
    }
    let bi = [&b.spec_id, &b.contract_id, &b.abi_id];
    let (ro, ok) = rac::verify_wc_optb_precheck_core(
        &rh,
        &eq,
        [mn.spec_id(), mn.contract_id(), mn.abi_id(), ms],
        [bi[0], bi[1], bi[2], &bb],
    )
    .map_err(rac_e)?;
    let ve = verify_option_b_export(raw, b, pr, base)?;
    let (ta, bc, eb, d) = (
        ve.target_theorem_ast_blake3(),
        ve.base_closure_blake3(),
        ve.export_blake3(),
        ve.verification_depth(),
    );
    let rep = live
        .filter(|_| cic_optb_should_replay_live(true, mt, &ta, ms, &bc))
        .map(|k| {
            replay_option_b_export_triple_kernel(
                &ve,
                &PinnedToolchain::verify(&k.lean_bin, &Default::default())?,
                k.timeout_ms,
            )
        })
        .transpose()?;
    let rp = rep.as_ref().map(|x| {
        (
            x.trust_model().as_bytes(),
            x.nanoda_stack_size_bytes(),
            x.nanoda_declarations_checked(),
            x.con_ron_declarations_checked(),
            x.leanchecker_paranoid_passed(),
        )
    });
    let (dj, ax) = (
        rj_s(&d),
        ve.axioms().iter().map(S::as_bytes).collect::<V<_>>(),
    );
    let (v, j) = mj(4096, |o| {
        rac::verify_wc_optb_approval_and_format_core(
            o,
            [mt, ms],
            [&ta, &bc],
            [ro, ok, rs],
            mn.lms_signature().leaf_index_q(),
            dj.as_bytes(),
            sb([
                &b.theorem_name,
                mn.manifest_blake3_hex(),
                base.closure_id(),
                ve.format_version(),
            ]),
            [
                bi[0],
                bi[1],
                bi[2],
                &b.candidate_ssa_blake3,
                &b.artifact_blake3,
                &eb,
            ],
            [ve.dag_decl_count(), ve.dag_top_level_decl_count()],
            &ax,
            rp,
        )
        .map(|(v, _, n)| (v, n))
    })?;
    Ok(Wit {
        admitted: v.admitted(),
        independent_kernel_verified: v.independent_kernel_verified(),
        export_blake3: hex32(&eb),
        m: rac::CoreOptbMetaCopy::from_verdict(&v),
        verification_depth: d,
        target_theorem: b.theorem_name.clone(),
        target_theorem_ast_blake3: hex32(&ta),
        j,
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
    vom(
        raw,
        &verify_spec_profile_manifest_json(man, pk, imps)?,
        &base_sw(),
        b,
        pr,
        &cconsts(pr),
        live,
        false,
    )
}
pub fn verify_option_b_export_standalone(q: &Req<'_>) -> WRes<Wit> {
    let ((mn, ar), base) = (verify_manifest_and_artifact(q)?, base_sw());
    let (cand, sb3) = m(q.precheck(mn.semantics_closure_blake3(), &base.closure_blake3()))?;
    let (dag, ty) = pthm(q.raw_ndjson, q.target_theorem)?;
    let pr = nd(mat_ast(&dag, ty, 0), E::OptbExportInvalid)?;
    let refs = cconsts(&pr);
    let mut defs = vec![Def::new(
        q.artifact_def_name,
        Val::ByteListMatchingBlake3 {
            is_chunked_list: q.artifact_chunked,
            expected_blake3: ar,
            expected_len: q.artifact_len,
        },
    )];
    if let Some(src) = q.ssa_source {
        let p = parse_ssa_checked(src, q.expected_candidate_ssa_blake3)?;
        let mk = |n: S, a: Ast| Def::new(n, Val::ExactDefValueAst(a));
        for (exp, ep, ast) in [
            (q.prog_def_name, false, store_world_prog_to_optb_ast(&p)?),
            (
                q.entry_pre_def_name,
                true,
                store_world_entry_pre_to_optb_ast(p.entry_pre())?,
            ),
        ] {
            if let Some(n) = exp {
                chk(refs.contains(n), BM)?;
                defs.push(mk(n.into(), ast));
                continue;
            }
            let (n0, fq) = (defs.len(), cic_optb_store_world_type_str(ep));
            defs.extend(
                refs.iter()
                    .filter(|cn| {
                        dag.get_decl_by_str(cn)
                            .filter(|x| cic_optb_is_def_decl(x.kind))
                            .and_then(|x| dag.strip_mdata_id(x.type_expr).ok())
                            .is_some_and(|x| matches!(dag.get_expr(x), Some(ExportExpr::Const { name, us: _ }) if dag.names().matches_dotted_str(*name, fq)))
                    })
                    .map(|cn| mk(cn.clone(), ast.clone())),
            );
            m(cic_optb_check_discovery_grew(defs.len(), n0))?;
        }
    }
    if let (Some(nm), Some(expected_ast_blake3)) = (q.spec_def_name, sb3) {
        defs.push(Def::new(
            nm,
            Val::BehavioralSpecAstDigest {
                expected_ast_blake3,
            },
        ));
    }
    vom(
        q.raw_ndjson,
        &mn,
        &base,
        &Bind {
            spec_id: *mn.spec_id(),
            contract_id: *mn.contract_id(),
            abi_id: *mn.abi_id(),
            candidate_ssa_blake3: cand,
            artifact_blake3: ar,
            theorem_name: q.target_theorem.into(),
            expected_defs: defs,
        },
        &pr,
        &refs,
        q.live_replay,
        q.require_spec_verified,
    )
}
pub fn run_verify_option_b_export_cli(
    rest: &[S],
    tc: &ToolchainSearchEnv,
) -> WRes<serde_json::Value> {
    let p = m(parse_optb_cli_args(
        &rest.iter().map(S::as_bytes).collect::<V<_>>(),
    ))?;
    let (v, o) = (
        |i: U| rest[p.req[i]].as_str(),
        |i: U| p.opt[i].map(|k| rest[k].as_str()),
    );
    let (ndj, man, pk, ssa) = (
        std::fs::read(v(0)).map_err(|e| io_e("n", e))?,
        read_text(v(1), "m")?,
        parse_lms_pubkey_hex(v(2))?,
        o(1).map(|f| read_text(f, "s")).transpose()?,
    );
    let rep = p.live_replay.then(|| Lrc {
        lean_bin: o(6)
            .map(Pb::from)
            .unwrap_or_else(|| resolve_default_lean_bin(tc)),
        timeout_ms: p.timeout_ms,
    });
    let rq = Req::from_cli_parsed(
        &p,
        &ndj,
        &man,
        &pk,
        [v(3), v(4), v(6), v(7)],
        [o(0), ssa.as_deref(), o(2), o(3), o(4), o(5)],
        rep.as_ref(),
    );
    if let Some(nm) = o(8) {
        serde_json::to_value(certify_store_world_export(&rq, nm)?)
    } else {
        serde_json::to_value(verify_option_b_export_standalone(&rq)?)
    }
    .map_err(|e| werr(E_INT, format!("{e}")))
}
