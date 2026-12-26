use crate::{npkg::*, *};
use noble_pcc::{
    pcc_elf::*,
    pqc_lms::*,
    release::{option_b_sandbox::*, spec_manifest::*, *},
};
use noble_ssa_ast::*;
use noble_verify_core::option_b_dag::*;
use std::{collections::BTreeSet as Bs, path::PathBuf as Pb};
mod certification;
pub use certification::certify_store_world_export;
const BM: SS = ec(E::OptbBindingMismatch);
type Wit = VerifiedOptionBExportWitness;
type Req<'a> = OptionBStandaloneRequest<'a>;
type Lrc = LiveReplayConfig;
type Rv = OptionBReplayVerdict;
type Ast = OptionBExprAst;
type Bind = OptionBTargetBinding;
type Def = OptionBExpectedDef;
type Val = OptionBExpectedDefValue;
type Man = VerifiedSpecProfileManifest;
type Bc = OptionBPinnedBaseClosure;
type Pk = LmsPublicKey;
type K = ExportDeclKind;
type X = ExportExpr;
st!(#[derive(Clone, Debug, PartialEq, Eq)] pub LiveReplayConfig {
    pub lean_bin: Pb;
    pub timeout_ms: u64;
});
st!(#[derive(Clone, Debug)] pub OptionBStandaloneRequest<'a> {
    pub raw_ndjson: &'a [u8];
    pub manifest_json, target_theorem, artifact_def_name, expected_candidate_ssa_blake3, expected_artifact_blake3: &'a str;
    pub pubkey: &'a Pk;
    pub resolved_sw_imports: &'a [SwImportId];
    pub artifact_len: U;
    pub artifact_chunked, require_spec_verified: bool;
    pub expected_prop_merkle_blake3, ssa_source, prog_def_name, entry_pre_def_name, spec_def_name, spec_ast_blake3: O<&'a str>;
    pub live_replay: O<&'a Lrc>;
});
def_fixed!(OptBFixed, OPTB_FIXED, { verified: bool = false, proven_execution_bound: O<u8> = None });
#[doc = "```compile_fail,E0451\nuse noble_witness_check::{VerifiedOptionBExportWitness, WitnessVerificationDepth}; fn forge() -> VerifiedOptionBExportWitness { VerifiedOptionBExportWitness { fx: todo!(), status: \"\", admitted: false, verification_mode: \"\", verification_depth: WitnessVerificationDepth::SpecVerified, live_replayed: false, independent_kernel_verified: false, trust_model: None, target_theorem: String::new(), spec_id: String::new(), contract_id: String::new(), abi_id: String::new(), candidate_ssa_blake3: String::new(), artifact_blake3: String::new(), manifest_blake3: String::new(), export_blake3: String::new(), base_closure_id: \"\", base_closure_blake3: String::new(), target_theorem_ast_blake3: String::new(), export_format_version: String::new(), dag_decl_count: 0, dag_top_level_decl_count: 0, axioms: Vec::new(), lms_leaf_index_q: 0, nanoda_stack_size_bytes: None, nanoda_declarations_checked: None, con_ron_declarations_checked: None, leanchecker_paranoid_passed: None } }\n```"]
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize)]
pub struct VerifiedOptionBExportWitness {
    #[serde(flatten)]
    fx: OptBFixed,
    status: SS,
    admitted: bool,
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
    axioms: V<S>,
    lms_leaf_index_q: u32,
    nanoda_stack_size_bytes: O<u64>,
    nanoda_declarations_checked: O<usize>,
    con_ron_declarations_checked: O<usize>,
    leanchecker_paranoid_passed: O<bool>,
}
impl Wit {
    wc_getters!(
        copy [status, verification_mode]: SS;
        copy [admitted, live_replayed, independent_kernel_verified]: bool;
        copy [verification_depth]: VerificationDepth;
        str [target_theorem, export_blake3, target_theorem_ast_blake3];
    );
    pub const fn proven_execution_bound(&self) -> O<&CertifiedExecutionBound> {
        None
    }
}
fn base_sw() -> Bc {
    Bc::compiled_in_store_world()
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
pub(super) fn verify_manifest_and_artifact(q: &Req<'_>) -> WRes<(Man, B3)> {
    let mn = verify_spec_profile_manifest_json(q.manifest_json, q.pubkey, q.resolved_sw_imports)?;
    let a = m(verify_optb_manifest_artifact_pins(
        q.expected_artifact_blake3.as_bytes(),
        q.expected_prop_merkle_blake3.map(str::as_bytes),
        mn.target_theorem_ast_blake3(),
    ))?;
    Ok((mn, a))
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
    let d = ExportDag::parse_ndjson(raw, 128 << 20).map_err(ei)?;
    let t = need(
        d.get_decl_by_str(thm).filter(|x| x.kind == K::Thm),
        "E_OPTB_THEOREM_MISSING",
    )?
    .type_expr;
    Ok((d, t))
}
pub fn compute_optb_theorem_ast_blake3_from_ndjson(r: &[u8], t: &str) -> WRes<B3> {
    let (d, x) = pthm(r, t)?;
    d.expr_merkle_digest(x).map_err(ei)
}
fn mat_ast(d: &ExportDag, id: u64, k: U) -> O<Ast> {
    use {Ast as A, ExportLit as L};
    (k <= 512).then_some(())?;
    let (b, n) = (
        |x| mat_ast(d, x, k + 1).map(Box::new),
        |x| d.names().display(x),
    );
    Some(match d.get_expr(d.strip_mdata_id(id).ok()?)? {
        X::BVar(i) => A::BVar(*i),
        X::Sort(l) => A::Sort(d.level_nat_val(*l)?),
        X::Const { name, us: _ } => A::Const(n(*name)),
        X::App {
            fn_expr: f,
            arg_expr: a,
        } => A::App(b(*f)?, b(*a)?),
        X::Lam {
            binder_name: _,
            binder_info: _,
            ty,
            body,
        } => A::Lam {
            ty: b(*ty)?,
            body: b(*body)?,
        },
        X::ForallE {
            binder_name: _,
            binder_info: _,
            ty,
            body,
        } => A::ForallE {
            ty: b(*ty)?,
            body: b(*body)?,
        },
        X::LetE {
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
        X::Proj {
            type_name: t,
            idx,
            struct_expr: s,
        } => A::Proj {
            type_name: n(*t),
            idx: *idx,
            struct_expr: b(*s)?,
        },
        X::Lit(L::NatVal(s)) => A::NatVal(s.clone()),
        X::Lit(L::StrVal(s)) => A::StrVal(s.clone()),
        X::MData { inner } => return mat_ast(d, *inner, k + 1),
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
    let (mut ro, mut ok, bb, mt, ms) = (
        true,
        false,
        base.closure_blake3(),
        mn.target_theorem_ast_blake3(),
        mn.semantics_closure_blake3(),
    );
    for d in &b.expected_defs {
        if let Val::ByteListMatchingBlake3 {
            is_chunked_list: _,
            expected_blake3: e,
            expected_len: _,
        } = d.expected
        {
            ro &= refs.contains(&d.name);
            ok |= e == b.artifact_blake3;
        }
    }
    let bi = [&b.spec_id, &b.contract_id, &b.abi_id];
    m(verify_optb_pre_export(
        [mn.spec_id(), mn.contract_id(), mn.abi_id(), ms],
        [bi[0], bi[1], bi[2], &bb],
        ro,
        ok,
    ))?;
    let ve = verify_option_b_export(raw, b, pr, base)?;
    let (ta, bc) = (ve.target_theorem_ast_blake3(), ve.base_closure_blake3());
    let rep = live
        .filter(|_| mt == &ta && ms == &bc)
        .map(|k| {
            replay_option_b_export_triple_kernel(
                &ve,
                &PinnedToolchain::verify(&k.lean_bin, &Default::default())?,
                k.timeout_ms,
            )
        })
        .transpose()?;
    let r = rep.as_ref();
    let g = m(verify_witness_option_b_gate(
        [mt, ms],
        [&ta, &bc],
        [ro, ok, rs],
        r.map(|v| {
            (
                v.trust_model().as_bytes(),
                v.nanoda_stack_size_bytes(),
                v.leanchecker_paranoid_passed(),
            )
        }),
    ))?;
    ck(
        g.manifest_ids_matched() && g.artifact_def_bound(),
        E::OptbManifestMismatch,
    )?;
    let [h0, h1, h2, h3, h4, h5, h6, h7] = [
        bi[0],
        bi[1],
        bi[2],
        &b.candidate_ssa_blake3,
        &b.artifact_blake3,
        &ve.export_blake3(),
        &bc,
        &ta,
    ]
    .map(hex32);
    Ok(Wit {
        fx: OPTB_FIXED,
        status: g.status_str(),
        admitted: false,
        verification_mode: g.verification_mode_str(),
        verification_depth: ve.verification_depth(),
        live_replayed: g.live_replayed(),
        independent_kernel_verified: g.triple_kernel_quorum(),
        trust_model: r.map(Rv::trust_model),
        target_theorem: b.theorem_name.clone(),
        spec_id: h0,
        contract_id: h1,
        abi_id: h2,
        candidate_ssa_blake3: h3,
        artifact_blake3: h4,
        manifest_blake3: mn.manifest_blake3_hex().into(),
        export_blake3: h5,
        base_closure_id: base.closure_id(),
        base_closure_blake3: h6,
        target_theorem_ast_blake3: h7,
        export_format_version: ve.format_version().into(),
        dag_decl_count: ve.dag_decl_count(),
        dag_top_level_decl_count: ve.dag_top_level_decl_count(),
        axioms: ve.axioms().to_vec(),
        lms_leaf_index_q: mn.lms_signature().leaf_index_q(),
        nanoda_stack_size_bytes: r.map(Rv::nanoda_stack_size_bytes),
        nanoda_declarations_checked: r.map(Rv::nanoda_declarations_checked),
        con_ron_declarations_checked: r.map(Rv::con_ron_declarations_checked),
        leanchecker_paranoid_passed: r.map(Rv::leanchecker_paranoid_passed),
    })
}
pub fn verify_option_b_export_with_binding(
    raw: &[u8],
    man: &str,
    pk: &Pk,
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
    let ((mn, ar), base, thm, raw, ad, cs) = (
        verify_manifest_and_artifact(q)?,
        base_sw(),
        q.target_theorem,
        q.raw_ndjson,
        q.artifact_def_name,
        q.expected_candidate_ssa_blake3,
    );
    let (pd, ep, sd, sa, ss) = (
        q.prog_def_name,
        q.entry_pre_def_name,
        q.spec_def_name,
        q.spec_ast_blake3,
        q.ssa_source,
    );
    let (cand, sb3) = m(verify_optb_standalone_precheck(
        mn.semantics_closure_blake3(),
        &base.closure_blake3(),
        raw.len(),
        thm.as_bytes(),
        ad.as_bytes(),
        cs.as_bytes(),
        sd.map(str::as_bytes),
        sa.map(str::as_bytes),
        [pd.is_some() || ep.is_some(), ss.is_some()],
    ))?;
    let (dag, ty) = pthm(raw, thm)?;
    let pr = nd(mat_ast(&dag, ty, 0), E::OptbExportInvalid)?;
    let refs = cconsts(&pr);
    let mut defs = vec![Def::new(
        ad,
        Val::ByteListMatchingBlake3 {
            is_chunked_list: q.artifact_chunked,
            expected_blake3: ar,
            expected_len: q.artifact_len,
        },
    )];
    if let Some(src) = ss {
        let p = parse_ssa_checked(src, cs)?;
        let mk = |n: S, a: Ast| Def::new(n, Val::ExactDefValueAst(a));
        for (exp, tc, ast) in [
            (pd, "Prog", store_world_prog_to_optb_ast(&p)?),
            (
                ep,
                "EntryPre",
                store_world_entry_pre_to_optb_ast(p.entry_pre())?,
            ),
        ] {
            if let Some(n) = exp {
                chk(refs.contains(n), BM)?;
                defs.push(mk(n.into(), ast));
                continue;
            }
            let (n0, fq) = (defs.len(), format!("X86_64StoreWorldSem.StoreWorld{tc}"));
            defs.extend(
                refs.iter()
                    .filter(|cn| {
                        dag.get_decl_by_str(cn)
                            .filter(|x| x.kind == K::Def)
                            .and_then(|x| dag.strip_mdata_id(x.type_expr).ok())
                            .is_some_and(|x| matches!(dag.get_expr(x), Some(X::Const { name, us: _ }) if dag.names().matches_dotted_str(*name, &fq)))
                    })
                    .map(|cn| mk(cn.clone(), ast.clone())),
            );
            chk(defs.len() > n0, BM)?;
        }
    }
    if let (Some(nm), Some(expected_ast_blake3)) = (sd, sb3) {
        defs.push(Def::new(
            nm,
            Val::BehavioralSpecAstDigest {
                expected_ast_blake3,
            },
        ));
    }
    vom(
        raw,
        &mn,
        &base,
        &Bind {
            spec_id: *mn.spec_id(),
            contract_id: *mn.contract_id(),
            abi_id: *mn.abi_id(),
            candidate_ssa_blake3: cand,
            artifact_blake3: ar,
            theorem_name: thm.into(),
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
    let rq = Req {
        raw_ndjson: &ndj,
        manifest_json: &man,
        pubkey: &pk,
        resolved_sw_imports: &[],
        target_theorem: v(3),
        artifact_def_name: v(4),
        artifact_len: p.artifact_len,
        artifact_chunked: p.artifact_chunked,
        expected_candidate_ssa_blake3: v(6),
        expected_artifact_blake3: v(7),
        expected_prop_merkle_blake3: o(0),
        ssa_source: ssa.as_deref(),
        prog_def_name: o(2),
        entry_pre_def_name: o(3),
        spec_def_name: o(4),
        spec_ast_blake3: o(5),
        require_spec_verified: p.require_spec_verified,
        live_replay: rep.as_ref(),
    };
    use serde_json::to_value as tv;
    if let Some(nm) = o(8) {
        tv(certify_store_world_export(&rq, nm)?)
    } else {
        tv(verify_option_b_export_standalone(&rq)?)
    }
    .map_err(|e| werr("E_INTERNAL", format!("{e}")))
}
