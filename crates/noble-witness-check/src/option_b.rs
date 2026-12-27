use crate::{npkg::*, *};
use alloc::{
    borrow::ToOwned, boxed::Box, collections::BTreeSet as Bs, string::String, vec, vec::Vec,
};
use core::ops::Deref;
use noble_pcc::{
    pcc_elf::*,
    pqc_lms::*,
    release::{option_b_sandbox::*, spec_manifest::*, *},
};
use noble_pcc_elf_core::{
    pqc_lms_core::ct_root_eq,
    tcb_parsers::{cic_ev_wc_core::*, roles_ast_wc_core as rac, wc_pin_ssa_core as wps},
};
use noble_ssa_ast::*;
use noble_verify_core::{
    option_b_dag::*, ports::HostIoPort, witness_envelope::mini_json::escape_json_string,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod certification;
pub use certification::certify_store_world_export;

#[cfg_attr(verus_keep_ghost, verus_verify)]
const BM: SS = "E_OPTB_BINDING_MISMATCH";

pub type LiveReplayConfig = CoreLiveReplayConfig<S>;
pub type OptionBStandaloneRequest<'a> =
    CoreOptionBStandaloneRequest<'a, LmsPublicKey, SwImportId, LiveReplayConfig>;

type Wit = VerifiedOptionBExportWitness;
type Req<'a> = OptionBStandaloneRequest<'a>;
type Ast = OptionBExprAst;
type Bind = OptionBTargetBinding;
type Def = OptionBExpectedDef;
type Val = OptionBExpectedDefValue;
type Inner = wps::CoreOptbWitnessInner<WcStr>;

/// ```compile_fail,E0451
/// use noble_witness_check::{VerifiedOptionBExportWitness as W, WitnessVerificationDepth as D};
/// fn forge() -> W {
///     W { admitted: false, independent_kernel_verified: false, export_blake3: String::new(),
///         verification_depth: D::SpecVerified, inner: todo!() }
/// }
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedOptionBExportWitness {
    admitted: bool,
    independent_kernel_verified: bool,
    export_blake3: String,
    verification_depth: VerificationDepth,
    inner: Inner,
}

impl Deref for Wit {
    type Target = Inner;
    fn deref(&self) -> &Inner {
        &self.inner
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Wit {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn proven_execution_bound(&self) -> O<&CertifiedExecutionBound> {
        None
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn admitted(&self) -> bool {
        self.admitted
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verification_depth(&self) -> VerificationDepth {
        self.verification_depth
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn export_blake3(&self) -> &str {
        self.export_blake3.as_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn json_str(&self) -> &str {
        self.inner.json_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string(&self) -> S {
        self.inner.json_str().to_owned()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn base_sw() -> OptionBPinnedBaseClosure {
    OptionBPinnedBaseClosure::compiled_in_store_world()
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn parse_ssa_checked(s: &str, exp: &str) -> WRes<StoreWorldSsaProgram> {
    let p = match parse_store_world_ssa_with_resolver(
        s,
        &BuiltinCalleeResolver::with_builtin_proved_kernels(),
    ) {
        Ok(v) => v,
        Err(e) => return Err(werr(E_OPTB_SSA, e.message)),
    };
    chk(p.ssa_blake3() == exp, BM)?;
    Ok(p)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) fn verify_manifest_and_artifact(q: &Req<'_>) -> WRes<(VerifiedSpecProfileManifest, B3)> {
    let mn = verify_spec_profile_manifest_json(q.manifest_json, q.pubkey, q.resolved_sw_imports)?;
    let ar = m(q.verify_manifest_pins(mn.target_theorem_ast_blake3()))?;
    Ok((mn, ar))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn cconsts_both(e: &Ast) -> (Bs<S>, Vec<S>) {
    let mut set: Bs<S> = Bs::new();
    let mut list: Vec<S> = Vec::new();
    let mut st: Vec<&Ast> = vec![e];
    let mut steps: usize = 0;
    let max_steps: usize = 65_536;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant steps <= max_steps, decreases max_steps - steps))]
    while steps < max_steps {
        let c = match st.pop() {
            Some(v) => v,
            None => break,
        };
        match c {
            Ast::Const(n) => {
                if set.insert(n.clone()) {
                    list.push(n.clone());
                }
            }
            Ast::ConstLevels(n, _) => {
                if set.insert(n.clone()) {
                    list.push(n.clone());
                }
            }
            Ast::App(f, a) => {
                st.push(&**f);
                st.push(&**a);
            }
            Ast::Lam { ty, body } => {
                st.push(&**ty);
                st.push(&**body);
            }
            Ast::ForallE { ty, body } => {
                st.push(&**ty);
                st.push(&**body);
            }
            Ast::LetE { ty, val, body } => {
                st.push(&**ty);
                st.push(&**val);
                st.push(&**body);
            }
            Ast::Proj {
                type_name: n,
                idx: _,
                struct_expr: s,
            } => {
                if set.insert(n.clone()) {
                    list.push(n.clone());
                }
                st.push(&**s);
            }
            Ast::BVar(_) | Ast::Sort(_) | Ast::NatVal(_) | Ast::StrVal(_) => {}
        }
        steps = steps + 1;
    }
    (set, list)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn ei(e: OptionBNoStdError) -> WitnessCheckError {
    werr(ec(E::OptbExportInvalid), e.message)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn pthm(raw: &[u8], thm: &str) -> WRes<(ExportDag, u64)> {
    let d = match ExportDag::parse_ndjson(raw, MAX_OPTB_EXP) {
        Ok(v) => v,
        Err(e) => return Err(ei(e)),
    };
    let decl = match d.get_decl_by_str(thm) {
        Some(x) => {
            if cic_optb_is_thm_decl(x.kind) {
                x
            } else {
                return Err(werr(E_OPTB_TM, E_OPTB_TM.to_owned()));
            }
        }
        None => return Err(werr(E_OPTB_TM, E_OPTB_TM.to_owned())),
    };
    let t = decl.type_expr;
    Ok((d, t))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn compute_optb_theorem_ast_blake3_from_ndjson(r: &[u8], t: &str) -> WRes<B3> {
    let (d, x) = pthm(r, t)?;
    match d.expr_merkle_digest(x) {
        Ok(v) => Ok(v),
        Err(e) => Err(ei(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(decreases rem))]
fn mat_ast_bounded(d: &ExportDag, id: u64, k: U, rem: U) -> O<Ast> {
    if rem == 0 {
        return None;
    }
    let nk = match rac::optb_mat_next_depth_core(k) {
        Some(v) => v,
        None => return None,
    };
    let next_rem = rem - 1;
    let stripped = match d.strip_mdata_id(id) {
        Ok(v) => v,
        Err(_) => return None,
    };
    let ex = match d.get_expr(stripped) {
        Some(v) => v,
        None => return None,
    };
    match ex {
        ExportExpr::BVar(i) => Some(Ast::BVar(*i)),
        ExportExpr::Sort(l) => match d.level_nat_val(*l) {
            Some(v) => Some(Ast::Sort(v)),
            None => None,
        },
        ExportExpr::Const { name, us: _ } => Some(Ast::Const(d.names().display(*name))),
        ExportExpr::App { fn_expr, arg_expr } => {
            let fv = match mat_ast_bounded(d, *fn_expr, nk, next_rem) {
                Some(v) => v,
                None => return None,
            };
            let av = match mat_ast_bounded(d, *arg_expr, nk, next_rem) {
                Some(v) => v,
                None => return None,
            };
            Some(Ast::App(Box::new(fv), Box::new(av)))
        }
        ExportExpr::Lam {
            ty,
            body,
            binder_name: _,
            binder_info: _,
        } => {
            let tv = match mat_ast_bounded(d, *ty, nk, next_rem) {
                Some(v) => v,
                None => return None,
            };
            let bv = match mat_ast_bounded(d, *body, nk, next_rem) {
                Some(v) => v,
                None => return None,
            };
            Some(Ast::Lam {
                ty: Box::new(tv),
                body: Box::new(bv),
            })
        }
        ExportExpr::ForallE {
            ty,
            body,
            binder_name: _,
            binder_info: _,
        } => {
            let tv = match mat_ast_bounded(d, *ty, nk, next_rem) {
                Some(v) => v,
                None => return None,
            };
            let bv = match mat_ast_bounded(d, *body, nk, next_rem) {
                Some(v) => v,
                None => return None,
            };
            Some(Ast::ForallE {
                ty: Box::new(tv),
                body: Box::new(bv),
            })
        }
        ExportExpr::LetE {
            ty,
            val,
            body,
            decl_name: _,
            nondep: _,
        } => {
            let tv = match mat_ast_bounded(d, *ty, nk, next_rem) {
                Some(v) => v,
                None => return None,
            };
            let vv = match mat_ast_bounded(d, *val, nk, next_rem) {
                Some(v) => v,
                None => return None,
            };
            let bv = match mat_ast_bounded(d, *body, nk, next_rem) {
                Some(v) => v,
                None => return None,
            };
            Some(Ast::LetE {
                ty: Box::new(tv),
                val: Box::new(vv),
                body: Box::new(bv),
            })
        }
        ExportExpr::Proj {
            type_name,
            idx,
            struct_expr,
        } => {
            let sv = match mat_ast_bounded(d, *struct_expr, nk, next_rem) {
                Some(v) => v,
                None => return None,
            };
            Some(Ast::Proj {
                type_name: d.names().display(*type_name),
                idx: *idx,
                struct_expr: Box::new(sv),
            })
        }
        ExportExpr::Lit(ExportLit::NatVal(s)) => Some(Ast::NatVal(s.clone())),
        ExportExpr::Lit(ExportLit::StrVal(s)) => Some(Ast::StrVal(s.clone())),
        ExportExpr::MData { inner } => mat_ast_bounded(d, *inner, nk, next_rem),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn vom<P: HostIoPort>(
    io: &P,
    raw: &[u8],
    mn: &VerifiedSpecProfileManifest,
    base: &OptionBPinnedBaseClosure,
    b: &Bind,
    pr: &Ast,
    refs: &Bs<S>,
    live: O<&LiveReplayConfig>,
    rs: bool,
) -> WRes<Wit> {
    let bb = base.closure_blake3();
    let mt = mn.target_theorem_ast_blake3();
    let ms = mn.semantics_closure_blake3();
    let mut rh: Vec<bool> = Vec::new();
    let mut eq: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= b.expected_defs@.len(), decreases b.expected_defs@.len() - i))]
    while i < b.expected_defs.len() {
        let d = &b.expected_defs[i];
        match &d.expected {
            Val::ByteListMatchingBlake3 {
                expected_blake3: e,
                is_chunked_list: _,
                expected_len: _,
            } => {
                rh.push(refs.contains(&d.name));
                eq.push(ct_root_eq(e, &b.artifact_blake3));
            }
            Val::ExactDefValueAst(_)
            | Val::CompanionTheoremAst(_)
            | Val::BehavioralSpecAstDigest {
                expected_ast_blake3: _,
            } => {}
        }
        i = i + 1;
    }
    let mn_spec = mn.spec_id();
    let mn_contract = mn.contract_id();
    let mn_abi = mn.abi_id();
    let bi = [&b.spec_id, &b.contract_id, &b.abi_id];
    let (ro, ok) = match rac::verify_wc_optb_precheck_core(
        rh.as_slice(),
        eq.as_slice(),
        [mn_spec, mn_contract, mn_abi, ms],
        [bi[0], bi[1], bi[2], &bb],
    ) {
        Ok(v) => v,
        Err(e) => return Err(rac_e(e)),
    };
    let ve = verify_option_b_export(io, raw, b, pr, base)?;
    let ta = ve.target_theorem_ast_blake3();
    let bc = ve.base_closure_blake3();
    let eb = ve.export_blake3();
    let d = ve.verification_depth();
    let rep = match live {
        Some(k) => {
            if wps::optb_live_replay_eligible_core(true, mt, &ta, ms, &bc) {
                let trust = LeanTrustOptions {
                    expected_lean_blake3: None,
                    expected_libleanshared_blake3: None,
                    expected_lean_sha256: None,
                    expected_libleanshared_sha256: None,
                    expected_source_closure: None,
                    allow_unpinned_lean: false,
                    allow_unpinned_semantics: false,
                    require_pinned_oleans: false,
                    allow_unpinned_base_cache: false,
                    expected_olean_blake3: alloc::collections::BTreeMap::new(),
                };
                let tc = match PinnedToolchain::verify(io, k.lean_bin.as_str(), &trust) {
                    Ok(v) => v,
                    Err(e) => {
                        ve.sealed_export().cleanup(io);
                        return Err(e);
                    }
                };
                match replay_option_b_export_triple_kernel(io, &ve, &tc, k.timeout_ms) {
                    Ok(v) => Some(v),
                    Err(e) => {
                        ve.sealed_export().cleanup(io);
                        return Err(e);
                    }
                }
            } else {
                None
            }
        }
        None => None,
    };
    ve.sealed_export().cleanup(io);
    let rp = match rep.as_ref() {
        Some(x) => {
            let tm = x.trust_model().as_bytes();
            let ns = x.nanoda_stack_size_bytes();
            let ndc = x.nanoda_declarations_checked();
            let cdc = x.con_ron_declarations_checked();
            let lcp = x.leanchecker_paranoid_passed();
            Some((tm, ns, ndc, cdc, lcp))
        }
        None => None,
    };
    let dj = escape_json_string(d.as_str());
    let ve_ax = ve.axioms();
    let mut ax: Vec<&[u8]> = Vec::new();
    let mut ai: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ai <= ve_ax@.len(), decreases ve_ax@.len() - ai))]
    while ai < ve_ax.len() {
        ax.push(ve_ax[ai].as_str().as_bytes());
        ai = ai + 1;
    }
    let lb0 = b.theorem_name.as_str().as_bytes();
    let lb1 = mn.manifest_blake3_hex().as_bytes();
    let lb2 = base.closure_id().as_bytes();
    let lb3 = ve.format_version().as_bytes();
    let lb: [&[u8]; 4] = [lb0, lb1, lb2, lb3];
    let b6 = [
        bi[0],
        bi[1],
        bi[2],
        &b.candidate_ssa_blake3,
        &b.artifact_blake3,
        &eb,
    ];
    let q0 = mn.lms_signature().leaf_index_q();
    let c0 = ve.dag_decl_count();
    let c1 = ve.dag_top_level_decl_count();
    let cnt = [c0, c1];
    let mut sz: usize = 4096;
    let mut tries: usize = 0;
    let mut res_a = false;
    let mut res_ik = false;
    let mut res_m: Option<rac::CoreOptbMetaCopy> = None;
    let mut res_j = S::new();
    let mut done = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant tries <= 8, decreases 8 - tries))]
    while tries < 8 && !done {
        let mut buf = vec![0u8; sz];
        match wps::wc_optb_verify_and_format_with_meta_core(
            buf.as_mut_slice(),
            [mt, ms],
            [&ta, &bc],
            [ro, ok, rs],
            q0,
            dj.as_str().as_bytes(),
            lb,
            b6,
            cnt,
            ax.as_slice(),
            rp,
        ) {
            Ok((a, ik, meta, n)) => {
                let end = if n <= buf.len() { n } else { buf.len() };
                res_a = a;
                res_ik = ik;
                res_m = Some(meta);
                res_j = match decode_utf8_string(&buf[0..end]) {
                    Some(v) => v,
                    None => S::new(),
                };
                done = true;
            }
            Err(rac::RolesAstWcCoreError::CapacityExceeded) => {
                sz = sz.saturating_add(sz);
            }
            Err(e) => return Err(rac_e(e)),
        }
        tries = tries + 1;
    }
    let meta = match res_m {
        Some(v) => v,
        None => return Err(rac_e(rac::RolesAstWcCoreError::CapacityExceeded)),
    };
    Ok(Wit {
        admitted: res_a,
        independent_kernel_verified: res_ik,
        export_blake3: hex32(&eb),
        verification_depth: d,
        inner: Inner::from_verified(meta, ws(b.theorem_name.as_str()), ws(hex32(&ta)), ws(res_j)),
    })
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_option_b_export_with_binding<P: HostIoPort>(
    io: &P,
    raw: &[u8],
    man: &str,
    pk: &LmsPublicKey,
    imps: &[SwImportId],
    b: &Bind,
    pr: &Ast,
    live: O<&LiveReplayConfig>,
) -> WRes<Wit> {
    let mn = verify_spec_profile_manifest_json(man, pk, imps)?;
    let (refs, _) = cconsts_both(pr);
    vom(io, raw, &mn, &base_sw(), b, pr, &refs, live, false)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn push_ssa_def_binding(
    dag: &ExportDag,
    refs: &Bs<S>,
    ref_list: &[S],
    exp: O<&str>,
    ep: bool,
    ast: Ast,
    defs: &mut Vec<Def>,
) -> WRes<()> {
    if let Some(n) = exp {
        let nk = n.to_owned();
        match wps::verify_optb_explicit_def_ref_core(refs.contains(&nk)) {
            Ok(()) => {}
            Err(e) => return Err(wps_e(e)),
        }
        defs.push(Def {
            name: nk,
            expected: Val::ExactDefValueAst(ast),
        });
        return Ok(());
    }
    let n0 = defs.len();
    let fq = cic_optb_store_world_type_str(ep);
    let mut ri: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ri <= ref_list@.len(), decreases ref_list@.len() - ri))]
    while ri < ref_list.len() {
        let cn = &ref_list[ri];
        let matches_fq = match dag.get_decl_by_str(cn.as_str()) {
            Some(x) => {
                if cic_optb_is_def_decl(x.kind) {
                    match dag.strip_mdata_id(x.type_expr) {
                        Ok(tid) => match dag.get_expr(tid) {
                            Some(ExportExpr::Const { name, us: _ }) => {
                                dag.names().matches_dotted_str(*name, fq)
                            }
                            _ => false,
                        },
                        Err(_) => false,
                    }
                } else {
                    false
                }
            }
            None => false,
        };
        if matches_fq {
            defs.push(Def {
                name: cn.clone(),
                expected: Val::ExactDefValueAst(ast.clone_ast()),
            });
        }
        ri = ri + 1;
    }
    match wps::verify_optb_discovery_grew_core(defs.len(), n0) {
        Ok(()) => Ok(()),
        Err(e) => Err(wps_e(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_option_b_export_standalone<P: HostIoPort>(io: &P, q: &Req<'_>) -> WRes<Wit> {
    let ma = verify_manifest_and_artifact(q)?;
    let mn = ma.0;
    let ar = ma.1;
    let base = base_sw();
    let base_b3 = base.closure_blake3();
    let pre = m(q.precheck(mn.semantics_closure_blake3(), &base_b3))?;
    let cand = pre.0;
    let sb3 = pre.1;
    let dt = pthm(q.raw_ndjson, q.target_theorem)?;
    let dag = dt.0;
    let ty = dt.1;
    let pr = nd(mat_ast_bounded(&dag, ty, 0, 512), E::OptbExportInvalid)?;
    let cc = cconsts_both(&pr);
    let refs = cc.0;
    let ref_list = cc.1;
    let mut defs: Vec<Def> = Vec::new();
    defs.push(Def {
        name: q.artifact_def_name.to_owned(),
        expected: Val::ByteListMatchingBlake3 {
            is_chunked_list: q.artifact_chunked,
            expected_blake3: ar,
            expected_len: q.artifact_len,
        },
    });
    if let Some(src) = q.ssa_source {
        let p = parse_ssa_checked(src, q.expected_candidate_ssa_blake3)?;
        let prog_ast = store_world_prog_to_optb_ast(&p)?;
        let ep_ast = store_world_entry_pre_to_optb_ast(p.entry_pre())?;
        push_ssa_def_binding(
            &dag,
            &refs,
            ref_list.as_slice(),
            q.prog_def_name,
            false,
            prog_ast,
            &mut defs,
        )?;
        push_ssa_def_binding(
            &dag,
            &refs,
            ref_list.as_slice(),
            q.entry_pre_def_name,
            true,
            ep_ast,
            &mut defs,
        )?;
    }
    if let Some(nm) = q.spec_def_name {
        if let Some(expected_ast_blake3) = sb3 {
            defs.push(Def {
                name: nm.to_owned(),
                expected: Val::BehavioralSpecAstDigest {
                    expected_ast_blake3,
                },
            });
        }
    }
    let bind = Bind {
        spec_id: *mn.spec_id(),
        contract_id: *mn.contract_id(),
        abi_id: *mn.abi_id(),
        candidate_ssa_blake3: cand,
        artifact_blake3: ar,
        theorem_name: q.target_theorem.to_owned(),
        expected_defs: defs,
    };
    vom(
        io,
        q.raw_ndjson,
        &mn,
        &base,
        &bind,
        &pr,
        &refs,
        q.live_replay,
        q.require_spec_verified,
    )
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn opt_arg_at<'a>(rest: &'a [S], opt: &[O<U>], idx: usize) -> O<&'a str> {
    if idx < opt.len() {
        match opt[idx] {
            Some(k) => {
                if k < rest.len() {
                    Some(rest[k].as_str())
                } else {
                    None
                }
            }
            None => None,
        }
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn run_verify_option_b_export_cli<P: HostIoPort>(
    io: &P,
    rest: &[S],
    tc: &ToolchainSearchEnv,
) -> WRes<String> {
    let mut rb: Vec<&[u8]> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= rest@.len(), decreases rest@.len() - i))]
    while i < rest.len() {
        rb.push(rest[i].as_str().as_bytes());
        i = i + 1;
    }
    let p = m(parse_optb_cli_args(rb.as_slice()))?;
    let i0 = p.req[0];
    let i1 = p.req[1];
    let i2 = p.req[2];
    let i3 = p.req[3];
    let i4 = p.req[4];
    let i6 = p.req[6];
    let i7 = p.req[7];
    if i0 >= rest.len()
        || i1 >= rest.len()
        || i2 >= rest.len()
        || i3 >= rest.len()
        || i4 >= rest.len()
        || i6 >= rest.len()
        || i7 >= rest.len()
    {
        return Err(werr("E_USAGE", "optb req arg oob".to_owned()));
    }
    let v0 = rest[i0].as_str();
    let v1 = rest[i1].as_str();
    let v2 = rest[i2].as_str();
    let v3 = rest[i3].as_str();
    let v4 = rest[i4].as_str();
    let v6 = rest[i6].as_str();
    let v7 = rest[i7].as_str();
    let ndj = match io.read_file(v0, None) {
        Ok(val) => val,
        Err(e) => return Err(io_e_str("n", e.message.as_str())),
    };
    let man = read_text(io, v1, "m")?;
    let pk = parse_lms_pubkey_hex(v2)?;
    let ssa: Option<String> = match opt_arg_at(rest, p.opt.as_slice(), 1) {
        Some(f) => {
            let txt = read_text(io, f, "s")?;
            Some(txt)
        }
        None => None,
    };
    let ssa_ref: Option<&str> = match &ssa {
        Some(s) => Some(s.as_str()),
        None => None,
    };
    let rep = if p.live_replay {
        let lean_bin = match opt_arg_at(rest, p.opt.as_slice(), 6) {
            Some(s) => s.to_owned(),
            None => resolve_default_lean_bin(io, tc),
        };
        Some(LiveReplayConfig {
            lean_bin,
            timeout_ms: p.timeout_ms,
        })
    } else {
        None
    };
    let o0 = opt_arg_at(rest, p.opt.as_slice(), 0);
    let o2 = opt_arg_at(rest, p.opt.as_slice(), 2);
    let o3 = opt_arg_at(rest, p.opt.as_slice(), 3);
    let o4 = opt_arg_at(rest, p.opt.as_slice(), 4);
    let o5 = opt_arg_at(rest, p.opt.as_slice(), 5);
    let rq = Req::from_cli_parsed(
        &p,
        ndj.as_slice(),
        man.as_str(),
        &pk,
        [v3, v4, v6, v7],
        [o0, ssa_ref, o2, o3, o4, o5],
        rep.as_ref(),
    );
    if let Some(nm) = opt_arg_at(rest, p.opt.as_slice(), 8) {
        let rec = certify_store_world_export(io, &rq, nm)?;
        Ok(rec.to_json_string_pretty())
    } else {
        let wit = verify_option_b_export_standalone(io, &rq)?;
        Ok(wit.json_str().to_owned())
    }
}
