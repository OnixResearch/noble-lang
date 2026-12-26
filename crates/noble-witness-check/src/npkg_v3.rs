use crate::{npkg::*, *};
use noble_pcc::pqc_lms::LmsPublicKey as PccPk;
pub use noble_pcc_elf_core::tcb_parsers::witness_verify_core as wvc;
use noble_verify_core::{
    lean_kernel_nostd::*,
    npkg_v3_core::*,
    pqc_lms::{LmsPublicKey as Pk, LmsSignature as Sig},
    ByteListLayout as Bl, OptionBNoStdExprAst as Ast,
};
use serde::Serialize;
use std::{
    collections::BTreeMap as Bm,
    path::{Path, PathBuf as Pb},
};
pub use wvc::*;
type Sm<T> = Bm<(S, S), T>;
type Wit = VerifiedNpkgV3Witness;
type Sp = VerifiedNpkgV3SymbolProof;
type Cust = ReleaseKeyCustodyProfile;
type Dcb = DeltaCodeBinding;
type Kcl = KernelCheckLimits;
type Va<'a> = NpkgV3Auth<'a>;
fn mv<T>(r: Result<T, NpkgV3Error>) -> WRes<T> {
    r.map_err(map_v3_err)
}
wit_st!(VerifiedNpkgV3SymbolProof {
    s S: symbol_name, isa_profile, target_root, spec_id, artifact_blake3, nld1_blake3;
    c usize: delta_checked_decls, delta_checked_theorems;
    v S: axioms_used, target_axioms_used;
    os S: meaning_closure_blake3;
    c u64: steps_used;
});
wit_st!(VerifiedNpkgV3Witness {
    c SS: schema, status;
    c bool: statement_bound, code_bound, authenticated, admitted, verified, spec_verified, live_replayed, independent_kernel_verified;
    s S: npkg_blake3, header_blake3, proof_table_blake3, spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, base_closure_blake3;
    c usize: exported_symbol_count, replayed_symbol_count, verified_symbol_count;
    v Sp: symbol_proofs;
});
st!(#[derive(Clone, Debug)] pub NpkgReleaseCliOptions {
    pub release_mode, strict_v3, allow_unreplayed_auth_only, require_con_ron: bool;
    pub con_ron_bin: O<Pb>;
    pub timeout_ms: u64;
    pub base_ndjson_path, admission_policy_json_path: O<S>;
    pub base_closure_blake3: O<B3>;
});
fn eval_ast(r: &str, ops: &[V3AstOp]) -> WRes<Ast> {
    use V3AstOp as P;
    let (mut k, pe) = (vec![], ec(E::PolicyInvalid));
    for &o in ops {
        let n = match o {
            P::Const(a, b) => Ast::Const(r[a..b].into()),
            P::Nat(a, b) => Ast::NatVal(r[a..b].into()),
            P::Str(a, b) => Ast::StrVal(r[a..b].into()),
            P::BVar(u) => Ast::BVar(u),
            P::Sort(u) => Ast::Sort(u),
            _ => {
                let (b, a) = (Box::new(need(k.pop(), pe)?), Box::new(need(k.pop(), pe)?));
                match o {
                    P::App => Ast::App(a, b),
                    P::Lam => Ast::Lam { ty: a, body: b },
                    _ => Ast::ForallE { ty: a, body: b },
                }
            }
        };
        k.push(n);
    }
    chk(k.len() == 1, pe)?;
    need(k.pop(), pe)
}
fn load_policy(p: &str) -> WRes<(Sm<Ast>, Sm<Dcb>, Sm<B3>, O<(SS, u64, S, S, S)>)> {
    let raw = read_bounded_utf8(p, 1 << 20, "p", ec(E::PolicyInvalid))?;
    let (mut sy, mut op) = (
        vec![V3PolicySymEntry::empty(); 4096],
        vec![V3AstOp::App; 131_072],
    );
    let pd = m(parse_v3_admission_policy_json(
        raw.as_bytes(),
        &mut sy,
        &mut op,
    ))?;
    let sl = |r: (U, U)| S::from(&raw[r.0..r.1]);
    let (mut st, mut bd, mut sp) = (Bm::new(), Bm::new(), Bm::new());
    for e in &sy[..pd.sym_count] {
        let k = (sl(e.isa), sl(e.symbol));
        if let Some((a, b)) = e.stmt_ops {
            st.insert(k.clone(), eval_ast(&raw, &op[a..b])?);
        }
        if let Some(d) = e.spec_id {
            sp.insert(k.clone(), d);
        }
        let (Some(cd), Some(mc)) = (e.code_def, e.meaning_closure) else {
            continue;
        };
        if e.code_layout != 0 {
            bd.insert(
                k,
                Dcb {
                    code_def: sl(cd),
                    code_layout: if e.code_layout == 1 {
                        Bl::FlatU8
                    } else {
                        Bl::ChunkedListU8
                    },
                    meaning_closure_blake3: mc,
                },
            );
        }
    }
    Ok((
        st,
        bd,
        sp,
        pd.bound.map(|b| {
            (
                b.model,
                b.steps_const,
                sl(b.theorem_ref),
                sl(b.exec_fn),
                sl(b.peak_stack_fn),
            )
        }),
    ))
}
pub fn map_v3_err(e: NpkgV3Error) -> WitnessCheckError {
    werr(e.code, e.message)
}
pub fn is_npkg_v3_bytes(b: &[u8]) -> bool {
    is_npkg_v3_magic(b)
}
pub fn convert_pcc_pubkey_to_core(pk: &PccPk) -> WRes<Pk> {
    Pk::from_bytes(&pk.to_bytes()).map_err(|e| werr("E_WITNESS_INVALID_PUBKEY", format!("{e}")))
}
pub fn check_pcc_lms_key_for_release(pk: &PccPk, k: Cust) -> WRes {
    m(verify_v3_release_key_custody(
        k == Cust::ProductionRelease,
        is_dev_ci_lms_pubkey_bytes(&pk.to_bytes()),
    ))
}
pub fn validate_safe_nld1_path_component(s: &str, _: &str) -> WRes {
    m(wvc::validate_safe_nld1_path_component(s.as_bytes()))
}
pub fn verify_npkg_v3_with_nostd_replay(
    nb: &[u8],
    auth: &Va<'_>,
    pol: &NpkgV3ReplayPolicy<'_>,
) -> WRes<Wit> {
    let v = mv(verify_npkg_v3_and_replay_nld1(nb, auth, pol))?;
    let (s, sb, adm, sv, h) = (
        v.structure(),
        v.statement_bound(),
        v.admitted(),
        v.spec_verified(),
        hex32,
    );
    let syms: V<_> = v
        .replayed_symbols()
        .iter()
        .map(|x| {
            let r = x.kernel_report();
            Sp {
                symbol_name: x.symbol_name().into(),
                isa_profile: x.isa_profile().as_str().into(),
                target_root: x.target_root().into(),
                spec_id: h(x.spec_id()),
                artifact_blake3: h(x.artifact_blake3()),
                nld1_blake3: h(x.nld1_blake3()),
                delta_checked_decls: r.delta_checked_decls(),
                delta_checked_theorems: r.delta_checked_theorems(),
                axioms_used: r.axioms_used().into(),
                target_axioms_used: r.target_axioms_used().unwrap_or(&[]).into(),
                meaning_closure_blake3: r.meaning_closure_blake3().map(|d| h(&d)),
                steps_used: r.steps_used(),
            }
        })
        .collect();
    let n = syms.len();
    let [hb, pb, sp, ct, ab, ar, ex, bc] = [
        s.header_blake3(),
        s.proof_table_blake3(),
        s.spec_id(),
        s.contract_id(),
        s.abi_id(),
        s.artifact_blake3(),
        s.exec_text_blake3(),
        &pol.base_checkpoint.closure_blake3(),
    ]
    .map(h);
    Ok(Wit {
        schema: NPKG_V3_WITNESS_SCHEMA,
        status: v3_witness_status(sv, sb, NPKG_SPEC_VERIFIED_STATUS),
        statement_bound: sb,
        code_bound: v.code_bound(),
        authenticated: v.authenticated(),
        admitted: adm,
        verified: adm,
        spec_verified: sv,
        live_replayed: true,
        independent_kernel_verified: v.independent_kernel_verified(),
        npkg_blake3: b3_hex(nb),
        header_blake3: hb,
        proof_table_blake3: pb,
        spec_id: sp,
        contract_id: ct,
        abi_id: ab,
        artifact_blake3: ar,
        exec_text_blake3: ex,
        exported_symbol_count: s.symbols().len(),
        replayed_symbol_count: n,
        verified_symbol_count: if sv { n } else { 0 },
        base_closure_blake3: bc,
        symbol_proofs: syms,
    })
}
macro_rules! def_v3_lms {
    ($n:ident ($($a:ident : $t:ty),*) => ($st:expr, $bd:expr)) => {
        pub fn $n(
            n: &[u8],
            p: &Pk,
            g: &Sig,
            u: Cust,
            b: &BaseEnvCheckpoint,
            $($a: $t),*
        ) -> WRes<Wit> {
            verify_npkg_v3_with_nostd_replay(
                n,
                &Va::PinnedLmsSignatureV3 { pubkey: p, signature: g, custody: u },
                &NpkgV3ReplayPolicy {
                    base_checkpoint: b,
                    expected_symbol_spec_ids: None,
                    expected_statements: $st,
                    symbol_bindings: $bd,
                    limits: Kcl::default_nostd(),
                },
            )
        }
    };
}
def_v3_lms!(verify_npkg_v3_with_lms() => (None, None));
def_v3_lms!(verify_npkg_v3_with_lms_bound(s: &Sm<Ast>) => (Some(s), None));
def_v3_lms!(verify_npkg_v3_with_lms_code_bound(s: &Sm<Ast>, d: &Sm<Dcb>) => (Some(s), Some(d)));
fn extract_sig(a: &[u8]) -> WRes<Sig> {
    ck(!a.is_empty(), E::ApprovalMissing)?;
    Sig::from_bytes(a).or_else(|_| {
        let (x, y) = m(extract_v3_approval_sig_hex_from_json(a))?;
        let s = std::str::from_utf8(&a[x..y]).map_err(|_| wve(E::ApprovalInvalid))?;
        Sig::from_hex(s).map_err(|_| wve(E::ApprovalInvalid))
    })
}
pub(crate) fn run_verify_npkg_cli_dispatch(
    req: &NpkgVerifyPolicyRequest<'_>,
    isa: O<&str>,
    o: &NpkgReleaseCliOptions,
) -> WRes<VerifiedNpkgWitness> {
    use NpkgAuthVerdict as Av;
    let (nb, (pk, pin), mb, rm, rc, eb, rf) = (
        req.npkg_bytes,
        req.auth.split(),
        MAX_BASE_NDJSON_BYTES,
        o.release_mode,
        o.require_con_ron,
        o.base_closure_blake3.as_ref(),
        E_NPKG_V3_REPLAY_FAILED,
    );
    let (hp, hn, dv) = (
        pk.is_some(),
        pin.is_some(),
        pk.is_some_and(|k| is_dev_ci_lms_pubkey_bytes(&k.to_bytes())),
    );
    if !m(verify_v3_cli_entry_gate(
        nb,
        [
            rm,
            hp,
            dv,
            o.strict_v3,
            req.replay_policy.live(),
            o.allow_unreplayed_auth_only,
        ],
    ))? {
        return verify_npkg_bytes_with_policy_for_isa(req, isa);
    }
    let raw = read_bounded_bytes(
        Path::new(need(o.base_ndjson_path.as_deref(), rf)?),
        mb,
        "b",
        "E_IO",
    )?;
    let lm = Kcl::default_nostd();
    let cp = checkpoint_base_env(&raw, BaseCheckpointRoots::AllDeclsInDag, mb as U, &lm)
        .map_err(|e| werr(rf, format!("{e}")))?;
    let s = mv(verify_npkg_v3_structural_bytes(nb))?;
    let (cb, io, ft) = (
        cp.closure_blake3(),
        isa.map(|r| NpkgCoreIsaProfile::parse_strict(r).is_some()),
        s.layout() == NpkgFatLayoutMode::FatMultiIsa,
    );
    m(verify_v3_dispatch_precheck(eb, &cb, io, [hn, ft]))?;
    let ks = pk
        .map(|k| {
            Ok((
                convert_pcc_pubkey_to_core(k)?,
                extract_sig(s.approval_slice())?,
            ))
        })
        .transpose()?;
    let (mut sy, mut sp) = (vec![], Bm::new());
    for (x, e) in s
        .symbols()
        .iter()
        .zip(s.proof_entries())
        .filter(|(x, _)| isa.is_none_or(|r| x.isa() == r))
    {
        sp.insert(x.name().into(), *e.spec_id());
        sy.push(VerifiedNpkgSymbol::from_flat(
            x,
            x.exec_offset().into(),
            e.artifact_blake3(),
        ));
    }
    ck(!sy.is_empty(), E::IsaSliceNotFound)?;
    let vp = pin.map(|p| v3_pin(p, &s, &sy, &sp)).transpose()?.flatten();
    let au = match ks.as_ref() {
        Some((pubkey, signature)) => Va::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature,
            custody: if rm {
                Cust::ProductionRelease
            } else {
                Cust::DevTestOnly
            },
        },
        None => Va::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: pin.map(|_| *s.exec_text_blake3()),
            expected_artifact_blake3: pin.map(|_| *s.artifact_blake3()),
        },
    };
    let (vw, bm) = if let Some(pol) = &o.admission_policy_json_path {
        let (st, bd, sx, bnd) = load_policy(pol)?;
        let ad = mv(verify_npkg_v3_and_admit(
            nb,
            &au,
            &NpkgV3AdmissionPolicy {
                base_checkpoint: &cp,
                expected_symbol_spec_ids: (!sx.is_empty()).then_some(&sx),
                expected_statements: &st,
                symbol_bindings: &bd,
                limits: lm,
            },
        ))?;
        let bm = bnd
            .map(|(m, n, tr, ef, pf)| {
                Ok((
                    m.into(),
                    ef,
                    pf,
                    CertifiedExecutionBound::from_admitted_npkg_v3(&ad, m, n, &tr)?,
                ))
            })
            .transpose()?;
        (ad.view().clone(), bm)
    } else {
        (
            mv(verify_npkg_v3_structural_only_unadmitted(nb, &au, &cp, lm))?,
            None,
        )
    };
    let cr = rc && {
        con_ron_backstop::replay_v3_symbols_with_con_ron(
            &s,
            &raw,
            o.con_ron_bin.as_deref(),
            o.timeout_ms,
        )?;
        true
    };
    let vk = match vw.auth_verdict() {
        Av::LmsVerified(_) | Av::HssVerified(_) => 1,
        Av::Unauthenticated | Av::KeylessBlake3Pin => 2,
    };
    let g = m(verify_witness_npkg_v3_gate(
        eb,
        &cb,
        io,
        [rm, hp, dv, hn, ft],
        [
            vw.statement_bound(),
            vw.code_bound(),
            rc,
            cr,
            vw.independent_kernel_verified(),
        ],
        sy.len() as u64,
        vk,
    ))?;
    ck(g.dev_key_rejected(), E::DevKeyForbidden)?;
    Ok(v3_wit(nb, &s, &g, sy, vp, isa.map(str::to_owned), bm))
}
