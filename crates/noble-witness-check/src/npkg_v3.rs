use crate::{npkg::*, *};
use noble_pcc::pqc_lms::LmsPublicKey as PccPk;
use noble_pcc_elf_core::tcb_parsers::cic_ev_wc_core::*;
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
pub type NpkgReleaseCliOptions = CoreNpkgReleaseCliOptions<Pb, S>;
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
fn eval_ast(r: &str, ops: &[V3AstOp]) -> WRes<Ast> {
    use V3AstOp as P;
    let pe = ec(E::PolicyInvalid);
    let mut k = V::with_capacity(m(cic_verify_v3_ast_ops_stack(ops))?);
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
    need(k.pop(), pe)
}
fn load_policy(p: &str) -> WRes<(Sm<Ast>, Sm<Dcb>, Sm<B3>, O<(SS, u64, S, S, S)>)> {
    let raw = read_bounded_utf8(p, MAX_V3_POL, "p", ec(E::PolicyInvalid))?;
    let (mut sy, mut op) = (
        vec![V3PolicySymEntry::empty(); MAX_KL_SYMS],
        vec![V3AstOp::App; MAX_V3_OPS],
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
        if let Some((ch, cd, mc)) = wc_v3_sym_binding(e) {
            bd.insert(
                k,
                Dcb {
                    code_def: sl(cd),
                    code_layout: if ch { Bl::ChunkedListU8 } else { Bl::FlatU8 },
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
    Pk::from_bytes(&pk.to_bytes()).map_err(|e| werr(E_BAD_PK, format!("{e}")))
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
    let (s, h) = (v.structure(), hex32);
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
    let av = m(wc_v3_nostd_v(
        [
            v.spec_verified(),
            v.statement_bound(),
            v.code_bound(),
            v.authenticated(),
            v.admitted(),
            v.independent_kernel_verified(),
        ],
        [s.symbols().len(), syms.len()],
    ))?;
    Ok(Wit {
        schema: NPKG_V3_WITNESS_SCHEMA,
        status: av.status(),
        statement_bound: av.statement_bound(),
        code_bound: v.code_bound(),
        authenticated: v.authenticated(),
        admitted: av.admitted(),
        verified: av.verified(),
        spec_verified: av.spec_verified(),
        live_replayed: av.live_replayed(),
        independent_kernel_verified: av.independent_kernel_verified(),
        npkg_blake3: b3_hex(nb),
        header_blake3: h(s.header_blake3()),
        proof_table_blake3: h(s.proof_table_blake3()),
        spec_id: h(s.spec_id()),
        contract_id: h(s.contract_id()),
        abi_id: h(s.abi_id()),
        artifact_blake3: h(s.artifact_blake3()),
        exec_text_blake3: h(s.exec_text_blake3()),
        exported_symbol_count: av.exported_symbol_count(),
        replayed_symbol_count: av.replayed_symbol_count(),
        verified_symbol_count: av.verified_symbol_count(),
        base_closure_blake3: h(&pol.base_checkpoint.closure_blake3()),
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
    m(cic_verify_v3_sig_nonempty(a))?;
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
    let (nb, (pk, pin), mb, rf) = (
        req.npkg_bytes,
        req.auth.split(),
        MAX_BASE_NDJSON_BYTES,
        E_NPKG_V3_REPLAY_FAILED,
    );
    let (hp, hn, dv) = (
        pk.is_some(),
        pin.is_some(),
        pk.is_some_and(|k| is_dev_ci_lms_pubkey_bytes(&k.to_bytes())),
    );
    if !m(o.entry_gate(nb, hp, dv, req.replay_policy.live()))? {
        return verify_npkg_bytes_with_policy_for_isa(req, isa);
    }
    let raw = read_bounded_bytes(
        Path::new(need(o.base_ndjson_path.as_deref(), rf)?),
        mb,
        "b",
        E_IO,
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
    m(o.dispatch_precheck(&cb, io, hn, ft))?;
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
    m(cic_verify_v3_filtered_syms_nonempty(sy.len()))?;
    let vp = pin.map(|p| v3_pin(p, &s, &sy, &sp)).transpose()?.flatten();
    let au = match ks.as_ref() {
        Some((pubkey, signature)) => Va::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature,
            custody: if o.release_mode {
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
    let cr = o.require_con_ron && {
        con_ron_backstop::replay_v3_symbols_with_con_ron(
            &s,
            &raw,
            o.con_ron_bin.as_deref(),
            o.timeout_ms,
        )?;
        true
    };
    let xl = s.exec_text_len();
    let av = m(o.finish_verdict(
        &cb,
        io,
        [
            hp,
            dv,
            hn,
            ft,
            vw.statement_bound(),
            vw.code_bound(),
            cr,
            vw.independent_kernel_verified(),
            matches!(vw.auth_verdict(), Av::LmsVerified(_) | Av::HssVerified(_)),
        ],
        sy.len(),
        [
            xl,
            uspan(xl, sy.iter().map(|x| (x.offset(), x.size()))),
            uflat(xl, s.symbols()),
        ],
    ))?;
    Ok(v3_wit(nb, &s, &av, sy, vp, isa.map(str::to_owned), bm))
}
