use crate::{npkg::*, *};
use alloc::{borrow::ToOwned, boxed::Box, collections::BTreeMap as Bm, vec, vec::Vec};
use core::ops::Deref;
use noble_pcc::pqc_lms::LmsPublicKey as PccPk;
pub use noble_pcc_elf_core::tcb_parsers::witness_verify_core as wvc;
use noble_pcc_elf_core::tcb_parsers::{cic_ev_wc_core::*, wc_pin_ssa_core as wps};
use noble_verify_core::{
    lean_kernel_nostd::*,
    npkg_v3_core::*,
    option_b_dag::decode_utf8_string,
    ports::HostIoPort,
    pqc_lms::{LmsPublicKey as Pk, LmsSignature as Sig},
    ByteListLayout as Bl, OptionBNoStdExprAst as Ast,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub use wvc::{
    E_NPKG_V3_BASE_CLOSURE_MISMATCH, NPKG_REPLAYED_STATEMENT_ONLY_STATUS,
    NPKG_REPLAYED_UNBOUND_STATUS, NPKG_SPEC_VERIFIED_STATUS,
};

pub type NpkgReleaseCliOptions = CoreNpkgReleaseCliOptions<S, S>;
pub type VerifiedNpkgV3SymbolProof = wps::CoreVerifiedNpkgV3SymbolProof<WcStr, WcVec<WcStr>>;

type Sm<T> = Bm<(S, S), T>;
type Wit = VerifiedNpkgV3Witness;
type Sp = VerifiedNpkgV3SymbolProof;
type Cust = ReleaseKeyCustodyProfile;
type Dcb = DeltaCodeBinding;
type Kcl = KernelCheckLimits;
type Va<'a> = NpkgV3Auth<'a>;

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn mv<T>(r: Result<T, NpkgV3Error>) -> WRes<T> {
    match r {
        Ok(v) => Ok(v),
        Err(e) => Err(map_v3_err(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedNpkgV3Witness(wps::CoreVerifiedNpkgV3Witness<WcStr, WcVec<Sp>>);

impl Deref for VerifiedNpkgV3Witness {
    type Target = wps::CoreVerifiedNpkgV3Witness<WcStr, WcVec<Sp>>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedNpkgV3Witness {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string(&self) -> S {
        self.0.json_str().to_owned()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn json_str(&self) -> &str {
        self.0.json_str()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn eval_ast(raw: &str, ops: &[V3AstOp]) -> WRes<Ast> {
    let cap = m(cic_verify_v3_ast_ops_stack(ops))?;
    let mut st: V<Ast> = V::with_capacity(cap);
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= ops@.len(), decreases ops@.len() - i))]
    while i < ops.len() {
        let op = ops[i];
        let n = match op {
            V3AstOp::Const(a, b) => Ast::Const(str_slice_sub(raw, a, b).to_owned()),
            V3AstOp::Nat(a, b) => Ast::NatVal(str_slice_sub(raw, a, b).to_owned()),
            V3AstOp::Str(a, b) => Ast::StrVal(str_slice_sub(raw, a, b).to_owned()),
            V3AstOp::BVar(u) => Ast::BVar(u),
            V3AstOp::Sort(u) => Ast::Sort(u),
            V3AstOp::App | V3AstOp::Lam | V3AstOp::Forall => {
                let r = Box::new(nd(st.pop(), E::PolicyInvalid)?);
                let l = Box::new(nd(st.pop(), E::PolicyInvalid)?);
                match op {
                    V3AstOp::App => Ast::App(l, r),
                    V3AstOp::Lam => Ast::Lam { ty: l, body: r },
                    _ => Ast::ForallE { ty: l, body: r },
                }
            }
        };
        st.push(n);
        i = i + 1;
    }
    nd(st.pop(), E::PolicyInvalid)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn load_policy<P: HostIoPort>(
    io: &P,
    p: &str,
) -> WRes<(Sm<Ast>, Sm<Dcb>, Sm<B3>, O<(SS, u64, S, S, S)>)> {
    let raw = read_bounded_utf8(io, p, MAX_V3_POL, "p", ec(E::PolicyInvalid))?;
    let mut sy = vec![V3PolicySymEntry::empty(); MAX_KL_SYMS];
    let mut op = vec![V3AstOp::App; MAX_V3_OPS];
    let pd = m(parse_v3_admission_policy_json(
        raw.as_str().as_bytes(),
        sy.as_mut_slice(),
        op.as_mut_slice(),
    ))?;
    let rs = raw.as_str();
    let mut st: Sm<Ast> = Bm::new();
    let mut bd: Sm<Dcb> = Bm::new();
    let mut sp: Sm<B3> = Bm::new();
    let cnt = if pd.sym_count <= sy.len() {
        pd.sym_count
    } else {
        sy.len()
    };
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= cnt <= sy@.len(), decreases cnt - i))]
    while i < cnt {
        let e = &sy[i];
        let k0 = str_slice_sub(rs, e.isa.0, e.isa.1).to_owned();
        let k1 = str_slice_sub(rs, e.symbol.0, e.symbol.1).to_owned();
        if let Some((a, b)) = e.stmt_ops {
            if a > b || b > op.len() {
                return Err(wve(E::PolicyInvalid));
            }
            let ast = eval_ast(rs, &op[a..b])?;
            let _old = st.insert((k0.clone(), k1.clone()), ast);
        }
        if let Some(d) = e.spec_id {
            let _old = sp.insert((k0.clone(), k1.clone()), d);
        }
        if let Some((ch, cd, mc)) = wc_v3_sym_binding(e) {
            let code_layout = if ch { Bl::ChunkedListU8 } else { Bl::FlatU8 };
            let _old = bd.insert(
                (k0, k1),
                Dcb {
                    code_def: str_slice_sub(rs, cd.0, cd.1).to_owned(),
                    code_layout,
                    meaning_closure_blake3: mc,
                },
            );
        }
        i = i + 1;
    }
    let bnd = match pd.bound {
        Some(b) => Some((
            b.model,
            b.steps_const,
            str_slice_sub(rs, b.theorem_ref.0, b.theorem_ref.1).to_owned(),
            str_slice_sub(rs, b.exec_fn.0, b.exec_fn.1).to_owned(),
            str_slice_sub(rs, b.peak_stack_fn.0, b.peak_stack_fn.1).to_owned(),
        )),
        None => None,
    };
    Ok((st, bd, sp, bnd))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn map_v3_err(e: NpkgV3Error) -> WitnessCheckError {
    werr(e.code, e.message)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn is_npkg_v3_bytes(b: &[u8]) -> bool {
    is_npkg_v3_magic(b)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn convert_pcc_pubkey_to_core(pk: &PccPk) -> WRes<Pk> {
    let bytes = pk.to_bytes();
    match Pk::from_bytes(bytes.as_slice()) {
        Ok(v) => Ok(v),
        Err(e) => Err(werr(E_BAD_PK, e.message)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn check_pcc_lms_key_for_release(pk: &PccPk, k: Cust) -> WRes {
    let bytes = pk.to_bytes();
    m(verify_v3_release_key_custody(
        matches!(k, Cust::ProductionRelease),
        is_dev_ci_lms_pubkey_bytes(bytes.as_slice()),
    ))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn validate_safe_nld1_path_component(s: &str, _lbl: &str) -> WRes {
    m(wvc::validate_safe_nld1_path_component(s.as_bytes()))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_with_nostd_replay(
    nb: &[u8],
    auth: &Va<'_>,
    pol: &NpkgV3ReplayPolicy<'_>,
) -> WRes<Wit> {
    let v = mv(verify_npkg_v3_and_replay_nld1(nb, auth, pol))?;
    let s = v.structure();
    let reps = v.replayed_symbols();
    let mut sp: Vec<Sp> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= reps@.len(), decreases reps@.len() - i))]
    while i < reps.len() {
        let x = &reps[i];
        let r = x.kernel_report();
        let ss = [
            ws(x.symbol_name()),
            ws(x.isa_profile().as_str()),
            ws(x.target_root()),
            ws(hex32(x.spec_id())),
            ws(hex32(x.artifact_blake3())),
            ws(hex32(x.nld1_blake3())),
        ];
        let mut ax0: Vec<WcStr> = Vec::new();
        let au = r.axioms_used();
        let mut ai: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant ai <= au@.len(), decreases au@.len() - ai))]
        while ai < au.len() {
            ax0.push(ws(au[ai].as_str()));
            ai = ai + 1;
        }
        let mut ax1: Vec<WcStr> = Vec::new();
        if let Some(tau) = r.target_axioms_used() {
            let mut ti: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant ti <= tau@.len(), decreases tau@.len() - ti))]
            while ti < tau.len() {
                ax1.push(ws(tau[ti].as_str()));
                ti = ti + 1;
            }
        }
        let mc = match r.meaning_closure_blake3() {
            Some(d) => Some(ws(hex32(&d))),
            None => None,
        };
        sp.push(Sp::from_verified(
            ss,
            [r.delta_checked_decls(), r.delta_checked_theorems()],
            [wv(ax0), wv(ax1)],
            mc,
            r.steps_used(),
        ));
        i = i + 1;
    }
    let nb3 = b3_bytes(nb);
    let bc3 = pol.base_checkpoint.closure_blake3();
    let b3s: [&B3; 9] = [
        &nb3,
        s.header_blake3(),
        s.proof_table_blake3(),
        s.spec_id(),
        s.contract_id(),
        s.abi_id(),
        s.artifact_blake3(),
        s.exec_text_blake3(),
        &bc3,
    ];
    let fl = [
        v.spec_verified(),
        v.statement_bound(),
        v.code_bound(),
        v.authenticated(),
        v.admitted(),
        v.independent_kernel_verified(),
    ];
    let sp_bytes = match sp.len().checked_mul(1024) {
        Some(val) => val,
        None => usize::MAX,
    };
    let mut sz = 8192usize.saturating_add(sp_bytes);
    if sz < 4096 {
        sz = 4096;
    }
    let mut m_meta = None;
    let mut j = S::new();
    let mut tries: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant tries <= 8, decreases 8 - tries))]
    while tries < 8 && m_meta.is_none() {
        let mut buf = vec![0u8; sz];
        let half = buf.len() / 2;
        let (out, sp_buf) = buf.as_mut_slice().split_at_mut(half);
        match wps::wc_v3_nostd_format_full_core(
            out,
            sp_buf,
            fl,
            b3s,
            s.symbols().len(),
            sp.as_slice(),
        ) {
            Ok((meta, n)) => {
                let end = if n <= out.len() { n } else { out.len() };
                m_meta = Some(meta);
                j = match decode_utf8_string(&out[0..end]) {
                    Some(val) => val,
                    None => S::new(),
                };
            }
            Err(rac::RolesAstWcCoreError::CapacityExceeded) => {
                sz = sz.saturating_add(sz);
            }
            Err(e) => return Err(rac_e(e)),
        }
        tries = tries + 1;
    }
    let meta = match m_meta {
        Some(val) => val,
        None => return Err(rac_e(rac::RolesAstWcCoreError::CapacityExceeded)),
    };
    let h9 = [
        ws(hex32(b3s[0])),
        ws(hex32(b3s[1])),
        ws(hex32(b3s[2])),
        ws(hex32(b3s[3])),
        ws(hex32(b3s[4])),
        ws(hex32(b3s[5])),
        ws(hex32(b3s[6])),
        ws(hex32(b3s[7])),
        ws(hex32(b3s[8])),
    ];
    Ok(VerifiedNpkgV3Witness(
        wps::CoreVerifiedNpkgV3Witness::from_verified(meta, h9, wv(sp), ws(j)),
    ))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_with_lms(
    n: &[u8],
    p: &Pk,
    g: &Sig,
    u: Cust,
    b: &BaseEnvCheckpoint,
) -> WRes<Wit> {
    let auth = Va::PinnedLmsSignatureV3 {
        pubkey: p,
        signature: g,
        custody: u,
    };
    let pol = NpkgV3ReplayPolicy {
        base_checkpoint: b,
        expected_symbol_spec_ids: None,
        expected_statements: None,
        symbol_bindings: None,
        limits: Kcl::default_nostd(),
    };
    verify_npkg_v3_with_nostd_replay(n, &auth, &pol)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_with_lms_bound(
    n: &[u8],
    p: &Pk,
    g: &Sig,
    u: Cust,
    b: &BaseEnvCheckpoint,
    s: &Sm<Ast>,
) -> WRes<Wit> {
    let auth = Va::PinnedLmsSignatureV3 {
        pubkey: p,
        signature: g,
        custody: u,
    };
    let pol = NpkgV3ReplayPolicy {
        base_checkpoint: b,
        expected_symbol_spec_ids: None,
        expected_statements: Some(s),
        symbol_bindings: None,
        limits: Kcl::default_nostd(),
    };
    verify_npkg_v3_with_nostd_replay(n, &auth, &pol)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_npkg_v3_with_lms_code_bound(
    n: &[u8],
    p: &Pk,
    g: &Sig,
    u: Cust,
    b: &BaseEnvCheckpoint,
    s: &Sm<Ast>,
    d: &Sm<Dcb>,
) -> WRes<Wit> {
    let auth = Va::PinnedLmsSignatureV3 {
        pubkey: p,
        signature: g,
        custody: u,
    };
    let pol = NpkgV3ReplayPolicy {
        base_checkpoint: b,
        expected_symbol_spec_ids: None,
        expected_statements: Some(s),
        symbol_bindings: Some(d),
        limits: Kcl::default_nostd(),
    };
    verify_npkg_v3_with_nostd_replay(n, &auth, &pol)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn extract_sig(a: &[u8]) -> WRes<Sig> {
    m(cic_verify_v3_sig_nonempty(a))?;
    if let Ok(sig) = Sig::from_bytes(a) {
        return Ok(sig);
    }
    let (x, y) = match wps::extract_v3_sig_hex_span_core(a) {
        Ok(v) => v,
        Err(e) => return Err(wps_e(e)),
    };
    if x > y || y > a.len() {
        return Err(wve(E::ApprovalInvalid));
    }
    let hs = match decode_utf8_string(&a[x..y]) {
        Some(v) => v,
        None => return Err(wve(E::ApprovalInvalid)),
    };
    match Sig::from_hex(hs.as_str()) {
        Ok(sig) => Ok(sig),
        Err(_) => Err(wve(E::ApprovalInvalid)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn run_verify_npkg_cli_dispatch<P: HostIoPort>(
    io: &P,
    req: &NpkgVerifyPolicyRequest<'_>,
    isa: O<&str>,
    o: &NpkgReleaseCliOptions,
) -> WRes<VerifiedNpkgWitness> {
    use NpkgAuthVerdict as Av;
    let nb = req.npkg_bytes;
    let (pk, pin) = req.auth.split();
    let mb = MAX_BASE_NDJSON_BYTES;
    let rf = E_NPKG_V3_REPLAY_FAILED;
    let hp = pk.is_some();
    let hn = pin.is_some();
    let dv = match pk {
        Some(k) => {
            let kb = k.to_bytes();
            is_dev_ci_lms_pubkey_bytes(kb.as_slice())
        }
        None => false,
    };
    if !m(o.entry_gate(nb, hp, dv, req.replay_policy.live()))? {
        return verify_npkg_bytes_with_policy_for_isa(req, isa);
    }
    let base_p: Option<&str> = match &o.base_ndjson_path {
        Some(s) => Some(s.as_str()),
        None => None,
    };
    let raw = read_bounded_bytes(io, need(base_p, rf)?, mb, "b", E_IO)?;
    let lm = Kcl::default_nostd();
    let cp = match checkpoint_base_env(
        raw.as_slice(),
        BaseCheckpointRoots::AllDeclsInDag,
        mb as U,
        &lm,
    ) {
        Ok(v) => v,
        Err(e) => return Err(werr(rf, e.message)),
    };
    let s = mv(verify_npkg_v3_structural_bytes(nb))?;
    let cb = cp.closure_blake3();
    let io_ok = match isa {
        Some(r) => Some(NpkgCoreIsaProfile::parse_strict(r).is_some()),
        None => None,
    };
    let ft = matches!(s.layout(), NpkgFatLayoutMode::FatMultiIsa);
    m(o.dispatch_precheck(&cb, io_ok, hn, ft))?;
    let ks = match pk {
        Some(k) => Some((
            convert_pcc_pubkey_to_core(k)?,
            extract_sig(s.approval_slice())?,
        )),
        None => None,
    };
    let syms = s.symbols();
    let ents = s.proof_entries();
    let n_pair = if syms.len() < ents.len() {
        syms.len()
    } else {
        ents.len()
    };
    let mut sy: Vec<VerifiedNpkgSymbol> = Vec::new();
    let mut sp: Bm<S, B3> = Bm::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= n_pair <= syms@.len(), n_pair <= ents@.len(), decreases n_pair - i))]
    while i < n_pair {
        let x = &syms[i];
        let e = &ents[i];
        let keep = match isa {
            Some(r) => x.isa() == r,
            None => true,
        };
        if keep {
            let _old = sp.insert(x.name().to_owned(), *e.spec_id());
            sy.push(sym_from_flat(
                x,
                x.exec_offset() as u64,
                e.artifact_blake3(),
            ));
        }
        i = i + 1;
    }
    match wps::verify_v3_filtered_syms_core(sy.len()) {
        Ok(()) => {}
        Err(e) => return Err(wps_e(e)),
    }
    let vp = match pin {
        Some(p) => v3_pin(p, &s, sy.as_slice(), &sp)?,
        None => None,
    };
    let custody = if o.release_mode {
        Cust::ProductionRelease
    } else {
        Cust::DevTestOnly
    };
    let au = match ks.as_ref() {
        Some((pubkey, signature)) => Va::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        },
        None => Va::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: if pin.is_some() {
                Some(*s.exec_text_blake3())
            } else {
                None
            },
            expected_artifact_blake3: if pin.is_some() {
                Some(*s.artifact_blake3())
            } else {
                None
            },
        },
    };
    let (vw_sb, vw_cb, vw_ikv, vw_lms, bm) = if let Some(pol) = &o.admission_policy_json_path {
        let (st, bd, sx, bnd) = load_policy(io, pol.as_str())?;
        let exp_sx = if !sx.is_empty() { Some(&sx) } else { None };
        let ap = NpkgV3AdmissionPolicy {
            base_checkpoint: &cp,
            expected_symbol_spec_ids: exp_sx,
            expected_statements: &st,
            symbol_bindings: &bd,
            limits: lm,
        };
        let ad = mv(verify_npkg_v3_and_admit(nb, &au, &ap))?;
        let bm_v = match bnd {
            Some((m_str, n_steps, tr, ef, pf)) => Some((
                m_str.to_owned(),
                ef,
                pf,
                CertifiedExecutionBound::from_admitted_npkg_v3(&ad, m_str, n_steps, tr.as_str())?,
            )),
            None => None,
        };
        let vw = ad.view();
        (
            vw.statement_bound(),
            vw.code_bound(),
            vw.independent_kernel_verified(),
            matches!(vw.auth_verdict(), Av::LmsVerified(_) | Av::HssVerified(_)),
            bm_v,
        )
    } else {
        let vw = mv(verify_npkg_v3_structural_only_unadmitted(nb, &au, &cp, lm))?;
        (
            vw.statement_bound(),
            vw.code_bound(),
            vw.independent_kernel_verified(),
            matches!(vw.auth_verdict(), Av::LmsVerified(_) | Av::HssVerified(_)),
            None,
        )
    };
    let cr = if o.require_con_ron {
        let cb_ref: Option<&str> = match &o.con_ron_bin {
            Some(x) => Some(x.as_str()),
            None => None,
        };
        let _ = con_ron_backstop::replay_v3_symbols_with_con_ron(
            io,
            &s,
            raw.as_slice(),
            cb_ref,
            o.timeout_ms,
        )?;
        true
    } else {
        false
    };
    let xl = s.exec_text_len();
    let mut sb_sp = vec![(0u32, 0u32); sy.len()];
    let fl = [hp, dv, hn, ft, vw_sb, vw_cb, cr, vw_ikv, vw_lms];
    let av = m(wps::wc_v3_finish_verdict_syms_core(
        o,
        &cb,
        io_ok,
        fl,
        sy.as_slice(),
        sb_sp.as_mut_slice(),
        xl,
        uflat(xl, syms),
    ))?;
    let isa_o = match isa {
        Some(x) => Some(x.to_owned()),
        None => None,
    };
    Ok(v3_wit(nb, &s, &av, sy, vp, isa_o, bm))
}
