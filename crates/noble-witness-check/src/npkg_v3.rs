use crate::{npkg::*, *};
use noble_pcc::pqc_lms::LmsPublicKey as PccPk;
use noble_pcc_elf_core::npkg_header_core::NPKG_MAGIC_V3;
use noble_verify_core::{
    lean_kernel_nostd::*,
    npkg_v3_core::*,
    pqc_lms::{LmsPublicKey as Pk, LmsSignature as Sig},
    ByteListLayout as Bl, OptionBNoStdExprAst as Ast,
};
use serde::{Deserialize, Serialize};
use serde_json::Value as Jv;
use std::{
    collections::BTreeMap as Bm,
    path::{Path, PathBuf},
};
macro_rules! pc {
    ($v:vis $($n:ident = $x:expr),+ $(,)?) => { $($v const $n: SS = $x;)+ };
}
pc!(pub
    NPKG_V3_WITNESS_SCHEMA = "noble-witness-check-npkg-v3/v1",
    NPKG_SPEC_VERIFIED_STATUS = "spec_verified",
    NPKG_REPLAYED_STATEMENT_ONLY_STATUS = "replayed_statement_bound_unadmitted",
    NPKG_REPLAYED_UNBOUND_STATUS = "replayed_unbound_unadmitted",
    NPKG_V3_ADMISSION_POLICY_SCHEMA = "noble-npkg-v3-admission-policy/v1",
    E_NPKG_V3_BASE_CLOSURE_MISMATCH = "E_NPKG_V3_BASE_CLOSURE_MISMATCH"
);
pub const MAX_BASE_NDJSON_BYTES: u64 = 64 << 20;
pc!(E_POL = "E_POLICY_INVALID", E_RF = E_NPKG_V3_REPLAY_FAILED);
type S = String;
type SS = &'static str;
type O<T> = Option<T>;
type Sm<T> = Bm<(S, S), T>;
type Wit = VerifiedNpkgV3Witness;
type Sp = VerifiedNpkgV3SymbolProof;
type Cust = ReleaseKeyCustodyProfile;
type Dcb = DeltaCodeBinding;
macro_rules! ne {
    ($s:literal) => {
        concat!("E_NPKG_", $s)
    };
}
fn mv<T>(r: Result<T, NpkgV3Error>) -> WRes<T> {
    r.map_err(map_v3_err)
}
pub(crate) fn v3_status(sv: bool, sb: bool, ok: SS) -> SS {
    if sv {
        ok
    } else if sb {
        NPKG_REPLAYED_STATEMENT_ONLY_STATUS
    } else {
        NPKG_REPLAYED_UNBOUND_STATUS
    }
}
macro_rules! ds {
    (w $n:ident { $($k:ident $t:ty : $($f:ident),+;)+ }) => {
        #[derive(Clone, Debug, PartialEq, Eq, Serialize)]
        pub struct $n { $($($f: ds!(@t $k $t),)+)+ }
        impl $n { $(ds!(@g $k $t [$($f),+]);)+ }
    };
    ($(#[$m:meta])* $v:vis $n:ident { $($fv:vis $($f:ident),+ : $t:ty;)+ }) => {
        $(#[$m])* $v struct $n { $($($fv $f: $t,)+)+ }
    };
    (@t c $t:ty) => { $t };
    (@t s $t:ty) => { $t };
    (@t os $t:ty) => { O<$t> };
    (@t v $t:ty) => { Vec<$t> };
    (@g c $t:ty [$($f:ident),+]) => { $(pub const fn $f(&self) -> $t { self.$f })+ };
    (@g s $t:ty [$($f:ident),+]) => { $(pub fn $f(&self) -> &str { &self.$f })+ };
    (@g os $t:ty [$($f:ident),+]) => { $(pub fn $f(&self) -> O<&str> { self.$f.as_deref() })+ };
    (@g v $t:ty [$($f:ident),+]) => { $(pub fn $f(&self) -> &[$t] { &self.$f })+ };
}
ds!(w VerifiedNpkgV3SymbolProof {
    s S: symbol_name, isa_profile, target_root, spec_id, artifact_blake3, nld1_blake3;
    c usize: delta_checked_decls, delta_checked_theorems;
    v S: axioms_used, target_axioms_used;
    os S: meaning_closure_blake3;
    c u64: steps_used;
});
ds!(w VerifiedNpkgV3Witness {
    c SS: schema, status;
    c bool: statement_bound, code_bound, authenticated, admitted, verified, spec_verified,
        live_replayed, independent_kernel_verified;
    s S: npkg_blake3, header_blake3, proof_table_blake3, spec_id, contract_id, abi_id,
        artifact_blake3, exec_text_blake3, base_closure_blake3;
    c usize: exported_symbol_count, replayed_symbol_count, verified_symbol_count;
    v Sp: symbol_proofs;
});
ds!(#[derive(Clone, Debug)] pub NpkgReleaseCliOptions {
    pub release_mode, strict_v3, allow_unreplayed_auth_only, require_con_ron: bool;
    pub con_ron_bin: O<PathBuf>;
    pub timeout_ms: u64;
    pub base_ndjson_path, admission_policy_json_path: O<S>;
    pub base_closure_blake3: O<[u8; 32]>;
});
ds!(#[derive(Deserialize)] Rb {
    execution_model, theorem_ref, exec_fn, peak_stack_fn: S;
    steps_const: u64;
});
ds!(#[derive(Deserialize)] Rs {
    isa, symbol: S;
    expected_statement: O<Jv>;
    spec_id, code_def, code_layout, meaning_closure_blake3: O<S>;
});
ds!(#[derive(Deserialize)] Rp {
    schema: S;
    symbols: Vec<Rs>;
    certified_bound: O<Rb>;
});
fn parse_ast(v: &Jv, d: usize) -> WRes<Ast> {
    chk(d <= 128, E_POL)?;
    let (t, b) = need(
        v.as_object()
            .filter(|o| o.len() == 1)
            .and_then(|o| o.iter().next()),
        E_POL,
    )?;
    let s = || need(b.as_str(), E_POL).map(str::to_owned);
    let u = || need(b.as_u64(), E_POL);
    Ok(match t.as_str() {
        "const" => Ast::Const(s()?),
        "nat" => Ast::NatVal(s()?),
        "str" => Ast::StrVal(s()?),
        "bvar" => Ast::BVar(u()?),
        "sort" => Ast::Sort(u()?),
        "app" | "lam" | "forall" => {
            let a = need(b.as_array().filter(|x| x.len() == 2), E_POL)?;
            let bx = |v| parse_ast(v, d + 1).map(Box::new);
            let (l, r) = (bx(&a[0])?, bx(&a[1])?);
            match t.as_str() {
                "app" => Ast::App(l, r),
                "lam" => Ast::Lam { ty: l, body: r },
                _ => Ast::ForallE { ty: l, body: r },
            }
        }
        _ => return Err(werr(E_POL, t)),
    })
}
fn load_policy(p: &str) -> WRes<(Sm<Ast>, Sm<Dcb>, Sm<[u8; 32]>, O<(SS, u64, S, S, S)>)> {
    let raw = read_bounded_utf8(p, 1 << 20, "p", E_POL)?;
    let rp: Rp = from_json(parse_strict_json(&raw, E_POL, E_POL, "p")?, E_POL, "p")?;
    chk(rp.schema == NPKG_V3_ADMISSION_POLICY_SCHEMA, E_POL)?;
    let (mut st, mut bd, mut sp) = (Bm::new(), Bm::new(), Bm::new());
    let dec = |s: &str| h32(s).map_err(|_| werr(E_POL, E_POL));
    for e in rp.symbols {
        let k = (e.isa, e.symbol);
        if let Some(v) = e.expected_statement {
            st.insert(k.clone(), parse_ast(&v, 0)?);
        }
        if let Some(id) = e.spec_id {
            sp.insert(k.clone(), dec(&id)?);
        }
        if let (Some(code_def), Some(l), Some(pin)) =
            (e.code_def, e.code_layout, e.meaning_closure_blake3)
        {
            bd.insert(
                k,
                Dcb {
                    code_def,
                    code_layout: match l.as_str() {
                        "flat_u8" => Bl::FlatU8,
                        "chunked_list_u8" => Bl::ChunkedListU8,
                        _ => return Err(werr(E_POL, l)),
                    },
                    meaning_closure_blake3: dec(&pin)?,
                },
            );
        }
    }
    let bm = rp
        .certified_bound
        .map(|b| {
            let m = need(
                "x86_64_store_world x86_64_regalloc_linked x86_64_native_admitted"
                    .split(' ')
                    .find(|&x| x == b.execution_model),
                E_POL,
            )?;
            Ok((m, b.steps_const, b.theorem_ref, b.exec_fn, b.peak_stack_fn))
        })
        .transpose()?;
    Ok((st, bd, sp, bm))
}
pub fn map_v3_err(e: NpkgV3Error) -> WitnessCheckError {
    werr(e.code, e.message)
}
pub fn is_npkg_v3_bytes(b: &[u8]) -> bool {
    b.len() >= 8 && b[..8] == NPKG_MAGIC_V3
}
pub fn convert_pcc_pubkey_to_core(pk: &PccPk) -> WRes<Pk> {
    Pk::from_bytes(&pk.to_bytes()).map_err(|e| werr("E_WITNESS_INVALID_PUBKEY", format!("{e}")))
}
pub fn check_pcc_lms_key_for_release(pk: &PccPk, c: Cust) -> WRes {
    chk(
        !(c == Cust::ProductionRelease && is_dev_ci_lms_pubkey_bytes(&pk.to_bytes())),
        E_RELEASE_DEV_KEY_FORBIDDEN,
    )
}
pub fn validate_safe_nld1_path_component(c: &str, _: &str) -> WRes {
    chk(
        !c.is_empty()
            && !matches!(c, "." | "..")
            && !c.contains("..")
            && c.bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-')),
        "E_WITNESS_INVALID_PATH_COMPONENT",
    )
}
pub fn verify_npkg_v3_with_nostd_replay(
    nb: &[u8],
    auth: &NpkgV3Auth<'_>,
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
    let syms: Vec<_> = v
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
    Ok(Wit {
        schema: NPKG_V3_WITNESS_SCHEMA,
        status: v3_status(sv, sb, NPKG_SPEC_VERIFIED_STATUS),
        statement_bound: sb,
        code_bound: v.code_bound(),
        authenticated: v.authenticated(),
        admitted: adm,
        verified: adm,
        spec_verified: sv,
        live_replayed: true,
        independent_kernel_verified: v.independent_kernel_verified(),
        npkg_blake3: b3_hex(nb),
        header_blake3: h(s.header_blake3()),
        proof_table_blake3: h(s.proof_table_blake3()),
        spec_id: h(s.spec_id()),
        contract_id: h(s.contract_id()),
        abi_id: h(s.abi_id()),
        artifact_blake3: h(s.artifact_blake3()),
        exec_text_blake3: h(s.exec_text_blake3()),
        exported_symbol_count: s.symbols().len(),
        replayed_symbol_count: n,
        verified_symbol_count: if sv { n } else { 0 },
        base_closure_blake3: h(&pol.base_checkpoint.closure_blake3()),
        symbol_proofs: syms,
    })
}
macro_rules! def_v3_lms {
    ($n:ident ($($a:ident : $t:ty),*) => ($st:expr, $bd:expr)) => {
        pub fn $n(n: &[u8], pubkey: &Pk, signature: &Sig, custody: Cust, base_checkpoint: &BaseEnvCheckpoint, $($a: $t),*) -> WRes<Wit> {
            verify_npkg_v3_with_nostd_replay(
                n,
                &NpkgV3Auth::PinnedLmsSignatureV3 { pubkey, signature, custody },
                &NpkgV3ReplayPolicy {
                    base_checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: $st,
                    symbol_bindings: $bd,
                    limits: KernelCheckLimits::default_nostd(),
                },
            )
        }
    };
}
def_v3_lms!(verify_npkg_v3_with_lms() => (None, None));
def_v3_lms!(verify_npkg_v3_with_lms_bound(s: &Sm<Ast>) => (Some(s), None));
def_v3_lms!(verify_npkg_v3_with_lms_code_bound(s: &Sm<Ast>, b: &Sm<Dcb>) => (Some(s), Some(b)));
fn extract_sig(a: &[u8]) -> WRes<Sig> {
    let c = ne!("APPROVAL_INVALID");
    chk(!a.is_empty(), ne!("APPROVAL_MISSING"))?;
    Sig::from_bytes(a).or_else(|_| {
        let v = parse_json(std::str::from_utf8(a).map_err(|_| werr(c, c))?, c, "a")?;
        Sig::from_hex(need(
            v.get("signature_hex")
                .or_else(|| v.get("lms_signature_hex"))
                .and_then(Jv::as_str),
            c,
        )?)
        .map_err(|e| werr(c, format!("{e}")))
    })
}
pub(crate) fn run_verify_npkg_cli_dispatch(
    req: &NpkgVerifyPolicyRequest<'_>,
    isa: O<&str>,
    o: &NpkgReleaseCliOptions,
) -> WRes<VerifiedNpkgWitness> {
    use {NpkgAuthVerdict as Av, NpkgV3Auth as Va, ReleaseAdmissionMode as Ram};
    let (nb, (pk_o, pin), mb) = (req.npkg_bytes, req.auth.split(), MAX_BASE_NDJSON_BYTES);
    if let Some(pk) = pk_o.filter(|_| o.release_mode) {
        check_pcc_lms_key_for_release(pk, Cust::ProductionRelease)?;
    }
    if o.strict_v3 {
        mv(reject_legacy_v1_v2_container(nb))?;
    }
    if !is_npkg_v3_bytes(nb) {
        if o.release_mode && !matches!(req.replay_policy, NpkgReplayPolicy::RequireLiveReplay(_)) {
            mv(enforce_default_spec_verified_mode(
                if o.allow_unreplayed_auth_only {
                    Ram::AllowUnreplayedAuthOnly
                } else {
                    Ram::RequireSpecVerifiedReplay
                },
            ))?;
        }
        return verify_npkg_bytes_with_policy_for_isa(req, isa);
    }
    let raw = read_bounded_bytes(
        Path::new(need(o.base_ndjson_path.as_deref(), E_RF)?),
        mb,
        "b",
        "E_IO",
    )?;
    let lim = KernelCheckLimits::default_nostd();
    let cp = checkpoint_base_env(&raw, BaseCheckpointRoots::AllDeclsInDag, mb as usize, &lim)
        .map_err(|e| werr(E_RF, format!("{e}")))?;
    if let Some(exp) = o.base_closure_blake3 {
        chk(cp.closure_blake3() == exp, E_NPKG_V3_BASE_CLOSURE_MISMATCH)?;
    }
    let (s, custody) = (
        mv(verify_npkg_v3_structural_bytes(nb))?,
        if o.release_mode {
            Cust::ProductionRelease
        } else {
            Cust::DevTestOnly
        },
    );
    let pks = pk_o
        .map(|pk| {
            Ok((
                convert_pcc_pubkey_to_core(pk)?,
                extract_sig(s.approval_slice())?,
            ))
        })
        .transpose()?;
    if let Some(r) = isa {
        chk(
            NpkgCoreIsaProfile::parse_strict(r).is_some(),
            ne!("UNKNOWN_ISA"),
        )?;
    } else {
        chk(
            !(pin.is_some() && s.layout() == NpkgFatLayoutMode::FatMultiIsa),
            ne!("TARGET_ISA_REQUIRED"),
        )?;
    }
    let (mut syms, mut specs) = (vec![], Bm::new());
    for (x, e) in s
        .symbols()
        .iter()
        .zip(s.proof_entries())
        .filter(|(x, _)| isa.is_none_or(|r| x.isa() == r))
    {
        specs.insert(x.name().into(), *e.spec_id());
        syms.push(VerifiedNpkgSymbol::from_flat(
            x,
            x.exec_offset().into(),
            e.artifact_blake3(),
        ));
    }
    chk(!syms.is_empty(), ne!("ISA_SLICE_NOT_FOUND"))?;
    let vpin = pin
        .map(|p| verify_v3_pinned_spec_policy(p, &s, &syms, &specs))
        .transpose()?
        .flatten();
    let auth = match pks.as_ref() {
        Some((pubkey, signature)) => Va::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        },
        None => Va::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: pin.map(|_| *s.exec_text_blake3()),
            expected_artifact_blake3: pin.map(|_| *s.artifact_blake3()),
        },
    };
    let (view, bm) = if let Some(ref pol) = o.admission_policy_json_path {
        let (st, bd, sp, bnd) = load_policy(pol)?;
        let adm = mv(verify_npkg_v3_and_admit(
            nb,
            &auth,
            &NpkgV3AdmissionPolicy {
                base_checkpoint: &cp,
                expected_symbol_spec_ids: (!sp.is_empty()).then_some(&sp),
                expected_statements: &st,
                symbol_bindings: &bd,
                limits: lim,
            },
        ))?;
        let bm = bnd
            .map(|(m, n, tr, ef, pf)| {
                Ok((
                    m.into(),
                    ef,
                    pf,
                    CertifiedExecutionBound::from_admitted_npkg_v3(&adm, m, n, &tr)?,
                ))
            })
            .transpose()?;
        (adm.view().clone(), bm)
    } else {
        (
            mv(verify_npkg_v3_structural_only_unadmitted(
                nb, &auth, &cp, lim,
            ))?,
            None,
        )
    };
    let ind = if o.require_con_ron {
        con_ron_backstop::replay_v3_symbols_with_con_ron(
            &s,
            &raw,
            o.con_ron_bin.as_deref(),
            o.timeout_ms,
        )?;
        true
    } else {
        view.independent_kernel_verified()
    };
    let am = match (view.auth_verdict(), pin.is_some()) {
        (Av::LmsVerified(_) | Av::HssVerified(_), p) => {
            if p {
                NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC
            } else {
                NPKG_AUTH_MODE_LMS_PUBKEY
            }
        }
        (Av::Unauthenticated | Av::KeylessBlake3Pin, true) => NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
        _ => return Err(werr(ne!("AUTH_REQUIRED"), "auth")),
    };
    Ok(mint_v3_replayed_witness(
        nb,
        &s,
        &view,
        am,
        ind,
        syms,
        vpin,
        isa.map(str::to_owned),
        bm,
    ))
}
