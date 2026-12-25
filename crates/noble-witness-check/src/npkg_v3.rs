use crate::{bound::CertifiedExecutionBound, npkg::*, *};
use noble_pcc::pqc_lms::{encode_hex, LmsPublicKey as PccPk};
use noble_pcc_elf_core::npkg_header_core::NPKG_MAGIC_V3;
use noble_verify_core::{
    lean_kernel_nostd::{
        checkpoint_base_env, BaseCheckpointRoots, BaseEnvCheckpoint as Bec,
        DeltaCodeBinding as Dcb, KernelCheckLimits as Lim,
    },
    npkg_core::{NpkgAuthVerdict, NpkgCoreIsaProfile, NpkgFatLayoutMode},
    npkg_v3_core::*,
    pqc_lms::{LmsPublicKey as Pk, LmsSignature as Sig},
    ByteListLayout as Bl, OptionBNoStdExprAst as Ast,
};
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
};
pub const NPKG_V3_WITNESS_SCHEMA: &str = "noble-witness-check-npkg-v3/v1";
pub const NPKG_SPEC_VERIFIED_STATUS: &str = "spec_verified";
pub const NPKG_REPLAYED_STATEMENT_ONLY_STATUS: &str = "replayed_statement_bound_unadmitted";
pub const NPKG_REPLAYED_UNBOUND_STATUS: &str = "replayed_unbound_unadmitted";
pub const NPKG_V3_ADMISSION_POLICY_SCHEMA: &str = "noble-npkg-v3-admission-policy/v1";
pub const E_NPKG_V3_BASE_CLOSURE_MISMATCH: &str = "E_NPKG_V3_BASE_CLOSURE_MISMATCH";
pub const MAX_BASE_NDJSON_BYTES: u64 = 64 << 20;
const MAX_POL_BYTES: u64 = 1 << 20;
const E_POL: &str = "E_POLICY_INVALID";
type SymMap<T> = BTreeMap<(String, String), T>;
type Wit = VerifiedNpkgV3Witness;
type Sp = VerifiedNpkgV3SymbolProof;
type Cust = ReleaseKeyCustodyProfile;
type Err = WitnessCheckError;
fn mv<T>(r: Result<T, NpkgV3Error>) -> WRes<T> {
    r.map_err(map_v3_err)
}
pub(crate) fn v3_status(sv: bool, sb: bool, ok: &'static str) -> &'static str {
    if sv {
        ok
    } else if sb {
        NPKG_REPLAYED_STATEMENT_ONLY_STATUS
    } else {
        NPKG_REPLAYED_UNBOUND_STATUS
    }
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgV3SymbolProof {
    symbol_name: String,
    isa_profile: String,
    target_root: String,
    spec_id: String,
    artifact_blake3: String,
    nld1_blake3: String,
    delta_checked_decls: usize,
    delta_checked_theorems: usize,
    axioms_used: Vec<String>,
    target_axioms_used: Vec<String>,
    meaning_closure_blake3: Option<String>,
    steps_used: u64,
}
impl Sp {
    wc_getters!(
        str [symbol_name, isa_profile, target_root, spec_id, artifact_blake3, nld1_blake3];
        copy [delta_checked_decls, delta_checked_theorems]: usize;
        slice [axioms_used: String, target_axioms_used: String];
        opt_str [meaning_closure_blake3];
        copy [steps_used]: u64;
    );
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedNpkgV3Witness {
    schema: &'static str,
    status: &'static str,
    statement_bound: bool,
    code_bound: bool,
    authenticated: bool,
    admitted: bool,
    verified: bool,
    spec_verified: bool,
    live_replayed: bool,
    independent_kernel_verified: bool,
    npkg_blake3: String,
    header_blake3: String,
    proof_table_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    artifact_blake3: String,
    exec_text_blake3: String,
    exported_symbol_count: usize,
    replayed_symbol_count: usize,
    verified_symbol_count: usize,
    base_closure_blake3: String,
    symbol_proofs: Vec<Sp>,
}
impl Wit {
    wc_getters!(
        copy [schema, status]: &'static str;
        copy [statement_bound, code_bound, authenticated, admitted, verified, spec_verified, live_replayed, independent_kernel_verified]: bool;
        str [npkg_blake3, header_blake3, proof_table_blake3, spec_id, contract_id, abi_id, artifact_blake3, exec_text_blake3, base_closure_blake3];
        copy [exported_symbol_count, replayed_symbol_count, verified_symbol_count]: usize;
        slice [symbol_proofs: Sp];
    );
}
#[derive(Clone, Debug)]
pub struct NpkgReleaseCliOptions {
    pub release_mode: bool,
    pub strict_v3: bool,
    pub allow_unreplayed_auth_only: bool,
    pub require_con_ron: bool,
    pub con_ron_bin: Option<PathBuf>,
    pub timeout_ms: u64,
    pub base_ndjson_path: Option<String>,
    pub base_closure_blake3: Option<[u8; 32]>,
    pub admission_policy_json_path: Option<String>,
}
#[derive(Deserialize)]
struct RawBound {
    execution_model: String,
    steps_const: u64,
    theorem_ref: String,
    exec_fn: String,
    peak_stack_fn: String,
}
#[derive(Deserialize)]
struct RawSym {
    isa: String,
    symbol: String,
    expected_statement: Option<serde_json::Value>,
    spec_id: Option<String>,
    code_def: Option<String>,
    code_layout: Option<String>,
    meaning_closure_blake3: Option<String>,
}
#[derive(Deserialize)]
struct RawPol {
    schema: String,
    symbols: Vec<RawSym>,
    certified_bound: Option<RawBound>,
}
type BoundMeta = (&'static str, u64, String, String, String);
fn parse_ast(val: &serde_json::Value, d: usize) -> WRes<Ast> {
    let pe = |m| werr(E_POL, m);
    req_wc!(d <= 128, E_POL, "depth");
    let (tag, body) = val
        .as_object()
        .filter(|o| o.len() == 1)
        .and_then(|o| o.iter().next())
        .ok_or_else(|| pe("1-key obj"))?;
    let rs = || {
        body.as_str()
            .ok_or_else(|| pe("str"))
            .map(ToOwned::to_owned)
    };
    let ru = || body.as_u64().ok_or_else(|| pe("u64"));
    Ok(match tag.as_str() {
        "const" => Ast::Const(rs()?),
        "nat" => Ast::NatVal(rs()?),
        "str" => Ast::StrVal(rs()?),
        "bvar" => Ast::BVar(ru()?),
        "sort" => Ast::Sort(ru()?),
        "app" | "lam" | "forall" => {
            let a = body
                .as_array()
                .filter(|x| x.len() == 2)
                .ok_or_else(|| pe("pair"))?;
            let (l, r) = (
                Box::new(parse_ast(&a[0], d + 1)?),
                Box::new(parse_ast(&a[1], d + 1)?),
            );
            match tag.as_str() {
                "app" => Ast::App(l, r),
                "lam" => Ast::Lam { ty: l, body: r },
                _ => Ast::ForallE { ty: l, body: r },
            }
        }
        o => return Err(werr(E_POL, format!("tag `{o}`"))),
    })
}
fn load_policy(
    path: &str,
) -> WRes<(
    SymMap<Ast>,
    SymMap<Dcb>,
    SymMap<[u8; 32]>,
    Option<BoundMeta>,
)> {
    let raw = read_bounded_utf8(path, MAX_POL_BYTES, "policy", E_POL)?;
    let p: RawPol = from_json(
        parse_strict_json(&raw, E_POL, E_POL, "policy")?,
        E_POL,
        "policy",
    )?;
    req_wc!(p.schema == NPKG_V3_ADMISSION_POLICY_SCHEMA, E_POL, "schema");
    let (mut stmts, mut binds, mut specs, dec) = (
        BTreeMap::new(),
        BTreeMap::new(),
        BTreeMap::new(),
        |s: &str, m| noble_verify_core::decode_hex32_strict(s).map_err(|_| werr(E_POL, m)),
    );
    for e in p.symbols {
        let k = (e.isa, e.symbol);
        if let Some(sv) = e.expected_statement {
            stmts.insert(k.clone(), parse_ast(&sv, 0)?);
        }
        if let Some(sid) = e.spec_id {
            specs.insert(k.clone(), dec(&sid, "spec_id")?);
        }
        if let (Some(code_def), Some(lay), Some(pin)) =
            (e.code_def, e.code_layout, e.meaning_closure_blake3)
        {
            binds.insert(
                k,
                Dcb {
                    code_def,
                    code_layout: match lay.as_str() {
                        "flat_u8" => Bl::FlatU8,
                        "chunked_list_u8" => Bl::ChunkedListU8,
                        _ => return Err(werr(E_POL, "layout")),
                    },
                    meaning_closure_blake3: dec(&pin, "meaning_closure")?,
                },
            );
        }
    }
    let bound = p
        .certified_bound
        .map(|b| {
            let m = [
                "x86_64_store_world",
                "x86_64_regalloc_linked",
                "x86_64_native_admitted",
            ]
            .into_iter()
            .find(|&x| x == b.execution_model)
            .ok_or_else(|| werr(E_POL, "model"))?;
            Ok((m, b.steps_const, b.theorem_ref, b.exec_fn, b.peak_stack_fn))
        })
        .transpose()?;
    Ok((stmts, binds, specs, bound))
}
pub fn map_v3_err(err: NpkgV3Error) -> Err {
    werr(err.code, err.message)
}
pub fn is_npkg_v3_bytes(b: &[u8]) -> bool {
    b.len() >= 8 && b[0..8] == NPKG_MAGIC_V3
}
pub fn convert_pcc_pubkey_to_core(pk: &PccPk) -> Result<Pk, Err> {
    Pk::from_bytes(&pk.to_bytes()).map_err(|e| werr("E_WITNESS_INVALID_PUBKEY", format!("{e}")))
}
pub fn check_pcc_lms_key_for_release(pk: &PccPk, c: Cust) -> Result<(), Err> {
    req_wc!(
        !(c == Cust::ProductionRelease && is_dev_ci_lms_pubkey_bytes(&pk.to_bytes())),
        E_RELEASE_DEV_KEY_FORBIDDEN,
        DEV_CI_LMS_PUBKEY_BLAKE3_HEX
    );
    Ok(())
}
pub fn validate_safe_nld1_path_component(c: &str, lbl: &str) -> Result<(), Err> {
    req_wc!(
        !c.is_empty()
            && !matches!(c, "." | "..")
            && !c.contains("..")
            && !c.contains('/')
            && !c.contains('\\')
            && c.bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-')),
        "E_WITNESS_INVALID_PATH_COMPONENT",
        format!("{lbl} `{c}`")
    );
    Ok(())
}
pub fn verify_npkg_v3_with_nostd_replay(
    nb: &[u8],
    auth: &NpkgV3Auth<'_>,
    pol: &NpkgV3ReplayPolicy<'_>,
) -> Result<Wit, Err> {
    let view = mv(verify_npkg_v3_and_replay_nld1(nb, auth, pol))?;
    let (s, sb, adm, sv) = (
        view.structure(),
        view.statement_bound(),
        view.admitted(),
        view.spec_verified(),
    );
    let syms: Vec<_> = view
        .replayed_symbols()
        .iter()
        .map(|rec| {
            let rep = rec.kernel_report();
            let [sp, ar, n1] =
                [rec.spec_id(), rec.artifact_blake3(), rec.nld1_blake3()].map(|h| encode_hex(h));
            Sp {
                symbol_name: rec.symbol_name().into(),
                isa_profile: rec.isa_profile().as_str().into(),
                target_root: rec.target_root().into(),
                spec_id: sp,
                artifact_blake3: ar,
                nld1_blake3: n1,
                delta_checked_decls: rep.delta_checked_decls(),
                delta_checked_theorems: rep.delta_checked_theorems(),
                axioms_used: rep.axioms_used().to_vec(),
                target_axioms_used: rep
                    .target_axioms_used()
                    .map(<[String]>::to_vec)
                    .unwrap_or_default(),
                meaning_closure_blake3: rep.meaning_closure_blake3().map(|d| encode_hex(&d)),
                steps_used: rep.steps_used(),
            }
        })
        .collect();
    let [hb, pt, sp, ct, ab, ar, ex, bc] = [
        *s.header_blake3(),
        *s.proof_table_blake3(),
        *s.spec_id(),
        *s.contract_id(),
        *s.abi_id(),
        *s.artifact_blake3(),
        *s.exec_text_blake3(),
        pol.base_checkpoint.closure_blake3(),
    ]
    .map(|h| encode_hex(&h));
    Ok(Wit {
        schema: NPKG_V3_WITNESS_SCHEMA,
        status: v3_status(sv, sb, NPKG_SPEC_VERIFIED_STATUS),
        statement_bound: sb,
        code_bound: view.code_bound(),
        authenticated: view.authenticated(),
        admitted: adm,
        verified: adm,
        spec_verified: sv,
        live_replayed: true,
        independent_kernel_verified: view.independent_kernel_verified(),
        npkg_blake3: b3_hex(nb),
        header_blake3: hb,
        proof_table_blake3: pt,
        spec_id: sp,
        contract_id: ct,
        abi_id: ab,
        artifact_blake3: ar,
        exec_text_blake3: ex,
        exported_symbol_count: s.symbols().len(),
        replayed_symbol_count: syms.len(),
        verified_symbol_count: if sv { syms.len() } else { 0 },
        base_closure_blake3: bc,
        symbol_proofs: syms,
    })
}
macro_rules! def_v3_lms {
    ($name:ident ( $($arg:ident : $ty:ty),* ) => ($st:expr, $bd:expr)) => {
        pub fn $name(
            n: &[u8],
            pubkey: &Pk,
            signature: &Sig,
            custody: Cust,
            base_checkpoint: &Bec,
            $($arg: $ty),*
        ) -> Result<Wit, Err> {
            verify_npkg_v3_with_nostd_replay(
                n,
                &NpkgV3Auth::PinnedLmsSignatureV3 { pubkey, signature, custody },
                &NpkgV3ReplayPolicy {
                    base_checkpoint,
                    expected_symbol_spec_ids: None,
                    expected_statements: $st,
                    symbol_bindings: $bd,
                    limits: Lim::default_nostd(),
                },
            )
        }
    };
}
def_v3_lms!(verify_npkg_v3_with_lms() => (None, None));
def_v3_lms!(verify_npkg_v3_with_lms_bound(s: &SymMap<Ast>) => (Some(s), None));
def_v3_lms!(verify_npkg_v3_with_lms_code_bound(s: &SymMap<Ast>, bd: &SymMap<Dcb>) => (Some(s), Some(bd)));
fn extract_sig(app: &[u8]) -> WRes<Sig> {
    let ai = "E_NPKG_APPROVAL_INVALID";
    req_wc!(!app.is_empty(), "E_NPKG_APPROVAL_MISSING", "empty");
    if let Ok(sig) = Sig::from_bytes(app) {
        return Ok(sig);
    }
    let val = parse_json(
        core::str::from_utf8(app).map_err(|_| werr(ai, "utf8"))?,
        ai,
        "approval",
    )?;
    Sig::from_hex(
        val.get("signature_hex")
            .or_else(|| val.get("lms_signature_hex"))
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| werr(ai, "signature_hex"))?,
    )
    .map_err(|e| werr(ai, format!("{e}")))
}
pub(crate) fn run_verify_npkg_cli_dispatch(
    req: &NpkgVerifyPolicyRequest<'_>,
    isa: Option<&str>,
    opts: &NpkgReleaseCliOptions,
) -> WRes<VerifiedNpkgWitness> {
    let (nb, (pk_opt, pinned)) = (req.npkg_bytes, req.auth.split());
    if opts.release_mode {
        if let Some(pk) = pk_opt {
            check_pcc_lms_key_for_release(pk, Cust::ProductionRelease)?;
        }
    }
    if opts.strict_v3 {
        mv(reject_legacy_v1_v2_container(nb))?;
    }
    if !is_npkg_v3_bytes(nb) {
        if opts.release_mode && !matches!(req.replay_policy, NpkgReplayPolicy::RequireLiveReplay(_))
        {
            mv(enforce_default_spec_verified_mode(
                if opts.allow_unreplayed_auth_only {
                    ReleaseAdmissionMode::AllowUnreplayedAuthOnly
                } else {
                    ReleaseAdmissionMode::RequireSpecVerifiedReplay
                },
            ))?;
        }
        return verify_npkg_bytes_with_policy_for_isa(req, isa);
    }
    let raw_base = crate::read_bounded_bytes(
        Path::new(
            opts.base_ndjson_path
                .as_deref()
                .ok_or_else(|| werr(E_NPKG_V3_REPLAY_FAILED, "--base-ndjson"))?,
        ),
        MAX_BASE_NDJSON_BYTES,
        "base-ndjson",
        "E_IO",
    )?;
    let lim = Lim::default_nostd();
    let cp = checkpoint_base_env(
        &raw_base,
        BaseCheckpointRoots::AllDeclsInDag,
        MAX_BASE_NDJSON_BYTES as usize,
        &lim,
    )
    .map_err(|e| werr(E_NPKG_V3_REPLAY_FAILED, format!("{e}")))?;
    if let Some(exp) = opts.base_closure_blake3.as_ref() {
        req_wc!(
            cp.closure_blake3() == *exp,
            E_NPKG_V3_BASE_CLOSURE_MISMATCH,
            "closure"
        );
    }
    let (s, custody) = (
        mv(verify_npkg_v3_structural_bytes(nb))?,
        if opts.release_mode {
            Cust::ProductionRelease
        } else {
            Cust::DevTestOnly
        },
    );
    let pk_sig = pk_opt
        .map(|pk| {
            Ok((
                convert_pcc_pubkey_to_core(pk)?,
                extract_sig(s.approval_slice())?,
            ))
        })
        .transpose()?;
    if let Some(r) = isa {
        req_wc!(
            NpkgCoreIsaProfile::parse_strict(r).is_some(),
            "E_NPKG_UNKNOWN_ISA",
            r
        );
    } else {
        req_wc!(
            !(pinned.is_some() && s.layout() == NpkgFatLayoutMode::FatMultiIsa),
            "E_NPKG_TARGET_ISA_REQUIRED",
            "--target-isa"
        );
    }
    let (mut syms, mut specs) = (Vec::with_capacity(s.symbols().len()), BTreeMap::new());
    for (sym, ent) in s
        .symbols()
        .iter()
        .zip(s.proof_entries())
        .filter(|(sym, _)| isa.is_none_or(|r| sym.isa() == r))
    {
        specs.insert(sym.name().to_owned(), *ent.spec_id());
        syms.push(VerifiedNpkgSymbol::from_flat(
            sym,
            u64::from(sym.exec_offset()),
            ent.artifact_blake3(),
        ));
    }
    req_wc!(
        !syms.is_empty(),
        "E_NPKG_ISA_SLICE_NOT_FOUND",
        "no isa slice"
    );
    let vpin = pinned
        .map(|p| verify_v3_pinned_spec_policy(p, &s, &syms, &specs))
        .transpose()?
        .flatten();
    let v3_auth = match pk_sig.as_ref() {
        Some((pubkey, signature)) => NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        },
        None => NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: pinned.map(|_| *s.exec_text_blake3()),
            expected_artifact_blake3: pinned.map(|_| *s.artifact_blake3()),
        },
    };
    let (view, bmeta) = if let Some(ref pol) = opts.admission_policy_json_path {
        let (stmts, binds, sp, bound) = load_policy(pol)?;
        let adm = mv(verify_npkg_v3_and_admit(
            nb,
            &v3_auth,
            &NpkgV3AdmissionPolicy {
                base_checkpoint: &cp,
                expected_symbol_spec_ids: (!sp.is_empty()).then_some(&sp),
                expected_statements: &stmts,
                symbol_bindings: &binds,
                limits: lim,
            },
        ))?;
        let bm = bound
            .map(|(m, st, tr, ef, pf)| {
                Ok((
                    m.into(),
                    ef,
                    pf,
                    CertifiedExecutionBound::from_admitted_npkg_v3(&adm, m, st, &tr)?,
                ))
            })
            .transpose()?;
        (adm.view().clone(), bm)
    } else {
        (
            mv(verify_npkg_v3_structural_only_unadmitted(
                nb, &v3_auth, &cp, lim,
            ))?,
            None,
        )
    };
    let ind_ok = if opts.require_con_ron {
        crate::con_ron_backstop::replay_v3_symbols_with_con_ron(
            &s,
            &raw_base,
            opts.con_ron_bin.as_deref(),
            opts.timeout_ms,
        )?;
        true
    } else {
        view.independent_kernel_verified()
    };
    use NpkgAuthVerdict as V;
    let auth_mode = match (view.auth_verdict(), pinned.is_some()) {
        (V::LmsVerified(_) | V::HssVerified(_), false) => NPKG_AUTH_MODE_LMS_PUBKEY,
        (V::LmsVerified(_) | V::HssVerified(_), true) => NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC,
        (V::Unauthenticated | V::KeylessBlake3Pin, true) => NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
        _ => return Err(werr("E_NPKG_AUTH_REQUIRED", "auth required")),
    };
    Ok(mint_v3_replayed_witness(
        nb,
        &s,
        &view,
        auth_mode,
        ind_ok,
        syms,
        vpin,
        isa.map(ToOwned::to_owned),
        bmeta,
    ))
}
