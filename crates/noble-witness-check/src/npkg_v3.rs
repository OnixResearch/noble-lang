use crate::{
    bound::CertifiedExecutionBound,
    from_json,
    npkg::{
        mint_v3_replayed_witness, verify_npkg_bytes_with_policy_for_isa,
        verify_v3_pinned_spec_policy, NpkgAuthPolicy, NpkgReplayPolicy, NpkgVerifyPolicyRequest,
        VerifiedNpkgSymbol, VerifiedNpkgWitness, NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC,
        NPKG_AUTH_MODE_LMS_PUBKEY, NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY,
    },
    parse_strict_json, read_bounded_utf8, req_wc, wc_getters, werr, WitnessCheckError,
};
use noble_pcc::pqc_lms::{encode_hex, LmsPublicKey as PccLmsPublicKey};
use noble_pcc_elf_core::npkg_header_core::NPKG_MAGIC_V3;
use noble_verify_core::{
    lean_kernel_nostd::{
        checkpoint_base_env, BaseCheckpointRoots, BaseEnvCheckpoint, DeltaCodeBinding,
        KernelCheckLimits,
    },
    npkg_core::{NpkgAuthVerdict, NpkgCoreIsaProfile, NpkgFatLayoutMode},
    npkg_v3_core::{
        enforce_default_spec_verified_mode, is_dev_ci_lms_pubkey_bytes,
        reject_legacy_v1_v2_container, verify_npkg_v3_and_admit, verify_npkg_v3_and_replay_nld1,
        verify_npkg_v3_structural_bytes, verify_npkg_v3_structural_only_unadmitted,
        NpkgV3AdmissionPolicy, NpkgV3Auth, NpkgV3Error, NpkgV3ReplayPolicy, ReleaseAdmissionMode,
        ReleaseKeyCustodyProfile, DEV_CI_LMS_PUBKEY_BLAKE3_HEX, E_NPKG_V3_REPLAY_FAILED,
        E_RELEASE_DEV_KEY_FORBIDDEN,
    },
    pqc_lms::{LmsPublicKey, LmsSignature},
    OptionBNoStdExprAst,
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
const MAX_ADMISSION_POLICY_JSON_BYTES: u64 = 1 << 20;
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
impl VerifiedNpkgV3SymbolProof {
    wc_getters!(
        str symbol_name: &str;
        str isa_profile: &str;
        str target_root: &str;
        str spec_id: &str;
        str artifact_blake3: &str;
        str nld1_blake3: &str;
        copy delta_checked_decls: usize;
        copy delta_checked_theorems: usize;
        slice axioms_used: String;
        slice target_axioms_used: String;
        opt_str meaning_closure_blake3: &str;
        copy steps_used: u64;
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
    symbol_proofs: Vec<VerifiedNpkgV3SymbolProof>,
}
impl VerifiedNpkgV3Witness {
    wc_getters!(
        copy schema: &'static str;
        copy status: &'static str;
        copy statement_bound: bool;
        copy code_bound: bool;
        copy authenticated: bool;
        copy admitted: bool;
        copy verified: bool;
        copy spec_verified: bool;
        copy live_replayed: bool;
        copy independent_kernel_verified: bool;
        str npkg_blake3: &str;
        str header_blake3: &str;
        str proof_table_blake3: &str;
        str spec_id: &str;
        str contract_id: &str;
        str abi_id: &str;
        str artifact_blake3: &str;
        str exec_text_blake3: &str;
        copy exported_symbol_count: usize;
        copy replayed_symbol_count: usize;
        copy verified_symbol_count: usize;
        str base_closure_blake3: &str;
        slice symbol_proofs: VerifiedNpkgV3SymbolProof;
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
struct RawCliBoundSpec {
    execution_model: String,
    steps_const: u64,
    theorem_ref: String,
    exec_fn: String,
    peak_stack_fn: String,
}
#[derive(Deserialize)]
struct RawCliSymPolicy {
    isa: String,
    symbol: String,
    expected_statement: Option<serde_json::Value>,
    spec_id: Option<String>,
    code_def: Option<String>,
    code_layout: Option<String>,
    meaning_closure_blake3: Option<String>,
}
#[derive(Deserialize)]
struct RawV3CliPolicy {
    schema: String,
    symbols: Vec<RawCliSymPolicy>,
    certified_bound: Option<RawCliBoundSpec>,
}
struct ParsedV3CliPolicy {
    stmts: BTreeMap<(String, String), OptionBNoStdExprAst>,
    binds: BTreeMap<(String, String), DeltaCodeBinding>,
    specs: BTreeMap<(String, String), [u8; 32]>,
    bound: Option<(&'static str, u64, String, String, String)>,
}
fn parse_expr_ast_json(
    val: &serde_json::Value,
    depth: usize,
) -> Result<OptionBNoStdExprAst, WitnessCheckError> {
    let pe = |m: &str| werr("E_POLICY_INVALID", m);
    req_wc!(depth <= 128, "E_POLICY_INVALID", "AST depth > 128");
    let (tag, body) = val
        .as_object()
        .filter(|o| o.len() == 1)
        .and_then(|o| o.iter().next())
        .ok_or_else(|| pe("1-key AST object required"))?;
    let (rs, ru) = (
        || {
            body.as_str()
                .ok_or_else(|| pe("expected str"))
                .map(ToOwned::to_owned)
        },
        || body.as_u64().ok_or_else(|| pe("expected u64")),
    );
    match tag.as_str() {
        "const" => Ok(OptionBNoStdExprAst::Const(rs()?)),
        "nat" => Ok(OptionBNoStdExprAst::NatVal(rs()?)),
        "str" => Ok(OptionBNoStdExprAst::StrVal(rs()?)),
        "bvar" => Ok(OptionBNoStdExprAst::BVar(ru()?)),
        "sort" => Ok(OptionBNoStdExprAst::Sort(ru()?)),
        "app" | "lam" | "forall" => {
            let a = body
                .as_array()
                .filter(|x| x.len() == 2)
                .ok_or_else(|| pe("2-elem array"))?;
            let (l, r) = (
                Box::new(parse_expr_ast_json(&a[0], depth + 1)?),
                Box::new(parse_expr_ast_json(&a[1], depth + 1)?),
            );
            Ok(match tag.as_str() {
                "app" => OptionBNoStdExprAst::App(l, r),
                "lam" => OptionBNoStdExprAst::Lam { ty: l, body: r },
                _ => OptionBNoStdExprAst::ForallE { ty: l, body: r },
            })
        }
        o => Err(werr(
            "E_POLICY_INVALID",
            format!("unsupported AST tag `{o}`"),
        )),
    }
}
fn load_v3_cli_admission_policy(path: &str) -> Result<ParsedV3CliPolicy, WitnessCheckError> {
    let p: RawV3CliPolicy = from_json(
        parse_strict_json(
            &read_bounded_utf8(
                path,
                MAX_ADMISSION_POLICY_JSON_BYTES,
                "admission-policy-json",
                "E_POLICY_INVALID",
            )?,
            "E_POLICY_INVALID",
            "E_POLICY_INVALID",
            "admission-policy-json",
        )?,
        "E_POLICY_INVALID",
        "policy JSON",
    )?;
    req_wc!(
        p.schema == NPKG_V3_ADMISSION_POLICY_SCHEMA,
        "E_POLICY_INVALID",
        "bad policy schema"
    );
    let (mut stmts, mut binds, mut specs, dec) = (
        BTreeMap::new(),
        BTreeMap::new(),
        BTreeMap::new(),
        |s: &str, m: &str| {
            noble_verify_core::decode_hex32_strict(s).map_err(|_| werr("E_POLICY_INVALID", m))
        },
    );
    for e in p.symbols {
        let k = (e.isa, e.symbol);
        if let Some(sv) = e.expected_statement {
            stmts.insert(k.clone(), parse_expr_ast_json(&sv, 0)?);
        }
        if let Some(sid) = e.spec_id {
            specs.insert(k.clone(), dec(&sid, "bad spec_id")?);
        }
        if let (Some(code_def), Some(lay), Some(pin)) =
            (e.code_def, e.code_layout, e.meaning_closure_blake3)
        {
            binds.insert(
                k,
                DeltaCodeBinding {
                    code_def,
                    code_layout: match lay.as_str() {
                        "flat_u8" => noble_verify_core::ByteListLayout::FlatU8,
                        "chunked_list_u8" => noble_verify_core::ByteListLayout::ChunkedListU8,
                        _ => return Err(werr("E_POLICY_INVALID", "bad code_layout")),
                    },
                    meaning_closure_blake3: dec(&pin, "bad meaning_closure_blake3")?,
                },
            );
        }
    }
    Ok(ParsedV3CliPolicy {
        stmts,
        binds,
        specs,
        bound: p
            .certified_bound
            .map(|b| {
                Ok((
                    match b.execution_model.as_str() {
                        "x86_64_store_world" => "x86_64_store_world",
                        "x86_64_regalloc_linked" => "x86_64_regalloc_linked",
                        "x86_64_native_admitted" => "x86_64_native_admitted",
                        _ => return Err(werr("E_POLICY_INVALID", "bad execution_model")),
                    },
                    b.steps_const,
                    b.theorem_ref,
                    b.exec_fn,
                    b.peak_stack_fn,
                ))
            })
            .transpose()?,
    })
}
pub fn map_v3_err(err: NpkgV3Error) -> WitnessCheckError {
    werr(err.code, err.message)
}
pub fn is_npkg_v3_bytes(b: &[u8]) -> bool {
    b.len() >= 8 && b[0..8] == NPKG_MAGIC_V3
}
pub fn convert_pcc_pubkey_to_core(pk: &PccLmsPublicKey) -> Result<LmsPublicKey, WitnessCheckError> {
    LmsPublicKey::from_bytes(&pk.to_bytes())
        .map_err(|e| werr("E_WITNESS_INVALID_PUBKEY", format!("LMS pubkey: {e}")))
}
pub fn check_pcc_lms_key_for_release(
    pubkey: &PccLmsPublicKey,
    custody: ReleaseKeyCustodyProfile,
) -> Result<(), WitnessCheckError> {
    req_wc!(
        !(custody == ReleaseKeyCustodyProfile::ProductionRelease
            && is_dev_ci_lms_pubkey_bytes(&pubkey.to_bytes())),
        E_RELEASE_DEV_KEY_FORBIDDEN,
        format!("CI dev LMS key ({DEV_CI_LMS_PUBKEY_BLAKE3_HEX}) forbidden in --release")
    );
    Ok(())
}
pub fn validate_safe_nld1_path_component(c: &str, lbl: &str) -> Result<(), WitnessCheckError> {
    req_wc!(
        !c.is_empty()
            && !matches!(c, "." | "..")
            && !c.contains("..")
            && !c.contains('/')
            && !c.contains('\\')
            && c.bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-')),
        "E_WITNESS_INVALID_PATH_COMPONENT",
        format!("unsafe {lbl} `{c}`")
    );
    Ok(())
}
pub fn verify_npkg_v3_with_nostd_replay(
    npkg_bytes: &[u8],
    auth: &NpkgV3Auth<'_>,
    replay_policy: &NpkgV3ReplayPolicy<'_>,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    let view =
        verify_npkg_v3_and_replay_nld1(npkg_bytes, auth, replay_policy).map_err(map_v3_err)?;
    let (s, sb, cb, authd, adm, sv) = (
        view.structure(),
        view.statement_bound(),
        view.code_bound(),
        view.authenticated(),
        view.admitted(),
        view.spec_verified(),
    );
    let symbol_proofs: Vec<_> = view
        .replayed_symbols()
        .iter()
        .map(|rec| {
            let rep = rec.kernel_report();
            VerifiedNpkgV3SymbolProof {
                symbol_name: rec.symbol_name().into(),
                isa_profile: rec.isa_profile().as_str().into(),
                target_root: rec.target_root().into(),
                spec_id: encode_hex(rec.spec_id()),
                artifact_blake3: encode_hex(rec.artifact_blake3()),
                nld1_blake3: encode_hex(rec.nld1_blake3()),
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
    Ok(VerifiedNpkgV3Witness {
        schema: NPKG_V3_WITNESS_SCHEMA,
        status: match (sv, sb) {
            (true, _) => NPKG_SPEC_VERIFIED_STATUS,
            (false, true) => NPKG_REPLAYED_STATEMENT_ONLY_STATUS,
            (false, false) => NPKG_REPLAYED_UNBOUND_STATUS,
        },
        statement_bound: sb,
        code_bound: cb,
        authenticated: authd,
        admitted: adm,
        verified: adm,
        spec_verified: sv,
        live_replayed: true,
        independent_kernel_verified: view.independent_kernel_verified(),
        npkg_blake3: blake3::hash(npkg_bytes).to_hex().to_string(),
        header_blake3: encode_hex(s.header_blake3()),
        proof_table_blake3: encode_hex(s.proof_table_blake3()),
        spec_id: encode_hex(s.spec_id()),
        contract_id: encode_hex(s.contract_id()),
        abi_id: encode_hex(s.abi_id()),
        artifact_blake3: encode_hex(s.artifact_blake3()),
        exec_text_blake3: encode_hex(s.exec_text_blake3()),
        exported_symbol_count: s.symbols().len(),
        replayed_symbol_count: symbol_proofs.len(),
        verified_symbol_count: if sv { symbol_proofs.len() } else { 0 },
        base_closure_blake3: encode_hex(&replay_policy.base_checkpoint.closure_blake3()),
        symbol_proofs,
    })
}
fn verify_v3_lms(
    npkg: &[u8],
    pk: &LmsPublicKey,
    sig: &LmsSignature,
    custody: ReleaseKeyCustodyProfile,
    base: &BaseEnvCheckpoint,
    expected_statements: Option<&BTreeMap<(String, String), OptionBNoStdExprAst>>,
    symbol_bindings: Option<&BTreeMap<(String, String), DeltaCodeBinding>>,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    verify_npkg_v3_with_nostd_replay(
        npkg,
        &NpkgV3Auth::PinnedLmsSignatureV3 {
            pubkey: pk,
            signature: sig,
            custody,
        },
        &NpkgV3ReplayPolicy {
            base_checkpoint: base,
            expected_symbol_spec_ids: None,
            expected_statements,
            symbol_bindings,
            limits: KernelCheckLimits::default_nostd(),
        },
    )
}
pub fn verify_npkg_v3_with_lms(
    n: &[u8],
    pk: &LmsPublicKey,
    sig: &LmsSignature,
    c: ReleaseKeyCustodyProfile,
    b: &BaseEnvCheckpoint,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    verify_v3_lms(n, pk, sig, c, b, None, None)
}
pub fn verify_npkg_v3_with_lms_bound(
    n: &[u8],
    pk: &LmsPublicKey,
    sig: &LmsSignature,
    c: ReleaseKeyCustodyProfile,
    b: &BaseEnvCheckpoint,
    stmts: &BTreeMap<(String, String), OptionBNoStdExprAst>,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    verify_v3_lms(n, pk, sig, c, b, Some(stmts), None)
}
pub fn verify_npkg_v3_with_lms_code_bound(
    n: &[u8],
    pk: &LmsPublicKey,
    sig: &LmsSignature,
    c: ReleaseKeyCustodyProfile,
    b: &BaseEnvCheckpoint,
    stmts: &BTreeMap<(String, String), OptionBNoStdExprAst>,
    binds: &BTreeMap<(String, String), DeltaCodeBinding>,
) -> Result<VerifiedNpkgV3Witness, WitnessCheckError> {
    verify_v3_lms(n, pk, sig, c, b, Some(stmts), Some(binds))
}
fn extract_v3_lms_sig(approval: &[u8]) -> Result<LmsSignature, WitnessCheckError> {
    req_wc!(
        !approval.is_empty(),
        "E_NPKG_APPROVAL_MISSING",
        ".npkg v3 approval empty"
    );
    if let Ok(sig) = LmsSignature::from_bytes(approval) {
        return Ok(sig);
    }
    let val = parse_strict_json(
        core::str::from_utf8(approval)
            .map_err(|_| werr("E_NPKG_APPROVAL_INVALID", "approval UTF-8"))?,
        "E_WITNESS_DUPLICATE_JSON_KEY",
        "E_NPKG_APPROVAL_INVALID",
        "v3 approval",
    )?;
    LmsSignature::from_hex(
        val.get("signature_hex")
            .or_else(|| val.get("lms_signature_hex"))
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| werr("E_NPKG_APPROVAL_INVALID", "missing signature_hex"))?,
    )
    .map_err(|e| werr("E_NPKG_APPROVAL_INVALID", format!("LMS sig: {e}")))
}
pub(crate) fn run_verify_npkg_cli_dispatch(
    req: &NpkgVerifyPolicyRequest<'_>,
    target_isa: Option<&str>,
    opts: &NpkgReleaseCliOptions,
) -> Result<VerifiedNpkgWitness, WitnessCheckError> {
    if opts.release_mode {
        if let NpkgAuthPolicy::LmsPubkey(pk)
        | NpkgAuthPolicy::LmsPubkeyAndPinnedSpec {
            pubkey: pk,
            pinned_specs: _,
        } = req.auth
        {
            check_pcc_lms_key_for_release(pk, ReleaseKeyCustodyProfile::ProductionRelease)?;
        }
    }
    if opts.strict_v3 {
        reject_legacy_v1_v2_container(req.npkg_bytes).map_err(map_v3_err)?;
    }
    if !is_npkg_v3_bytes(req.npkg_bytes) {
        if opts.release_mode && !matches!(req.replay_policy, NpkgReplayPolicy::RequireLiveReplay(_))
        {
            enforce_default_spec_verified_mode(if opts.allow_unreplayed_auth_only {
                ReleaseAdmissionMode::AllowUnreplayedAuthOnly
            } else {
                ReleaseAdmissionMode::RequireSpecVerifiedReplay
            })
            .map_err(map_v3_err)?;
        }
        return verify_npkg_bytes_with_policy_for_isa(req, target_isa);
    }
    let raw_base = crate::read_bounded_bytes(
        Path::new(
            opts.base_ndjson_path
                .as_deref()
                .ok_or_else(|| werr(E_NPKG_V3_REPLAY_FAILED, ".npkg v3 requires --base-ndjson"))?,
        ),
        MAX_BASE_NDJSON_BYTES,
        "base-ndjson",
        "E_IO",
    )?;
    let base_cp = checkpoint_base_env(
        &raw_base,
        BaseCheckpointRoots::AllDeclsInDag,
        MAX_BASE_NDJSON_BYTES as usize,
        &KernelCheckLimits::default_nostd(),
    )
    .map_err(|e| werr(E_NPKG_V3_REPLAY_FAILED, format!("base-ndjson: {e}")))?;
    if let Some(exp) = opts.base_closure_blake3.as_ref() {
        req_wc!(
            base_cp.closure_blake3() == *exp,
            E_NPKG_V3_BASE_CLOSURE_MISMATCH,
            "base-ndjson closure mismatch"
        );
    }
    let (s, custody) = (
        verify_npkg_v3_structural_bytes(req.npkg_bytes).map_err(map_v3_err)?,
        if opts.release_mode {
            ReleaseKeyCustodyProfile::ProductionRelease
        } else {
            ReleaseKeyCustodyProfile::DevTestOnly
        },
    );
    let (core_pk_sig, opt_pinned) = match req.auth {
        NpkgAuthPolicy::LmsPubkey(pk) => (
            Some((
                convert_pcc_pubkey_to_core(pk)?,
                extract_v3_lms_sig(s.approval_slice())?,
            )),
            None,
        ),
        NpkgAuthPolicy::PinnedSpecZeroKey(p) => (None, Some(p)),
        NpkgAuthPolicy::LmsPubkeyAndPinnedSpec {
            pubkey: pk,
            pinned_specs: p,
        } => (
            Some((
                convert_pcc_pubkey_to_core(pk)?,
                extract_v3_lms_sig(s.approval_slice())?,
            )),
            Some(p),
        ),
    };
    if let Some(r) = target_isa {
        req_wc!(
            NpkgCoreIsaProfile::parse_strict(r).is_some(),
            "E_NPKG_UNKNOWN_ISA",
            format!("unknown --target-isa `{r}`")
        );
    } else {
        req_wc!(
            !(opt_pinned.is_some() && s.layout() == NpkgFatLayoutMode::FatMultiIsa),
            "E_NPKG_TARGET_ISA_REQUIRED",
            "fat v3 requires --target-isa"
        );
    }
    let (mut syms, mut sym_specs) = (Vec::with_capacity(s.symbols().len()), BTreeMap::new());
    for (sym, entry) in s
        .symbols()
        .iter()
        .zip(s.proof_entries().iter())
        .filter(|(sym, _)| target_isa.is_none_or(|r| sym.isa() == r))
    {
        sym_specs.insert(sym.name().to_owned(), *entry.spec_id());
        syms.push(VerifiedNpkgSymbol {
            name: sym.name().into(),
            offset: sym.exec_offset(),
            size: sym.size_bytes(),
            stack_bound: sym.stack_bound_bytes(),
            isa: sym.isa().into(),
            vaddr: u64::from(sym.exec_offset()),
            slice_blake3: encode_hex(entry.artifact_blake3()),
        });
    }
    req_wc!(
        !syms.is_empty(),
        "E_NPKG_ISA_SLICE_NOT_FOUND",
        "no symbols matching --target-isa"
    );
    let verified_pinned_map = opt_pinned
        .map(|p| verify_v3_pinned_spec_policy(p, &s, &syms, &sym_specs))
        .transpose()?
        .flatten();
    let v3_auth = match core_pk_sig.as_ref() {
        Some((pubkey, signature)) => NpkgV3Auth::PinnedEmbeddedLmsSignatureV3 {
            pubkey,
            signature,
            custody,
        },
        None => NpkgV3Auth::ProofReplayWithOptionalPins {
            expected_spec_id: None,
            expected_exec_text_blake3: opt_pinned.map(|_| *s.exec_text_blake3()),
            expected_artifact_blake3: opt_pinned.map(|_| *s.artifact_blake3()),
        },
    };
    let (view, bound_meta) = if let Some(ref pol_path) = opts.admission_policy_json_path {
        let p = load_v3_cli_admission_policy(pol_path)?;
        let adm = verify_npkg_v3_and_admit(
            req.npkg_bytes,
            &v3_auth,
            &NpkgV3AdmissionPolicy {
                base_checkpoint: &base_cp,
                expected_symbol_spec_ids: (!p.specs.is_empty()).then_some(&p.specs),
                expected_statements: &p.stmts,
                symbol_bindings: &p.binds,
                limits: KernelCheckLimits::default_nostd(),
            },
        )
        .map_err(map_v3_err)?;
        let bm = p
            .bound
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
            verify_npkg_v3_structural_only_unadmitted(
                req.npkg_bytes,
                &v3_auth,
                &base_cp,
                KernelCheckLimits::default_nostd(),
            )
            .map_err(map_v3_err)?,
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
    let auth_mode = match (view.auth_verdict(), opt_pinned.is_some()) {
        (NpkgAuthVerdict::LmsVerified(_) | NpkgAuthVerdict::HssVerified(_), false) => {
            NPKG_AUTH_MODE_LMS_PUBKEY
        }
        (NpkgAuthVerdict::LmsVerified(_) | NpkgAuthVerdict::HssVerified(_), true) => {
            NPKG_AUTH_MODE_LMS_AND_PINNED_SPEC
        }
        (NpkgAuthVerdict::Unauthenticated | NpkgAuthVerdict::KeylessBlake3Pin, true) => {
            NPKG_AUTH_MODE_PINNED_SPEC_ZERO_KEY
        }
        _ => {
            return Err(werr(
                "E_NPKG_AUTH_REQUIRED",
                ".npkg v3 CLI requires LMS/HSS or PinnedSpecPolicy",
            ))
        }
    };
    Ok(mint_v3_replayed_witness(
        req.npkg_bytes,
        &s,
        &view,
        auth_mode,
        ind_ok,
        syms,
        verified_pinned_map,
        target_isa.map(ToOwned::to_owned),
        bound_meta,
    ))
}
