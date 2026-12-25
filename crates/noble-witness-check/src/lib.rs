#![forbid(unsafe_code)]
pub mod bound;
pub mod con_ron_backstop;
pub mod npkg;
pub mod npkg_v3;
pub mod option_b;
pub mod package_so;
pub use bound::CertifiedExecutionBound;
pub use noble_pcc::release::receipt::VerificationDepth as WitnessVerificationDepth;
use noble_pcc::{
    cli::{cli_arg_val_checked, parse_opt_u64_checked},
    pcc_elf::*,
    pqc_lms::*,
    release::{
        custody::*,
        option_b_sandbox::OptionBPinnedBaseClosure,
        receipt::{
            verify_lms_signed_release_receipt, FormatValidatedUnreplayed,
            UntrustedLmsSignedReceiptEnvelope, VerificationDepth,
            LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA,
        },
        spec_manifest::{
            verify_spec_profile_manifest_json, HardeningPolicy, SPEC_PROFILE_MANIFEST_SCHEMA,
        },
        ReleaseDenial, ReleasePolicy, UntrustedReceipt, RELEASE_RECEIPT_SCHEMA,
    },
    strict_json::parse_strict_json_mapped,
};
use noble_ssa_ast::SwImportId;
pub use npkg::{
    compute_symbol_receipt_bundle_blake3, parse_lms_pubkey_json, run_verify_npkg_cli,
    verify_npkg_bytes, NpkgReplayPolicy, NpkgVerifyRequest, PackageSoLiveReplayConfig,
    SymbolReceiptDigestInput, VerifiedNpkgSymbol, VerifiedNpkgWitness, FLAG_ELF_DYN, FLAG_ELF_EXEC,
    FLAG_HAS_APPROVAL, FLAG_HAS_EXEC_TEXT, FLAG_HAS_WITNESS, KNOWN_FLAGS_MASK,
    NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_MAGIC, NPKG_PAGE_SIZE,
    NPKG_STATIC_UNREPLAYED_STATUS, NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION, NPKG_WITNESS_SCHEMA,
    SYMBOL_RECEIPT_BUNDLE_SCHEMA,
};
pub use option_b::{
    compute_optb_theorem_ast_blake3_from_ndjson, verify_option_b_export_standalone,
    verify_option_b_export_with_binding, LiveReplayConfig, OptionBStandaloneRequest,
    VerifiedOptionBExportWitness,
};
pub use package_so::{
    canonical_boundary_package_signing_message, compute_impl_cert_blake3,
    run_verify_package_so_cli, verify_package_so_bytes, BoundaryPackageSigningInputs,
    UntrustedBoundaryPackageLmsEnvelope, VerifiedPackageSoWitness,
    BOUNDARY_PACKAGE_LMS_ENVELOPE_SCHEMA, BOUNDARY_PACKAGE_LMS_SIGNING_DOMAIN,
    BOUNDARY_PACKAGE_SCHEMA, TRIPLE_KERNEL_ADMITTED_STATUS, UNVERIFIED_BUILD_ARTIFACT_STATUS,
};
use serde::{Deserialize, Serialize};
use std::{fs, io::Read as _, path::Path};
pub const SELF_DISCLOSURE_SCHEMA: &str = "noble-witness-check-self-disclosure/v1";
pub const OFFLINE_STRUCTURAL_MODE: &str = "offline_structural_check_only";
pub const OFFLINE_FORMAT_VALIDATED_STATUS: &str = "format_validated_unreplayed";
pub const EXPORT_DAG_UNREPLAYED_MODE: &str = "export_dag_checked_unreplayed";
pub const TRIPLE_KERNEL_LIVE_REPLAYED_MODE: &str = "triple_kernel_live_replayed";
pub const ALLOWED_WRAPPER_RECEIPT_SCHEMAS: &[&str] = &[
    PCC_STORE_WORLD_RECEIPT_SCHEMA,
    PCC_REGALLOC_RECEIPT_SCHEMA,
    PCC_LEAF_RECEIPT_SCHEMA,
    PCC_LINKED_RECEIPT_SCHEMA,
];
macro_rules! wc_getters {
    (copy [$($n:ident),+ $(,)?]: $t:ty; $($r:tt)*) => { $(pub const fn $n(&self) -> $t { self.$n })+ wc_getters!($($r)*); };
    (str [$($n:ident),+ $(,)?]; $($r:tt)*) => { $(pub fn $n(&self) -> &str { &self.$n })+ wc_getters!($($r)*); };
    (opt_str [$($n:ident),+ $(,)?]; $($r:tt)*) => { $(pub fn $n(&self) -> Option<&str> { self.$n.as_deref() })+ wc_getters!($($r)*); };
    (opt_ref [$($n:ident: $t:ty),+ $(,)?]; $($r:tt)*) => { $(pub fn $n(&self) -> Option<&$t> { self.$n.as_ref() })+ wc_getters!($($r)*); };
    (slice [$($n:ident: $t:ty),+ $(,)?]; $($r:tt)*) => { $(pub fn $n(&self) -> &[$t] { &self.$n })+ wc_getters!($($r)*); };
    () => {};
}
macro_rules! req_wc {
    ($c:expr, $code:expr, $msg:expr) => {
        if !$c {
            return Err(crate::werr($code, $msg));
        }
    };
}
macro_rules! dec32 {
    (check $($s:ident),+ $(,)?) => { $(let _ = crate::decode_strict_hex_32(&$s, stringify!($s))?;)+ };
    ($s:ident) => { crate::decode_strict_hex_32(&$s, stringify!($s))? };
    ($s:expr, $f:literal) => { crate::decode_strict_hex_32($s, $f)? };
}
macro_rules! dec_opt32 {
    ($s:ident) => {
        crate::decode_opt_hex_32($s.as_deref(), stringify!($s))?
    };
}
pub(crate) use {dec32, dec_opt32, req_wc, wc_getters};
pub type WitnessCheckError = ReleaseDenial;
pub(crate) type WRes<T = ()> = Result<T, WitnessCheckError>;
pub(crate) fn werr(code: &'static str, msg: impl Into<String>) -> WitnessCheckError {
    WitnessCheckError::new(code, msg)
}
pub(crate) fn req_all(checks: &[(bool, &'static str, &str)]) -> WRes {
    for &(ok, c, m) in checks {
        req_wc!(ok, c, m);
    }
    Ok(())
}
pub(crate) fn uerr(e: PccElfError) -> WitnessCheckError {
    werr("E_USAGE", e.message)
}
pub fn check_flag_allowlist(r: &[String], cmd: &str, vf: &[&str], bf: &[&str]) -> WRes {
    noble_pcc::cli::check_flag_allowlist(r, cmd, vf, bf, "E_USAGE").map_err(uerr)
}
pub(crate) fn cli_opt(r: &[String], f: &str) -> WRes<Option<String>> {
    cli_arg_val_checked(r, f).map_err(uerr)
}
pub(crate) fn cli_req(r: &[String], cmd: &str, f: &str) -> WRes<String> {
    cli_opt(r, f)?.ok_or_else(|| werr("E_USAGE", format!("{cmd} {f}")))
}
pub(crate) fn cli_timeout_ms(r: &[String]) -> WRes<u64> {
    Ok(parse_opt_u64_checked(r, "--timeout-ms")
        .map_err(uerr)?
        .unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS))
}
pub(crate) fn read_text(p: &str, l: &str) -> WRes<String> {
    fs::read_to_string(p).map_err(|e| werr("E_IO", format!("{l}: {e}")))
}
pub(crate) fn cli_read_bytes(r: &[String], cmd: &str, f: &str, l: &str) -> WRes<Vec<u8>> {
    fs::read(cli_req(r, cmd, f)?).map_err(|e| werr("E_IO", format!("{l}: {e}")))
}
pub(crate) fn read_bounded_bytes(p: &Path, max: u64, l: &str, cap: &'static str) -> WRes<Vec<u8>> {
    let (mut buf, io) = (Vec::new(), |e| werr("E_IO", format!("{l}: {e}")));
    fs::File::open(p)
        .map_err(io)?
        .take(max.saturating_add(1))
        .read_to_end(&mut buf)
        .map_err(io)?;
    req_wc!(
        u64::try_from(buf.len()).unwrap_or(u64::MAX) <= max,
        cap,
        format!("{l} > {max}")
    );
    Ok(buf)
}
pub(crate) fn read_bounded_utf8(p: &str, max: u64, l: &str, cap: &'static str) -> WRes<String> {
    String::from_utf8(read_bounded_bytes(Path::new(p), max, l, cap)?)
        .map_err(|e| werr("E_IO", format!("{l}: {e}")))
}
pub(crate) fn parse_strict_json(
    raw: &str,
    dup: &'static str,
    syn: &'static str,
    l: &str,
) -> WRes<serde_json::Value> {
    parse_strict_json_mapped(raw, dup, syn, l, WitnessCheckError::new)
}
pub(crate) fn parse_json(raw: &str, syn: &'static str, l: &str) -> WRes<serde_json::Value> {
    parse_strict_json(raw, "E_WITNESS_DUPLICATE_JSON_KEY", syn, l)
}
pub(crate) fn from_json<T: serde::de::DeserializeOwned>(
    v: serde_json::Value,
    c: &'static str,
    l: &str,
) -> WRes<T> {
    serde_json::from_value(v).map_err(|e| werr(c, format!("{l}: {e}")))
}
pub(crate) fn axioms_permitted(ax: &[String]) -> bool {
    ax.iter()
        .all(|a| a != "sorryAx" && RELEASE_PERMITTED_AXIOMS.contains(&a.as_str()))
}
pub(crate) fn b3_bytes(b: &[u8]) -> [u8; 32] {
    *blake3::hash(b).as_bytes()
}
pub(crate) fn b3_hex(b: &[u8]) -> String {
    encode_hex(&b3_bytes(b))
}
pub(crate) fn decode_strict_hex_32(h: &str, f: &str) -> WRes<[u8; 32]> {
    req_wc!(
        h.len() == 64 && h.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
        "E_WITNESS_INVALID_HEX",
        f
    );
    noble_verify_core::option_b_dag::decode_hex32_strict(h)
        .map_err(|e| werr("E_WITNESS_INVALID_HEX", format!("{f}: {e}")))
}
pub(crate) fn decode_opt_hex_32(h: Option<&str>, f: &str) -> WRes<Option<[u8; 32]>> {
    h.map(|s| decode_strict_hex_32(s, f)).transpose()
}
pub fn parse_lms_pubkey_hex(hex: &str) -> Result<LmsPublicKey, WitnessCheckError> {
    LmsPublicKey::from_hex(hex.trim()).map_err(|e| werr(e.code, e.message))
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedManifestWitness {
    status: &'static str,
    verified: bool,
    schema: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    manifest_blake3: String,
    semantics_closure_blake3: String,
    target_theorem_ast_blake3: String,
    obligations_count: usize,
    allowed_sw_imports_count: usize,
    max_stack_bytes: u64,
    max_unverified_rx_bytes: u64,
    hardening_policy: HardeningPolicy,
    lms_algorithm: String,
    lms_leaf_index_q: u32,
    lms_pubkey_blake3: String,
}
impl VerifiedManifestWitness {
    wc_getters!(
        str [spec_id, contract_id, abi_id, manifest_blake3];
        copy [obligations_count]: usize;
        copy [lms_leaf_index_q]: u32;
    );
}
pub fn verify_lms_manifest_json(
    raw: &str,
    pk: &LmsPublicKey,
    imps: &[SwImportId],
) -> Result<VerifiedManifestWitness, WitnessCheckError> {
    let m = verify_spec_profile_manifest_json(raw, pk, imps)?;
    let sig = m.lms_signature();
    let [sp, ct, ab, sc, th] = [
        m.spec_id(),
        m.contract_id(),
        m.abi_id(),
        m.semantics_closure_blake3(),
        m.target_theorem_ast_blake3(),
    ]
    .map(|h| encode_hex(h));
    Ok(VerifiedManifestWitness {
        status: "verified",
        verified: true,
        schema: m.schema().into(),
        spec_id: sp,
        contract_id: ct,
        abi_id: ab,
        manifest_blake3: m.manifest_blake3_hex().into(),
        semantics_closure_blake3: sc,
        target_theorem_ast_blake3: th,
        obligations_count: 1usize.saturating_add(m.allowed_sw_imports().len()),
        allowed_sw_imports_count: m.allowed_sw_imports().len(),
        max_stack_bytes: m.max_stack_bytes(),
        max_unverified_rx_bytes: m.max_unverified_rx_bytes(),
        hardening_policy: m.hardening_policy(),
        lms_algorithm: sig.algorithm().into(),
        lms_leaf_index_q: sig.leaf_index_q(),
        lms_pubkey_blake3: sig.pubkey_blake3().into(),
    })
}
#[derive(Clone, Debug)]
pub struct ReceiptCheckOptions<'a> {
    pub expected_claim_id_hex: Option<&'a str>,
    pub expected_artifact_blake3_hex: Option<&'a str>,
    pub manifest_json: Option<&'a str>,
    pub lms_pubkey_hex: Option<&'a str>,
    pub resolved_sw_imports: &'a [SwImportId],
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedManifestReceiptBinding {
    manifest_blake3: String,
    spec_id: String,
    contract_id: String,
    abi_id: String,
    semantics_closure_blake3: String,
    lms_leaf_index_q: u32,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct VerifiedReceiptWitness {
    status: &'static str,
    admitted: bool,
    verification_mode: &'static str,
    claimed_verification_depth: VerificationDepth,
    live_replayed: bool,
    independent_kernel_verified: bool,
    all_expected_pins_supplied: bool,
    schema: String,
    subject_kind: String,
    trust_model: String,
    artifact_blake3: String,
    claim_id: String,
    source_closure_blake3: String,
    base_closure_blake3: String,
    receipt_blake3: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    certified_bound_blake3: Option<String>,
    nanoda_stack_size_bytes: u64,
    con_ron_declarations_checked: usize,
    con_ron_passed_claimed: bool,
    leanchecker_paranoid_passed_claimed: bool,
    axioms: Vec<String>,
    lms_envelope_authenticated: bool,
    manifest_binding: Option<VerifiedManifestReceiptBinding>,
}
impl VerifiedReceiptWitness {
    wc_getters!(
        copy [status, verification_mode]: &'static str;
        copy [
            admitted, live_replayed, independent_kernel_verified, all_expected_pins_supplied,
            lms_envelope_authenticated
        ]: bool;
        copy [claimed_verification_depth]: VerificationDepth;
        str [claim_id, artifact_blake3, receipt_blake3];
        opt_str [certified_bound_blake3];
    );
}
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct UntrustedWrapperRecheck {
    nanoda_passed: bool,
    nanoda_stack_size_bytes: u64,
    con_ron_passed: Option<bool>,
    leanchecker_paranoid_passed: bool,
    axioms: Vec<String>,
    export_blake3: String,
    leanexport_sha256: String,
    nanoda_sha256: String,
    leanchecker_paranoid_sha256: String,
}
fn revalidate_v2(
    u: &UntrustedReceipt,
    p: &ReleasePolicy,
    ea: Option<&str>,
    ec: Option<&str>,
) -> WRes<(FormatValidatedUnreplayed, [u8; 32], [u8; 32])> {
    req_wc!(
        axioms_permitted(&u.axioms),
        "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM",
        "axiom"
    );
    let (a, c) = (
        dec32!(ea.unwrap_or(&u.artifact_blake3), "art"),
        dec32!(ec.unwrap_or(&u.claim_id), "cl"),
    );
    Ok((u.revalidate_against(p, a, c)?, a, c))
}
pub fn verify_receipt_json(
    raw: &str,
    opts: &ReceiptCheckOptions<'_>,
) -> Result<VerifiedReceiptWitness, WitnessCheckError> {
    let ReceiptCheckOptions {
        expected_claim_id_hex: ec_hex,
        expected_artifact_blake3_hex: ea_hex,
        manifest_json: mjson,
        lms_pubkey_hex: pk_hex,
        resolved_sw_imports: imps,
    } = *opts;
    let pv = parse_json(raw, "E_WITNESS_INVALID_JSON", "receipt")?;
    let (pol, rp, schema) = (
        ReleasePolicy::pinned_435(),
        "E_WITNESS_RECEIPT_PARSE",
        pv["schema"]
            .as_str()
            .ok_or_else(|| werr("E_RELEASE_RECEIPT_SCHEMA", "schema"))?
            .to_string(),
    );
    let pk_req = || {
        parse_lms_pubkey_hex(pk_hex.ok_or_else(|| werr("E_WITNESS_MISSING_LMS_PUBKEY", "pubkey"))?)
    };
    let (u, lms_env) = match schema.as_str() {
        s if s == RELEASE_RECEIPT_SCHEMA => (from_json::<UntrustedReceipt>(pv, rp, "v2")?, None),
        s if s == LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA => {
            let pk = pk_req()?;
            let env: UntrustedLmsSignedReceiptEnvelope = from_json(pv, rp, "lms")?;
            (env.receipt.clone(), Some((env, pk)))
        }
        s if ALLOWED_WRAPPER_RECEIPT_SCHEMAS.contains(&s) => {
            req_all(&[
                (
                    pv["status"].as_str() == Some("verified")
                        && pv["verified"].as_bool() == Some(true),
                    "E_WITNESS_RECEIPT_STATUS",
                    "status",
                ),
                (
                    pv["trust_model"].as_str() == Some(RELEASE_TRUST_MODEL),
                    "E_RELEASE_RECEIPT_TRUST_MODEL",
                    "tm",
                ),
            ])?;
            let UntrustedWrapperRecheck {
                nanoda_passed: np,
                nanoda_stack_size_bytes: nss,
                con_ron_passed: crp,
                leanchecker_paranoid_passed: lpp,
                axioms: ia,
                export_blake3: ie,
                leanexport_sha256: le,
                nanoda_sha256: na,
                leanchecker_paranoid_sha256: lp,
            } = from_json(pv["independent_kernel_recheck"].clone(), rp, "recheck")?;
            req_all(&[
                (np && lpp, "E_WITNESS_KERNEL_FAILED", "kernel"),
                (
                    nss == RELEASE_NANODA_STACK_BYTES,
                    "E_RELEASE_RECEIPT_STACK_LIMIT",
                    "stack",
                ),
                (crp == Some(true), "E_WITNESS_CON_RON_REQUIRED", "con_ron"),
                (
                    le == pol.expected_leanexport_sha256
                        && na == pol.expected_nanoda_sha256
                        && lp == pol.expected_leanchecker_paranoid_sha256,
                    "E_RELEASE_RECEIPT_TOOLCHAIN_PIN",
                    "pin",
                ),
                (
                    axioms_permitted(&ia),
                    "E_RELEASE_RECEIPT_FORBIDDEN_AXIOM",
                    "axiom",
                ),
            ])?;
            let u: UntrustedReceipt = from_json(pv["release_receipt"].clone(), rp, "rr")?;
            req_wc!(
                u.export_blake3 == ie && u.axioms == ia,
                "E_WITNESS_RECEIPT_MISMATCH",
                "rr"
            );
            (u, None)
        }
        _ => {
            return Err(werr(
                "E_RELEASE_RECEIPT_SCHEMA",
                format!("schema `{schema}`"),
            ))
        }
    };
    let (v, ea, ec) = revalidate_v2(&u, &pol, ea_hex, ec_hex)?;
    let lms_auth = if let Some((env, pk)) = lms_env {
        let _ = verify_lms_signed_release_receipt(&env, &pk, &pol, ea, ec)?;
        true
    } else {
        false
    };
    let mb = mjson
        .map(|raw| -> WRes<_> {
            let m = verify_spec_profile_manifest_json(raw, &pk_req()?, imps)?;
            let sem = encode_hex(m.semantics_closure_blake3());
            req_wc!(
                v.source_closure_blake3() == sem
                    && (v.subject_kind() != "option_b_verified_export"
                        || v.base_closure_blake3() == sem),
                "E_WITNESS_MANIFEST_CLOSURE_MISMATCH",
                "closure"
            );
            Ok(VerifiedManifestReceiptBinding {
                manifest_blake3: m.manifest_blake3_hex().into(),
                spec_id: encode_hex(m.spec_id()),
                contract_id: encode_hex(m.contract_id()),
                abi_id: encode_hex(m.abi_id()),
                semantics_closure_blake3: sem,
                lms_leaf_index_q: m.lms_signature().leaf_index_q(),
            })
        })
        .transpose()?;
    Ok(VerifiedReceiptWitness {
        status: OFFLINE_FORMAT_VALIDATED_STATUS,
        admitted: false,
        verification_mode: OFFLINE_STRUCTURAL_MODE,
        claimed_verification_depth: v.verification_depth(),
        live_replayed: false,
        independent_kernel_verified: false,
        all_expected_pins_supplied: ea_hex.is_some() && ec_hex.is_some(),
        schema,
        subject_kind: v.subject_kind().into(),
        trust_model: v.trust_model().into(),
        artifact_blake3: v.artifact_blake3_hex(),
        claim_id: v.claim_id_hex(),
        source_closure_blake3: v.source_closure_blake3().into(),
        base_closure_blake3: v.base_closure_blake3().into(),
        receipt_blake3: v.receipt_blake3().into(),
        certified_bound_blake3: v.certified_bound_blake3().map(str::to_owned),
        nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        con_ron_declarations_checked: v.con_ron_declarations_checked(),
        con_ron_passed_claimed: true,
        leanchecker_paranoid_passed_claimed: true,
        axioms: u.axioms,
        lms_envelope_authenticated: lms_auth,
        manifest_binding: mb,
    })
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct PinnedToolchainDisclosure {
    lean_435_store_prefix: &'static str,
    lean_binary_sha256: &'static str,
    libleanshared_sha256: &'static str,
    libinit_shared_sha256: &'static str,
    leanexport_sha256: &'static str,
    nanoda_sha256: &'static str,
    con_ron_sha256: &'static str,
    leanchecker_paranoid_sha256: &'static str,
}
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct SelfDisclosure {
    schema: &'static str,
    crate_name: &'static str,
    crate_version: &'static str,
    forbid_unsafe_code: bool,
    zero_compiler_deps: bool,
    allowed_dependencies: [&'static str; 7],
    forbidden_dependencies: [&'static str; 4],
    pinned_trust_model: &'static str,
    pinned_receipt_schema: &'static str,
    pinned_manifest_schema: &'static str,
    pinned_lms_algorithm: &'static str,
    pinned_lms_typecode: u32,
    pinned_lmots_typecode: u32,
    pinned_lms_signature_kind: &'static str,
    pinned_nanoda_stack_size_bytes: u64,
    permitted_axioms: [&'static str; 3],
    pinned_toolchain: PinnedToolchainDisclosure,
    pinned_option_b_store_world_closure_id: &'static str,
    pinned_option_b_store_world_closure_blake3: String,
}
impl SelfDisclosure {
    wc_getters!(
        copy [forbid_unsafe_code, zero_compiler_deps]: bool;
        copy [pinned_nanoda_stack_size_bytes]: u64;
        copy [pinned_lms_algorithm]: &'static str;
    );
    pub const fn pinned_lean_binary_sha256(&self) -> &'static str {
        self.pinned_toolchain.lean_binary_sha256
    }
}
pub fn self_disclosure() -> SelfDisclosure {
    let sw = OptionBPinnedBaseClosure::compiled_in_store_world();
    SelfDisclosure {
        schema: SELF_DISCLOSURE_SCHEMA,
        crate_name: "noble-witness-check",
        crate_version: env!("CARGO_PKG_VERSION"),
        forbid_unsafe_code: true,
        zero_compiler_deps: true,
        allowed_dependencies: [
            "noble-pcc",
            "noble-pcc-elf-core",
            "noble-ssa-ast",
            "noble-verify-core",
            "blake3",
            "serde",
            "serde_json",
        ],
        forbidden_dependencies: [
            "noble-lower",
            "noble-research",
            "noble-pcc-legacy",
            "noble-embed",
        ],
        pinned_trust_model: RELEASE_TRUST_MODEL,
        pinned_receipt_schema: RELEASE_RECEIPT_SCHEMA,
        pinned_manifest_schema: SPEC_PROFILE_MANIFEST_SCHEMA,
        pinned_lms_algorithm: LMS_ALGORITHM_LABEL,
        pinned_lms_typecode: LMS_SHAKE_M32_H5,
        pinned_lmots_typecode: LMOTS_SHAKE_N32_W8,
        pinned_lms_signature_kind: LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
        pinned_nanoda_stack_size_bytes: RELEASE_NANODA_STACK_BYTES,
        permitted_axioms: RELEASE_PERMITTED_AXIOMS,
        pinned_toolchain: PinnedToolchainDisclosure {
            lean_435_store_prefix: PINNED_LEAN_435_STORE_PREFIX,
            lean_binary_sha256: PINNED_LEAN_435_BINARY_SHA256,
            libleanshared_sha256: PINNED_LIBLEANSHARED_435_SHA256,
            libinit_shared_sha256: PINNED_LIBINIT_SHARED_435_SHA256,
            leanexport_sha256: PINNED_LEANEXPORT_435_SHA256,
            nanoda_sha256: PINNED_NANODA_435_SHA256,
            con_ron_sha256: PINNED_CON_RON_435_SHA256,
            leanchecker_paranoid_sha256: PINNED_LEANCHECKER_PARANOID_435_SHA256,
        },
        pinned_option_b_store_world_closure_id: sw.closure_id(),
        pinned_option_b_store_world_closure_blake3: encode_hex(&sw.closure_blake3()),
    }
}
pub fn run_verify_lms_manifest_cli(
    rest: &[String],
) -> Result<VerifiedManifestWitness, WitnessCheckError> {
    let cmd = "verify-lms-manifest";
    check_flag_allowlist(rest, cmd, &["--manifest", "--lms-pubkey-hex"], &[])?;
    let req = |f| cli_req(rest, cmd, f);
    verify_lms_manifest_json(
        &read_text(&req("--manifest")?, "manifest")?,
        &parse_lms_pubkey_hex(&req("--lms-pubkey-hex")?)?,
        &[],
    )
}
pub fn run_verify_receipt_cli(
    rest: &[String],
) -> Result<VerifiedReceiptWitness, WitnessCheckError> {
    let cmd = "verify-receipt";
    check_flag_allowlist(
        rest,
        cmd,
        &[
            "--receipt",
            "--manifest",
            "--lms-pubkey-hex",
            "--expected-claim-id",
            "--expected-artifact-blake3",
        ],
        &[],
    )?;
    let opt = |f| cli_opt(rest, f);
    let (r, m, pk, cl, art) = (
        read_text(&cli_req(rest, cmd, "--receipt")?, "receipt")?,
        opt("--manifest")?
            .map(|p| read_text(&p, "manifest"))
            .transpose()?,
        opt("--lms-pubkey-hex")?,
        opt("--expected-claim-id")?,
        opt("--expected-artifact-blake3")?,
    );
    verify_receipt_json(
        &r,
        &ReceiptCheckOptions {
            expected_claim_id_hex: cl.as_deref(),
            expected_artifact_blake3_hex: art.as_deref(),
            manifest_json: m.as_deref(),
            lms_pubkey_hex: pk.as_deref(),
            resolved_sw_imports: &[],
        },
    )
}
