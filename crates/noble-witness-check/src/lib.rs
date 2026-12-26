#![forbid(unsafe_code)]
pub mod bound;
pub mod con_ron_backstop;
pub mod npkg;
pub mod npkg_v3;
pub mod option_b;
pub use bound::CertifiedExecutionBound;
pub use noble_pcc::release::receipt::VerificationDepth as WitnessVerificationDepth;
use noble_pcc::{
    cli::{cli_arg_val_checked as cav, parse_opt_u64_checked as pou},
    pcc_elf::*,
    pqc_lms::*,
    release::{
        custody::*, option_b_sandbox::OptionBPinnedBaseClosure, receipt::*, spec_manifest::*,
    },
    strict_json::parse_strict_json_mapped,
};
use noble_ssa_ast::SwImportId;
pub use npkg::*;
pub use option_b::*;
use serde::{Deserialize, Serialize};
use serde_json::Value as Jv;
use std::{fs, io::Read as _, path::Path};
type S = String;
type B3 = [u8; 32];
type SS = &'static str;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type U = usize;
type Vmb = VerifiedManifestReceiptBinding;
type Vmw = VerifiedManifestWitness;
type Vrw = VerifiedReceiptWitness;
type Sd = SelfDisclosure;
macro_rules! pc { ($($n:ident = $v:expr),+) => { $(pub const $n: SS = $v;)+ }; }
pc!(
    SELF_DISCLOSURE_SCHEMA = "noble-witness-check-self-disclosure/v1",
    OFFLINE_STRUCTURAL_MODE = "offline_structural_check_only",
    OFFLINE_FORMAT_VALIDATED_STATUS = "format_validated_unreplayed",
    EXPORT_DAG_UNREPLAYED_MODE = "export_dag_checked_unreplayed",
    TRIPLE_KERNEL_LIVE_REPLAYED_MODE = "triple_kernel_live_replayed"
);
pub const ALLOWED_WRAPPER_RECEIPT_SCHEMAS: &[SS] = &[
    PCC_STORE_WORLD_RECEIPT_SCHEMA,
    PCC_REGALLOC_RECEIPT_SCHEMA,
    PCC_LEAF_RECEIPT_SCHEMA,
    PCC_LINKED_RECEIPT_SCHEMA,
];
macro_rules! we {
    ($s:literal) => {
        concat!("E_WITNESS_", $s)
    };
}
macro_rules! re {
    ($s:literal) => {
        concat!("E_RELEASE_RECEIPT_", $s)
    };
}
macro_rules! wc_getters {
    (copy [$($n:ident),+]: $t:ty; $($r:tt)*) => { $(pub const fn $n(&self) -> $t { self.$n })+ wc_getters!($($r)*); };
    (cref [$($n:ident),+]: $t:ty; $($r:tt)*) => { $(pub const fn $n(&self) -> &$t { &self.$n })+ wc_getters!($($r)*); };
    (sub $p:ident [$($n:ident),+]: $t:ty; $($r:tt)*) => { $(pub const fn $n(&self) -> $t { self.$p.$n })+ wc_getters!($($r)*); };
    (sub_str $p:ident [$($n:ident),+]; $($r:tt)*) => { $(pub fn $n(&self) -> &str { &self.$p.$n })+ wc_getters!($($r)*); };
    (str [$($n:ident),+]; $($r:tt)*) => { $(pub fn $n(&self) -> &str { &self.$n })+ wc_getters!($($r)*); };
    (opt_str [$($n:ident),+]; $($r:tt)*) => { $(pub fn $n(&self) -> Option<&str> { self.$n.as_deref() })+ wc_getters!($($r)*); };
    (opt_ref [$($n:ident: $t:ty),+]; $($r:tt)*) => { $(pub fn $n(&self) -> Option<&$t> { self.$n.as_ref() })+ wc_getters!($($r)*); };
    (slice [$($n:ident: $t:ty),+]; $($r:tt)*) => { $(pub fn $n(&self) -> &[$t] { &self.$n })+ wc_getters!($($r)*); };
    () => {};
}
macro_rules! def_fixed {
    ($v:vis $name:ident, $inst:ident, { $($f:ident : $t:ty = $val:expr),+ $(,)? }) => {
        #[derive(Clone, Debug, PartialEq, Eq, Serialize)]
        $v struct $name { $($f: $t,)+ }
        const $inst: $name = $name { $($f: $val,)+ };
    };
}
macro_rules! ser_st {
    ($($v:vis struct $n:ident { $($($(#[$m:meta])* $f:ident),+ : $t:ty;)+ })+) => {
        $(#[derive(Clone, Debug, PartialEq, Eq, Serialize)] $v struct $n { $($($(#[$m])* $f: $t,)+)+ })+
    };
}
macro_rules! req_wc {
    ($c:expr, $code:expr, $msg:expr) => {
        if !$c {
            return Err(crate::werr($code, $msg));
        }
    };
}
macro_rules! dec32 {
    ($s:ident) => {
        crate::decode_strict_hex_32(&$s, stringify!($s))?
    };
    ($s:expr, $f:literal) => {
        crate::decode_strict_hex_32($s, $f)?
    };
}
macro_rules! dec_opt32 {
    ($s:ident) => {
        crate::decode_opt_hex_32($s.as_deref(), stringify!($s))?
    };
}
pub(crate) use {dec32, dec_opt32, req_wc, wc_getters};
pub type WitnessCheckError = ReleaseDenial;
type Err = WitnessCheckError;
pub(crate) type WRes<T = ()> = Result<T, Err>;
pub(crate) fn werr(c: SS, m: impl Into<S>) -> Err {
    Err::new(c, m)
}
pub(crate) fn chk(ok: bool, c: SS) -> WRes {
    req_wc!(ok, c, c);
    Ok(())
}
pub(crate) fn need<T>(o: O<T>, c: SS) -> WRes<T> {
    o.ok_or_else(|| werr(c, c))
}
pub(crate) fn req_all(checks: &[(bool, SS)]) -> WRes {
    for &(ok, c) in checks {
        chk(ok, c)?;
    }
    Ok(())
}
pub(crate) fn uerr(e: PccElfError) -> Err {
    werr("E_USAGE", e.message)
}
pub fn check_flag_allowlist(r: &[S], cmd: &str, vf: &[&str], bf: &[&str]) -> WRes {
    noble_pcc::cli::check_flag_allowlist(r, cmd, vf, bf, "E_USAGE").map_err(uerr)
}
pub(crate) fn cli_opt(r: &[S], f: &str) -> WRes<O<S>> {
    cav(r, f).map_err(uerr)
}
pub(crate) fn cli_req(r: &[S], cmd: &str, f: &str) -> WRes<S> {
    cli_opt(r, f)?.ok_or_else(|| werr("E_USAGE", format!("{cmd} {f}")))
}
pub(crate) fn cli_timeout_ms(r: &[S]) -> WRes<u64> {
    Ok(pou(r, "--timeout-ms")
        .map_err(uerr)?
        .unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS))
}
fn io_e(l: &str, e: impl std::fmt::Display) -> Err {
    werr("E_IO", format!("{l}: {e}"))
}
pub(crate) fn read_text(p: &str, l: &str) -> WRes<S> {
    fs::read_to_string(p).map_err(|e| io_e(l, e))
}
pub(crate) fn cli_read_bytes(r: &[S], cmd: &str, f: &str, l: &str) -> WRes<V<u8>> {
    fs::read(cli_req(r, cmd, f)?).map_err(|e| io_e(l, e))
}
pub(crate) fn read_bounded_bytes(p: &Path, max: u64, l: &str, cap: SS) -> WRes<V<u8>> {
    let mut buf = vec![];
    fs::File::open(p)
        .map_err(|e| io_e(l, e))?
        .take(max.saturating_add(1))
        .read_to_end(&mut buf)
        .map_err(|e| io_e(l, e))?;
    req_wc!(buf.len() as u64 <= max, cap, format!("{l} > {max}"));
    Ok(buf)
}
pub(crate) fn read_bounded_utf8(p: &str, max: u64, l: &str, cap: SS) -> WRes<S> {
    S::from_utf8(read_bounded_bytes(Path::new(p), max, l, cap)?).map_err(|e| io_e(l, e))
}
pub(crate) fn parse_strict_json(raw: &str, dup: SS, syn: SS, l: &str) -> WRes<Jv> {
    parse_strict_json_mapped(raw, dup, syn, l, Err::new)
}
pub(crate) fn parse_json(raw: &str, syn: SS, l: &str) -> WRes<Jv> {
    parse_strict_json(raw, we!("DUPLICATE_JSON_KEY"), syn, l)
}
pub(crate) fn from_json<T: serde::de::DeserializeOwned>(v: Jv, c: SS, l: &str) -> WRes<T> {
    serde_json::from_value(v).map_err(|e| werr(c, format!("{l}: {e}")))
}
pub(crate) fn axioms_permitted(ax: &[S]) -> bool {
    ax.iter()
        .all(|a| RELEASE_PERMITTED_AXIOMS.contains(&a.as_str()))
}
pub(crate) fn b3_bytes(b: &[u8]) -> B3 {
    *blake3::hash(b).as_bytes()
}
pub(crate) fn hex32(h: &B3) -> S {
    encode_hex(h)
}
pub(crate) fn b3_hex(b: &[u8]) -> S {
    hex32(&b3_bytes(b))
}
pub(crate) fn decode_strict_hex_32(h: &str, f: &str) -> WRes<B3> {
    let e = we!("INVALID_HEX");
    chk(
        h.len() == 64 && h.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')),
        e,
    )?;
    noble_verify_core::option_b_dag::decode_hex32_strict(h)
        .map_err(|x| werr(e, format!("{f}: {x}")))
}
pub(crate) fn h32(h: &str) -> WRes<B3> {
    decode_strict_hex_32(h, "hex")
}
pub(crate) fn decode_opt_hex_32(h: O<&str>, f: &str) -> WRes<O<B3>> {
    h.map(|s| decode_strict_hex_32(s, f)).transpose()
}
pub fn parse_lms_pubkey_hex(hex: &str) -> WRes<LmsPublicKey> {
    LmsPublicKey::from_hex(hex.trim()).map_err(|e| werr(e.code, e.message))
}
ser_st!(
    pub struct VerifiedManifestReceiptBinding {
        manifest_blake3, spec_id, contract_id, abi_id, semantics_closure_blake3: S;
        lms_leaf_index_q: u32;
    }
    pub struct VerifiedManifestWitness {
        status: SS; verified: bool; schema, target_theorem_ast_blake3, lms_algorithm, lms_pubkey_blake3: S;
        #[serde(flatten)] b: Vmb;
        obligations_count, allowed_sw_imports_count: U;
        max_stack_bytes, max_unverified_rx_bytes: u64;
        hardening_policy: HardeningPolicy;
    }
    pub struct VerifiedReceiptWitness {
        #[serde(flatten)] fx: RcFixed;
        claimed_verification_depth: VerificationDepth;
        all_expected_pins_supplied, lms_envelope_authenticated: bool;
        schema, subject_kind, trust_model, artifact_blake3, claim_id, source_closure_blake3, base_closure_blake3, receipt_blake3: S;
        #[serde(skip_serializing_if = "Option::is_none")] certified_bound_blake3: O<S>;
        con_ron_declarations_checked: U;
        axioms: V<S>;
        manifest_binding: O<Vmb>;
    }
    pub struct SelfDisclosure {
        #[serde(flatten)] c: SdConst;
        pinned_option_b_store_world_closure_id: SS;
        pinned_option_b_store_world_closure_blake3: S;
    }
);
impl Vmw {
    wc_getters!(
        sub_str b [spec_id, contract_id, abi_id, manifest_blake3];
        copy [obligations_count]: U;
        sub b [lms_leaf_index_q]: u32;
    );
}
pub fn verify_lms_manifest_json(raw: &str, pk: &LmsPublicKey, imps: &[SwImportId]) -> WRes<Vmw> {
    let m = verify_spec_profile_manifest_json(raw, pk, imps)?;
    let (sig, imp) = (m.lms_signature(), m.allowed_sw_imports().len());
    let [sp, ct, ab, sc, th] = [
        m.spec_id(),
        m.contract_id(),
        m.abi_id(),
        m.semantics_closure_blake3(),
        m.target_theorem_ast_blake3(),
    ]
    .map(hex32);
    Ok(Vmw {
        status: "verified",
        verified: true,
        schema: m.schema().into(),
        b: Vmb {
            manifest_blake3: m.manifest_blake3_hex().into(),
            spec_id: sp,
            contract_id: ct,
            abi_id: ab,
            semantics_closure_blake3: sc,
            lms_leaf_index_q: sig.leaf_index_q(),
        },
        target_theorem_ast_blake3: th,
        obligations_count: imp + 1,
        allowed_sw_imports_count: imp,
        max_stack_bytes: m.max_stack_bytes(),
        max_unverified_rx_bytes: m.max_unverified_rx_bytes(),
        hardening_policy: m.hardening_policy(),
        lms_algorithm: sig.algorithm().into(),
        lms_pubkey_blake3: sig.pubkey_blake3().into(),
    })
}
#[derive(Clone, Debug)]
pub struct ReceiptCheckOptions<'a> {
    pub expected_claim_id_hex: O<&'a str>,
    pub expected_artifact_blake3_hex: O<&'a str>,
    pub manifest_json: O<&'a str>,
    pub lms_pubkey_hex: O<&'a str>,
    pub resolved_sw_imports: &'a [SwImportId],
}
def_fixed!(RcFixed, RC_FIXED, {
    status: SS = OFFLINE_FORMAT_VALIDATED_STATUS,
    admitted: bool = false,
    verification_mode: SS = OFFLINE_STRUCTURAL_MODE,
    live_replayed: bool = false,
    independent_kernel_verified: bool = false,
    nanoda_stack_size_bytes: u64 = RELEASE_NANODA_STACK_BYTES,
    con_ron_passed_claimed: bool = true,
    leanchecker_paranoid_passed_claimed: bool = true
});
impl Vrw {
    wc_getters!(
        sub fx [status]: SS;
        sub fx [admitted, live_replayed, independent_kernel_verified]: bool;
        copy [all_expected_pins_supplied, lms_envelope_authenticated]: bool;
        str [claim_id, artifact_blake3, receipt_blake3];
        opt_str [certified_bound_blake3];
    );
}
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct WrapperRecheck {
    nanoda_passed: bool,
    nanoda_stack_size_bytes: u64,
    con_ron_passed: O<bool>,
    leanchecker_paranoid_passed: bool,
    axioms: V<S>,
    export_blake3: S,
    leanexport_sha256: S,
    nanoda_sha256: S,
    leanchecker_paranoid_sha256: S,
}
pub fn verify_receipt_json(raw: &str, o: &ReceiptCheckOptions<'_>) -> WRes<Vrw> {
    fn fj<T: serde::de::DeserializeOwned>(v: Jv) -> WRes<T> {
        from_json(v, we!("RECEIPT_PARSE"), "r")
    }
    let mut pv = parse_json(raw, we!("INVALID_JSON"), "receipt")?;
    let (pol, schema) = (
        ReleasePolicy::pinned_435(),
        need(pv["schema"].as_str(), re!("SCHEMA"))?.to_string(),
    );
    let pk_req = || parse_lms_pubkey_hex(need(o.lms_pubkey_hex, we!("MISSING_LMS_PUBKEY"))?);
    let (u, lms_env) = match schema.as_str() {
        s if s == RELEASE_RECEIPT_SCHEMA => (fj::<UntrustedReceipt>(pv)?, None),
        s if s == LMS_SIGNED_RECEIPT_ENVELOPE_SCHEMA => {
            let (pk, env) = (pk_req()?, fj::<UntrustedLmsSignedReceiptEnvelope>(pv)?);
            (env.receipt.clone(), Some((env, pk)))
        }
        s if ALLOWED_WRAPPER_RECEIPT_SCHEMAS.contains(&s) => {
            req_all(&[
                (
                    pv["status"].as_str() == Some("verified")
                        && pv["verified"].as_bool() == Some(true),
                    we!("RECEIPT_STATUS"),
                ),
                (
                    pv["trust_model"].as_str() == Some(RELEASE_TRUST_MODEL),
                    re!("TRUST_MODEL"),
                ),
            ])?;
            let rc: WrapperRecheck = fj(pv["independent_kernel_recheck"].take())?;
            req_all(&[
                (
                    rc.nanoda_passed && rc.leanchecker_paranoid_passed,
                    we!("KERNEL_FAILED"),
                ),
                (
                    rc.nanoda_stack_size_bytes == RELEASE_NANODA_STACK_BYTES,
                    re!("STACK_LIMIT"),
                ),
                (rc.con_ron_passed == Some(true), we!("CON_RON_REQUIRED")),
                (
                    (
                        &rc.leanexport_sha256,
                        &rc.nanoda_sha256,
                        &rc.leanchecker_paranoid_sha256,
                    ) == (
                        &pol.expected_leanexport_sha256,
                        &pol.expected_nanoda_sha256,
                        &pol.expected_leanchecker_paranoid_sha256,
                    ),
                    re!("TOOLCHAIN_PIN"),
                ),
                (axioms_permitted(&rc.axioms), re!("FORBIDDEN_AXIOM")),
            ])?;
            let u: UntrustedReceipt = fj(pv["release_receipt"].take())?;
            chk(
                u.export_blake3 == rc.export_blake3 && u.axioms == rc.axioms,
                we!("RECEIPT_MISMATCH"),
            )?;
            (u, None)
        }
        _ => return Err(werr(re!("SCHEMA"), &schema)),
    };
    chk(axioms_permitted(&u.axioms), re!("FORBIDDEN_AXIOM"))?;
    let (ea_h, ec_h) = (o.expected_artifact_blake3_hex, o.expected_claim_id_hex);
    let (ea, ec) = (
        h32(ea_h.unwrap_or(&u.artifact_blake3))?,
        h32(ec_h.unwrap_or(&u.claim_id))?,
    );
    let v = u.revalidate_against(&pol, ea, ec)?;
    let lms_auth = lms_env
        .map(|(env, pk)| verify_lms_signed_release_receipt(&env, &pk, &pol, ea, ec))
        .transpose()?
        .is_some();
    let mb = o
        .manifest_json
        .map(|raw| -> WRes<_> {
            let m = verify_lms_manifest_json(raw, &pk_req()?, o.resolved_sw_imports)?;
            let sc = &m.b.semantics_closure_blake3;
            chk(
                u.source_closure_blake3 == *sc
                    && (u.subject_kind != "option_b_verified_export"
                        || u.base_closure_blake3 == *sc),
                we!("MANIFEST_CLOSURE_MISMATCH"),
            )?;
            Ok(m.b)
        })
        .transpose()?;
    Ok(Vrw {
        fx: RC_FIXED,
        claimed_verification_depth: v.verification_depth(),
        all_expected_pins_supplied: ea_h.is_some() && ec_h.is_some(),
        schema,
        subject_kind: u.subject_kind,
        trust_model: u.trust_model,
        artifact_blake3: u.artifact_blake3,
        claim_id: u.claim_id,
        source_closure_blake3: u.source_closure_blake3,
        base_closure_blake3: u.base_closure_blake3,
        receipt_blake3: u.receipt_blake3,
        certified_bound_blake3: u.certified_bound_blake3,
        con_ron_declarations_checked: u.con_ron_declarations_checked,
        axioms: u.axioms,
        lms_envelope_authenticated: lms_auth,
        manifest_binding: mb,
    })
}
def_fixed!(pub PinnedToolchainDisclosure, TC_DISC, {
    lean_435_store_prefix: SS = PINNED_LEAN_435_STORE_PREFIX,
    lean_binary_sha256: SS = PINNED_LEAN_435_BINARY_SHA256,
    libleanshared_sha256: SS = PINNED_LIBLEANSHARED_435_SHA256,
    libinit_shared_sha256: SS = PINNED_LIBINIT_SHARED_435_SHA256,
    leanexport_sha256: SS = PINNED_LEANEXPORT_435_SHA256,
    nanoda_sha256: SS = PINNED_NANODA_435_SHA256,
    con_ron_sha256: SS = PINNED_CON_RON_435_SHA256,
    leanchecker_paranoid_sha256: SS = PINNED_LEANCHECKER_PARANOID_435_SHA256
});
def_fixed!(SdConst, SD_CONST, {
    schema: SS = SELF_DISCLOSURE_SCHEMA,
    crate_name: SS = "noble-witness-check",
    crate_version: SS = env!("CARGO_PKG_VERSION"),
    forbid_unsafe_code: bool = true,
    zero_compiler_deps: bool = true,
    allowed_dependencies: [SS; 7] = [
        "noble-pcc", "noble-pcc-elf-core", "noble-ssa-ast", "noble-verify-core",
        "blake3", "serde", "serde_json"
    ],
    forbidden_dependencies: [SS; 4] = ["noble-lower", "noble-research", "noble-pcc-legacy", "noble-embed"],
    pinned_trust_model: SS = RELEASE_TRUST_MODEL,
    pinned_receipt_schema: SS = RELEASE_RECEIPT_SCHEMA,
    pinned_manifest_schema: SS = SPEC_PROFILE_MANIFEST_SCHEMA,
    pinned_lms_algorithm: SS = LMS_ALGORITHM_LABEL,
    pinned_lms_typecode: u32 = LMS_SHAKE_M32_H5,
    pinned_lmots_typecode: u32 = LMOTS_SHAKE_N32_W8,
    pinned_lms_signature_kind: SS = LMS_DOSSIER_APPROVAL_SIGNATURE_KIND,
    pinned_nanoda_stack_size_bytes: u64 = RELEASE_NANODA_STACK_BYTES,
    permitted_axioms: [SS; 3] = RELEASE_PERMITTED_AXIOMS,
    pinned_toolchain: PinnedToolchainDisclosure = TC_DISC
});
impl Sd {
    wc_getters!(
        sub c [forbid_unsafe_code, zero_compiler_deps]: bool;
        sub c [pinned_nanoda_stack_size_bytes]: u64;
        sub c [pinned_lms_algorithm]: SS;
    );
    pub const fn pinned_lean_binary_sha256(&self) -> SS {
        self.c.pinned_toolchain.lean_binary_sha256
    }
}
pub fn self_disclosure() -> Sd {
    let sw = OptionBPinnedBaseClosure::compiled_in_store_world();
    Sd {
        c: SD_CONST,
        pinned_option_b_store_world_closure_id: sw.closure_id(),
        pinned_option_b_store_world_closure_blake3: hex32(&sw.closure_blake3()),
    }
}
pub fn run_verify_lms_manifest_cli(rest: &[S]) -> WRes<Vmw> {
    let (cmd, fs) = ("verify-lms-manifest", ["--manifest", "--lms-pubkey-hex"]);
    check_flag_allowlist(rest, cmd, &fs, &[])?;
    let req = |i| cli_req(rest, cmd, fs[i]);
    verify_lms_manifest_json(
        &read_text(&req(0)?, "manifest")?,
        &parse_lms_pubkey_hex(&req(1)?)?,
        &[],
    )
}
pub fn run_verify_receipt_cli(rest: &[S]) -> WRes<Vrw> {
    let (cmd, fs) = (
        "verify-receipt",
        [
            "--receipt",
            "--manifest",
            "--lms-pubkey-hex",
            "--expected-claim-id",
            "--expected-artifact-blake3",
        ],
    );
    check_flag_allowlist(rest, cmd, &fs, &[])?;
    let opt = |i| cli_opt(rest, fs[i]);
    let (r, m, pk, cl, art) = (
        read_text(&cli_req(rest, cmd, fs[0])?, "receipt")?,
        opt(1)?.map(|p| read_text(&p, "manifest")).transpose()?,
        opt(2)?,
        opt(3)?,
        opt(4)?,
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
