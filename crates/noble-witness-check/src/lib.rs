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
use noble_pcc_elf_core::tcb_parsers::{
    npkg_res_cli_core as nrc, roles_ast_wc_core as rac, wc_pin_ssa_core as wps,
};
use noble_ssa_ast::SwImportId;
pub use npkg::*;
pub use nrc::wc_api::*;
pub use option_b::*;
use serde::{Serialize, Serializer};
use serde_json::Value as Jv;
use std::{fs, io::Read as _, ops::Deref, path::Path};
type S = String;
type B3 = [u8; 32];
type SS = &'static str;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type U = usize;
pub type VerifiedManifestReceiptBinding = rac::CoreManifestBinding<S>;
pub type ReceiptCheckOptions<'a> = rac::CoreReceiptCheckOptions<'a, SwImportId>;
pub const ALLOWED_WRAPPER_RECEIPT_SCHEMAS: &[SS] = &nrc::ALLOWED_WRAPPER_RECEIPT_SCHEMAS;
#[doc(hidden)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WcStr(S);
impl wps::CoreStr for WcStr {
    fn as_core_str(&self) -> &str {
        &self.0
    }
}
#[doc(hidden)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WcVec<T>(V<T>);
impl<T> wps::CoreSlice for WcVec<T> {
    type Item = T;
    fn as_core_slice(&self) -> &[T] {
        &self.0
    }
}
pub(crate) fn ws(s: impl Into<S>) -> WcStr {
    WcStr(s.into())
}
pub(crate) fn wv<T>(v: V<T>) -> WcVec<T> {
    WcVec(v)
}
macro_rules! cs { ($v:vis $($n:ident = $x:expr),+ $(,)?) => { $($v const $n: &'static str = $x;)+ }; }
macro_rules! st {
    ($(#[$m:meta])* $v:vis $n:ident $(<$l:lifetime>)? { $($fv:vis $($f:ident),+ : $t:ty;)+ }) => {
        $(#[$m])* $v struct $n $(<$l>)? { $($($fv $f: $t,)+)+ }
    };
}
macro_rules! ne {
    ($s:literal) => {
        concat!("E_NPKG_", $s)
    };
}
macro_rules! g {
    (c [$($n:ident),+]: $t:ty; $($r:tt)*) => { $(pub const fn $n(&self) -> $t { self.$n })+ g!($($r)*); };
    (mc $p:ident [$($n:ident: $t:ty),+]; $($r:tt)*) => { $(pub const fn $n(&self) -> $t { self.$p.$n() })+ g!($($r)*); };
    (s [$($n:ident),+]; $($r:tt)*) => { $(pub fn $n(&self) -> &str { &self.$n })+ g!($($r)*); };
    (ib $p:ident [$($i:literal $n:ident),+]; $($r:tt)*) => { $(pub const fn $n(&self) -> &B3 { &self.$p[$i] })+ g!($($r)*); };
    (rb [$($n:ident),+]; $($r:tt)*) => { $(pub const fn $n(&self) -> &B3 { &self.$n })+ g!($($r)*); };
    () => {};
}
macro_rules! req_wc {
    ($c:expr, $code:expr, $msg:expr) => {
        if !$c {
            return Err(crate::werr($code, $msg));
        }
    };
}
macro_rules! ser_json_str {
    ($t:ty, |$s:ident| $e:expr) => {
        impl Serialize for $t {
            fn serialize<Se: Serializer>(&self, s: Se) -> Result<Se::Ok, Se::Error> {
                let $s = self;
                serde_json::from_str::<Jv>($e).map_err(serde::ser::Error::custom)?.serialize(s)
            }
        }
    };
}
macro_rules! wrap_wit {
    ($n:ident, $t:ty) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub struct $n($t);
        impl Deref for $n {
            type Target = $t;
            fn deref(&self) -> &$t {
                &self.0
            }
        }
        ser_json_str!($n, |s| s.0.json_str());
    };
}
pub(crate) use {cs, g, ne, req_wc, ser_json_str, st, wrap_wit};
pub type WitnessCheckError = ReleaseDenial;
type Err = WitnessCheckError;
pub(crate) type WRes<T = ()> = Result<T, Err>;
pub(crate) fn werr(c: SS, m: impl Into<S>) -> Err {
    Err::new(c, m)
}
pub(crate) fn rac_e(e: rac::RolesAstWcCoreError) -> Err {
    let c = e.error_code();
    werr(c, c)
}
pub(crate) fn wps_e(e: wps::WcPinSsaError) -> Err {
    let c = e.error_code();
    werr(c, c)
}
pub(crate) fn chk(ok: bool, c: SS) -> WRes {
    need(ok.then_some(()), c)
}
pub(crate) fn need<T>(o: O<T>, c: SS) -> WRes<T> {
    o.ok_or_else(|| werr(c, c))
}
pub(crate) fn req_all(checks: &[(bool, SS)]) -> WRes {
    checks.iter().try_for_each(|&(ok, c)| chk(ok, c))
}
fn uerr(e: PccElfError) -> Err {
    werr(nrc::E_WC_USAGE, e.message)
}
pub fn check_flag_allowlist(r: &[S], cmd: &str, vf: &[&str], bf: &[&str]) -> WRes {
    noble_pcc::cli::check_flag_allowlist(r, cmd, vf, bf, nrc::E_WC_USAGE).map_err(uerr)
}
pub(crate) fn cli_opt(r: &[S], f: &str) -> WRes<O<S>> {
    cav(r, f).map_err(uerr)
}
pub(crate) fn cli_req(r: &[S], cmd: &str, f: &str) -> WRes<S> {
    cli_opt(r, f)?.ok_or_else(|| werr(nrc::E_WC_USAGE, format!("{cmd} {f}")))
}
pub(crate) fn cli_timeout_ms(r: &[S]) -> WRes<u64> {
    Ok(pou(r, "--timeout-ms")
        .map_err(uerr)?
        .unwrap_or(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS))
}
pub(crate) fn io_e(l: &str, e: impl std::fmt::Display) -> Err {
    werr(nrc::E_WC_IO, format!("{l}: {e}"))
}
pub(crate) fn read_text(p: &str, l: &str) -> WRes<S> {
    fs::read_to_string(p).map_err(|e| io_e(l, e))
}
pub(crate) fn read_bounded_bytes(p: &Path, max: u64, l: &str, cap: SS) -> WRes<V<u8>> {
    let mut b = vec![];
    fs::File::open(p)
        .map_err(|e| io_e(l, e))?
        .take(max.saturating_add(1))
        .read_to_end(&mut b)
        .map_err(|e| io_e(l, e))?;
    req_wc!(
        nrc::check_bounded_read_len_core(b.len() as u64, max),
        cap,
        format!("{l} > {max}")
    );
    Ok(b)
}
pub(crate) fn read_bounded_utf8(p: &str, max: u64, l: &str, cap: SS) -> WRes<S> {
    S::from_utf8(read_bounded_bytes(Path::new(p), max, l, cap)?).map_err(|e| io_e(l, e))
}
pub(crate) fn parse_json(raw: &str, syn: SS, l: &str) -> WRes<Jv> {
    parse_strict_json_mapped(raw, nrc::E_WC_DUPLICATE_JSON_KEY, syn, l, Err::new)
}
pub(crate) fn axioms_permitted(ax: &[S]) -> bool {
    ax.iter()
        .all(|a| nrc::is_permitted_release_axiom_bytes(a.as_bytes()))
}
pub(crate) fn b3_bytes(b: &[u8]) -> B3 {
    *blake3::hash(b).as_bytes()
}
pub(crate) fn hex32(h: &B3) -> S {
    encode_hex(h)
}
pub(crate) fn h32(h: &str) -> WRes<B3> {
    nrc::decode_hex32_strict_bytes_core(h.as_bytes()).map_err(|c| werr(c, c))
}
pub fn parse_lms_pubkey_hex(hex: &str) -> WRes<LmsPublicKey> {
    LmsPublicKey::from_hex(hex.trim()).map_err(|e| werr(e.code, e.message))
}
pub(crate) fn sb<const N: U>(a: [&str; N]) -> [&[u8]; N] {
    a.map(str::as_bytes)
}
pub(crate) fn ob(o: O<&str>) -> O<&[u8]> {
    o.map(str::as_bytes)
}
pub(crate) fn mj<T>(
    cap: U,
    f: impl Fn(&mut [u8]) -> Result<(T, U), rac::RolesAstWcCoreError>,
) -> WRes<(T, S)> {
    let mut sz = cap.max(4096);
    loop {
        let mut buf = vec![0u8; sz];
        match f(&mut buf) {
            Ok((t, n)) => return Ok((t, S::from_utf8(buf[..n].to_vec()).unwrap_or_default())),
            Err(rac::RolesAstWcCoreError::CapacityExceeded) => sz = sz.saturating_mul(2),
            Err(e) => return Err(rac_e(e)),
        }
    }
}
pub(crate) fn rj_s(v: &impl Serialize) -> S {
    serde_json::to_string(v).unwrap_or_else(|_| "null".into())
}
wrap_wit!(
    VerifiedManifestWitness,
    wps::CoreVerifiedManifestWitness<WcStr>
);
pub fn verify_lms_manifest_json(
    raw: &str,
    pk: &LmsPublicKey,
    imps: &[SwImportId],
) -> WRes<VerifiedManifestWitness> {
    let m = verify_spec_profile_manifest_json(raw, pk, imps)?;
    let (sg, hp) = (m.lms_signature(), rj_s(&m.hardening_policy()));
    let s = sb([
        m.schema(),
        sg.algorithm(),
        sg.pubkey_blake3(),
        m.manifest_blake3_hex(),
    ]);
    let rb = [
        m.spec_id(),
        m.contract_id(),
        m.abi_id(),
        m.semantics_closure_blake3(),
        m.target_theorem_ast_blake3(),
    ];
    let (li, imp, q0) = (
        [m.max_stack_bytes(), m.max_unverified_rx_bytes()],
        m.allowed_sw_imports().len(),
        sg.leaf_index_q(),
    );
    let ((q, oc), j) = mj(2048 + hp.len(), |o| {
        wps::wc_manifest_verify_and_format_core(o, imp, q0, s, rb, li, hp.as_bytes())
            .map(|(q, oc, n)| ((q, oc), n))
    })?;
    let h = (
        ws(m.manifest_blake3_hex()),
        ws(hex32(rb[0])),
        ws(hex32(rb[1])),
        ws(hex32(rb[2])),
        ws(hex32(rb[3])),
    );
    Ok(VerifiedManifestWitness(wps::build_manifest_witness_core(
        q,
        oc,
        h,
        ws(j),
    )))
}
wrap_wit!(
    VerifiedReceiptWitness,
    wps::CoreVerifiedReceiptWitness<WcStr>
);
pub fn verify_receipt_json(raw: &str, o: &ReceiptCheckOptions<'_>) -> WRes<VerifiedReceiptWitness> {
    use nrc::ReceiptSchemaKindCore as Sk;
    fn fs<T: serde::de::DeserializeOwned>(s: &str) -> WRes<T> {
        serde_json::from_str(s).map_err(|e| werr(nrc::E_WC_RECEIPT_PARSE, format!("{e}")))
    }
    let (pol, rb) = (ReleasePolicy::pinned_435(), raw.as_bytes());
    let p4 = sb([
        RELEASE_TRUST_MODEL,
        &pol.expected_leanexport_sha256,
        &pol.expected_nanoda_sha256,
        &pol.expected_leanchecker_paranoid_sha256,
    ]);
    let (kind, s0, s1, wsp) = wps::parse_receipt_435_core(rb, p4).map_err(|c| werr(c, c))?;
    let pk_req = || parse_lms_pubkey_hex(need(o.lms_pubkey_hex, nrc::E_WC_MISSING_LMS_PUBKEY)?);
    let (u, env, wi) = match (kind, wsp) {
        (Sk::DirectReleaseReceipt, _) => (fs::<UntrustedReceipt>(raw)?, None, None),
        (Sk::LmsSignedReceiptEnvelope, _) => {
            let (pk, e) = (pk_req()?, fs::<UntrustedLmsSignedReceiptEnvelope>(raw)?);
            (e.receipt.clone(), Some((e, pk)), None)
        }
        (Sk::WrapperReceipt, Some(sp)) => {
            let u: UntrustedReceipt = fs(&raw[sp.release_receipt_off..sp.release_receipt_end])?;
            let ax: V<S> = fs(&raw[sp.recheck_axioms_off..sp.recheck_axioms_end])?;
            let exp = &rb[sp.recheck_export_off..sp.recheck_export_end];
            (
                u.clone(),
                None,
                Some(rac::finalize_wrapper_recheck_input_core(
                    sp.policy_input,
                    u.export_blake3.as_bytes(),
                    exp,
                    u.axioms == ax,
                )),
            )
        }
        (Sk::WrapperReceipt, None) => return Err(werr(nrc::E_WC_RECEIPT_PARSE, "wrap")),
    };
    let (eah, ech) = (o.expected_artifact_blake3_hex, o.expected_claim_id_hex);
    let mb = o
        .manifest_json
        .map(|r| {
            verify_lms_manifest_json(r, &pk_req()?, o.resolved_sw_imports)
                .map(|m| m.0.into_binding())
        })
        .transpose()?;
    let rf = sb([
        &u.artifact_blake3,
        &u.claim_id,
        &u.source_closure_blake3,
        &u.base_closure_blake3,
    ]);
    let pins =
        wps::prep_receipt_pins_mb_core([ob(eah), ob(ech)], mb.as_ref(), rf).map_err(rac_e)?;
    let (ea, ec, he) = (
        pins.expected_artifact_b3,
        pins.expected_claim_b3,
        env.is_some(),
    );
    let la = env
        .map(|(e, k)| verify_lms_signed_release_receipt(&e, &k, &pol, ea, ec))
        .transpose()?
        .is_some();
    let v = u.revalidate_against(&pol, ea, ec)?;
    let (dj, ax) = (
        rj_s(&v.verification_depth()),
        u.axioms.iter().map(S::as_bytes).collect::<V<_>>(),
    );
    let st = sb([
        &raw[s0..s1],
        &u.subject_kind,
        &u.trust_model,
        &u.artifact_blake3,
        &u.claim_id,
        &u.source_closure_blake3,
        &u.base_closure_blake3,
        &u.receipt_blake3,
    ]);
    let fl = [
        axioms_permitted(&u.axioms),
        eah.is_some(),
        ech.is_some(),
        he,
        la,
    ];
    let (cb, crd) = (
        ob(u.certified_bound_blake3.as_deref()),
        u.con_ron_declarations_checked,
    );
    let ((ap, auth), j) = mj(4096, |o| {
        wps::wc_receipt_verify_fmt_mb_core(
            o,
            kind,
            fl,
            &pins,
            wi.as_ref(),
            dj.as_bytes(),
            st,
            cb,
            crd,
            &ax,
            mb.as_ref(),
        )
        .map(|(a, b, n)| ((a, b), n))
    })?;
    let cw = wps::CoreVerifiedReceiptWitness::from_verified(
        ap,
        auth,
        ws(u.claim_id),
        ws(u.artifact_blake3),
        ws(u.receipt_blake3),
        u.certified_bound_blake3.map(ws),
        ws(j),
    );
    Ok(VerifiedReceiptWitness(cw))
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelfDisclosure(wps::CoreSelfDisclosure<WcStr>);
impl Deref for SelfDisclosure {
    type Target = wps::CoreSelfDisclosure<WcStr>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
ser_json_str!(SelfDisclosure, |s| s.0.json_str());
const _: () = assert!(rac::verify_wc_self_disclosure_bundle_core(
    true,
    true,
    nrc::WC_NANODA_STACK_BYTES,
    nrc::WC_ALLOWED_DEPENDENCIES.len(),
    nrc::WC_FORBIDDEN_DEPENDENCIES.len(),
));
pub fn self_disclosure() -> SelfDisclosure {
    let sw = OptionBPinnedBaseClosure::compiled_in_store_world();
    let tc = sb([
        PINNED_LEAN_435_STORE_PREFIX,
        PINNED_LEAN_435_BINARY_SHA256,
        PINNED_LIBLEANSHARED_435_SHA256,
        PINNED_LIBINIT_SHARED_435_SHA256,
        PINNED_LEANEXPORT_435_SHA256,
        PINNED_NANODA_435_SHA256,
        PINNED_CON_RON_435_SHA256,
        PINNED_LEANCHECKER_PARANOID_435_SHA256,
    ]);
    let (cid, cb3) = (sw.closure_id().as_bytes(), sw.closure_blake3());
    let j = mj(4096, |o| {
        rac::format_self_disclosure_json_into(
            o,
            env!("CARGO_PKG_VERSION").as_bytes(),
            tc,
            cid,
            &cb3,
        )
        .map(|n| ((), n))
    })
    .map_or_else(|_| "{}".into(), |(_, s)| s);
    SelfDisclosure(wps::CoreSelfDisclosure::from_verified(
        ws(j),
        LMS_ALGORITHM_LABEL,
        PINNED_LEAN_435_BINARY_SHA256,
    ))
}
pub fn run_verify_lms_manifest_cli(r: &[S]) -> WRes<VerifiedManifestWitness> {
    let p = rac::parse_wc_manifest_cli_args_core(&r.iter().map(S::as_bytes).collect::<V<_>>())
        .map_err(rac_e)?;
    verify_lms_manifest_json(
        &read_text(&r[p.manifest_idx], "manifest")?,
        &parse_lms_pubkey_hex(&r[p.pubkey_hex_idx])?,
        &[],
    )
}
pub fn run_verify_receipt_cli(r: &[S]) -> WRes<VerifiedReceiptWitness> {
    let p = rac::parse_wc_receipt_cli_args_core(&r.iter().map(S::as_bytes).collect::<V<_>>())
        .map_err(rac_e)?;
    let opt = |i: O<U>| i.map(|k| r[k].as_str());
    let m = opt(p.manifest_idx)
        .map(|f| read_text(f, "manifest"))
        .transpose()?;
    verify_receipt_json(
        &read_text(&r[p.receipt_idx], "receipt")?,
        &ReceiptCheckOptions {
            expected_claim_id_hex: opt(p.expected_claim_id_idx),
            expected_artifact_blake3_hex: opt(p.expected_artifact_idx),
            manifest_json: m.as_deref(),
            lms_pubkey_hex: opt(p.pubkey_hex_idx),
            resolved_sw_imports: &[],
        },
    )
}
