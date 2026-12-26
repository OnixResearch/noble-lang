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
use noble_pcc_elf_core::tcb_parsers::{npkg_res_cli_core as nrc, roles_ast_wc_core as rac};
use noble_ssa_ast::SwImportId;
pub use npkg::*;
pub use nrc::wc_api::*;
pub use option_b::*;
use serde::{Serialize, Serializer};
use serde_json::Value as Jv;
use std::{fs, io::Read as _, path::Path};
type S = String;
type B3 = [u8; 32];
type SS = &'static str;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type U = usize;
pub type VerifiedManifestReceiptBinding = rac::CoreManifestBinding<S>;
pub type ReceiptCheckOptions<'a> = rac::CoreReceiptCheckOptions<'a, SwImportId>;
type Vmb = VerifiedManifestReceiptBinding;
type Vmw = VerifiedManifestWitness;
type Vrw = VerifiedReceiptWitness;
type Sd = SelfDisclosure;
pub const ALLOWED_WRAPPER_RECEIPT_SCHEMAS: &[SS] = &nrc::ALLOWED_WRAPPER_RECEIPT_SCHEMAS;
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
    (v [$($n:ident: $t:ty = $v:expr),+]; $($r:tt)*) => { $(pub const fn $n(&self) -> $t { $v })+ g!($($r)*); };
    (c [$($n:ident),+]: $t:ty; $($r:tt)*) => { $(pub const fn $n(&self) -> $t { self.$n })+ g!($($r)*); };
    (m $p:ident [$($n:ident),+]: $t:ty; $($r:tt)*) => { $(pub const fn $n(&self) -> $t { self.$p.$n })+ g!($($r)*); };
    (ms $p:ident [$($n:ident),+]; $($r:tt)*) => { $(pub fn $n(&self) -> &str { &self.$p.$n })+ g!($($r)*); };
    (mc $p:ident [$($n:ident: $t:ty),+]; $($r:tt)*) => { $(pub const fn $n(&self) -> $t { self.$p.$n() })+ g!($($r)*); };
    (s [$($n:ident),+]; $($r:tt)*) => { $(pub fn $n(&self) -> &str { &self.$n })+ g!($($r)*); };
    (is $p:ident [$($i:literal $n:ident),+]; $($r:tt)*) => { $(pub fn $n(&self) -> &str { &self.$p[$i] })+ g!($($r)*); };
    (io $p:ident [$($i:literal $n:ident),+]; $($r:tt)*) => { $(pub fn $n(&self) -> O<&str> { self.$p[$i].as_deref() })+ g!($($r)*); };
    (ib $p:ident [$($i:literal $n:ident),+]; $($r:tt)*) => { $(pub const fn $n(&self) -> &B3 { &self.$p[$i] })+ g!($($r)*); };
    (rb [$($n:ident),+]; $($r:tt)*) => { $(pub const fn $n(&self) -> &B3 { &self.$n })+ g!($($r)*); };
    () => {};
}
macro_rules! wit_st {
    ($n:ident { $($k:ident $t:ty : $($f:ident),+;)+ }) => {
        #[derive(Clone, Debug, PartialEq, Eq, Serialize)]
        pub struct $n { $($($f: wit_st!(@t $k $t),)+)+ }
        impl $n { $(wit_st!(@g $k $t [$($f),+]);)+ }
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
macro_rules! req_wc {
    ($c:expr, $code:expr, $msg:expr) => {
        if !$c {
            return Err(crate::werr($code, $msg));
        }
    };
}
macro_rules! ser_j {
    ($t:ty, $f:tt) => {
        impl Serialize for $t {
            fn serialize<Se: Serializer>(&self, s: Se) -> Result<Se::Ok, Se::Error> {
                serde_json::from_str::<Jv>(&self.$f)
                    .map_err(serde::ser::Error::custom)?
                    .serialize(s)
            }
        }
    };
}
pub(crate) use {cs, g, ne, req_wc, ser_j, st, wit_st};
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
    let mut buf = vec![];
    fs::File::open(p)
        .map_err(|e| io_e(l, e))?
        .take(max.saturating_add(1))
        .read_to_end(&mut buf)
        .map_err(|e| io_e(l, e))?;
    req_wc!(
        nrc::check_bounded_read_len_core(buf.len() as u64, max),
        cap,
        format!("{l} > {max}")
    );
    Ok(buf)
}
pub(crate) fn read_bounded_utf8(p: &str, max: u64, l: &str, cap: SS) -> WRes<S> {
    S::from_utf8(read_bounded_bytes(Path::new(p), max, l, cap)?).map_err(|e| io_e(l, e))
}
pub(crate) fn parse_json(raw: &str, syn: SS, l: &str) -> WRes<Jv> {
    parse_strict_json_mapped(raw, nrc::E_WC_DUPLICATE_JSON_KEY, syn, l, Err::new)
}
pub(crate) fn from_json<T: serde::de::DeserializeOwned>(v: Jv, c: SS, l: &str) -> WRes<T> {
    serde_json::from_value(v).map_err(|e| werr(c, format!("{l}: {e}")))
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
pub(crate) fn b3_hex(b: &[u8]) -> S {
    hex32(&b3_bytes(b))
}
pub(crate) fn h32(h: &str) -> WRes<B3> {
    nrc::decode_hex32_strict_bytes_core(h.as_bytes()).map_err(|c| werr(c, c))
}
pub(crate) fn oh32(h: O<&str>) -> WRes<O<B3>> {
    h.map(h32).transpose()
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
st!(#[derive(Clone, Debug, PartialEq, Eq)] pub VerifiedManifestWitness { b: Vmb; obligations_count: U; j: S; });
ser_j!(Vmw, j);
impl Vmw {
    g!(ms b [spec_id, contract_id, abi_id, manifest_blake3]; c [obligations_count]: U; m b [lms_leaf_index_q]: u32;);
}
pub fn verify_lms_manifest_json(raw: &str, pk: &LmsPublicKey, imps: &[SwImportId]) -> WRes<Vmw> {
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
    let (aw, j) = mj(2048 + hp.len(), |o| {
        rac::verify_wc_manifest_and_format_core(
            o,
            m.allowed_sw_imports().len(),
            sg.leaf_index_q(),
            s,
            rb,
            [m.max_stack_bytes(), m.max_unverified_rx_bytes()],
            hp.as_bytes(),
        )
    })?;
    let [spec_id, contract_id, abi_id, semantics_closure_blake3] =
        [rb[0], rb[1], rb[2], rb[3]].map(hex32);
    Ok(Vmw {
        b: Vmb {
            manifest_blake3: m.manifest_blake3_hex().into(),
            spec_id,
            contract_id,
            abi_id,
            semantics_closure_blake3,
            lms_leaf_index_q: aw.lms_leaf_index_q(),
        },
        obligations_count: aw.obligations_count(),
        j,
    })
}
st!(#[derive(Clone, Debug, PartialEq, Eq)] pub VerifiedReceiptWitness {
    all_expected_pins_supplied, lms_envelope_authenticated: bool;
    claim_id, artifact_blake3, receipt_blake3, j: S;
    certified_bound_blake3: O<S>;
});
ser_j!(Vrw, j);
impl Vrw {
    pub fn certified_bound_blake3(&self) -> O<&str> {
        self.certified_bound_blake3.as_deref()
    }
    g!(
        v [status: SS = OFFLINE_FORMAT_VALIDATED_STATUS, admitted: bool = false, live_replayed: bool = false, independent_kernel_verified: bool = false];
        c [all_expected_pins_supplied, lms_envelope_authenticated]: bool;
        s [claim_id, artifact_blake3, receipt_blake3];
    );
}
pub fn verify_receipt_json(raw: &str, o: &ReceiptCheckOptions<'_>) -> WRes<Vrw> {
    use nrc::ReceiptSchemaKindCore as Sk;
    fn fs<T: serde::de::DeserializeOwned>(s: &str) -> WRes<T> {
        serde_json::from_str(s).map_err(|e| werr(nrc::E_WC_RECEIPT_PARSE, format!("{e}")))
    }
    let (pol, ce, rb) = (ReleasePolicy::pinned_435(), |c| werr(c, c), raw.as_bytes());
    let (kind, s0, s1) = nrc::parse_receipt_envelope_header_core(rb).map_err(ce)?;
    let pk_req = || parse_lms_pubkey_hex(need(o.lms_pubkey_hex, nrc::E_WC_MISSING_LMS_PUBKEY)?);
    let (u, lms_env, wi) = match kind {
        Sk::DirectReleaseReceipt => (fs::<UntrustedReceipt>(raw)?, None, None),
        Sk::LmsSignedReceiptEnvelope => {
            let (pk, e) = (pk_req()?, fs::<UntrustedLmsSignedReceiptEnvelope>(raw)?);
            (e.receipt.clone(), Some((e, pk)), None)
        }
        Sk::WrapperReceipt => {
            let sp = nrc::parse_and_verify_wrapper_receipt_json_core(
                rb,
                RELEASE_TRUST_MODEL.as_bytes(),
                pol.expected_leanexport_sha256.as_bytes(),
                pol.expected_nanoda_sha256.as_bytes(),
                pol.expected_leanchecker_paranoid_sha256.as_bytes(),
            )
            .map_err(ce)?;
            let u: UntrustedReceipt = fs(&raw[sp.release_receipt_off..sp.release_receipt_end])?;
            let ax: V<S> = fs(&raw[sp.recheck_axioms_off..sp.recheck_axioms_end])?;
            let w = rac::finalize_wrapper_recheck_input_core(
                sp.policy_input,
                u.export_blake3.as_bytes(),
                &rb[sp.recheck_export_off..sp.recheck_export_end],
                u.axioms == ax,
            );
            (u, None, Some(w))
        }
    };
    let (eah, ech) = (o.expected_artifact_blake3_hex, o.expected_claim_id_hex);
    let mb = o
        .manifest_json
        .map(|r| verify_lms_manifest_json(r, &pk_req()?, o.resolved_sw_imports).map(|m| m.b))
        .transpose()?;
    let pins = rac::prepare_wc_receipt_pins_core(
        ob(eah),
        ob(ech),
        u.artifact_blake3.as_bytes(),
        u.claim_id.as_bytes(),
        mb.as_ref().map(|m| m.semantics_closure_blake3.as_bytes()),
        u.source_closure_blake3.as_bytes(),
        u.base_closure_blake3.as_bytes(),
    )
    .map_err(rac_e)?;
    let (ea, ec, he) = (
        pins.expected_artifact_b3,
        pins.expected_claim_b3,
        lms_env.is_some(),
    );
    let la = lms_env
        .map(|(e, k)| verify_lms_signed_release_receipt(&e, &k, &pol, ea, ec))
        .transpose()?
        .is_some();
    let v = u.revalidate_against(&pol, ea, ec)?;
    let (dj, ax) = (
        rj_s(&v.verification_depth()),
        u.axioms.iter().map(S::as_bytes).collect::<V<_>>(),
    );
    let mbf = mb.as_ref().map(|m| {
        let a = sb([
            &m.manifest_blake3,
            &m.spec_id,
            &m.contract_id,
            &m.abi_id,
            &m.semantics_closure_blake3,
        ]);
        (a, m.lms_leaf_index_q)
    });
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
    let (aw, j) = mj(4096, |o| {
        rac::verify_wc_receipt_and_format_core(
            o,
            kind,
            [
                axioms_permitted(&u.axioms),
                eah.is_some(),
                ech.is_some(),
                he,
                la,
            ],
            &pins,
            wi.as_ref(),
            dj.as_bytes(),
            st,
            ob(u.certified_bound_blake3.as_deref()),
            u.con_ron_declarations_checked,
            &ax,
            mbf,
        )
    })?;
    Ok(Vrw {
        all_expected_pins_supplied: aw.all_pins_supplied(),
        lms_envelope_authenticated: aw.lms_authenticated(),
        claim_id: u.claim_id,
        artifact_blake3: u.artifact_blake3,
        receipt_blake3: u.receipt_blake3,
        certified_bound_blake3: u.certified_bound_blake3,
        j,
    })
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelfDisclosure(S);
ser_j!(Sd, 0);
impl Sd {
    g!(v [
        forbid_unsafe_code: bool = true,
        zero_compiler_deps: bool = true,
        pinned_nanoda_stack_size_bytes: u64 = nrc::WC_NANODA_STACK_BYTES,
        pinned_lms_algorithm: SS = LMS_ALGORITHM_LABEL,
        pinned_lean_binary_sha256: SS = PINNED_LEAN_435_BINARY_SHA256
    ];);
}
const _: () = assert!(rac::verify_wc_self_disclosure_bundle_core(
    true,
    true,
    nrc::WC_NANODA_STACK_BYTES,
    nrc::WC_ALLOWED_DEPENDENCIES.len(),
    nrc::WC_FORBIDDEN_DEPENDENCIES.len(),
));
pub fn self_disclosure() -> Sd {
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
    SelfDisclosure(
        mj(4096, |o| {
            rac::format_self_disclosure_json_into(
                o,
                env!("CARGO_PKG_VERSION").as_bytes(),
                tc,
                sw.closure_id().as_bytes(),
                &sw.closure_blake3(),
            )
            .map(|n| ((), n))
        })
        .map_or_else(|_| "{}".into(), |(_, s)| s),
    )
}
pub fn run_verify_lms_manifest_cli(r: &[S]) -> WRes<Vmw> {
    let p = rac::parse_wc_manifest_cli_args_core(&r.iter().map(S::as_bytes).collect::<V<_>>())
        .map_err(rac_e)?;
    verify_lms_manifest_json(
        &read_text(&r[p.manifest_idx], "manifest")?,
        &parse_lms_pubkey_hex(&r[p.pubkey_hex_idx])?,
        &[],
    )
}
pub fn run_verify_receipt_cli(r: &[S]) -> WRes<Vrw> {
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
