#![forbid(unsafe_code)]
#![no_std]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
extern crate alloc;

pub mod bound;
pub mod cli_dispatch;
pub mod con_ron_backstop;
pub mod npkg;
pub mod npkg_v3;
pub mod option_b;
pub use bound::CertifiedExecutionBound;
pub use noble_pcc::release::receipt::VerificationDepth as WitnessVerificationDepth;
pub use npkg::*;
pub use nrc::wc_api::*;
pub use option_b::*;

use alloc::{borrow::ToOwned, string::String, vec, vec::Vec};
use core::ops::Deref;
use noble_pcc::{
    cli::{cli_arg_val_checked as cav, parse_opt_u64_checked as pou},
    pcc_elf::*,
    pqc_lms::*,
    release::{
        custody::*, option_b_sandbox::OptionBPinnedBaseClosure, receipt::*, spec_manifest::*,
    },
    strict_json::{parse_strict_json_mapped, parse_strict_json_object, DecodeObj},
};
use noble_pcc_elf_core::{
    blake3_core::blake3_hash_256,
    tcb_parsers::{
        npkg_res_cli_core as nrc, roles_ast_wc_core as rac, strict_json_core as sjc,
        wc_pin_ssa_core as wps,
    },
};
use noble_ssa_ast::SwImportId;
use noble_verify_core::{
    option_b_dag::decode_utf8_string,
    ports::{concat_strs, u64_to_decimal_string, HostIoPort, JsonWriter},
    witness_envelope::mini_json::{escape_json_string, parse_strict_json, JsonValue},
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type S = String;
type B3 = [u8; 32];
type SS = &'static str;
type O<T> = Option<T>;
type V<T> = Vec<T>;
type U = usize;

pub type VerifiedManifestReceiptBinding = rac::CoreManifestBinding<WcStr>;
pub type ReceiptCheckOptions<'a> = rac::CoreReceiptCheckOptions<'a, SwImportId>;
pub const ALLOWED_WRAPPER_RECEIPT_SCHEMAS: &[SS] = &nrc::ALLOWED_WRAPPER_RECEIPT_SCHEMAS;

#[doc(hidden)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WcStr(S);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl wps::CoreStr for WcStr {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn as_core_str(&self) -> &str {
        self.0.as_str()
    }
}

#[doc(hidden)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WcVec<T>(V<T>);

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<T> wps::CoreSlice for WcVec<T> {
    type Item = T;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn as_core_slice(&self) -> &[T] {
        self.0.as_slice()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn ws(s: impl Into<S>) -> WcStr {
    WcStr(s.into())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn wv<T>(v: V<T>) -> WcVec<T> {
    WcVec(v)
}

pub type WitnessCheckError = ReleaseDenial;
type Err = WitnessCheckError;
pub(crate) type WRes<T = ()> = Result<T, Err>;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn werr(c: SS, m: impl Into<S>) -> Err {
    Err::new(c, m)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn rac_e(e: rac::RolesAstWcCoreError) -> Err {
    let c = e.error_code();
    werr(c, c.to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn wps_e(e: wps::WcPinSsaError) -> Err {
    let c = e.error_code();
    werr(c, c.to_owned())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn chk(ok: bool, c: SS) -> WRes {
    if ok {
        Ok(())
    } else {
        Err(werr(c, c.to_owned()))
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn need<T>(o: O<T>, c: SS) -> WRes<T> {
    match o {
        Some(v) => Ok(v),
        None => Err(werr(c, c.to_owned())),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn req_all(checks: &[(bool, SS)]) -> WRes {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= checks@.len(), decreases checks@.len() - i))]
    while i < checks.len() {
        let (ok, c) = checks[i];
        chk(ok, c)?;
        i = i + 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn str_slice_sub<'a>(s: &'a str, a: usize, b: usize) -> &'a str {
    if a <= b && b <= s.len() && s.is_char_boundary(a) && s.is_char_boundary(b) {
        let (_, tail) = s.split_at(a);
        let len = b - a;
        if len <= tail.len() && tail.is_char_boundary(len) {
            let (mid, _) = tail.split_at(len);
            return mid;
        }
    }
    ""
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn trim_ascii<'a>(s: &'a str) -> &'a str {
    let b = s.as_bytes();
    let mut lo: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant lo <= b@.len(), decreases b@.len() - lo))]
    while lo < b.len() && (b[lo] == 0x20u8 || b[lo] == 0x09u8 || b[lo] == 0x0Au8 || b[lo] == 0x0Du8)
    {
        lo = lo + 1;
    }
    let mut hi = b.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant lo <= hi <= b@.len(), decreases hi - lo))]
    while hi > lo
        && (b[hi - 1] == 0x20u8
            || b[hi - 1] == 0x09u8
            || b[hi - 1] == 0x0Au8
            || b[hi - 1] == 0x0Du8)
    {
        hi = hi - 1;
    }
    str_slice_sub(s, lo, hi)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn uerr(e: PccElfError) -> Err {
    werr(nrc::E_WC_USAGE, e.message)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn check_flag_allowlist(r: &[S], cmd: &str, vf: &[&str], bf: &[&str]) -> WRes {
    match noble_pcc::cli::check_flag_allowlist(r, cmd, vf, bf, nrc::E_WC_USAGE) {
        Ok(()) => Ok(()),
        Err(e) => Err(uerr(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn cli_opt(r: &[S], f: &str) -> WRes<O<S>> {
    match cav(r, f) {
        Ok(v) => Ok(v),
        Err(e) => Err(uerr(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn cli_req(r: &[S], cmd: &str, f: &str) -> WRes<S> {
    match cli_opt(r, f)? {
        Some(v) => Ok(v),
        None => Err(werr(nrc::E_WC_USAGE, concat_strs(&[cmd, " ", f]))),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn cli_timeout_ms(r: &[S]) -> WRes<u64> {
    match pou(r, "--timeout-ms") {
        Ok(Some(v)) => Ok(v),
        Ok(None) => Ok(DEFAULT_STORE_WORLD_INDEPENDENT_KERNEL_TIMEOUT_MS),
        Err(e) => Err(uerr(e)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn io_e_str(l: &str, msg: &str) -> Err {
    werr(nrc::E_WC_IO, concat_strs(&[l, ": ", msg]))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn read_text<P: HostIoPort>(io: &P, p: &str, l: &str) -> WRes<S> {
    let bytes = match io.read_file(p, None) {
        Ok(v) => v,
        Err(e) => return Err(io_e_str(l, e.message.as_str())),
    };
    match decode_utf8_string(bytes.as_slice()) {
        Some(s) => Ok(s),
        None => Err(io_e_str(l, "invalid utf8")),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn read_bounded_bytes<P: HostIoPort>(
    io: &P,
    p: &str,
    max: u64,
    l: &str,
    cap: SS,
) -> WRes<V<u8>> {
    let lim = max.saturating_add(1);
    let b = match io.read_file(p, Some(lim)) {
        Ok(v) => v,
        Err(e) => {
            if matches!(
                e.kind,
                noble_verify_core::ports::HostIoErrorKind::QuotaExceeded
            ) {
                let ms = u64_to_decimal_string(max);
                return Err(werr(cap, concat_strs(&[l, " > ", ms.as_str()])));
            }
            return Err(io_e_str(l, e.message.as_str()));
        }
    };
    if !nrc::check_bounded_read_len_core(b.len() as u64, max) {
        let ms = u64_to_decimal_string(max);
        return Err(werr(cap, concat_strs(&[l, " > ", ms.as_str()])));
    }
    Ok(b)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn read_bounded_utf8<P: HostIoPort>(
    io: &P,
    p: &str,
    max: u64,
    l: &str,
    cap: SS,
) -> WRes<S> {
    let bytes = read_bounded_bytes(io, p, max, l, cap)?;
    match decode_utf8_string(bytes.as_slice()) {
        Some(s) => Ok(s),
        None => Err(io_e_str(l, "invalid utf8")),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn validate_strict_json_obj_str(raw: &str, syn: SS, l: &str) -> WRes<()> {
    match parse_strict_json_mapped(raw, nrc::E_WC_DUPLICATE_JSON_KEY, syn, l) {
        Ok(_) => Ok(()),
        Err((c, m)) => Err(werr(c, m)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires pos <= bytes@.len(),
    ensures res.is_some() ==> res.unwrap().1 <= bytes@.len(),
    decreases depth,
))]
fn canonicalize_json_val(bytes: &[u8], pos: usize, depth: usize) -> Option<(String, usize)> {
    if depth == 0 {
        return None;
    }
    let p = sjc::skip_json_ws(bytes, pos);
    if p >= bytes.len() {
        return None;
    }
    let b = bytes[p];
    if b == 0x7Bu8 {
        let mut cur = sjc::skip_json_ws(bytes, p + 1);
        let mut entries: Vec<(String, String)> = Vec::new();
        if cur < bytes.len() && bytes[cur] == 0x7Du8 {
            return Some(("{}".to_owned(), cur + 1));
        }
        let mut guard: usize = 0;
        let max_g: usize = 4096;
        let next_d = depth - 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant guard <= max_g, cur <= bytes@.len(), next_d < depth, decreases max_g - guard))]
        while guard < max_g {
            cur = sjc::skip_json_ws(bytes, cur);
            if cur >= bytes.len() || bytes[cur] != 0x22u8 {
                return None;
            }
            let ks = cur;
            let ke = match sjc::scan_json_string_end(bytes, ks) {
                Ok(v) if v <= bytes.len() && ks < v => v,
                _ => return None,
            };
            let k_raw = decode_utf8_string(&bytes[ks..ke])?;
            let k_val = match parse_strict_json(k_raw.as_str()) {
                Ok(JsonValue::Str(s)) => s,
                _ => return None,
            };
            let mut dup = false;
            let mut di: usize = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(invariant di <= entries@.len(), decreases entries@.len() - di))]
            while di < entries.len() {
                if entries[di].0.as_str() == k_val.as_str() {
                    dup = true;
                }
                di = di + 1;
            }
            if dup {
                return None;
            }
            cur = sjc::skip_json_ws(bytes, ke);
            if cur >= bytes.len() || bytes[cur] != 0x3Au8 {
                return None;
            }
            let (v_canon, next_p) = canonicalize_json_val(bytes, cur + 1, next_d)?;
            entries.push((k_val, v_canon));
            cur = sjc::skip_json_ws(bytes, next_p);
            if cur >= bytes.len() {
                return None;
            }
            if bytes[cur] == 0x7Du8 {
                cur = cur + 1;
                break;
            }
            if bytes[cur] != 0x2Cu8 {
                return None;
            }
            cur = cur + 1;
            guard = guard + 1;
        }
        let mut si: usize = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant si <= entries@.len() || entries@.len() == 0,
            decreases if entries@.len() > si { entries@.len() - si } else { 0 },
        ))]
        while si < entries.len() {
            #[cfg(verus_keep_ghost)]
            let n_before = entries.len();
            let item = (entries[si].0.clone(), entries[si].1.clone());
            let mut sj = si;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant sj <= si < entries@.len(), entries@.len() == n_before,
                decreases sj,
            ))]
            while sj > 0 && item.0.as_str().as_bytes() < entries[sj - 1].0.as_str().as_bytes() {
                let prev = (entries[sj - 1].0.clone(), entries[sj - 1].1.clone());
                entries[sj] = prev;
                sj = sj - 1;
            }
            entries[sj] = item;
            si = si + 1;
        }
        let mut out: Vec<u8> = Vec::new();
        out.push(0x7Bu8);
        let mut oi: usize = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant oi <= entries@.len(), decreases entries@.len() - oi))]
        while oi < entries.len() {
            if oi > 0 {
                out.push(0x2Cu8);
            }
            let ek = escape_json_string(entries[oi].0.as_str());
            out.extend_from_slice(ek.as_str().as_bytes());
            out.push(0x3Au8);
            out.extend_from_slice(entries[oi].1.as_str().as_bytes());
            oi = oi + 1;
        }
        out.push(0x7Du8);
        return Some((decode_utf8_string(out.as_slice())?, cur));
    }
    if b == 0x5Bu8 {
        let mut cur = sjc::skip_json_ws(bytes, p + 1);
        if cur < bytes.len() && bytes[cur] == 0x5Du8 {
            return Some(("[]".to_owned(), cur + 1));
        }
        let mut out: Vec<u8> = Vec::new();
        out.push(0x5Bu8);
        let mut first = true;
        let mut guard: usize = 0;
        let max_g: usize = 4096;
        let next_d = depth - 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant guard <= max_g, cur <= bytes@.len(), next_d < depth, decreases max_g - guard))]
        while guard < max_g {
            let (v_canon, next_p) = canonicalize_json_val(bytes, cur, next_d)?;
            if !first {
                out.push(0x2Cu8);
            }
            first = false;
            out.extend_from_slice(v_canon.as_str().as_bytes());
            cur = sjc::skip_json_ws(bytes, next_p);
            if cur >= bytes.len() {
                return None;
            }
            if bytes[cur] == 0x5Du8 {
                out.push(0x5Du8);
                return Some((decode_utf8_string(out.as_slice())?, cur + 1));
            }
            if bytes[cur] != 0x2Cu8 {
                return None;
            }
            cur = cur + 1;
            guard = guard + 1;
        }
        return None;
    }
    if b == 0x22u8 {
        let end = match sjc::scan_json_string_end(bytes, p) {
            Ok(v) if v <= bytes.len() && p < v => v,
            _ => return None,
        };
        let raw_s = decode_utf8_string(&bytes[p..end])?;
        let val = match parse_strict_json(raw_s.as_str()) {
            Ok(JsonValue::Str(s)) => s,
            _ => return None,
        };
        return Some((escape_json_string(val.as_str()), end));
    }
    if b == 0x74u8
        && bytes.len() >= 4
        && p <= bytes.len() - 4
        && &bytes[p..p + 4] == "true".as_bytes()
    {
        return Some(("true".to_owned(), p + 4));
    }
    if b == 0x66u8
        && bytes.len() >= 5
        && p <= bytes.len() - 5
        && &bytes[p..p + 5] == "false".as_bytes()
    {
        return Some(("false".to_owned(), p + 5));
    }
    if b == 0x6Eu8
        && bytes.len() >= 4
        && p <= bytes.len() - 4
        && &bytes[p..p + 4] == "null".as_bytes()
    {
        return Some(("null".to_owned(), p + 4));
    }
    let end = match sjc::scan_json_int_token(bytes, p) {
        Ok((v, _)) if v <= bytes.len() && p < v => v,
        _ => return None,
    };
    Some((decode_utf8_string(&bytes[p..end])?, end))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn canonicalize_strict_json_obj(raw: &str, syn: SS, l: &str) -> WRes<String> {
    validate_strict_json_obj_str(raw, syn, l)?;
    let b = raw.as_bytes();
    let (canon, end) = match canonicalize_json_val(b, 0, 32) {
        Some(v) => v,
        None => return Err(werr(syn, l.to_owned())),
    };
    let tail = sjc::skip_json_ws(b, end);
    if tail != b.len() {
        return Err(werr(syn, l.to_owned()));
    }
    Ok(canon)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn axioms_permitted(ax: &[S]) -> bool {
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= ax@.len(), decreases ax@.len() - i))]
    while i < ax.len() {
        if !nrc::is_permitted_release_axiom_bytes(ax[i].as_str().as_bytes()) {
            return false;
        }
        i = i + 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn str_vec_eq(a: &[S], b: &[S]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= a@.len(), a@.len() == b@.len(), decreases a@.len() - i))]
    while i < a.len() {
        if a[i].as_str() != b[i].as_str() {
            return false;
        }
        i = i + 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn b3_bytes(b: &[u8]) -> B3 {
    blake3_hash_256(b)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn hex32(h: &B3) -> S {
    encode_hex(h)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn h32(h: &str) -> WRes<B3> {
    match nrc::decode_hex32_strict_bytes_core(h.as_bytes()) {
        Ok(v) => Ok(v),
        Err(c) => Err(werr(c, c.to_owned())),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn parse_lms_pubkey_hex(hex: &str) -> WRes<LmsPublicKey> {
    match LmsPublicKey::from_hex(trim_ascii(hex)) {
        Ok(v) => Ok(v),
        Err(e) => Err(werr(e.code, e.message)),
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn ob<'a>(o: O<&'a str>) -> O<&'a [u8]> {
    match o {
        Some(s) => Some(s.as_bytes()),
        None => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) fn format_hardening_policy_json(hp: HardeningPolicy) -> S {
    let mut w = JsonWriter::new(false);
    w.begin_obj();
    w.field_bool("require_pku_no_wrpkru", hp.require_pku_no_wrpkru);
    w.field_bool("require_constant_time", hp.require_constant_time);
    w.field_bool(
        "require_zero_indirect_gadgets",
        hp.require_zero_indirect_gadgets,
    );
    w.field_bool("require_spectre_v1_slh", hp.require_spectre_v1_slh);
    w.field_bool("require_w_xor_x", hp.require_w_xor_x);
    w.end_obj();
    w.finish()
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedManifestWitness(wps::CoreVerifiedManifestWitness<WcStr>);

impl Deref for VerifiedManifestWitness {
    type Target = wps::CoreVerifiedManifestWitness<WcStr>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedManifestWitness {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string(&self) -> S {
        self.0.json_str().to_owned()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn json_str(&self) -> &str {
        self.0.json_str()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn into_binding(self) -> VerifiedManifestReceiptBinding {
        self.0.into_binding()
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_lms_manifest_json(
    raw: &str,
    pk: &LmsPublicKey,
    imps: &[SwImportId],
) -> WRes<VerifiedManifestWitness> {
    let m = verify_spec_profile_manifest_json(raw, pk, imps)?;
    let sg = m.lms_signature();
    let hp = format_hardening_policy_json(m.hardening_policy());
    let s: [&[u8]; 4] = [
        m.schema().as_bytes(),
        sg.algorithm().as_bytes(),
        sg.pubkey_blake3().as_bytes(),
        m.manifest_blake3_hex().as_bytes(),
    ];
    let rb: [&B3; 5] = [
        m.spec_id(),
        m.contract_id(),
        m.abi_id(),
        m.semantics_closure_blake3(),
        m.target_theorem_ast_blake3(),
    ];
    let li = [m.max_stack_bytes(), m.max_unverified_rx_bytes()];
    let imp = m.allowed_sw_imports().len();
    let q0 = sg.leaf_index_q();
    let base_cap = 2048usize.saturating_add(hp.as_str().len());
    let mut sz = if base_cap > 4096 { base_cap } else { 4096 };
    let mut tries: usize = 0;
    let mut res_q: u32 = 0;
    let mut res_oc: usize = 0;
    let mut res_j = S::new();
    let mut done = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant tries <= 8, decreases 8 - tries))]
    while tries < 8 && !done {
        let mut buf = vec![0u8; sz];
        match wps::wc_manifest_verify_and_format_core(
            buf.as_mut_slice(),
            imp,
            q0,
            s,
            rb,
            li,
            hp.as_str().as_bytes(),
        ) {
            Ok((q, oc, n)) => {
                let end = if n <= buf.len() { n } else { buf.len() };
                res_q = q;
                res_oc = oc;
                res_j = match decode_utf8_string(&buf[0..end]) {
                    Some(v) => v,
                    None => S::new(),
                };
                done = true;
            }
            Err(rac::RolesAstWcCoreError::CapacityExceeded) => {
                sz = sz.saturating_add(sz);
            }
            Err(e) => return Err(rac_e(e)),
        }
        tries = tries + 1;
    }
    if !done {
        return Err(rac_e(rac::RolesAstWcCoreError::CapacityExceeded));
    }
    let h = (
        ws(m.manifest_blake3_hex()),
        ws(hex32(rb[0])),
        ws(hex32(rb[1])),
        ws(hex32(rb[2])),
        ws(hex32(rb[3])),
    );
    Ok(VerifiedManifestWitness(wps::build_manifest_witness_core(
        res_q,
        res_oc,
        h,
        ws(res_j),
    )))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedReceiptWitness(wps::CoreVerifiedReceiptWitness<WcStr>);

impl Deref for VerifiedReceiptWitness {
    type Target = wps::CoreVerifiedReceiptWitness<WcStr>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl VerifiedReceiptWitness {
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
fn parse_str_array_json(raw: &str) -> WRes<Vec<String>> {
    let jv = match parse_strict_json(raw) {
        Ok(v) => v,
        Err(_) => {
            return Err(werr(
                nrc::E_WC_RECEIPT_PARSE,
                "invalid json array".to_owned(),
            ))
        }
    };
    let arr = match jv {
        JsonValue::Array(xs) => xs,
        _ => return Err(werr(nrc::E_WC_RECEIPT_PARSE, "expected array".to_owned())),
    };
    let mut out: Vec<String> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= arr@.len(), decreases arr@.len() - i))]
    while i < arr.len() {
        match &arr[i] {
            JsonValue::Str(s) => out.push(s.clone()),
            _ => return Err(werr(nrc::E_WC_RECEIPT_PARSE, "expected string".to_owned())),
        }
        i = i + 1;
    }
    Ok(out)
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn verify_receipt_json(raw: &str, o: &ReceiptCheckOptions<'_>) -> WRes<VerifiedReceiptWitness> {
    use nrc::ReceiptSchemaKindCore as Sk;
    let pol = ReleasePolicy::pinned_435();
    let rb = raw.as_bytes();
    let p4: [&[u8]; 4] = [
        RELEASE_TRUST_MODEL.as_bytes(),
        pol.expected_leanexport_sha256.as_str().as_bytes(),
        pol.expected_nanoda_sha256.as_str().as_bytes(),
        pol.expected_leanchecker_paranoid_sha256.as_str().as_bytes(),
    ];
    let (kind, s0, s1, wsp) = match wps::parse_receipt_435_core(rb, p4) {
        Ok(v) => v,
        Err(c) => return Err(werr(c, c.to_owned())),
    };
    let (u, env, wi) = match (kind, wsp) {
        (Sk::DirectReleaseReceipt, _) => {
            let ur = match UntrustedReceipt::from_json_str(raw) {
                Ok(v) => v,
                Err(e) => return Err(werr(nrc::E_WC_RECEIPT_PARSE, e.message)),
            };
            (ur, None, None)
        }
        (Sk::LmsSignedReceiptEnvelope, _) => {
            let pk_hex = need(o.lms_pubkey_hex, nrc::E_WC_MISSING_LMS_PUBKEY)?;
            let pk = parse_lms_pubkey_hex(pk_hex)?;
            let obj = match parse_strict_json_object(raw) {
                Ok(v) => v,
                Err(_) => {
                    return Err(werr(
                        nrc::E_WC_RECEIPT_PARSE,
                        "invalid envelope json".to_owned(),
                    ))
                }
            };
            let e = match UntrustedLmsSignedReceiptEnvelope::from_json_obj(DecodeObj::new(&obj)) {
                Ok(v) => v,
                Err(_) => return Err(werr(nrc::E_WC_RECEIPT_PARSE, "invalid envelope".to_owned())),
            };
            (e.receipt.clone(), Some((e, pk)), None)
        }
        (Sk::WrapperReceipt, Some(sp)) => {
            let r_sub = str_slice_sub(raw, sp.release_receipt_off, sp.release_receipt_end);
            let ur = match UntrustedReceipt::from_json_str(r_sub) {
                Ok(v) => v,
                Err(e) => return Err(werr(nrc::E_WC_RECEIPT_PARSE, e.message)),
            };
            let ax_sub = str_slice_sub(raw, sp.recheck_axioms_off, sp.recheck_axioms_end);
            let ax = parse_str_array_json(ax_sub)?;
            let exp: &[u8] = if sp.recheck_export_off <= sp.recheck_export_end
                && sp.recheck_export_end <= rb.len()
            {
                &rb[sp.recheck_export_off..sp.recheck_export_end]
            } else {
                &[]
            };
            let w_in = rac::finalize_wrapper_recheck_input_core(
                sp.policy_input,
                ur.export_blake3.as_str().as_bytes(),
                exp,
                str_vec_eq(ur.axioms.as_slice(), ax.as_slice()),
            );
            (ur, None, Some(w_in))
        }
        (Sk::WrapperReceipt, None) => return Err(werr(nrc::E_WC_RECEIPT_PARSE, "wrap".to_owned())),
    };
    let eah = o.expected_artifact_blake3_hex;
    let ech = o.expected_claim_id_hex;
    let mb: Option<VerifiedManifestReceiptBinding> = match o.manifest_json {
        Some(r) => {
            let pk_hex = need(o.lms_pubkey_hex, nrc::E_WC_MISSING_LMS_PUBKEY)?;
            let pk = parse_lms_pubkey_hex(pk_hex)?;
            let mw = verify_lms_manifest_json(r, &pk, o.resolved_sw_imports)?;
            Some(mw.into_binding())
        }
        None => None,
    };
    let rf: [&[u8]; 4] = [
        u.artifact_blake3.as_str().as_bytes(),
        u.claim_id.as_str().as_bytes(),
        u.source_closure_blake3.as_str().as_bytes(),
        u.base_closure_blake3.as_str().as_bytes(),
    ];
    let pins = match wps::prep_receipt_pins_mb_core([ob(eah), ob(ech)], mb.as_ref(), rf) {
        Ok(v) => v,
        Err(e) => return Err(rac_e(e)),
    };
    let ea = pins.expected_artifact_b3;
    let ec_b3 = pins.expected_claim_b3;
    let he = env.is_some();
    let la = match env {
        Some((e, k)) => {
            let _ = verify_lms_signed_release_receipt(&e, &k, &pol, ea, ec_b3)?;
            true
        }
        None => false,
    };
    let v = u.revalidate_against(&pol, ea, ec_b3)?;
    let dj = escape_json_string(v.verification_depth().as_str());
    let mut ax: Vec<&[u8]> = Vec::new();
    let mut ai: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant ai <= u.axioms@.len(), decreases u.axioms@.len() - ai))]
    while ai < u.axioms.len() {
        ax.push(u.axioms[ai].as_str().as_bytes());
        ai = ai + 1;
    }
    let schema_sub = str_slice_sub(raw, s0, s1);
    let st: [&[u8]; 8] = [
        schema_sub.as_bytes(),
        u.subject_kind.as_str().as_bytes(),
        u.trust_model.as_str().as_bytes(),
        u.artifact_blake3.as_str().as_bytes(),
        u.claim_id.as_str().as_bytes(),
        u.source_closure_blake3.as_str().as_bytes(),
        u.base_closure_blake3.as_str().as_bytes(),
        u.receipt_blake3.as_str().as_bytes(),
    ];
    let fl = [
        axioms_permitted(u.axioms.as_slice()),
        eah.is_some(),
        ech.is_some(),
        he,
        la,
    ];
    let cb_str: Option<&str> = match &u.certified_bound_blake3 {
        Some(s) => Some(s.as_str()),
        None => None,
    };
    let cb = ob(cb_str);
    let crd = u.con_ron_declarations_checked;
    let mut sz: usize = 4096;
    let mut tries: usize = 0;
    let mut ap = false;
    let mut auth = false;
    let mut res_j = S::new();
    let mut done = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant tries <= 8, decreases 8 - tries))]
    while tries < 8 && !done {
        let mut buf = vec![0u8; sz];
        match wps::wc_receipt_verify_fmt_mb_core(
            buf.as_mut_slice(),
            kind,
            fl,
            &pins,
            wi.as_ref(),
            dj.as_str().as_bytes(),
            st,
            cb,
            crd,
            ax.as_slice(),
            mb.as_ref(),
        ) {
            Ok((a, b, n)) => {
                let end = if n <= buf.len() { n } else { buf.len() };
                ap = a;
                auth = b;
                res_j = match decode_utf8_string(&buf[0..end]) {
                    Some(val) => val,
                    None => S::new(),
                };
                done = true;
            }
            Err(rac::RolesAstWcCoreError::CapacityExceeded) => {
                sz = sz.saturating_add(sz);
            }
            Err(e) => return Err(rac_e(e)),
        }
        tries = tries + 1;
    }
    if !done {
        return Err(rac_e(rac::RolesAstWcCoreError::CapacityExceeded));
    }
    let cb_ws = match u.certified_bound_blake3 {
        Some(s) => Some(ws(s)),
        None => None,
    };
    let cw = wps::CoreVerifiedReceiptWitness::from_verified(
        ap,
        auth,
        ws(u.claim_id),
        ws(u.artifact_blake3),
        ws(u.receipt_blake3),
        cb_ws,
        ws(res_j),
    );
    Ok(VerifiedReceiptWitness(cw))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelfDisclosure(wps::CoreSelfDisclosure<WcStr>);

impl Deref for SelfDisclosure {
    type Target = wps::CoreSelfDisclosure<WcStr>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl SelfDisclosure {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn to_json_string(&self) -> S {
        self.0.json_str().to_owned()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn json_str(&self) -> &str {
        self.0.json_str()
    }
}

const _: () = assert!(rac::verify_wc_self_disclosure_bundle_core(
    true,
    true,
    nrc::WC_NANODA_STACK_BYTES,
    nrc::WC_ALLOWED_DEPENDENCIES.len(),
    nrc::WC_FORBIDDEN_DEPENDENCIES.len(),
));

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn self_disclosure() -> SelfDisclosure {
    let sw = OptionBPinnedBaseClosure::compiled_in_store_world();
    let tc: [&[u8]; 8] = [
        PINNED_LEAN_435_STORE_PREFIX.as_bytes(),
        PINNED_LEAN_435_BINARY_SHA256.as_bytes(),
        PINNED_LIBLEANSHARED_435_SHA256.as_bytes(),
        PINNED_LIBINIT_SHARED_435_SHA256.as_bytes(),
        PINNED_LEANEXPORT_435_SHA256.as_bytes(),
        PINNED_NANODA_435_SHA256.as_bytes(),
        PINNED_CON_RON_435_SHA256.as_bytes(),
        PINNED_LEANCHECKER_PARANOID_435_SHA256.as_bytes(),
    ];
    let cid = sw.closure_id().as_bytes();
    let cb3 = sw.closure_blake3();
    let ver = env!("CARGO_PKG_VERSION").as_bytes();
    let mut sz: usize = 4096;
    let mut tries: usize = 0;
    let mut j = "{}".to_owned();
    let mut done = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant tries <= 8, decreases 8 - tries))]
    while tries < 8 && !done {
        let mut buf = vec![0u8; sz];
        match rac::format_self_disclosure_json_into(buf.as_mut_slice(), ver, tc, cid, &cb3) {
            Ok(n) => {
                let end = if n <= buf.len() { n } else { buf.len() };
                j = match decode_utf8_string(&buf[0..end]) {
                    Some(v) => v,
                    None => "{}".to_owned(),
                };
                done = true;
            }
            Err(rac::RolesAstWcCoreError::CapacityExceeded) => {
                sz = sz.saturating_add(sz);
            }
            Err(_) => {
                done = true;
            }
        }
        tries = tries + 1;
    }
    SelfDisclosure(wps::CoreSelfDisclosure::from_verified(
        ws(j),
        LMS_ALGORITHM_LABEL,
        PINNED_LEAN_435_BINARY_SHA256,
    ))
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn run_verify_lms_manifest_cli<P: HostIoPort>(
    io: &P,
    r: &[S],
) -> WRes<VerifiedManifestWitness> {
    let mut rb: Vec<&[u8]> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= r@.len(), decreases r@.len() - i))]
    while i < r.len() {
        rb.push(r[i].as_str().as_bytes());
        i = i + 1;
    }
    let p = match rac::parse_wc_manifest_cli_args_core(rb.as_slice()) {
        Ok(v) => v,
        Err(e) => return Err(rac_e(e)),
    };
    if p.manifest_idx >= r.len() || p.pubkey_hex_idx >= r.len() {
        return Err(werr(nrc::E_WC_USAGE, "verify-lms-manifest".to_owned()));
    }
    let man = read_text(io, r[p.manifest_idx].as_str(), "manifest")?;
    let pk = parse_lms_pubkey_hex(r[p.pubkey_hex_idx].as_str())?;
    verify_lms_manifest_json(man.as_str(), &pk, &[])
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn opt_str_at<'a>(r: &'a [S], idx: O<U>) -> O<&'a str> {
    match idx {
        Some(k) if k < r.len() => Some(r[k].as_str()),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn run_verify_receipt_cli<P: HostIoPort>(io: &P, r: &[S]) -> WRes<VerifiedReceiptWitness> {
    let mut rb: Vec<&[u8]> = Vec::new();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= r@.len(), decreases r@.len() - i))]
    while i < r.len() {
        rb.push(r[i].as_str().as_bytes());
        i = i + 1;
    }
    let p = match rac::parse_wc_receipt_cli_args_core(rb.as_slice()) {
        Ok(v) => v,
        Err(e) => return Err(rac_e(e)),
    };
    if p.receipt_idx >= r.len() {
        return Err(werr(nrc::E_WC_USAGE, "verify-receipt".to_owned()));
    }
    let m: Option<String> = match opt_str_at(r, p.manifest_idx) {
        Some(f) => Some(read_text(io, f, "manifest")?),
        None => None,
    };
    let m_ref: Option<&str> = match &m {
        Some(s) => Some(s.as_str()),
        None => None,
    };
    let rec = read_text(io, r[p.receipt_idx].as_str(), "receipt")?;
    verify_receipt_json(
        rec.as_str(),
        &ReceiptCheckOptions {
            expected_claim_id_hex: opt_str_at(r, p.expected_claim_id_idx),
            expected_artifact_blake3_hex: opt_str_at(r, p.expected_artifact_idx),
            manifest_json: m_ref,
            lms_pubkey_hex: opt_str_at(r, p.pubkey_hex_idx),
            resolved_sw_imports: &[],
        },
    )
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
fn push_indent_spaces(out: &mut Vec<u8>, depth: usize) {
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant k <= depth, decreases depth - k))]
    while k < depth {
        out.push(0x20u8);
        out.push(0x20u8);
        k = k + 1;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(requires start <= bytes@.len()))]
fn next_non_ws_byte(bytes: &[u8], start: usize) -> Option<u8> {
    let mut j = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant j <= bytes@.len(), decreases bytes@.len() - j))]
    while j < bytes.len() {
        let c = bytes[j];
        if c != 0x20u8 && c != 0x0Au8 && c != 0x0Du8 && c != 0x09u8 {
            return Some(c);
        }
        j = j + 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn pretty_print_compact_json(raw: &str) -> String {
    let bytes = raw.as_bytes();
    let mut out: Vec<u8> = Vec::new();
    let mut in_str = false;
    let mut esc = false;
    let mut depth: usize = 0;
    let mut prev_open = false;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= bytes@.len(), decreases bytes@.len() - i))]
    while i < bytes.len() {
        let c = bytes[i];
        if in_str {
            out.push(c);
            if esc {
                esc = false;
            } else if c == 0x5Cu8 {
                esc = true;
            } else if c == 0x22u8 {
                in_str = false;
            }
            prev_open = false;
        } else if c == 0x20u8 || c == 0x0Au8 || c == 0x0Du8 || c == 0x09u8 {
            // Skip existing formatting whitespace outside strings.
        } else if c == 0x22u8 {
            in_str = true;
            out.push(c);
            prev_open = false;
        } else if c == 0x7Bu8 || c == 0x5Bu8 {
            out.push(c);
            let close = if c == 0x7Bu8 { 0x7Du8 } else { 0x5Du8 };
            let next = next_non_ws_byte(bytes, i + 1);
            if next != Some(close) {
                if depth < 64 {
                    depth = depth + 1;
                }
                out.push(0x0Au8);
                push_indent_spaces(&mut out, depth);
                prev_open = false;
            } else {
                prev_open = true;
            }
        } else if c == 0x7Du8 || c == 0x5Du8 {
            if !prev_open {
                if depth > 0 {
                    depth = depth - 1;
                }
                out.push(0x0Au8);
                push_indent_spaces(&mut out, depth);
            }
            out.push(c);
            prev_open = false;
        } else if c == 0x2Cu8 {
            out.push(c);
            out.push(0x0Au8);
            push_indent_spaces(&mut out, depth);
            prev_open = false;
        } else if c == 0x3Au8 {
            out.push(c);
            out.push(0x20u8);
            prev_open = false;
        } else {
            out.push(c);
            prev_open = false;
        }
        i = i + 1;
    }
    match decode_utf8_string(out.as_slice()) {
        Some(s) => s,
        None => raw.to_owned(),
    }
}
