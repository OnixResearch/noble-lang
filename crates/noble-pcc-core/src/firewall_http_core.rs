//! Verus-verified `#![no_std]` Strict HTTP/1.1 Request-Line & Security-Header
//! Parser, Loopback Anti-DNS-Rebinding, RFC 9110 Case-Insensitive `Bearer`
//! Parser, and `ExecdLibraryAdmit` Policy Digest Binding Core for
//! `noble-agent-firewall`.
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus and compiled by
//! `rustc` with zero code duplication, zero `unsafe`, zero proof bypasses,
//! and zero lint suppressions.
//!
//! Proves:
//! - Strict HTTP/1.1 request-line parsing (exactly 3 single-SP-separated fields,
//!   version `HTTP/1.1`, zero disallowed control chars).
//! - Strict HTTP/1.1 security-header parsing rejecting obs-fold, missing colon,
//!   invalid RFC 9110 header field names, `Transfer-Encoding` smuggling, AND
//!   duplicate `Authorization`/`Host`/`Origin`/`Sec-Fetch-Site`/`Content-Type`/
//!   `Content-Length` headers (`HTTP 400`).
//! - Loopback anti-DNS-rebinding (`127.0.0.1`, `localhost`, `[::1]` with
//!   optional valid `u16` port) for `Host` and `Origin` (`http://` / `https://`).
//! - RFC 9110 case-insensitive `Bearer` scheme parsing requiring exact ASCII
//!   space (`0x20`) delimiter.
//! - Exhaustive 6-digest + policy-pin binding for `ExecdLibraryAdmit`.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::execd_slot_core::digest32_eq_ct;
#[cfg(verus_keep_ghost)]
use crate::execd_slot_core::spec_digest32_eq;

/// Closed enum of fail-closed HTTP/1.1 & policy-binding rejection errors.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HttpCoreError {
    EmptyRequestLine,
    ControlCharForbidden,
    MalformedRequestLine,
    UnsupportedHttpVersion,
    ObsFoldForbidden,
    MissingColon,
    InvalidHeaderName,
    TransferEncodingForbidden,
    DuplicateContentLength,
    DuplicateHost,
    DuplicateOrigin,
    DuplicateSecFetchSite,
    DuplicateContentType,
    DuplicateAuthorization,
    InvalidContentLength,
    ContentLengthOverflow,
    ExecdNpkgDigestMismatch,
    ExecdContainerDigestMismatch,
    PolicyDigestMismatch,
    PolicyPinRequired,
}

/// Closed classification of security-relevant HTTP/1.1 header names.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HttpHeaderKind {
    TransferEncoding,
    ContentLength,
    Host,
    Origin,
    SecFetchSite,
    ContentType,
    Authorization,
    Other,
}

/// Byte-index spans of a validated HTTP/1.1 request line (`METHOD SP TARGET SP HTTP/1.1`).
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParsedRequestLine {
    pub method_end: usize,
    pub path_start: usize,
    pub path_end: usize,
}

/// Byte-index span and classification of one validated HTTP/1.1 header line.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParsedHttpHeader {
    pub kind: HttpHeaderKind,
    pub val_start: usize,
    pub val_end: usize,
}

/// Monotone presence tracker enforcing at-most-once occurrence for every
/// security-critical HTTP/1.1 header.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SecurityHeaderSeen {
    pub content_length: bool,
    pub host: bool,
    pub origin: bool,
    pub sec_fetch_site: bool,
    pub content_type: bool,
    pub authorization: bool,
}

/// Exhaustive 6-digest + policy-pin binding input for `ExecdLibraryAdmit`.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExecdAdmitDigestBinding {
    pub computed_npkg_blake3: [u8; 32],
    pub admitted_npkg_blake3: [u8; 32],
    pub core_header_blake3: [u8; 32],
    pub admitted_header_blake3: [u8; 32],
    pub core_spec_id: [u8; 32],
    pub admitted_spec_id: [u8; 32],
    pub core_contract_id: [u8; 32],
    pub admitted_contract_id: [u8; 32],
    pub core_abi_id: [u8; 32],
    pub admitted_abi_id: [u8; 32],
    pub core_artifact_blake3: [u8; 32],
    pub admitted_artifact_blake3: [u8; 32],
    pub policy_blake3: [u8; 32],
    pub has_pinned_policy_digest: bool,
    pub pinned_policy_blake3: [u8; 32],
    pub require_policy_pin: bool,
}

#[cfg(verus_keep_ghost)]
verus! {

/// ASCII lowercase folding for a single byte.
pub open spec fn spec_ascii_lower(b: u8) -> u8 {
    if 0x41u8 <= b && b <= 0x5Au8 {
        ((b as int) + 32) as u8
    } else {
        b
    }
}

/// True iff `b` is a disallowed HTTP control byte (`< 0x20` except HTAB `0x09`, or DEL `0x7F`).
pub open spec fn spec_is_disallowed_http_ctrl(b: u8) -> bool {
    (b < 0x20u8 && b != 0x09u8) || b == 0x7Fu8
}

/// True iff byte sequence `s` contains any disallowed HTTP control byte.
pub open spec fn spec_has_disallowed_http_ctrl(s: Seq<u8>) -> bool {
    exists|i: int| 0 <= i < s.len() && spec_is_disallowed_http_ctrl(#[trigger] s[i])
}

/// True iff `b` is a valid RFC 9110 §5.6.2 HTTP header `tchar`.
pub open spec fn spec_is_http_tchar(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8)
        || (0x41u8 <= b && b <= 0x5Au8)
        || (0x61u8 <= b && b <= 0x7Au8)
        || b == 0x21u8
        || b == 0x23u8
        || b == 0x24u8
        || b == 0x25u8
        || b == 0x26u8
        || b == 0x27u8
        || b == 0x2Au8
        || b == 0x2Bu8
        || b == 0x2Du8
        || b == 0x2Eu8
        || b == 0x5Eu8
        || b == 0x5Fu8
        || b == 0x60u8
        || b == 0x7Cu8
        || b == 0x7Eu8
}

/// True iff `s` is a non-empty valid RFC 9110 HTTP header field name.
pub open spec fn spec_valid_http_header_name(s: Seq<u8>) -> bool {
    s.len() >= 1 && (forall|i: int| 0 <= i < s.len() ==> spec_is_http_tchar(#[trigger] s[i]))
}

/// ASCII case-insensitive equality between two byte sequences.
pub open spec fn spec_eq_ignore_ascii_case(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() == b.len()
        && (forall|i: int| #![auto] 0 <= i < a.len() ==> spec_ascii_lower(a[i]) == spec_ascii_lower(b[i]))
}

/// Canonical byte sequence `"HTTP/1.1"`.
pub open spec fn spec_http11_version() -> Seq<u8> {
    seq![0x48u8, 0x54u8, 0x54u8, 0x50u8, 0x2Fu8, 0x31u8, 0x2Eu8, 0x31u8]
}

/// Canonical byte sequence `"bearer"`.
pub open spec fn spec_pat_bearer() -> Seq<u8> {
    seq![0x62u8, 0x65u8, 0x61u8, 0x72u8, 0x65u8, 0x72u8]
}

/// Canonical byte sequence `"transfer-encoding"`.
pub open spec fn spec_pat_transfer_encoding() -> Seq<u8> {
    seq![
        0x74u8, 0x72u8, 0x61u8, 0x6Eu8, 0x73u8, 0x66u8, 0x65u8, 0x72u8, 0x2Du8, 0x65u8, 0x6Eu8,
        0x63u8, 0x6Fu8, 0x64u8, 0x69u8, 0x6Eu8, 0x67u8,
    ]
}

/// Canonical byte sequence `"content-length"`.
pub open spec fn spec_pat_content_length() -> Seq<u8> {
    seq![
        0x63u8, 0x6Fu8, 0x6Eu8, 0x74u8, 0x65u8, 0x6Eu8, 0x74u8, 0x2Du8, 0x6Cu8, 0x65u8, 0x6Eu8,
        0x67u8, 0x74u8, 0x68u8,
    ]
}

/// Canonical byte sequence `"host"`.
pub open spec fn spec_pat_host() -> Seq<u8> {
    seq![0x68u8, 0x6Fu8, 0x73u8, 0x74u8]
}

/// Canonical byte sequence `"origin"`.
pub open spec fn spec_pat_origin() -> Seq<u8> {
    seq![0x6Fu8, 0x72u8, 0x69u8, 0x67u8, 0x69u8, 0x6Eu8]
}

/// Canonical byte sequence `"sec-fetch-site"`.
pub open spec fn spec_pat_sec_fetch_site() -> Seq<u8> {
    seq![
        0x73u8, 0x65u8, 0x63u8, 0x2Du8, 0x66u8, 0x65u8, 0x74u8, 0x63u8, 0x68u8, 0x2Du8, 0x73u8,
        0x69u8, 0x74u8, 0x65u8,
    ]
}

/// Canonical byte sequence `"content-type"`.
pub open spec fn spec_pat_content_type() -> Seq<u8> {
    seq![
        0x63u8, 0x6Fu8, 0x6Eu8, 0x74u8, 0x65u8, 0x6Eu8, 0x74u8, 0x2Du8, 0x74u8, 0x79u8, 0x70u8,
        0x65u8,
    ]
}

/// Canonical byte sequence `"authorization"`.
pub open spec fn spec_pat_authorization() -> Seq<u8> {
    seq![
        0x61u8, 0x75u8, 0x74u8, 0x68u8, 0x6Fu8, 0x72u8, 0x69u8, 0x7Au8, 0x61u8, 0x74u8, 0x69u8,
        0x6Fu8, 0x6Eu8,
    ]
}

/// Pure specification of security header name classification.
pub open spec fn spec_classify_header_name(name: Seq<u8>) -> HttpHeaderKind {
    if spec_eq_ignore_ascii_case(name, spec_pat_transfer_encoding()) {
        HttpHeaderKind::TransferEncoding
    } else if spec_eq_ignore_ascii_case(name, spec_pat_content_length()) {
        HttpHeaderKind::ContentLength
    } else if spec_eq_ignore_ascii_case(name, spec_pat_host()) {
        HttpHeaderKind::Host
    } else if spec_eq_ignore_ascii_case(name, spec_pat_origin()) {
        HttpHeaderKind::Origin
    } else if spec_eq_ignore_ascii_case(name, spec_pat_sec_fetch_site()) {
        HttpHeaderKind::SecFetchSite
    } else if spec_eq_ignore_ascii_case(name, spec_pat_content_type()) {
        HttpHeaderKind::ContentType
    } else if spec_eq_ignore_ascii_case(name, spec_pat_authorization()) {
        HttpHeaderKind::Authorization
    } else {
        HttpHeaderKind::Other
    }
}

/// True iff `seen` already recorded a security header of `kind`.
pub open spec fn spec_header_already_seen(seen: SecurityHeaderSeen, kind: HttpHeaderKind) -> bool {
    match kind {
        HttpHeaderKind::ContentLength => seen.content_length,
        HttpHeaderKind::Host => seen.host,
        HttpHeaderKind::Origin => seen.origin,
        HttpHeaderKind::SecFetchSite => seen.sec_fetch_site,
        HttpHeaderKind::ContentType => seen.content_type,
        HttpHeaderKind::Authorization => seen.authorization,
        HttpHeaderKind::TransferEncoding => false,
        HttpHeaderKind::Other => false,
    }
}

/// True iff `header` starts with RFC 9110 case-insensitive `"bearer"` followed
/// strictly by ASCII space (`0x20`).
pub open spec fn spec_valid_bearer_header(header: Seq<u8>) -> bool {
    header.len() >= 7
        && spec_eq_ignore_ascii_case(header.subrange(0, 6), spec_pat_bearer())
        && header[6] == 0x20u8
}

/// True iff `s` is an ASCII decimal digit sequence representing a `u16` port (`0..=65535`).
pub open spec fn spec_decimal_value(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        spec_decimal_value(s.subrange(0, s.len() - 1)) * 10
            + ((s[s.len() - 1] as int) - 0x30int)
    }
}

/// True iff every byte in `s` is an ASCII decimal digit (`'0'..='9'`).
pub open spec fn spec_all_ascii_digits(s: Seq<u8>) -> bool {
    s.len() >= 1
        && (forall|i: int| 0 <= i < s.len() ==> (0x30u8 <= #[trigger] s[i] && s[i] <= 0x39u8))
}

/// True iff `s` parses as a valid `u16` ASCII decimal port (`0..=65535`, non-empty digits).
pub open spec fn spec_valid_u16_port(s: Seq<u8>) -> bool {
    spec_all_ascii_digits(s) && 0 <= spec_decimal_value(s) <= 65535
}

/// Canonical byte sequence `"127.0.0.1"`.
pub open spec fn spec_pat_ipv4_loopback() -> Seq<u8> {
    seq![0x31u8, 0x32u8, 0x37u8, 0x2Eu8, 0x30u8, 0x2Eu8, 0x30u8, 0x2Eu8, 0x31u8]
}

/// Canonical byte sequence `"localhost"`.
pub open spec fn spec_pat_localhost() -> Seq<u8> {
    seq![0x6Cu8, 0x6Fu8, 0x63u8, 0x61u8, 0x6Cu8, 0x68u8, 0x6Fu8, 0x73u8, 0x74u8]
}

/// Canonical byte sequence `"[::1]"`.
pub open spec fn spec_pat_ipv6_loopback() -> Seq<u8> {
    seq![0x5Bu8, 0x3Au8, 0x3Au8, 0x31u8, 0x5Du8]
}

/// Canonical byte sequence `"http://"`.
pub open spec fn spec_pat_http_scheme() -> Seq<u8> {
    seq![0x68u8, 0x74u8, 0x74u8, 0x70u8, 0x3Au8, 0x2Fu8, 0x2Fu8]
}

/// Canonical byte sequence `"https://"`.
pub open spec fn spec_pat_https_scheme() -> Seq<u8> {
    seq![0x68u8, 0x74u8, 0x74u8, 0x70u8, 0x73u8, 0x3Au8, 0x2Fu8, 0x2Fu8]
}

/// True iff `b` is ASCII whitespace trimmed around HTTP Host/Origin values.
pub open spec fn spec_is_ascii_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0Au8 || b == 0x0Du8
}

/// True iff already-trimmed `h` is a strict loopback host (`[::1]`, `127.0.0.1`,
/// or ASCII case-insensitive `localhost`) with optional valid `:u16` port.
pub open spec fn spec_trimmed_loopback_host(h: Seq<u8>) -> bool {
    (h.len() == 5 && h == spec_pat_ipv6_loopback())
        || (h.len() > 6
            && h.subrange(0, 5) == spec_pat_ipv6_loopback()
            && h[5] == 0x3Au8
            && spec_valid_u16_port(h.subrange(6, h.len() as int)))
        || (h.len() == 9
            && (h == spec_pat_ipv4_loopback()
                || spec_eq_ignore_ascii_case(h, spec_pat_localhost())))
        || (h.len() > 10
            && (h.subrange(0, 9) == spec_pat_ipv4_loopback()
                || spec_eq_ignore_ascii_case(h.subrange(0, 9), spec_pat_localhost()))
            && h[9] == 0x3Au8
            && spec_valid_u16_port(h.subrange(10, h.len() as int)))
}

/// Complete `ExecdLibraryAdmit` 6-digest + policy-pin binding predicate.
pub open spec fn spec_execd_library_admit_bound(b: ExecdAdmitDigestBinding) -> bool {
    spec_digest32_eq(b.computed_npkg_blake3@, b.admitted_npkg_blake3@)
        && spec_digest32_eq(b.core_header_blake3@, b.admitted_header_blake3@)
        && spec_digest32_eq(b.core_spec_id@, b.admitted_spec_id@)
        && spec_digest32_eq(b.core_contract_id@, b.admitted_contract_id@)
        && spec_digest32_eq(b.core_abi_id@, b.admitted_abi_id@)
        && spec_digest32_eq(b.core_artifact_blake3@, b.admitted_artifact_blake3@)
        && (b.has_pinned_policy_digest ==> spec_digest32_eq(b.policy_blake3@, b.pinned_policy_blake3@))
        && (b.require_policy_pin ==> b.has_pinned_policy_digest)
}

/// Helper lemma: `spec_decimal_value` of a prefix of digits is non-negative.
proof fn lemma_decimal_value_nonneg(s: Seq<u8>)
    requires
        forall|i: int| 0 <= i < s.len() ==> (0x30u8 <= #[trigger] s[i] && s[i] <= 0x39u8),
    ensures
        spec_decimal_value(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        let prefix = s.subrange(0, s.len() - 1);
        assert(forall|i: int| 0 <= i < prefix.len() ==> (0x30u8 <= #[trigger] prefix[i] && prefix[i] <= 0x39u8)) by {
            assert forall|i: int| 0 <= i < prefix.len() implies (0x30u8 <= #[trigger] prefix[i] && prefix[i] <= 0x39u8) by {
                assert(prefix[i] == s[i]);
            };
        };
        lemma_decimal_value_nonneg(prefix);
    }
}

/// Helper lemma: adding one decimal digit extends `spec_decimal_value` cleanly.
proof fn lemma_decimal_value_step(s: Seq<u8>, idx: int)
    requires
        0 <= idx < s.len(),
    ensures
        s.subrange(0, idx + 1).subrange(0, idx) =~= s.subrange(0, idx),
        spec_decimal_value(s.subrange(0, idx + 1))
            == spec_decimal_value(s.subrange(0, idx)) * 10 + ((s[idx] as int) - 0x30int),
{
    let ext = s.subrange(0, idx + 1);
    assert(ext.len() == idx + 1);
    assert(ext.subrange(0, ext.len() - 1) =~= s.subrange(0, idx));
    assert(ext[ext.len() - 1] == s[idx]);
}

/// Helper lemma: once a decimal prefix exceeds `u64::MAX`, extending it with any
/// additional ASCII digits keeps the total value strictly above `u64::MAX`.
proof fn lemma_decimal_overflow_monotone(s: Seq<u8>, m: int)
    requires
        spec_all_ascii_digits(s),
        0 <= m <= s.len(),
        spec_decimal_value(s.subrange(0, m)) > u64::MAX as int,
    ensures
        spec_decimal_value(s) > u64::MAX as int,
    decreases s.len() - m,
{
    if m == s.len() {
        assert(s.subrange(0, m) =~= s);
    } else {
        lemma_decimal_value_step(s, m);
        lemma_decimal_overflow_monotone(s, m + 1);
    }
}

/// Anti-DNS-rebinding theorem: any trimmed hostname that does not begin with
/// `[::1]`, `127.0.0.1`, or case-insensitive `localhost` (e.g., `evil.example`)
/// fails [`spec_trimmed_loopback_host`].
pub proof fn lemma_non_loopback_host_rejected(h: Seq<u8>)
    requires
        h.len() > 0,
        h[0] != 0x5Bu8,
        h[0] != 0x31u8,
        h[0] != 0x6Cu8,
        h[0] != 0x4Cu8,
    ensures
        !spec_trimmed_loopback_host(h),
{
    if h.len() >= 5 {
        assert(h.subrange(0, 5)[0] == h[0]);
        assert(spec_pat_ipv6_loopback()[0] == 0x5Bu8);
    }
    if h.len() >= 9 {
        assert(h.subrange(0, 9)[0] == h[0]);
        assert(spec_pat_ipv4_loopback()[0] == 0x31u8);
        assert(spec_pat_localhost()[0] == 0x6Cu8);
        assert(spec_ascii_lower(h[0]) != 0x6Cu8);
    }
}

} // verus!

/// Constructs a fresh empty [`SecurityHeaderSeen`] tracker.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            !res.content_length
                && !res.host
                && !res.origin
                && !res.sec_fetch_site
                && !res.content_type
                && !res.authorization,
    )
)]
pub fn new_security_header_seen() -> SecurityHeaderSeen {
    SecurityHeaderSeen {
        content_length: false,
        host: false,
        origin: false,
        sec_fetch_site: false,
        content_type: false,
        authorization: false,
    }
}

/// ASCII lowercase fold helper.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_ascii_lower(b),
    )
)]
fn ascii_lower(b: u8) -> u8 {
    if b >= 0x41 && b <= 0x5A {
        b + 32
    } else {
        b
    }
}

/// Checks ASCII case-insensitive equality between `a` and `b`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_eq_ignore_ascii_case(a@, b@),
    )
)]
fn eq_ignore_ascii_case_bytes(a: &[u8], b: &[u8]) -> bool {
    let n = a.len();
    if n != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a.len(),
            n == b.len(),
            i <= n,
            forall|k: int| #![auto] 0 <= k < i ==> spec_ascii_lower(a@[k]) == spec_ascii_lower(b@[k]),
        decreases n - i,
    ))]
    while i < n {
        if ascii_lower(a[i]) != ascii_lower(b[i]) {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Checks exact byte-slice equality.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> (a@ == b@),
    )
)]
fn eq_exact_bytes(a: &[u8], b: &[u8]) -> bool {
    let n = a.len();
    if n != b.len() {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a.len(),
            n == b.len(),
            i <= n,
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases n - i,
    ))]
    while i < n {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a@ =~= b@);
    }
    true
}

/// Returns true iff `bytes` contains any disallowed HTTP/1.1 control byte
/// (`< 0x20` other than HTAB `0x09`, or DEL `0x7F`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_has_disallowed_http_ctrl(bytes@),
    )
)]
pub fn has_disallowed_http_ctrl_bytes(bytes: &[u8]) -> bool {
    let n = bytes.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == bytes.len(),
            i <= n,
            forall|k: int| 0 <= k < i ==> !spec_is_disallowed_http_ctrl(#[trigger] bytes@[k]),
        decreases n - i,
    ))]
    while i < n {
        let b = bytes[i];
        if (b < 0x20 && b != 0x09) || b == 0x7F {
            return true;
        }
        i = i + 1;
    }
    false
}

/// Returns true iff `name` is a non-empty valid RFC 9110 §5.6.2 HTTP header field name.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_valid_http_header_name(name@),
    )
)]
pub fn is_valid_http_header_name_bytes(name: &[u8]) -> bool {
    let n = name.len();
    if n == 0 {
        return false;
    }
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == name.len(),
            n >= 1,
            i <= n,
            forall|k: int| 0 <= k < i ==> spec_is_http_tchar(#[trigger] name@[k]),
        decreases n - i,
    ))]
    while i < n {
        let b = name[i];
        let ok = (b >= 0x30 && b <= 0x39)
            || (b >= 0x41 && b <= 0x5A)
            || (b >= 0x61 && b <= 0x7A)
            || b == 0x21
            || b == 0x23
            || b == 0x24
            || b == 0x25
            || b == 0x26
            || b == 0x27
            || b == 0x2A
            || b == 0x2B
            || b == 0x2D
            || b == 0x2E
            || b == 0x5E
            || b == 0x5F
            || b == 0x60
            || b == 0x7C
            || b == 0x7E;
        if !ok {
            return false;
        }
        i = i + 1;
    }
    true
}

/// Classifies an HTTP/1.1 header name ASCII case-insensitively into [`HttpHeaderKind`].
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res == spec_classify_header_name(name@),
    )
)]
pub fn classify_security_header_name(name: &[u8]) -> HttpHeaderKind {
    let pat_te: [u8; 17] = [
        0x74, 0x72, 0x61, 0x6E, 0x73, 0x66, 0x65, 0x72, 0x2D, 0x65, 0x6E, 0x63, 0x6F, 0x64, 0x69,
        0x6E, 0x67,
    ];
    let pat_cl: [u8; 14] = [
        0x63, 0x6F, 0x6E, 0x74, 0x65, 0x6E, 0x74, 0x2D, 0x6C, 0x65, 0x6E, 0x67, 0x74, 0x68,
    ];
    let pat_host: [u8; 4] = [0x68, 0x6F, 0x73, 0x74];
    let pat_origin: [u8; 6] = [0x6F, 0x72, 0x69, 0x67, 0x69, 0x6E];
    let pat_sfs: [u8; 14] = [
        0x73, 0x65, 0x63, 0x2D, 0x66, 0x65, 0x74, 0x63, 0x68, 0x2D, 0x73, 0x69, 0x74, 0x65,
    ];
    let pat_ct: [u8; 12] = [
        0x63, 0x6F, 0x6E, 0x74, 0x65, 0x6E, 0x74, 0x2D, 0x74, 0x79, 0x70, 0x65,
    ];
    let pat_auth: [u8; 13] = [
        0x61, 0x75, 0x74, 0x68, 0x6F, 0x72, 0x69, 0x7A, 0x61, 0x74, 0x69, 0x6F, 0x6E,
    ];

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pat_te@ =~= spec_pat_transfer_encoding());
        assert(pat_cl@ =~= spec_pat_content_length());
        assert(pat_host@ =~= spec_pat_host());
        assert(pat_origin@ =~= spec_pat_origin());
        assert(pat_sfs@ =~= spec_pat_sec_fetch_site());
        assert(pat_ct@ =~= spec_pat_content_type());
        assert(pat_auth@ =~= spec_pat_authorization());
    }

    if eq_ignore_ascii_case_bytes(name, &pat_te) {
        HttpHeaderKind::TransferEncoding
    } else if eq_ignore_ascii_case_bytes(name, &pat_cl) {
        HttpHeaderKind::ContentLength
    } else if eq_ignore_ascii_case_bytes(name, &pat_host) {
        HttpHeaderKind::Host
    } else if eq_ignore_ascii_case_bytes(name, &pat_origin) {
        HttpHeaderKind::Origin
    } else if eq_ignore_ascii_case_bytes(name, &pat_sfs) {
        HttpHeaderKind::SecFetchSite
    } else if eq_ignore_ascii_case_bytes(name, &pat_ct) {
        HttpHeaderKind::ContentType
    } else if eq_ignore_ascii_case_bytes(name, &pat_auth) {
        HttpHeaderKind::Authorization
    } else {
        HttpHeaderKind::Other
    }
}

/// Strictly parses an HTTP/1.1 request line (`METHOD SP TARGET SP HTTP/1.1`),
/// rejecting empty lines, disallowed control chars, extra spaces, empty method/target,
/// or any HTTP version other than `HTTP/1.1`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(parsed) => {
                    line@.len() >= 12
                        && !spec_has_disallowed_http_ctrl(line@)
                        && 0 < parsed.method_end
                        && parsed.method_end + 1 == parsed.path_start
                        && parsed.path_start < parsed.path_end
                        && parsed.path_end + 9 == line@.len()
                        && line@[parsed.method_end as int] == 0x20u8
                        && line@[parsed.path_end as int] == 0x20u8
                        && (forall|k: int| 0 <= k < parsed.method_end ==> line@[k] != 0x20u8)
                        && (forall|k: int|
                            parsed.path_start <= k < parsed.path_end ==> line@[k] != 0x20u8)
                        && line@.subrange(parsed.path_end + 1, line@.len() as int)
                            == spec_http11_version()
                },
                Err(_) => true,
            },
    )
)]
pub fn parse_http11_request_line(line: &[u8]) -> Result<ParsedRequestLine, HttpCoreError> {
    let n = line.len();
    if n == 0 {
        return Err(HttpCoreError::EmptyRequestLine);
    }
    if has_disallowed_http_ctrl_bytes(line) {
        return Err(HttpCoreError::ControlCharForbidden);
    }

    let mut sp1: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == line.len(),
            sp1 <= n,
            forall|k: int| 0 <= k < sp1 ==> line@[k] != 0x20u8,
        decreases n - sp1,
    ))]
    while sp1 < n && line[sp1] != 0x20 {
        sp1 = sp1 + 1;
    }
    if sp1 == 0 || sp1 >= n {
        return Err(HttpCoreError::MalformedRequestLine);
    }

    let path_start = sp1 + 1;
    let mut sp2: usize = path_start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == line.len(),
            path_start <= sp2 <= n,
            forall|k: int| path_start <= k < sp2 ==> line@[k] != 0x20u8,
        decreases n - sp2,
    ))]
    while sp2 < n && line[sp2] != 0x20 {
        sp2 = sp2 + 1;
    }
    if sp2 == path_start || sp2 >= n {
        return Err(HttpCoreError::MalformedRequestLine);
    }

    let ver_start = sp2 + 1;
    let ver_len = n - ver_start;
    if ver_len != 8 {
        return Err(HttpCoreError::UnsupportedHttpVersion);
    }
    let http11: [u8; 8] = [0x48, 0x54, 0x54, 0x50, 0x2F, 0x31, 0x2E, 0x31];
    let ver_slice = &line[ver_start..n];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(http11@ =~= spec_http11_version());
        assert(ver_slice@ =~= line@.subrange(ver_start as int, n as int));
    }
    if !eq_exact_bytes(ver_slice, &http11) {
        return Err(HttpCoreError::UnsupportedHttpVersion);
    }

    Ok(ParsedRequestLine {
        method_end: sp1,
        path_start,
        path_end: sp2,
    })
}

/// Strictly parses one HTTP/1.1 header line and updates `seen`, rejecting:
/// - disallowed control characters
/// - obs-fold (leading SP or HTAB)
/// - missing `:` or invalid RFC 9110 header name
/// - `Transfer-Encoding` (anti-smuggling)
/// - duplicate `Content-Length`, `Host`, `Origin`, `Sec-Fetch-Site`,
///   `Content-Type`, or `Authorization` headers (`HTTP 400`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(hdr) => {
                    !spec_has_disallowed_http_ctrl(line@)
                        && hdr.val_start <= hdr.val_end
                        && hdr.val_end <= line@.len()
                        && hdr.kind != HttpHeaderKind::TransferEncoding
                        && !spec_header_already_seen(*old(seen), hdr.kind)
                        && (hdr.kind == HttpHeaderKind::ContentLength ==> final(seen).content_length)
                        && (hdr.kind == HttpHeaderKind::Host ==> final(seen).host)
                        && (hdr.kind == HttpHeaderKind::Origin ==> final(seen).origin)
                        && (hdr.kind == HttpHeaderKind::SecFetchSite ==> final(seen).sec_fetch_site)
                        && (hdr.kind == HttpHeaderKind::ContentType ==> final(seen).content_type)
                        && (hdr.kind == HttpHeaderKind::Authorization ==> final(seen).authorization)
                        && (old(seen).content_length ==> final(seen).content_length)
                        && (old(seen).host ==> final(seen).host)
                        && (old(seen).origin ==> final(seen).origin)
                        && (old(seen).sec_fetch_site ==> final(seen).sec_fetch_site)
                        && (old(seen).content_type ==> final(seen).content_type)
                        && (old(seen).authorization ==> final(seen).authorization)
                },
                Err(_) => *final(seen) == *old(seen),
            },
    )
)]
pub fn parse_and_record_http_header(
    line: &[u8],
    seen: &mut SecurityHeaderSeen,
) -> Result<ParsedHttpHeader, HttpCoreError> {
    let n = line.len();
    if has_disallowed_http_ctrl_bytes(line) {
        return Err(HttpCoreError::ControlCharForbidden);
    }
    if n == 0 {
        return Err(HttpCoreError::MissingColon);
    }
    if line[0] == 0x20 || line[0] == 0x09 {
        return Err(HttpCoreError::ObsFoldForbidden);
    }

    let mut colon: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == line.len(),
            colon <= n,
            forall|k: int| 0 <= k < colon ==> line@[k] != 0x3Au8,
        decreases n - colon,
    ))]
    while colon < n && line[colon] != 0x3A {
        colon = colon + 1;
    }
    if colon >= n {
        return Err(HttpCoreError::MissingColon);
    }

    let name = &line[0..colon];
    if !is_valid_http_header_name_bytes(name) {
        return Err(HttpCoreError::InvalidHeaderName);
    }

    let mut val_start: usize = colon + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == line.len(),
            colon < n,
            colon + 1 <= val_start <= n,
        decreases n - val_start,
    ))]
    while val_start < n && (line[val_start] == 0x20 || line[val_start] == 0x09) {
        val_start = val_start + 1;
    }

    let mut val_end: usize = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == line.len(),
            val_start <= val_end <= n,
        decreases val_end - val_start,
    ))]
    while val_end > val_start && (line[val_end - 1] == 0x20 || line[val_end - 1] == 0x09) {
        val_end = val_end - 1;
    }

    let kind = classify_security_header_name(name);
    match kind {
        HttpHeaderKind::TransferEncoding => {
            return Err(HttpCoreError::TransferEncodingForbidden);
        }
        HttpHeaderKind::ContentLength => {
            if seen.content_length {
                return Err(HttpCoreError::DuplicateContentLength);
            }
            seen.content_length = true;
        }
        HttpHeaderKind::Host => {
            if seen.host {
                return Err(HttpCoreError::DuplicateHost);
            }
            seen.host = true;
        }
        HttpHeaderKind::Origin => {
            if seen.origin {
                return Err(HttpCoreError::DuplicateOrigin);
            }
            seen.origin = true;
        }
        HttpHeaderKind::SecFetchSite => {
            if seen.sec_fetch_site {
                return Err(HttpCoreError::DuplicateSecFetchSite);
            }
            seen.sec_fetch_site = true;
        }
        HttpHeaderKind::ContentType => {
            if seen.content_type {
                return Err(HttpCoreError::DuplicateContentType);
            }
            seen.content_type = true;
        }
        HttpHeaderKind::Authorization => {
            if seen.authorization {
                return Err(HttpCoreError::DuplicateAuthorization);
            }
            seen.authorization = true;
        }
        HttpHeaderKind::Other => {}
    }

    Ok(ParsedHttpHeader {
        kind,
        val_start,
        val_end,
    })
}

/// Strictly parses a non-empty ASCII decimal `Content-Length` value into `u64`,
/// rejecting signs, whitespace, non-digits, and integer overflow.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            match res {
                Ok(v) => {
                    spec_all_ascii_digits(val@)
                        && (v as int) == spec_decimal_value(val@)
                },
                Err(HttpCoreError::InvalidContentLength) => !spec_all_ascii_digits(val@),
                Err(HttpCoreError::ContentLengthOverflow) => {
                    spec_all_ascii_digits(val@) && spec_decimal_value(val@) > u64::MAX as int
                },
                Err(_) => false,
            },
    )
)]
pub fn parse_strict_content_length_bytes(val: &[u8]) -> Result<u64, HttpCoreError> {
    let n = val.len();
    if n == 0 {
        return Err(HttpCoreError::InvalidContentLength);
    }
    let mut j: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == val.len(),
            j <= n,
            forall|k: int| 0 <= k < j ==> (0x30u8 <= #[trigger] val@[k] && val@[k] <= 0x39u8),
        decreases n - j,
    ))]
    while j < n {
        let b = val[j];
        if b < 0x30 || b > 0x39 {
            return Err(HttpCoreError::InvalidContentLength);
        }
        j = j + 1;
    }

    let mut acc: u64 = 0;
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == val.len(),
            n >= 1,
            i <= n,
            spec_all_ascii_digits(val@),
            (acc as int) == spec_decimal_value(val@.subrange(0, i as int)),
        decreases n - i,
    ))]
    while i < n {
        let digit = (val[i] - 0x30) as u64;
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_decimal_value_step(val@, i as int);
        }
        let shifted = match acc.checked_mul(10) {
            Some(v) => v,
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(spec_decimal_value(val@.subrange(0, (i as int) + 1)) > u64::MAX as int);
                    lemma_decimal_overflow_monotone(val@, (i as int) + 1);
                }
                return Err(HttpCoreError::ContentLengthOverflow);
            }
        };
        let next = match shifted.checked_add(digit) {
            Some(v) => v,
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(spec_decimal_value(val@.subrange(0, (i as int) + 1)) > u64::MAX as int);
                    lemma_decimal_overflow_monotone(val@, (i as int) + 1);
                }
                return Err(HttpCoreError::ContentLengthOverflow);
            }
        };
        acc = next;
        i = i + 1;
    }

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(val@.subrange(0, n as int) =~= val@);
    }
    Ok(acc)
}

/// Returns true iff `port` is a valid non-empty ASCII decimal `u16` port (`0..=65535`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res <==> spec_valid_u16_port(port@),
    )
)]
fn is_valid_u16_port_bytes(port: &[u8]) -> bool {
    match parse_strict_content_length_bytes(port) {
        Ok(v) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_decimal_value_nonneg(port@);
            }
            v <= 65535
        }
        Err(_) => false,
    }
}

/// Trims leading and trailing ASCII whitespace (`SP`, `HTAB`, `LF`, `CR`) from `s`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.0 <= res.1 <= s@.len(),
            res.0 < res.1 ==> !spec_is_ascii_ws(s@[res.0 as int]),
            res.0 < res.1 ==> !spec_is_ascii_ws(s@[(res.1 as int) - 1]),
    )
)]
fn trim_ascii_ws_bounds(s: &[u8]) -> (usize, usize) {
    let n = s.len();
    let mut start: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == s.len(),
            start <= n,
        decreases n - start,
    ))]
    while start < n && (s[start] == 0x20 || s[start] == 0x09 || s[start] == 0x0A || s[start] == 0x0D)
    {
        start = start + 1;
    }
    let mut end: usize = n;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == s.len(),
            start <= end <= n,
            start < n ==> !spec_is_ascii_ws(s@[start as int]),
        decreases end - start,
    ))]
    while end > start
        && (s[end - 1] == 0x20
            || s[end - 1] == 0x09
            || s[end - 1] == 0x0A
            || s[end - 1] == 0x0D)
    {
        end = end - 1;
    }
    (start, end)
}

/// Enforces strict loopback anti-DNS-rebinding for HTTP `Host` values
/// (`[::1]`, `127.0.0.1`, or case-insensitive `localhost`, with optional `:u16` port).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res ==> (exists|lo: int, hi: int|
                0 <= lo <= hi <= host@.len()
                    && spec_trimmed_loopback_host(#[trigger] host@.subrange(lo, hi))),
    )
)]
pub fn is_valid_loopback_host_bytes(host: &[u8]) -> bool {
    let (lo, hi) = trim_ascii_ws_bounds(host);
    let h = &host[lo..hi];
    let n = h.len();
    if n == 0 {
        return false;
    }
    let ipv6: [u8; 5] = [0x5B, 0x3A, 0x3A, 0x31, 0x5D];
    let ipv4: [u8; 9] = [0x31, 0x32, 0x37, 0x2E, 0x30, 0x2E, 0x30, 0x2E, 0x31];
    let local: [u8; 9] = [0x6C, 0x6F, 0x63, 0x61, 0x6C, 0x68, 0x6F, 0x73, 0x74];

    #[cfg(verus_keep_ghost)]
    proof! {
        assert(ipv6@ =~= spec_pat_ipv6_loopback());
        assert(ipv4@ =~= spec_pat_ipv4_loopback());
        assert(local@ =~= spec_pat_localhost());
        assert(h@ =~= host@.subrange(lo as int, hi as int));
    }

    if n >= 5 && eq_exact_bytes(&h[0..5], &ipv6) {
        if n == 5 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(h@ =~= spec_pat_ipv6_loopback());
                assert(spec_trimmed_loopback_host(host@.subrange(lo as int, hi as int)));
            }
            return true;
        }
        if n > 6 && h[5] == 0x3A {
            let port_slice = &h[6..n];
            if is_valid_u16_port_bytes(port_slice) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(h@.subrange(0, 5) =~= spec_pat_ipv6_loopback());
                    assert(h@.subrange(6, n as int) =~= port_slice@);
                    assert(spec_trimmed_loopback_host(host@.subrange(lo as int, hi as int)));
                }
                return true;
            }
        }
        return false;
    }

    if n == 9 {
        let is_v4 = eq_exact_bytes(h, &ipv4);
        let is_local = eq_ignore_ascii_case_bytes(h, &local);
        if is_v4 || is_local {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(spec_trimmed_loopback_host(host@.subrange(lo as int, hi as int)));
            }
            return true;
        }
        return false;
    }

    if n > 10 && h[9] == 0x3A {
        let prefix = &h[0..9];
        let port_slice = &h[10..n];
        let is_v4 = eq_exact_bytes(prefix, &ipv4);
        let is_local = eq_ignore_ascii_case_bytes(prefix, &local);
        if (is_v4 || is_local) && is_valid_u16_port_bytes(port_slice) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(h@.subrange(0, 9) =~= prefix@);
                assert(h@.subrange(10, n as int) =~= port_slice@);
                assert(spec_trimmed_loopback_host(host@.subrange(lo as int, hi as int)));
            }
            return true;
        }
    }
    false
}

/// Enforces strict loopback `Origin` (`http://<loopback>` or `https://<loopback>`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res ==> (exists|lo: int, hi: int|
                0 <= lo <= hi <= origin@.len()
                    && spec_trimmed_loopback_host(#[trigger] origin@.subrange(lo, hi))),
    )
)]
pub fn is_allowed_loopback_origin_bytes(origin: &[u8]) -> bool {
    let (lo, hi) = trim_ascii_ws_bounds(origin);
    let trimmed = &origin[lo..hi];
    let n = trimmed.len();
    let http_pfx: [u8; 7] = [0x68, 0x74, 0x74, 0x70, 0x3A, 0x2F, 0x2F];
    let https_pfx: [u8; 8] = [0x68, 0x74, 0x74, 0x70, 0x73, 0x3A, 0x2F, 0x2F];

    if n >= 7 && eq_exact_bytes(&trimmed[0..7], &http_pfx) {
        let rest = &trimmed[7..n];
        let ok = is_valid_loopback_host_bytes(rest);
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                let (rlo, rhi) = choose|rlo: int, rhi: int|
                    0 <= rlo <= rhi <= rest@.len()
                        && spec_trimmed_loopback_host(#[trigger] rest@.subrange(rlo, rhi));
                assert(origin@.subrange(lo as int + 7 + rlo, lo as int + 7 + rhi)
                    =~= rest@.subrange(rlo, rhi));
            }
        }
        return ok;
    }
    if n >= 8 && eq_exact_bytes(&trimmed[0..8], &https_pfx) {
        let rest = &trimmed[8..n];
        let ok = is_valid_loopback_host_bytes(rest);
        #[cfg(verus_keep_ghost)]
        proof! {
            if ok {
                let (rlo, rhi) = choose|rlo: int, rhi: int|
                    0 <= rlo <= rhi <= rest@.len()
                        && spec_trimmed_loopback_host(#[trigger] rest@.subrange(rlo, rhi));
                assert(origin@.subrange(lo as int + 8 + rlo, lo as int + 8 + rhi)
                    =~= rest@.subrange(rlo, rhi));
            }
        }
        return ok;
    }
    false
}

/// Parses an RFC 9110 case-insensitive `Bearer <token>` authorization header,
/// requiring exact ASCII space (`0x20`) delimiter at byte 6 and returning the
/// token start offset (`Some(7)`).
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_some() <==> spec_valid_bearer_header(header@),
            match res {
                Some(tok_start) => {
                    tok_start == 7usize
                        && tok_start <= header@.len()
                        && spec_valid_bearer_header(header@)
                },
                None => !spec_valid_bearer_header(header@),
            },
    )
)]
pub fn extract_bearer_token_start(header: &[u8]) -> Option<usize> {
    if header.len() < 7 {
        return None;
    }
    let pat_bearer: [u8; 6] = [0x62, 0x65, 0x61, 0x72, 0x65, 0x72];
    let pfx = &header[0..6];
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pat_bearer@ =~= spec_pat_bearer());
        assert(pfx@ =~= header@.subrange(0, 6));
    }
    if !eq_ignore_ascii_case_bytes(pfx, &pat_bearer) {
        return None;
    }
    if header[6] != 0x20 {
        return None;
    }
    Some(7)
}

/// Verifies exhaustive 6-digest + policy-pin binding for `ExecdLibraryAdmit`.
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> spec_execd_library_admit_bound(*binding),
    )
)]
pub fn verify_execd_library_admit_binding(
    binding: &ExecdAdmitDigestBinding,
) -> Result<(), HttpCoreError> {
    let ExecdAdmitDigestBinding {
        computed_npkg_blake3,
        admitted_npkg_blake3,
        core_header_blake3,
        admitted_header_blake3,
        core_spec_id,
        admitted_spec_id,
        core_contract_id,
        admitted_contract_id,
        core_abi_id,
        admitted_abi_id,
        core_artifact_blake3,
        admitted_artifact_blake3,
        policy_blake3,
        has_pinned_policy_digest,
        pinned_policy_blake3,
        require_policy_pin,
    } = *binding;

    if !digest32_eq_ct(&computed_npkg_blake3, &admitted_npkg_blake3) {
        return Err(HttpCoreError::ExecdNpkgDigestMismatch);
    }
    if !digest32_eq_ct(&core_header_blake3, &admitted_header_blake3)
        || !digest32_eq_ct(&core_spec_id, &admitted_spec_id)
        || !digest32_eq_ct(&core_contract_id, &admitted_contract_id)
        || !digest32_eq_ct(&core_abi_id, &admitted_abi_id)
        || !digest32_eq_ct(&core_artifact_blake3, &admitted_artifact_blake3)
    {
        return Err(HttpCoreError::ExecdContainerDigestMismatch);
    }
    if has_pinned_policy_digest && !digest32_eq_ct(&policy_blake3, &pinned_policy_blake3) {
        return Err(HttpCoreError::PolicyDigestMismatch);
    }
    if require_policy_pin && !has_pinned_policy_digest {
        return Err(HttpCoreError::PolicyPinRequired);
    }
    Ok(())
}
