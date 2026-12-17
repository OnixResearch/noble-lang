#![forbid(unsafe_code)]
//! Full-parser refinement execution check (`check-full-parser-refinement`).
//!
//! Direct Rust port of `scripts/check-full-parser-refinement.mjs` (`noble-full-parser-refinement-check/v1`).
//! Compiles `kernels/parse/http1_req_parse.nssa` and `kernels/parse/dns_wire_parse.nssa` with
//! `noble-lower compile-store-world-regalloc`, verifies byte/length/BLAKE3/stack pins against
//! `verification/gpu-lower/proofs/NobleFullParserRefinement.lean`, executes the compiled bytes
//! through a W^X `mmap` C harness with `0xAA` `%ctx` canary and `0x00`/`0x5A` tail-poisoning probes,
//! checks KAT + deterministic grammar/mutation vectors against the Lean spec transcription,
//! checks the committed PCC route-coverage ledger, and verifies release metadata honesty.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde::Serialize;
use serde_json::{json, Value};

const MODULE_REL: &str = "verification/gpu-lower/proofs/NobleFullParserRefinement.lean";
const ROUTE_LEDGER_REL: &str = "verification/pcc-route-coverage.json";
const RELEASE_SCRIPT_REL: &str = "crates/noble-tools/src/release_bundle.rs";
const TRANSPORT_SCRIPT_REL: &str = "crates/noble-tools/src/evidence_transport.rs";
const CTX_CANARY: u64 = 0xAAAA_AAAA_AAAA_AAAA;

struct ParserPin {
    key: &'static str,
    nssa: &'static str,
    symbol: &'static str,
    lean_def: &'static str,
    ssa_blake3: &'static str,
    raw_text_blake3: &'static str,
    text_len: usize,
    stack_bound: u64,
    gate_bytes: usize,
}

const HTTP1_PIN: ParserPin = ParserPin {
    key: "http1",
    nssa: "kernels/parse/http1_req_parse.nssa",
    symbol: "noble_http1_req_parse",
    lean_def: "http1ReqParseSpec",
    ssa_blake3: "ed4bc2f68d4c8d5c92f87e5b61e32239b24c1e3105c16459001d4634cfc3f8a1",
    raw_text_blake3: "6fcbedc6d0bdb41e91a5fd112b455c6a111bbe07d55c6fa8ecf8f81919aa54c3",
    text_len: 3682,
    stack_bound: 352,
    gate_bytes: 89,
};

const DNS_PIN: ParserPin = ParserPin {
    key: "dns",
    nssa: "kernels/parse/dns_wire_parse.nssa",
    symbol: "noble_dns_wire_parse",
    lean_def: "dnsWireParseSpec",
    ssa_blake3: "52ee8efd809d8791c8cbdda93b252bcdc87c84bee3e785107193c4eea51e55a3",
    raw_text_blake3: "32b7b3e57081eeed84ad83fb0ad25eaefe275a560551e5dc1209c7ca938237ce",
    text_len: 1180,
    stack_bound: 160,
    gate_bytes: 85,
};

const HARNESS_C: &str = r#"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#include <fcntl.h>

typedef int64_t (*fn_t)(uint8_t *ctx, uint8_t *io, int64_t op, int64_t len);

static uint32_t rd32(FILE *f) {
    unsigned char b[4];
    if (fread(b, 1, 4, f) != 4) exit(3);
    return (uint32_t)b[0] | ((uint32_t)b[1] << 8) | ((uint32_t)b[2] << 16) | ((uint32_t)b[3] << 24);
}

int main(int argc, char **argv) {
    if (argc != 4) { fprintf(stderr, "usage: %s bin corpus tail\n", argv[0]); return 2; }
    int tail = (int)strtol(argv[3], 0, 0) & 0xff;
    int fd = open(argv[1], O_RDONLY);
    if (fd < 0) { perror("open bin"); return 2; }
    struct stat st;
    if (fstat(fd, &st) != 0) { perror("fstat bin"); return 2; }
    size_t ps = (size_t)sysconf(_SC_PAGESIZE);
    size_t map_sz = (((size_t)st.st_size + ps - 1) / ps) * ps;
    uint8_t *code = mmap(NULL, map_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (code == MAP_FAILED) { perror("mmap code"); return 2; }
    size_t done = 0;
    while (done < (size_t)st.st_size) {
        ssize_t n = read(fd, code + done, (size_t)st.st_size - done);
        if (n <= 0) { perror("read bin"); return 2; }
        done += (size_t)n;
    }
    close(fd);
    if (mprotect(code, map_sz, PROT_READ | PROT_EXEC) != 0) { perror("mprotect code"); return 2; }

    static uint8_t ctx[128] __attribute__((aligned(64)));
    static uint8_t io[8192] __attribute__((aligned(64)));
    FILE *f = fopen(argv[2], "rb");
    if (!f) { perror("open corpus"); return 2; }
    fn_t fn = (fn_t)(void *)code;
    for (;;) {
        int c = fgetc(f);
        if (c == EOF) break;
        uint32_t op = (uint32_t)c | ((uint32_t)fgetc(f) << 8) |
                      ((uint32_t)fgetc(f) << 16) | ((uint32_t)fgetc(f) << 24);
        uint32_t len = rd32(f);
        if (len > sizeof(io)) { fprintf(stderr, "vector too long: %u\n", len); return 3; }
        if (len && fread(io, 1, len, f) != len) { fprintf(stderr, "short corpus\n"); return 3; }
        memset(io + len, tail, sizeof(io) - len);
        memset(ctx, 0xAA, sizeof(ctx));
        int64_t rc = fn(ctx, io, (int64_t)op, (int64_t)len);
        uint64_t w0, w1, w2, w3;
        memcpy(&w0, ctx, 8);
        memcpy(&w1, ctx + 8, 8);
        memcpy(&w2, ctx + 16, 8);
        memcpy(&w3, ctx + 24, 8);
        int ctx_tail_clean = 1;
        for (int i = 32; i < (int)sizeof(ctx); i++) {
            if (ctx[i] != 0xAA) { ctx_tail_clean = 0; break; }
        }
        printf("%lld %llu %llu %llu %llu %d\n", (long long)rc,
               (unsigned long long)w0, (unsigned long long)w1,
               (unsigned long long)w2, (unsigned long long)w3, ctx_tail_clean);
    }
    return 0;
}
"#;

/// Expected output tuple from the pure parser specification.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
pub struct SpecOutput {
    pub rc: i64,
    pub w1: u64,
    pub w2: u64,
    pub w3: u64,
}

#[derive(Clone, Debug)]
struct TestVector {
    label: String,
    op: u32,
    bytes: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ObservedRow {
    rc: i64,
    words: [u64; 4],
    ctx_tail_clean: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct FailureRecord {
    pub code: String,
    pub message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub detail: Option<Value>,
}

fn bytes_to_hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(char::from(HEX[(b >> 4) as usize]));
        out.push(char::from(HEX[(b & 0x0f) as usize]));
    }
    out
}

/// Extract a Lean `def <def_name> : List UInt8 := [ 0x.., ... ]` literal byte array.
fn mask_range(out: &mut Vec<u8>, bytes: &[u8]) {
    for &b in bytes {
        out.push(if b == b'\n' { b'\n' } else { b' ' });
    }
}

fn is_ascii_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Replace Rust comments and string/char/raw-string literal bytes with spaces,
/// preserving byte length and newlines so byte offsets stay aligned with the
/// original source while marker searches cannot match inside non-code text.
fn mask_rust_noncode(src: &str) -> String {
    let b = src.as_bytes();
    let n = b.len();
    let mut out = Vec::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        if b[i] == b'/' && i + 1 < n && b[i + 1] == b'/' {
            let start = i;
            while i < n && b[i] != b'\n' {
                i += 1;
            }
            mask_range(&mut out, &b[start..i]);
            continue;
        }
        if b[i] == b'/' && i + 1 < n && b[i + 1] == b'*' {
            let start = i;
            i += 2;
            let mut depth = 1usize;
            while i < n && depth > 0 {
                if b[i] == b'/' && i + 1 < n && b[i + 1] == b'*' {
                    depth += 1;
                    i += 2;
                } else if b[i] == b'*' && i + 1 < n && b[i + 1] == b'/' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            mask_range(&mut out, &b[start..i]);
            continue;
        }
        let prev_ident = i > 0 && is_ascii_ident_byte(b[i - 1]);
        if !prev_ident {
            let mut quote_idx = None;
            let mut hashes = 0usize;
            let raw_prefix = if b[i] == b'r' {
                Some(i + 1)
            } else if b[i] == b'b' && i + 1 < n && b[i + 1] == b'r' {
                Some(i + 2)
            } else {
                None
            };
            if let Some(mut k) = raw_prefix {
                while k < n && b[k] == b'#' {
                    hashes += 1;
                    k += 1;
                }
                if k < n && b[k] == b'"' {
                    quote_idx = Some(k);
                }
            }
            if let Some(q) = quote_idx {
                let start = i;
                let mut k = q + 1;
                while k < n {
                    if b[k] == b'"' {
                        let mut matched = 0usize;
                        while matched < hashes
                            && k + 1 + matched < n
                            && b[k + 1 + matched] == b'#'
                        {
                            matched += 1;
                        }
                        if matched == hashes {
                            k += 1 + matched;
                            break;
                        }
                    }
                    k += 1;
                }
                mask_range(&mut out, &b[start..k]);
                i = k;
                continue;
            }
        }
        if b[i] == b'"' {
            let start = i;
            i += 1;
            while i < n {
                if b[i] == b'\\' {
                    i = (i + 2).min(n);
                } else if b[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            mask_range(&mut out, &b[start..i]);
            continue;
        }
        if b[i] == b'\'' && (i == 0 || !is_ascii_ident_byte(b[i - 1])) {
            let start = i;
            let mut k = i + 1;
            let mut matched = false;
            if k < n && b[k] == b'\\' {
                k += 1;
                let mut steps = 0usize;
                while k < n && b[k] != b'\n' && b[k] != b'\'' && steps < 12 {
                    k += 1;
                    steps += 1;
                }
                if k < n && b[k] == b'\'' {
                    k += 1;
                    matched = true;
                }
            } else if k < n && b[k] != b'\n' && b[k] != b'\'' {
                let len = src[k..].chars().next().map_or(0, char::len_utf8);
                if len > 0 && k + len < n && b[k + len] == b'\'' {
                    k += len + 1;
                    matched = true;
                }
            }
            if matched {
                mask_range(&mut out, &b[start..k]);
                i = k;
                continue;
            }
        }
        out.push(b[i]);
        i += 1;
    }
    String::from_utf8(out).unwrap_or_default()
}

fn skip_lean_block_comment(b: &[u8], mut i: usize) -> usize {
    let n = b.len();
    i += 2;
    let mut depth = 1usize;
    while i < n && depth > 0 {
        if b[i] == b'/' && i + 1 < n && b[i + 1] == b'-' {
            depth += 1;
            i += 2;
        } else if b[i] == b'-' && i + 1 < n && b[i + 1] == b'/' {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    i
}

fn skip_lean_string(b: &[u8], mut i: usize, interpolated: bool) -> usize {
    let n = b.len();
    // i points at opening quote
    i += 1;
    while i < n {
        if b[i] == b'\\' {
            i = (i + 2).min(n);
            continue;
        }
        if b[i] == b'"' {
            return i + 1;
        }
        if interpolated && b[i] == b'{' {
            i = skip_lean_expr(b, i + 1);
            continue;
        }
        i += 1;
    }
    n
}

fn skip_lean_expr(b: &[u8], mut i: usize) -> usize {
    let n = b.len();
    let mut depth = 1usize;
    while i < n && depth > 0 {
        match b[i] {
            b'{' => {
                depth += 1;
                i += 1;
            }
            b'}' => {
                depth -= 1;
                i += 1;
            }
            b'/' if i + 1 < n && b[i + 1] == b'-' => {
                i = skip_lean_block_comment(b, i);
            }
            b'-' if i + 1 < n && b[i + 1] == b'-' => {
                while i < n && b[i] != b'\n' {
                    i += 1;
                }
            }
            b'"' => {
                let interpolated =
                    i >= 2 && b[i - 1] == b'!' && is_ascii_ident_byte(b[i - 2]);
                i = skip_lean_string(b, i, interpolated);
            }
            _ => i += 1,
        }
    }
    i
}

/// Replace Lean comments, string/raw-string literals, character literals, and
/// guillemet identifiers with spaces while preserving byte length.
fn mask_lean_noncode(src: &str) -> String {
    let b = src.as_bytes();
    let n = b.len();
    let mut out = Vec::with_capacity(n);
    let mut i = 0usize;
    while i < n {
        if b[i] == b'/' && i + 1 < n && b[i + 1] == b'-' {
            let end = skip_lean_block_comment(b, i);
            mask_range(&mut out, &b[i..end]);
            i = end;
            continue;
        }
        if b[i] == b'-' && i + 1 < n && b[i + 1] == b'-' {
            let start = i;
            while i < n && b[i] != b'\n' {
                i += 1;
            }
            mask_range(&mut out, &b[start..i]);
            continue;
        }
        if b[i] == b'r' && (i == 0 || !is_ascii_ident_byte(b[i - 1])) {
            let mut k = i + 1;
            let mut hashes = 0usize;
            while k < n && b[k] == b'#' {
                hashes += 1;
                k += 1;
            }
            if k < n && b[k] == b'"' {
                let start = i;
                k += 1;
                while k < n {
                    if b[k] == b'"' {
                        let mut matched = 0usize;
                        while matched < hashes
                            && k + 1 + matched < n
                            && b[k + 1 + matched] == b'#'
                        {
                            matched += 1;
                        }
                        if matched == hashes {
                            k += 1 + matched;
                            break;
                        }
                    }
                    k += 1;
                }
                mask_range(&mut out, &b[start..k]);
                i = k;
                continue;
            }
        }
        if b[i] == 0xC2 && i + 1 < n && b[i + 1] == 0xAB {
            // Guillemet identifier `«...»`.
            let start = i;
            i += 2;
            while i + 1 < n {
                if b[i] == 0xC2 && b[i + 1] == 0xBB {
                    i += 2;
                    break;
                }
                i += 1;
            }
            mask_range(&mut out, &b[start..i]);
            continue;
        }
        if b[i] == b'"' {
            let interpolated =
                i >= 2 && b[i - 1] == b'!' && is_ascii_ident_byte(b[i - 2]);
            let end = skip_lean_string(b, i, interpolated);
            mask_range(&mut out, &b[i..end]);
            i = end;
            continue;
        }
        if b[i] == b'\'' && (i == 0 || !is_ascii_ident_byte(b[i - 1])) {
            let start = i;
            let mut k = i + 1;
            let mut matched = false;
            if k < n && b[k] == b'\\' {
                k += 1;
                let mut steps = 0usize;
                while k < n && b[k] != b'\n' && b[k] != b'\'' && steps < 12 {
                    k += 1;
                    steps += 1;
                }
                if k < n && b[k] == b'\'' {
                    k += 1;
                    matched = true;
                }
            } else if k < n && b[k] != b'\n' && b[k] != b'\'' {
                let len = src[k..].chars().next().map_or(0, char::len_utf8);
                if len > 0 && k + len < n && b[k + len] == b'\'' {
                    k += len + 1;
                    matched = true;
                }
            }
            if matched {
                mask_range(&mut out, &b[start..k]);
                i = k;
                continue;
            }
        }
        out.push(b[i]);
        i += 1;
    }
    String::from_utf8(out).unwrap_or_default()
}

pub fn extract_uint8_list(source: &str, def_name: &str) -> Result<Vec<u8>, String> {
    let masked = mask_lean_noncode(source);
    let marker = format!("def {def_name} : List UInt8 := [");
    let start = masked
        .find(&marker)
        .ok_or_else(|| format!("module is missing {marker}"))?;
    if masked.match_indices(&marker).count() != 1 {
        return Err(format!("module has duplicate {marker} declarations"));
    }
    let body_start = start + marker.len();
    let end_rel = masked[body_start..]
        .find(']')
        .ok_or_else(|| format!("unterminated {def_name} list"))?;
    let body = &masked[body_start..body_start + end_rel];
    let mut out = Vec::new();
    let bytes = body.as_bytes();
    let mut i = 0usize;
    while i + 2 < bytes.len() {
        if bytes[i] == b'0' && bytes[i + 1] == b'x' {
            let mut j = i + 2;
            while j < bytes.len() && j < i + 4 && bytes[j].is_ascii_hexdigit() {
                j += 1;
            }
            if j > i + 2 {
                let hex_str = &body[i + 2..j];
                let val = u8::from_str_radix(hex_str, 16)
                    .map_err(|e| format!("invalid hex token 0x{hex_str}: {e}"))?;
                out.push(val);
                i = j;
                continue;
            }
        }
        i += 1;
    }
    if out.is_empty() {
        return Err(format!("{def_name} list has no byte tokens"));
    }
    Ok(out)
}

/// Extract `def <def_name> : ParserProofDepth := .<ident>`.
pub fn extract_depth(source: &str, def_name: &str) -> Result<String, String> {
    let masked = mask_lean_noncode(source);
    let marker = format!("def {def_name} : ParserProofDepth := .");
    let start = masked
        .find(&marker)
        .ok_or_else(|| format!("module is missing {def_name}"))?;
    if masked.match_indices(&marker).count() != 1 {
        return Err(format!("module has duplicate {def_name} declarations"));
    }
    let rest = &masked[start + marker.len()..];
    let ident: String = rest
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    if ident.is_empty() {
        return Err(format!("module is missing {def_name}"));
    }
    Ok(ident)
}

// ---------------------------------------------------------------------------
// Specification oracle (transcription of NobleParseFastByteProof.lean)
// ---------------------------------------------------------------------------

fn get_d(a: &[u8], i: usize) -> u8 {
    a.get(i).copied().unwrap_or(0)
}

fn lower_b(b: u8) -> u8 {
    if b.is_ascii_uppercase() {
        b + 32
    } else {
        b
    }
}

const HTTP_VER: &[u8] = b"HTTP/1.1";
const HTTP_CL: &[u8] = b"content-length";
const HTTP_TE: &[u8] = b"transfer-encoding";

fn match_exact(bs: &[u8], start: usize, target: &[u8]) -> bool {
    for (k, &t) in target.iter().enumerate() {
        if get_d(bs, start + k) != t {
            return false;
        }
    }
    true
}

fn match_ci(bs: &[u8], start: usize, target: &[u8]) -> bool {
    for (k, &t) in target.iter().enumerate() {
        if lower_b(get_d(bs, start + k)) != t {
            return false;
        }
    }
    true
}

#[derive(Clone, Copy)]
struct Http1State {
    err: i64,
    done: bool,
    line_idx: usize,
    line_start: usize,
    cl_count: u64,
    te_count: u64,
    body_off: u64,
    expect_lf: bool,
    req_sp_count: usize,
    sp1_off: usize,
    sp2_off: usize,
    seen_colon: bool,
    colon_off: usize,
}

fn http1_step(bs: &[u8], st0: Http1State, i: usize) -> Http1State {
    if st0.err != 0 || st0.done {
        return st0;
    }
    let mut st = st0;
    let b = get_d(bs, i);
    let is_tab = b == 9;
    let is_lf = b == 10;
    let is_cr = b == 13;
    let bad_ctrl = (b < 32 && !(is_tab || is_lf || is_cr)) || b == 127;
    if bad_ctrl {
        st.err = -3;
        return st;
    }
    if st.expect_lf {
        if is_lf {
            let cr_off = i - 1;
            let content_len = cr_off.saturating_sub(st.line_start);
            if st.line_idx == 0 {
                if st.req_sp_count == 2 {
                    let method_len = st.sp1_off.saturating_sub(st.line_start);
                    let target_start = st.sp1_off + 1;
                    let target_len = st.sp2_off.saturating_sub(target_start);
                    let ver_start = st.sp2_off + 1;
                    let ver_len = cr_off.saturating_sub(ver_start);
                    let ok = (1..=usize::MAX).contains(&method_len)
                        && (1..=1024).contains(&target_len)
                        && ver_len == 8
                        && match_exact(bs, ver_start, HTTP_VER);
                    if !ok {
                        st.err = -5;
                    }
                } else {
                    st.err = -5;
                }
            } else if content_len == 0 {
                st.done = true;
                st.body_off = (i + 1) as u64;
            } else if st.seen_colon && st.colon_off > st.line_start {
                let pre = get_d(bs, st.colon_off - 1);
                if pre == 32 || pre == 9 {
                    st.err = -4;
                } else {
                    let name_len = st.colon_off - st.line_start;
                    if name_len == 14 && match_ci(bs, st.line_start, HTTP_CL) {
                        st.cl_count += 1;
                    }
                    if name_len == 17 && match_ci(bs, st.line_start, HTTP_TE) {
                        st.te_count += 1;
                    }
                }
            } else {
                st.err = -5;
            }
            st.expect_lf = false;
            st.line_idx += 1;
            st.line_start = i + 1;
            st.seen_colon = false;
            st.colon_off = 0;
            return st;
        }
        st.err = -2;
        return st;
    }
    if is_cr {
        st.expect_lf = true;
        return st;
    }
    if is_lf {
        st.err = -2;
        return st;
    }
    if st.line_idx == 0 {
        if b == 32 {
            let cnt = st.req_sp_count + 1;
            st.req_sp_count = cnt;
            if cnt == 1 {
                st.sp1_off = i;
            } else if cnt == 2 {
                st.sp2_off = i;
            }
        }
        return st;
    }
    if i == st.line_start && (b == 32 || is_tab) {
        st.err = -4;
        return st;
    }
    if !st.seen_colon && b == 58 {
        st.seen_colon = true;
        st.colon_off = i;
    }
    st
}

/// Pure HTTP/1.1 request parser specification matching `NobleParseFastByteProof.lean`.
pub fn http1_outputs(op: u32, bs: &[u8]) -> Option<SpecOutput> {
    if op != 1 || bs.is_empty() || bs.len() > 4096 {
        return None;
    }
    let mut st = Http1State {
        err: 0,
        done: false,
        line_idx: 0,
        line_start: 0,
        cl_count: 0,
        te_count: 0,
        body_off: 0,
        expect_lf: false,
        req_sp_count: 0,
        sp1_off: 0,
        sp2_off: 0,
        seen_colon: false,
        colon_off: 0,
    };
    for i in 0..bs.len() {
        st = http1_step(bs, st, i);
    }
    let rc = if st.err != 0 {
        st.err
    } else if !st.done {
        if st.expect_lf { -2 } else { -8 }
    } else if st.cl_count > 1 {
        -6
    } else if st.cl_count >= 1 && st.te_count >= 1 {
        -7
    } else {
        0
    };
    Some(SpecOutput {
        rc,
        w1: st.cl_count,
        w2: st.te_count,
        w3: st.body_off,
    })
}

#[derive(Clone, Copy)]
struct DnsNameState {
    err: i64,
    cur: usize,
    name_len: usize,
    jumped: bool,
    wire_end: usize,
    done: bool,
}

fn dns_name_step(pkt: &[u8], st0: DnsNameState) -> DnsNameState {
    if st0.err != 0 || st0.done {
        return st0;
    }
    let mut st = st0;
    if st.cur >= pkt.len() {
        st.err = -2;
        return st;
    }
    let tag = get_d(pkt, st.cur);
    if tag == 0 {
        let nl = st.name_len + 1;
        if nl > 255 {
            st.err = -5;
            return st;
        }
        st.name_len = nl;
        if !st.jumped {
            st.wire_end = st.cur + 1;
        }
        st.done = true;
        return st;
    }
    if (tag & 0xc0) == 0xc0 {
        if st.cur + 1 >= pkt.len() {
            st.err = -2;
            return st;
        }
        let lo = get_d(pkt, st.cur + 1) as usize;
        let ptr = (((tag & 0x3f) as usize) << 8) | lo;
        if 12 <= ptr && ptr < st.cur {
            if !st.jumped {
                st.wire_end = st.cur + 2;
            }
            st.cur = ptr;
            st.jumped = true;
            return st;
        }
        st.err = -3;
        return st;
    }
    if (tag & 0xc0) == 0 {
        let adv = (tag as usize) + 1;
        let next_cur = st.cur + adv;
        if next_cur > pkt.len() {
            st.err = -2;
            return st;
        }
        let nl = st.name_len + adv;
        if nl > 255 {
            st.err = -5;
            return st;
        }
        st.cur = next_cur;
        st.name_len = nl;
        return st;
    }
    st.err = -4;
    st
}

fn dns_decode_name(pkt: &[u8], start: usize) -> (i64, usize) {
    let mut st = DnsNameState {
        err: 0,
        cur: start,
        name_len: 0,
        jumped: false,
        wire_end: start,
        done: false,
    };
    for _ in 0..64 {
        st = dns_name_step(pkt, st);
    }
    if st.err != 0 {
        (st.err, st.wire_end)
    } else if !st.done {
        (-3, st.wire_end)
    } else {
        (0, st.wire_end)
    }
}

fn dns_parse_records_end(pkt: &[u8], qd: usize, total_recs: usize) -> (i64, usize) {
    let mut rem = total_recs;
    let mut rec_idx = 0usize;
    let mut off = 12usize;
    while rem > 0 {
        let (n_err, next_off) = dns_decode_name(pkt, off);
        if n_err != 0 {
            return (n_err, off);
        }
        if rec_idx < qd {
            if next_off + 4 > pkt.len() {
                return (-2, next_off);
            }
            off = next_off + 4;
        } else {
            if next_off + 10 > pkt.len() {
                return (-2, next_off);
            }
            let rd_len = ((get_d(pkt, next_off + 8) as usize) << 8)
                | (get_d(pkt, next_off + 9) as usize);
            if next_off + 10 + rd_len > pkt.len() {
                return (-2, next_off);
            }
            off = next_off + 10 + rd_len;
        }
        rem -= 1;
        rec_idx += 1;
    }
    (0, off)
}

/// Pure DNS wire parser specification matching `NobleParseFastByteProof.lean`.
pub fn dns_outputs(op: u32, pkt: &[u8]) -> Option<SpecOutput> {
    if op != 1 || pkt.len() < 12 || pkt.len() > 512 {
        return None;
    }
    let qd = ((get_d(pkt, 4) as usize) << 8) | (get_d(pkt, 5) as usize);
    let an = ((get_d(pkt, 6) as usize) << 8) | (get_d(pkt, 7) as usize);
    let ns = ((get_d(pkt, 8) as usize) << 8) | (get_d(pkt, 9) as usize);
    let ar = ((get_d(pkt, 10) as usize) << 8) | (get_d(pkt, 11) as usize);
    let total_rrs = an + ns + ar;
    let total_recs = qd + total_rrs;
    if total_recs > 128 {
        return Some(SpecOutput {
            rc: -2,
            w1: qd as u64,
            w2: total_rrs as u64,
            w3: 12,
        });
    }
    let (rc, off) = dns_parse_records_end(pkt, qd, total_recs);
    Some(SpecOutput {
        rc,
        w1: qd as u64,
        w2: total_rrs as u64,
        w3: off as u64,
    })
}

// ---------------------------------------------------------------------------
// Deterministic corpus generation (bit-for-bit identical mulberry32)
// ---------------------------------------------------------------------------

struct Mulberry32 {
    a: u32,
}

impl Mulberry32 {
    fn new(seed: u32) -> Self {
        Self { a: seed }
    }

    fn next_f64(&mut self) -> f64 {
        self.a = self.a.wrapping_add(0x6d2b_79f5);
        let mut t = (self.a ^ (self.a >> 15)).wrapping_mul(1 | self.a);
        t = t.wrapping_add((t ^ (t >> 7)).wrapping_mul(61 | t)) ^ t;
        let u = t ^ (t >> 14);
        (u as f64) / 4_294_967_296.0
    }

    fn ri(&mut self, n: usize) -> usize {
        (self.next_f64() * (n as f64)).floor() as usize
    }

    fn pick<'a, T>(&mut self, arr: &'a [T]) -> &'a T {
        let idx = self.ri(arr.len());
        &arr[idx]
    }
}

fn kat_expected_http1() -> BTreeMap<&'static str, Option<SpecOutput>> {
    BTreeMap::from([
        ("http1/ok/get", Some(SpecOutput { rc: 0, w1: 0, w2: 0, w3: 47 })),
        ("http1/ok/post-cl", Some(SpecOutput { rc: 0, w1: 1, w2: 0, w3: 50 })),
        ("http1/ok/no-headers", Some(SpecOutput { rc: 0, w1: 0, w2: 0, w3: 18 })),
        ("http1/reject/cl-te", Some(SpecOutput { rc: -7, w1: 1, w2: 1, w3: 66 })),
        ("http1/reject/dup-cl", Some(SpecOutput { rc: -6, w1: 2, w2: 0, w3: 57 })),
        ("http1/reject/bare-lf", Some(SpecOutput { rc: -2, w1: 0, w2: 0, w3: 0 })),
        ("http1/reject/bare-cr", Some(SpecOutput { rc: -2, w1: 0, w2: 0, w3: 0 })),
        ("http1/reject/nul", Some(SpecOutput { rc: -3, w1: 0, w2: 0, w3: 0 })),
        ("http1/reject/obs-fold", Some(SpecOutput { rc: -4, w1: 0, w2: 0, w3: 0 })),
        ("http1/ok/target-1024", Some(SpecOutput { rc: 0, w1: 0, w2: 0, w3: 1041 })),
        ("http1/reject/oversized-target", Some(SpecOutput { rc: -5, w1: 0, w2: 0, w3: 0 })),
        ("http1/reject/unterminated", Some(SpecOutput { rc: -8, w1: 0, w2: 0, w3: 0 })),
        ("http1/reject/bad-version", Some(SpecOutput { rc: -5, w1: 0, w2: 0, w3: 0 })),
        ("http1/reject/pre-colon-space", Some(SpecOutput { rc: -4, w1: 0, w2: 0, w3: 0 })),
        ("http1/reject/lower-te-cl", Some(SpecOutput { rc: -7, w1: 1, w2: 1, w3: 66 })),
        ("http1/reject/max-length-unterminated", Some(SpecOutput { rc: -8, w1: 0, w2: 0, w3: 0 })),
        ("http1/no-outputs/oversized-length", None),
        ("http1/no-outputs/empty", None),
        ("http1/no-outputs/wrong-op", None),
    ])
}

fn kat_expected_dns() -> BTreeMap<&'static str, Option<SpecOutput>> {
    BTreeMap::from([
        ("dns/ok/a-query", Some(SpecOutput { rc: 0, w1: 1, w2: 0, w3: 29 })),
        ("dns/ok/compressed-response", Some(SpecOutput { rc: 0, w1: 1, w2: 1, w3: 35 })),
        ("dns/ok/header-only", Some(SpecOutput { rc: 0, w1: 0, w2: 0, w3: 12 })),
        ("dns/ok/max-length", Some(SpecOutput { rc: 0, w1: 0, w2: 0, w3: 12 })),
        ("dns/no-outputs/oversized-length", None),
        ("dns/reject/self-loop", Some(SpecOutput { rc: -3, w1: 1, w2: 0, w3: 12 })),
        ("dns/reject/forward-pointer", Some(SpecOutput { rc: -3, w1: 1, w2: 0, w3: 12 })),
        ("dns/reject/label-gt-63", Some(SpecOutput { rc: -4, w1: 1, w2: 0, w3: 12 })),
        ("dns/reject/name-gt-255", Some(SpecOutput { rc: -5, w1: 1, w2: 0, w3: 12 })),
        ("dns/reject/truncated-rr", Some(SpecOutput { rc: -2, w1: 1, w2: 1, w3: 21 })),
        ("dns/reject/header-pointer", Some(SpecOutput { rc: -3, w1: 1, w2: 0, w3: 12 })),
        ("dns/reject/truncated-label", Some(SpecOutput { rc: -2, w1: 1, w2: 0, w3: 12 })),
        ("dns/reject/truncated-pointer", Some(SpecOutput { rc: -2, w1: 1, w2: 0, w3: 12 })),
        ("dns/no-outputs/short-header", None),
        ("dns/reject/records-129", Some(SpecOutput { rc: -2, w1: 129, w2: 0, w3: 12 })),
        ("dns/reject/records-138", Some(SpecOutput { rc: -2, w1: 129, w2: 9, w3: 12 })),
        ("dns/ok/name-255", Some(SpecOutput { rc: 0, w1: 1, w2: 0, w3: 271 })),
        ("dns/reject/name-256", Some(SpecOutput { rc: -5, w1: 1, w2: 0, w3: 12 })),
        ("dns/ok/fuel-63", Some(SpecOutput { rc: 0, w1: 1, w2: 0, w3: 143 })),
        ("dns/reject/fuel-64", Some(SpecOutput { rc: -3, w1: 1, w2: 0, w3: 12 })),
        ("dns/no-outputs/wrong-op", None),
    ])
}

fn kat_vectors() -> (Vec<TestVector>, Vec<TestVector>) {
    let mut nul_req = b"GET / HTTP/1.1\r\nX-A: ".to_vec();
    nul_req.push(0);
    nul_req.extend_from_slice(b"\r\n\r\n");

    let mut target_1024 = b"GET /".to_vec();
    target_1024.extend(std::iter::repeat_n(97u8, 1023));
    target_1024.extend_from_slice(b" HTTP/1.1\r\n\r\n");

    let mut target_1026 = b"GET /".to_vec();
    target_1026.extend(std::iter::repeat_n(97u8, 1025));
    target_1026.extend_from_slice(b" HTTP/1.1\r\n\r\n");

    let http = vec![
        TestVector { label: "http1/ok/get".to_string(), op: 1, bytes: b"GET /index.html HTTP/1.1\r\nHost: example.com\r\n\r\n".to_vec() },
        TestVector { label: "http1/ok/post-cl".to_string(), op: 1, bytes: b"POST /api HTTP/1.1\r\nHost: a\r\nContent-Length: 5\r\n\r\nhello".to_vec() },
        TestVector { label: "http1/ok/no-headers".to_string(), op: 1, bytes: b"GET / HTTP/1.1\r\n\r\n".to_vec() },
        TestVector { label: "http1/reject/cl-te".to_string(), op: 1, bytes: b"POST / HTTP/1.1\r\nContent-Length: 4\r\nTransfer-Encoding: chunked\r\n\r\n".to_vec() },
        TestVector { label: "http1/reject/dup-cl".to_string(), op: 1, bytes: b"POST / HTTP/1.1\r\nContent-Length: 4\r\ncontent-length: 8\r\n\r\n".to_vec() },
        TestVector { label: "http1/reject/bare-lf".to_string(), op: 1, bytes: b"GET / HTTP/1.1\nHost: a\r\n\r\n".to_vec() },
        TestVector { label: "http1/reject/bare-cr".to_string(), op: 1, bytes: b"GET / HTTP/1.1\rHost: a\r\n\r\n".to_vec() },
        TestVector { label: "http1/reject/nul".to_string(), op: 1, bytes: nul_req },
        TestVector { label: "http1/reject/obs-fold".to_string(), op: 1, bytes: b"GET / HTTP/1.1\r\nHost: a\r\n continued\r\n\r\n".to_vec() },
        TestVector { label: "http1/ok/target-1024".to_string(), op: 1, bytes: target_1024 },
        TestVector { label: "http1/reject/oversized-target".to_string(), op: 1, bytes: target_1026 },
        TestVector { label: "http1/reject/unterminated".to_string(), op: 1, bytes: b"GET / HTTP/1.1\r\nHost: a\r\n".to_vec() },
        TestVector { label: "http1/reject/bad-version".to_string(), op: 1, bytes: b"GET / HTTP/1.0\r\n\r\n".to_vec() },
        TestVector { label: "http1/reject/pre-colon-space".to_string(), op: 1, bytes: b"GET / HTTP/1.1\r\nHost : a\r\n\r\n".to_vec() },
        TestVector { label: "http1/reject/lower-te-cl".to_string(), op: 1, bytes: b"POST / HTTP/1.1\r\nContent-Length: 4\r\ntransfer-encoding: chunked\r\n\r\n".to_vec() },
        TestVector { label: "http1/reject/max-length-unterminated".to_string(), op: 1, bytes: vec![65u8; 4096] },
        TestVector { label: "http1/no-outputs/oversized-length".to_string(), op: 1, bytes: vec![65u8; 4097] },
        TestVector { label: "http1/no-outputs/empty".to_string(), op: 1, bytes: Vec::new() },
        TestVector { label: "http1/no-outputs/wrong-op".to_string(), op: 2, bytes: b"GET / HTTP/1.1\r\n\r\n".to_vec() },
    ];

    let dns_header_only = vec![0x12, 0x34, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let mut dns_max_len = dns_header_only.clone();
    dns_max_len.extend(std::iter::repeat_n(0u8, 500));

    let mut dns_name_gt_255 = vec![0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0];
    for _ in 0..5 {
        dns_name_gt_255.push(60);
        dns_name_gt_255.extend(std::iter::repeat_n(97u8, 60));
    }
    dns_name_gt_255.extend_from_slice(&[0, 0, 1, 0, 1]);

    let mut dns_name_255 = vec![0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0];
    dns_name_255.push(61);
    dns_name_255.extend(std::iter::repeat_n(97u8, 61));
    for _ in 0..3 {
        dns_name_255.push(63);
        dns_name_255.extend(std::iter::repeat_n(97u8, 63));
    }
    dns_name_255.extend_from_slice(&[0, 0, 1, 0, 1]);

    let mut dns_name_256 = vec![0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0];
    dns_name_256.push(62);
    dns_name_256.extend(std::iter::repeat_n(97u8, 62));
    for _ in 0..3 {
        dns_name_256.push(63);
        dns_name_256.extend(std::iter::repeat_n(97u8, 63));
    }
    dns_name_256.extend_from_slice(&[0, 0, 1, 0, 1]);

    let mut dns_fuel_63 = vec![0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0];
    for _ in 0..63 {
        dns_fuel_63.extend_from_slice(&[1, 97]);
    }
    dns_fuel_63.extend_from_slice(&[0, 0, 1, 0, 1]);

    let mut dns_fuel_64 = vec![0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0];
    for _ in 0..64 {
        dns_fuel_64.extend_from_slice(&[1, 97]);
    }
    dns_fuel_64.extend_from_slice(&[0, 0, 1, 0, 1]);

    let dns = vec![
        TestVector { label: "dns/ok/a-query".to_string(), op: 1, bytes: vec![0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 7, 0x65, 0x78, 0x61, 0x6d, 0x70, 0x6c, 0x65, 3, 0x63, 0x6f, 0x6d, 0, 0, 1, 0, 1] },
        TestVector { label: "dns/ok/compressed-response".to_string(), op: 1, bytes: vec![0x12, 0x34, 0x81, 0x80, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0x61, 0, 0, 1, 0, 1, 0xc0, 0x0c, 0, 1, 0, 1, 0, 0, 0, 0x3c, 0, 4, 1, 2, 3, 4] },
        TestVector { label: "dns/ok/header-only".to_string(), op: 1, bytes: dns_header_only.clone() },
        TestVector { label: "dns/ok/max-length".to_string(), op: 1, bytes: dns_max_len },
        TestVector { label: "dns/no-outputs/oversized-length".to_string(), op: 1, bytes: vec![0u8; 513] },
        TestVector { label: "dns/reject/self-loop".to_string(), op: 1, bytes: vec![0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0xc0, 0x0c, 0, 1, 0, 1] },
        TestVector { label: "dns/reject/forward-pointer".to_string(), op: 1, bytes: vec![0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0xc0, 0x0e, 1, 0x61, 0, 0, 1, 0, 1] },
        TestVector { label: "dns/reject/label-gt-63".to_string(), op: 1, bytes: vec![0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0x40, 0x61, 0, 0, 1, 0, 1] },
        TestVector { label: "dns/reject/name-gt-255".to_string(), op: 1, bytes: dns_name_gt_255 },
        TestVector { label: "dns/reject/header-pointer".to_string(), op: 1, bytes: vec![0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0xc0, 0x00, 0, 1, 0, 1] },
        TestVector { label: "dns/reject/truncated-label".to_string(), op: 1, bytes: vec![0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 5, 0x61, 0x62] },
        TestVector { label: "dns/reject/truncated-pointer".to_string(), op: 1, bytes: vec![0x12, 0x34, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0xc0] },
        TestVector { label: "dns/reject/truncated-rr".to_string(), op: 1, bytes: vec![0x12, 0x34, 0x81, 0x80, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0x61, 0, 0, 1, 0, 1, 0xc0, 0x0c, 0, 1, 0, 1, 0, 0, 0, 0x3c, 0, 8, 1, 2] },
        TestVector { label: "dns/no-outputs/short-header".to_string(), op: 1, bytes: vec![1, 2, 3, 4] },
        TestVector { label: "dns/reject/records-129".to_string(), op: 1, bytes: vec![0x12, 0x34, 1, 0, 0, 0x81, 0, 0, 0, 0, 0, 0] },
        TestVector { label: "dns/reject/records-138".to_string(), op: 1, bytes: vec![0x12, 0x34, 1, 0, 0, 0x81, 0, 2, 0, 3, 0, 4] },
        TestVector { label: "dns/ok/name-255".to_string(), op: 1, bytes: dns_name_255 },
        TestVector { label: "dns/reject/name-256".to_string(), op: 1, bytes: dns_name_256 },
        TestVector { label: "dns/ok/fuel-63".to_string(), op: 1, bytes: dns_fuel_63 },
        TestVector { label: "dns/reject/fuel-64".to_string(), op: 1, bytes: dns_fuel_64 },
        TestVector { label: "dns/no-outputs/wrong-op".to_string(), op: 0, bytes: dns_header_only },
    ];

    (http, dns)
}

fn generated_vectors(count: usize, seed: u32) -> (Vec<TestVector>, Vec<TestVector>) {
    let mut rnd = Mulberry32::new(seed);
    let mut http = Vec::new();
    let mut dns = Vec::new();

    let methods = ["GET", "POST", "PUT", "DELETE", "HEAD", "OPTIONS", "", "A", "G ET", "GE\tT"];
    let slash_1024 = "/".repeat(1024);
    let slash_1025 = "/".repeat(1025);
    let targets = [
        "/",
        "/a",
        "/index.html",
        "/a/b?c=d",
        "*",
        "",
        slash_1024.as_str(),
        slash_1025.as_str(),
    ];
    let versions = ["HTTP/1.1", "HTTP/1.0", "HTTP/1.2", "http/1.1", "HTTP/1.11", "HTTP/1.", "HTTPS/1.1"];
    let header_names = [
        "Host",
        "Content-Length",
        "content-length",
        "CONTENT-LENGTH",
        "Transfer-Encoding",
        "transfer-encoding",
        "X-A",
        "X",
        "X Y",
        "X\tY",
    ];
    let x_30 = "x".repeat(30);
    let header_values = ["a", "", "5", "chunked", "a:b", "a\rb", "a\tb", x_30.as_str()];
    let be16 = |n: usize| [((n >> 8) & 255) as u8, (n & 255) as u8];

    let gen_name = |rnd: &mut Mulberry32, cur: usize| -> Vec<u8> {
        let mode = rnd.ri(10);
        if mode < 6 || cur <= 12 {
            let mut labels = Vec::new();
            let lcount = rnd.ri(6);
            let mut total = 0usize;
            for _ in 0..lcount {
                let m = rnd.ri(12);
                let len = if m == 0 {
                    63
                } else if m == 1 {
                    64 + rnd.ri(64)
                } else {
                    1 + rnd.ri(63)
                };
                if total + len + 1 > 320 {
                    break;
                }
                labels.push(len as u8);
                for _ in 0..len {
                    labels.push((97 + rnd.ri(26)) as u8);
                }
                total += len + 1;
            }
            labels.push(0);
            labels
        } else {
            let span = (cur.saturating_sub(12)).max(1);
            let ptr = 12 + rnd.ri(span);
            vec![(0xc0 | ((ptr >> 8) & 0x3f)) as u8, (ptr & 255) as u8]
        }
    };

    let tails = ["body", "\r", "\n", "x\r\n"];
    let inj_bytes: [u8; 8] = [0, 10, 13, 127, 255, 58, 32, 9];

    for t in 0..count {
        let mut packet = Vec::new();
        packet.extend_from_slice(rnd.pick(&methods).as_bytes());
        packet.push(32);
        packet.extend_from_slice(rnd.pick(&targets).as_bytes());
        packet.push(32);
        packet.extend_from_slice(rnd.pick(&versions).as_bytes());
        packet.extend_from_slice(&[13, 10]);

        let header_count = rnd.ri(5);
        for _ in 0..header_count {
            let name = *rnd.pick(&header_names);
            let value = *rnd.pick(&header_values);
            let shape = rnd.ri(8);
            let sep = if shape == 0 { " : " } else { ": " };
            let prefix = if shape == 2 { " " } else { "" };
            packet.extend_from_slice(prefix.as_bytes());
            packet.extend_from_slice(name.as_bytes());
            packet.extend_from_slice(sep.as_bytes());
            packet.extend_from_slice(value.as_bytes());
            packet.extend_from_slice(b"\r\n");
        }
        packet.extend_from_slice(&[13, 10]);

        if rnd.ri(5) == 0 {
            packet.extend_from_slice(rnd.pick(&tails).as_bytes());
        }
        if rnd.ri(5) == 1 {
            let cut = rnd.ri(packet.len() + 1);
            packet.truncate(cut);
        }
        let injections = rnd.ri(3);
        for _ in 0..injections {
            let pos = rnd.ri(packet.len() + 1);
            let b = *rnd.pick(&inj_bytes);
            packet.insert(pos, b);
        }
        if packet.len() > 4096 {
            packet.truncate(4096);
        }
        http.push(TestVector {
            label: format!("generated/http#{t}"),
            op: 1,
            bytes: packet,
        });

        let qd = rnd.ri(5);
        let an = rnd.ri(4);
        let ns = rnd.ri(3);
        let ar = rnd.ri(3);
        let mut body = Vec::new();
        let mut cur = 12usize;
        let total_records = (qd + an + ns + ar).min(40);
        for idx in 0..total_records {
            let name = gen_name(&mut rnd, cur);
            cur += name.len();
            body.extend_from_slice(&name);
            if idx < qd {
                body.extend_from_slice(&[0, 1, 0, 1]);
                cur += 4;
            } else {
                let rd = if rnd.ri(20) == 0 { rnd.ri(300) } else { rnd.ri(8) };
                body.extend_from_slice(&[0, 1, 0, 1, 0, 0, 0, 0x3c]);
                body.extend_from_slice(&be16(rd));
                cur += 10;
                let actual = if rnd.ri(8) == 0 { rd } else { rnd.ri(rd + 1) };
                for _ in 0..actual {
                    body.push(rnd.ri(256) as u8);
                }
                cur += actual;
            }
            if cur > 520 {
                break;
            }
        }
        let mut dns_packet = vec![0x12, 0x34, 1, 0];
        dns_packet.extend_from_slice(&be16(qd));
        dns_packet.extend_from_slice(&be16(an));
        dns_packet.extend_from_slice(&be16(ns));
        dns_packet.extend_from_slice(&be16(ar));
        dns_packet.extend_from_slice(&body);
        if rnd.ri(6) == 0 {
            let extra = rnd.ri(8);
            for _ in 0..extra {
                dns_packet.push(rnd.ri(256) as u8);
            }
        }
        if rnd.ri(6) == 0 && dns_packet.len() > 12 {
            let cut = 12 + rnd.ri(dns_packet.len() - 11);
            dns_packet.truncate(cut);
        }
        if dns_packet.len() > 512 {
            dns_packet.truncate(512);
        }
        dns.push(TestVector {
            label: format!("generated/dns#{t}"),
            op: 1,
            bytes: dns_packet,
        });
    }

    let http_alphabet: [u8; 16] = [13, 10, 32, 0, 9, 58, 47, 46, 49, 65, 90, 97, 122, 127, 128, 255];
    let dns_alphabet: [u8; 13] = [0, 1, 2, 3, 0xc0, 0x0c, 0x3f, 0x40, 0x80, 0xbf, 0x41, 0x61, 0xff];
    let raw_count = (count / 2).max(500);
    for t in 0..raw_count {
        let n = rnd.ri(160);
        let mut hbytes = Vec::with_capacity(n);
        for _ in 0..n {
            let b = if rnd.ri(3) == 0 {
                rnd.ri(256) as u8
            } else {
                *rnd.pick(&http_alphabet)
            };
            hbytes.push(b);
        }
        http.push(TestVector {
            label: format!("generated/http-random#{t}"),
            op: 1,
            bytes: hbytes,
        });

        let dn = 12 + rnd.ri(100);
        let mut dbytes = Vec::with_capacity(dn);
        for _ in 0..dn {
            let b = if rnd.ri(3) == 0 {
                rnd.ri(256) as u8
            } else {
                *rnd.pick(&dns_alphabet)
            };
            dbytes.push(b);
        }
        dns.push(TestVector {
            label: format!("generated/dns-random#{t}"),
            op: 1,
            bytes: dbytes,
        });
    }

    (http, dns)
}

#[derive(Clone, Copy, Debug, Serialize)]
struct OutcomeStats {
    divergences: usize,
    accepted: usize,
    rejected: usize,
    #[serde(rename = "noOutputs")]
    no_outputs: usize,
    #[serde(rename = "tailDependent")]
    tail_dependent: usize,
}

fn compare_rows(
    label: &str,
    vectors: &[TestVector],
    observed: &[ObservedRow],
    parser: fn(u32, &[u8]) -> Option<SpecOutput>,
    failures: &mut Vec<FailureRecord>,
) -> OutcomeStats {
    let mut divergences = Vec::new();
    let mut accepted = 0usize;
    let mut rejected = 0usize;
    let mut no_outputs = 0usize;

    for (i, v) in vectors.iter().enumerate() {
        let spec = parser(v.op, &v.bytes);
        let obs = observed[i];
        let ok = match spec {
            None => {
                no_outputs += 1;
                obs.ctx_tail_clean && obs.words.iter().all(|&w| w == CTX_CANARY)
            }
            Some(sp) => {
                if sp.rc == 0 {
                    accepted += 1;
                } else if sp.rc < 0 {
                    rejected += 1;
                }
                obs.ctx_tail_clean
                    && obs.rc == sp.rc
                    && obs.words[0] == (sp.rc as u64)
                    && obs.words[1] == sp.w1
                    && obs.words[2] == sp.w2
                    && obs.words[3] == sp.w3
            }
        };
        if !ok {
            let spec_val = match spec {
                None => Value::String("no-outputs (ctx must be untouched)".to_string()),
                Some(sp) => json!({ "rc": sp.rc, "w1": sp.w1, "w2": sp.w2, "w3": sp.w3 }),
            };
            divergences.push(json!({
                "label": v.label,
                "index": i,
                "op": v.op,
                "len": v.bytes.len(),
                "bytes_hex": bytes_to_hex(&v.bytes),
                "observed": {
                    "rc": obs.rc,
                    "ctx": obs.words.iter().map(ToString::to_string).collect::<Vec<_>>(),
                },
                "spec": spec_val,
            }));
        }
    }

    if !divergences.is_empty() {
        failures.push(FailureRecord {
            code: "E_FULL_PARSER_SPEC_DIVERGENCE".to_string(),
            message: format!(
                "{label}: {}/{} executed vectors diverge from the pure specification",
                divergences.len(),
                vectors.len()
            ),
            detail: Some(Value::Array(divergences.iter().take(8).cloned().collect())),
        });
    }

    OutcomeStats {
        divergences: divergences.len(),
        accepted,
        rejected,
        no_outputs,
        tail_dependent: 0,
    }
}

fn resolve_noble_lower(explicit: Option<PathBuf>, repo_root: &Path) -> Result<PathBuf, String> {
    if let Some(p) = explicit {
        if p.is_file() {
            return Ok(p);
        }
        return Err(format!("explicit --noble-lower binary not found: {}", p.display()));
    }
    if let Ok(env_bin) = std::env::var("NOBLE_LOWER") {
        if !env_bin.is_empty() {
            let p = PathBuf::from(env_bin);
            if p.is_file() {
                return Ok(p);
            }
            return Err(format!("NOBLE_LOWER binary not found: {}", p.display()));
        }
    }
    let mut candidates = Vec::new();
    if let Ok(exe) = std::env::current_exe() {
        if let Some(dir) = exe.parent() {
            candidates.push(dir.join("noble-lower"));
        }
    }
    candidates.push(repo_root.join("target/release/noble-lower"));
    if let Ok(target_dir) = std::env::var("CARGO_TARGET_DIR") {
        if !target_dir.is_empty() {
            candidates.push(PathBuf::from(&target_dir).join("release/noble-lower"));
            candidates.push(PathBuf::from(&target_dir).join("debug/noble-lower"));
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        if !home.is_empty() {
            candidates.push(PathBuf::from(home).join(".cargo-target/release/noble-lower"));
        }
    }
    candidates.push(repo_root.join("target/debug/noble-lower"));

    for c in candidates {
        if c.is_file() {
            return Ok(c);
        }
    }
    if let Ok(out) = Command::new("which").arg("noble-lower").output() {
        if out.status.success() {
            let trimmed = String::from_utf8_lossy(&out.stdout).trim().to_string();
            if !trimmed.is_empty() {
                return Ok(PathBuf::from(trimmed));
            }
        }
    }
    Err("noble-lower not found; pass --noble-lower <bin> or set NOBLE_LOWER".to_string())
}

struct CompiledParser {
    bytes: Vec<u8>,
    meta: Value,
    bin_path: PathBuf,
}

fn compile_parser(
    lower: &Path,
    repo_root: &Path,
    pin: &ParserPin,
    out_dir: &Path,
) -> Result<CompiledParser, String> {
    let nssa_abs = repo_root.join(pin.nssa);
    let base = Path::new(pin.nssa)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("parser.nssa");
    let bin_path = out_dir.join(format!("{base}.bin"));
    let json_path = out_dir.join(format!("{base}.json"));

    let out = Command::new(lower)
        .arg("compile-store-world-regalloc")
        .arg("--ssa")
        .arg(&nssa_abs)
        .arg("--out-bin")
        .arg(&bin_path)
        .arg("--out-json")
        .arg(&json_path)
        .output()
        .map_err(|e| format!("failed spawning noble-lower for {}: {e}", pin.nssa))?;
    if !out.status.success() {
        return Err(format!(
            "noble-lower failed for {} (exit {:?})\n{}\n{}",
            pin.nssa,
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }

    let meta_raw = fs::read_to_string(&json_path)
        .map_err(|e| format!("failed reading {}: {e}", json_path.display()))?;
    let meta: Value = serde_json::from_str(&meta_raw)
        .map_err(|e| format!("invalid JSON from noble-lower {}: {e}", json_path.display()))?;
    if meta.get("status").and_then(Value::as_str) != Some("ok") {
        return Err(format!("noble-lower returned non-ok for {}", pin.nssa));
    }
    let bytes =
        fs::read(&bin_path).map_err(|e| format!("failed reading {}: {e}", bin_path.display()))?;
    let expected_len = meta
        .get("regalloc_text_len")
        .and_then(Value::as_u64)
        .map(|n| n as usize);
    if expected_len != Some(bytes.len()) {
        return Err(format!(
            "{}: compiled length {} != regalloc_text_len {expected_len:?}",
            pin.nssa,
            bytes.len()
        ));
    }
    Ok(CompiledParser {
        bytes,
        meta,
        bin_path,
    })
}

fn build_harness(dir: &Path) -> Result<PathBuf, String> {
    let src = dir.join("harness.c");
    let bin = dir.join("harness");
    fs::write(&src, HARNESS_C)
        .map_err(|e| format!("failed writing harness.c: {e}"))?;

    let mut candidates = Vec::new();
    if let Ok(cc) = std::env::var("CC") {
        if !cc.is_empty() {
            candidates.push(cc);
        }
    }
    candidates.push("cc".to_string());
    candidates.push("gcc".to_string());
    candidates.push("clang".to_string());
    candidates.push(
        "/nix/store/2msw5nclhpsm80z65dqmjiv8kkras989-clang-wrapper-21.1.8/bin/clang".to_string(),
    );

    let mut attempts = Vec::new();
    for cc in candidates {
        match Command::new(&cc).arg("-O2").arg("-o").arg(&bin).arg(&src).output() {
            Ok(r) if r.status.success() => return Ok(bin),
            Ok(r) => {
                let err = String::from_utf8_lossy(&r.stderr);
                let out = String::from_utf8_lossy(&r.stdout);
                attempts.push(format!("{cc}: {err}{out} (exit {:?})", r.status.code()));
            }
            Err(e) => attempts.push(format!("{cc}: {e}")),
        }
    }
    Err(format!(
        "harness C compile failed with every candidate compiler:\n{}",
        attempts.join("\n")
    ))
}

fn write_corpus(file: &Path, vectors: &[TestVector]) -> Result<(), String> {
    let total: usize = vectors.iter().map(|v| 8 + v.bytes.len()).sum();
    let mut buf = Vec::with_capacity(total);
    for v in vectors {
        buf.extend_from_slice(&v.op.to_le_bytes());
        buf.extend_from_slice(&(v.bytes.len() as u32).to_le_bytes());
        buf.extend_from_slice(&v.bytes);
    }
    fs::write(file, buf).map_err(|e| format!("failed writing corpus {}: {e}", file.display()))
}

fn run_corpus(
    harness: &Path,
    bin: &Path,
    corpus: &Path,
    expected_count: usize,
    tail: u8,
) -> Result<Vec<ObservedRow>, String> {
    let out = Command::new(harness)
        .arg(bin)
        .arg(corpus)
        .arg(tail.to_string())
        .output()
        .map_err(|e| format!("failed spawning harness {}: {e}", harness.display()))?;
    if !out.status.success() {
        return Err(format!(
            "harness execution failed (exit {:?}):\n{}\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let stdout = String::from_utf8_lossy(&out.stdout);
    let trimmed = stdout.trim();
    let lines: Vec<&str> = if trimmed.is_empty() {
        Vec::new()
    } else {
        trimmed.split('\n').collect()
    };
    if lines.len() != expected_count {
        return Err(format!(
            "harness returned {} rows, expected {expected_count}",
            lines.len()
        ));
    }
    let mut rows = Vec::with_capacity(lines.len());
    for line in lines {
        let parts: Vec<&str> = line.trim().split(' ').collect();
        if parts.len() != 6 {
            return Err(format!("malformed harness output row: `{line}`"));
        }
        let rc = parts[0]
            .parse::<i64>()
            .map_err(|e| format!("invalid rc `{}`: {e}", parts[0]))?;
        let w0 = parts[1]
            .parse::<u64>()
            .map_err(|e| format!("invalid w0 `{}`: {e}", parts[1]))?;
        let w1 = parts[2]
            .parse::<u64>()
            .map_err(|e| format!("invalid w1 `{}`: {e}", parts[2]))?;
        let w2 = parts[3]
            .parse::<u64>()
            .map_err(|e| format!("invalid w2 `{}`: {e}", parts[3]))?;
        let w3 = parts[4]
            .parse::<u64>()
            .map_err(|e| format!("invalid w3 `{}`: {e}", parts[4]))?;
        rows.push(ObservedRow {
            rc,
            words: [w0, w1, w2, w3],
            ctx_tail_clean: parts[5] == "1",
        });
    }
    Ok(rows)
}

fn unique_masked_match(masked: &str, key: &str) -> Option<usize> {
    if key.is_empty() {
        return None;
    }
    let mut matches = masked.match_indices(key);
    let (idx, _) = matches.next()?;
    if matches.next().is_some() {
        return None;
    }
    Some(idx)
}

fn extract_after_key_token(masked: &str, original: &str, key: &str) -> Option<String> {
    let idx = unique_masked_match(masked, key)?;
    let rest = original.get(idx + key.len()..)?.trim_start();
    let tok: String = rest
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_' || *c == '.' || *c == '"')
        .collect();
    if tok.is_empty() {
        None
    } else {
        Some(tok)
    }
}

fn extract_after_key_quoted(masked: &str, original: &str, key: &str) -> Option<String> {
    let idx = unique_masked_match(masked, key)?;
    let rest = original.get(idx + key.len()..)?.trim_start();
    let after_q = rest.strip_prefix('"')?;
    let end_q = after_q.find('"')?;
    Some(after_q[..end_q].to_string())
}

fn check_release_claim(
    repo_root: &Path,
    release_script_override: Option<&Path>,
    transport_script_override: Option<&Path>,
    http1_depth: &str,
    dns_depth: &str,
) -> Result<(Value, bool), String> {
    let release_path = match release_script_override {
        Some(p) => p.to_path_buf(),
        None => repo_root.join(RELEASE_SCRIPT_REL),
    };
    let release_src = fs::read_to_string(&release_path)
        .map_err(|e| format!("failed reading {}: {e}", release_path.display()))?;
    let release_masked = mask_rust_noncode(&release_src);

    let transport_path = match transport_script_override {
        Some(p) => p.to_path_buf(),
        None => repo_root.join(TRANSPORT_SCRIPT_REL),
    };
    let transport_src = fs::read_to_string(&transport_path).map_err(|e| {
        format!(
            "E_TRANSPORT_SCRIPT_UNREADABLE: failed reading {}: {e}",
            transport_path.display()
        )
    })?;
    let transport_masked = mask_rust_noncode(&transport_src);
    let authenticated_tier =
        extract_after_key_quoted(
            &transport_masked,
            &transport_src,
            "pub const AUTHENTICATED_BYTES_TIER: &str =",
        )
            .or_else(|| {
                extract_after_key_quoted(
                    &transport_masked,
                    &transport_src,
                    "export const AUTHENTICATED_BYTES_TIER =",
                )
            })
            .filter(|s| !s.trim().is_empty())
            .ok_or_else(|| {
                format!(
                    "E_TRANSPORT_TIER_MISSING: {} does not declare non-empty AUTHENTICATED_BYTES_TIER",
                    transport_path.display()
                )
            })?;

    let resolve_tier = |tok: Option<String>| -> Option<String> {
        tok.map(|t| {
            let trimmed = t.trim().trim_end_matches(';').trim();
            if trimmed == "AUTHENTICATED_BYTES_TIER" {
                authenticated_tier.clone()
            } else {
                trimmed.trim_matches('"').to_string()
            }
        })
    };

    let (manifest_tier, semantic_admission_false, manifest_evidence_scope) =
        if release_masked.contains("PARSE_MANIFEST_VERIFICATION_TIER") {
            let tier = resolve_tier(extract_after_key_token(
                &release_masked,
                &release_src,
                "pub const PARSE_MANIFEST_VERIFICATION_TIER: &str =",
            ));
            let scope = extract_after_key_quoted(
                &release_masked,
                &release_src,
                "pub const PARSE_MANIFEST_EVIDENCE_SCOPE: &str =",
            );
            let sem_false = extract_after_key_token(
                &release_masked,
                &release_src,
                "pub const PARSE_MANIFEST_SEMANTIC_ADMISSION: bool =",
            )
            .is_some_and(|tok| tok.trim().trim_end_matches(';') == "false");
            (tier, sem_false, scope)
        } else {
            let (sec_m, sec_o) = match release_masked.find("const parseManifest = {") {
                Some(start) => match release_masked[start..].find("const parseSoPath") {
                    Some(rel_end) => (
                        &release_masked[start..start + rel_end],
                        &release_src[start..start + rel_end],
                    ),
                    None => ("", ""),
                },
                None => ("", ""),
            };
            let tier = resolve_tier(extract_after_key_token(
                sec_m,
                sec_o,
                "verification_tier:",
            ));
            let sem_false = extract_after_key_token(sec_m, sec_o, "semantic_admission:")
                .is_some_and(|tok| tok.trim() == "false");
            let scope = extract_after_key_quoted(sec_m, sec_o, "evidence_scope:");
            (tier, sem_false, scope)
        };

    let parse_symbol = |symbol: &str| -> (bool, Option<String>, Option<String>) {
        let mut matched_idx = None;
        let mut match_count = 0usize;
        let mut from = 0usize;
        while let Some(rel) = release_masked[from..].find("symbol:") {
            let idx = from + rel;
            from = idx + 1;
            let rest = &release_src[idx + "symbol:".len()..];
            let Some(after_q) = rest.trim_start().strip_prefix('"') else {
                continue;
            };
            let Some(end_q) = after_q.find('"') else {
                continue;
            };
            if &after_q[..end_q] == symbol {
                matched_idx = Some(idx);
                match_count += 1;
            }
        }
        if match_count != 1 {
            return (false, None, None);
        }
        let idx = matched_idx.unwrap_or(0);
        let mut end = (idx + 1600).min(release_src.len());
        if let Some(rel) = release_masked[idx + "symbol:".len()..].find("symbol:") {
            end = end.min(idx + "symbol:".len() + rel);
        }
        if let Some(rel) = release_masked[idx..].find("\n];") {
            end = end.min(idx + rel);
        }
        let mut safe_end = end;
        while safe_end < release_src.len() && !release_src.is_char_boundary(safe_end) {
            safe_end += 1;
        }
        let sec_m = &release_masked[idx..safe_end];
        let sec_o = &release_src[idx..safe_end];
        let tier = resolve_tier(extract_after_key_token(
            sec_m,
            sec_o,
            "verification_tier:",
        ));
        let scope = extract_after_key_quoted(sec_m, sec_o, "evidence_scope:");
        (true, tier, scope)
    };

    let sym_http = parse_symbol("noble_http1_req_parse");
    let sym_dns = parse_symbol("noble_dns_wire_parse");
    let spec_only_scope = "spec_only_no_compiled_byte_refinement";

    let symbols_honest = [(&sym_http), (&sym_dns)].iter().all(|(present, tier, scope)| {
        *present
            && tier.as_deref() == Some(authenticated_tier.as_str())
            && scope.as_deref() == Some(spec_only_scope)
    });
    let manifest_honest = manifest_tier.as_deref() == Some(authenticated_tier.as_str())
        && semantic_admission_false
        && manifest_evidence_scope.as_deref() == Some("authenticated_bytes_only");
    let proof_claiming_tiers = [
        "T1_NATIVE_BYTES",
        "T2_SEMANTIC",
        "SPEC_VERIFIED",
        "STATEMENT_CHECKED",
        "COMPILATION_VERIFIED",
        "ADMITTED",
    ];
    let manifest_proof_claiming = manifest_tier
        .as_deref()
        .is_some_and(|t| proof_claiming_tiers.contains(&t));
    let depths_below_universal =
        http1_depth != "universalBytesExecution" || dns_depth != "universalBytesExecution";
    let unsupported =
        depths_below_universal && (manifest_proof_claiming || !manifest_honest || !symbols_honest);

    let claim_json = json!({
        "manifest_tier": manifest_tier,
        "manifest_evidence_scope": manifest_evidence_scope,
        "manifest_semantic_admission_false": semantic_admission_false,
        "symbols": {
            "noble_http1_req_parse": {
                "present": sym_http.0,
                "tier": sym_http.1,
                "evidenceScope": sym_http.2,
            },
            "noble_dns_wire_parse": {
                "present": sym_dns.0,
                "tier": sym_dns.1,
                "evidenceScope": sym_dns.2,
            },
        },
        "expected_symbol_scope": spec_only_scope,
        "module_depths": {
            "http1": http1_depth,
            "dns": dns_depth,
        },
        "acknowledged_spec_only_metadata": manifest_honest && symbols_honest,
        "unsupported": unsupported,
    });

    Ok((claim_json, unsupported))
}

fn check_route_ledger(
    repo_root: &Path,
    http1_len: usize,
    dns_len: usize,
    failures: &mut Vec<FailureRecord>,
) -> Result<(Value, Vec<Value>), String> {
    let ledger_raw = fs::read_to_string(repo_root.join(ROUTE_LEDGER_REL))
        .map_err(|e| format!("failed reading {ROUTE_LEDGER_REL}: {e}"))?;
    let ledger: Value = serde_json::from_str(&ledger_raw)
        .map_err(|e| format!("invalid JSON in {ROUTE_LEDGER_REL}: {e}"))?;

    struct RouteExpectation<'a> {
        route: &'a str,
        fields: Vec<(&'a str, Value)>,
    }
    struct KernelRouteExpectations<'a> {
        kernel: &'a str,
        routes: [RouteExpectation<'a>; 2],
    }
    let expected_map = [
        KernelRouteExpectations {
            kernel: HTTP1_PIN.nssa,
            routes: [
                RouteExpectation {
                    route: "regalloc_leaf",
                    fields: vec![
                        ("compile", json!("ok")),
                        ("text_len", json!(3682)),
                        ("verify", json!("rejected")),
                        ("error_code", json!("E_PCC_REGALLOC_ALLOC_MAP_INVALID")),
                    ],
                },
                RouteExpectation {
                    route: "regalloc_linked",
                    fields: vec![
                        ("compile", json!("ok")),
                        ("text_len", json!(5587)),
                        ("verify", json!("skipped")),
                        ("error_code", json!("E_COVERAGE_RESOURCE_BUDGET")),
                    ],
                },
            ],
        },
        KernelRouteExpectations {
            kernel: DNS_PIN.nssa,
            routes: [
                RouteExpectation {
                    route: "regalloc_leaf",
                    fields: vec![
                        ("compile", json!("ok")),
                        ("text_len", json!(1180)),
                        ("verify", json!("rejected")),
                        ("error_code", json!("E_PCC_REGALLOC_UNSUPPORTED_OP")),
                    ],
                },
                RouteExpectation {
                    route: "regalloc_linked",
                    fields: vec![
                        ("compile", json!("ok")),
                        ("text_len", json!(1992)),
                        ("verify", json!("verified")),
                    ],
                },
            ],
        },
    ];

    let mut route_ledger_out = serde_json::Map::new();
    let mut drift = Vec::new();
    let kernels = ledger.get("kernels");
    for item in &expected_map {
        let Some(rec) = kernels.and_then(|k| k.get(item.kernel)) else {
            drift.push(json!({ "kernel": item.kernel, "reason": "kernel missing from ledger" }));
            continue;
        };
        route_ledger_out.insert(item.kernel.to_string(), rec.clone());
        for route_exp in &item.routes {
            for (field, expected_val) in &route_exp.fields {
                let observed = rec.get(route_exp.route).and_then(|r| r.get(*field));
                if observed != Some(expected_val) {
                    drift.push(json!({
                        "kernel": item.kernel,
                        "route": route_exp.route,
                        "field": field,
                        "expected": expected_val,
                        "observed": observed,
                    }));
                }
            }
        }
    }

    let http1_rec_len = kernels
        .and_then(|k| k.get(HTTP1_PIN.nssa))
        .and_then(|r| r.get("regalloc_leaf"))
        .and_then(|r| r.get("text_len"))
        .and_then(Value::as_u64)
        .map(|n| n as usize);
    if http1_rec_len != Some(http1_len) {
        failures.push(FailureRecord {
            code: "E_ROUTE_LEDGER_STALE".to_string(),
            message: format!(
                "http1 leaf route text_len {http1_rec_len:?} != compiled {http1_len}"
            ),
            detail: None,
        });
    }

    let dns_rec_len = kernels
        .and_then(|k| k.get(DNS_PIN.nssa))
        .and_then(|r| r.get("regalloc_leaf"))
        .and_then(|r| r.get("text_len"))
        .and_then(Value::as_u64)
        .map(|n| n as usize);
    if dns_rec_len != Some(dns_len) {
        failures.push(FailureRecord {
            code: "E_ROUTE_LEDGER_STALE".to_string(),
            message: format!("dns leaf route text_len {dns_rec_len:?} != compiled {dns_len}"),
            detail: None,
        });
    }

    Ok((Value::Object(route_ledger_out), drift))
}

fn run_comparator_self_test(kats_http: &[TestVector], failures: &mut Vec<FailureRecord>) -> Result<(), String> {
    let synthetic = "def testBytes : List UInt8 := [\n  0x01, 0x02, 0xff,\n]\n";
    let parsed = extract_uint8_list(synthetic, "testBytes")?;
    if parsed != [1u8, 2, 255] {
        return Err("byte-list extractor self-test failed".to_string());
    }

    let vector = kats_http
        .iter()
        .find(|v| v.label == "http1/ok/get")
        .ok_or_else(|| "missing http1/ok/get KAT".to_string())?;
    let expected = kat_expected_http1()
        .get("http1/ok/get")
        .and_then(|o| *o)
        .ok_or_else(|| "missing http1/ok/get expected".to_string())?;
    let baseline = failures.len();

    let good = ObservedRow {
        rc: expected.rc,
        words: [0, 0, 0, expected.w3],
        ctx_tail_clean: true,
    };
    compare_rows("selftest/good", std::slice::from_ref(vector), &[good], http1_outputs, failures);
    let accepted_good = failures.len() == baseline;
    failures.truncate(baseline);

    let bad = ObservedRow {
        rc: expected.rc,
        words: [0, 0, 0, expected.w3 + 1],
        ctx_tail_clean: true,
    };
    compare_rows("selftest/bad-ctx", std::slice::from_ref(vector), &[bad], http1_outputs, failures);
    let rejected_bad = failures.len() == baseline + 1;
    failures.truncate(baseline);

    let null_vector = kats_http
        .iter()
        .find(|v| v.label == "http1/no-outputs/empty")
        .ok_or_else(|| "missing http1/no-outputs/empty KAT".to_string())?;
    let null_good = ObservedRow {
        rc: -1,
        words: [CTX_CANARY; 4],
        ctx_tail_clean: true,
    };
    compare_rows(
        "selftest/null-good",
        std::slice::from_ref(null_vector),
        &[null_good],
        http1_outputs,
        failures,
    );
    let accepted_untouched = failures.len() == baseline;
    failures.truncate(baseline);

    let null_bad = ObservedRow {
        rc: -1,
        words: [CTX_CANARY, CTX_CANARY, CTX_CANARY, 0],
        ctx_tail_clean: true,
    };
    compare_rows(
        "selftest/null-bad",
        std::slice::from_ref(null_vector),
        &[null_bad],
        http1_outputs,
        failures,
    );
    let rejected_touched = failures.len() == baseline + 1;
    failures.truncate(baseline);

    let good_dirty_tail = ObservedRow {
        rc: good.rc,
        words: good.words,
        ctx_tail_clean: false,
    };
    compare_rows(
        "selftest/ctx-tail-bad",
        std::slice::from_ref(vector),
        &[good_dirty_tail],
        http1_outputs,
        failures,
    );
    let rejected_tail = failures.len() == baseline + 1;
    failures.truncate(baseline);

    let null_dirty_tail = ObservedRow {
        rc: -1,
        words: [CTX_CANARY; 4],
        ctx_tail_clean: false,
    };
    compare_rows(
        "selftest/null-tail-bad",
        std::slice::from_ref(null_vector),
        &[null_dirty_tail],
        http1_outputs,
        failures,
    );
    let rejected_null_tail = failures.len() == baseline + 1;
    failures.truncate(baseline);

    if !(accepted_good
        && rejected_bad
        && accepted_untouched
        && rejected_touched
        && rejected_tail
        && rejected_null_tail)
    {
        return Err("spec/parser comparator self-test failed".to_string());
    }
    Ok(())
}

struct FullParserOpts {
    noble_lower: Option<PathBuf>,
    check: bool,
    strict_release_claim: bool,
    strict_route_ledger: bool,
    fuzz: usize,
    json: bool,
    keep: bool,
    module: Option<PathBuf>,
    release_script: Option<PathBuf>,
    transport_script: Option<PathBuf>,
}

/// Execute `noble-ci-gates check-full-parser-refinement`.
pub fn run_full_parser_refinement_cli(repo_root: &Path, args: &[String]) -> Result<(), String> {
    let mut opts = FullParserOpts {
        noble_lower: None,
        check: false,
        strict_release_claim: false,
        strict_route_ledger: false,
        fuzz: 2500,
        json: false,
        keep: false,
        module: None,
        release_script: None,
        transport_script: None,
    };

    let mut i = 0usize;
    while i < args.len() {
        match args[i].as_str() {
            "--noble-lower" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--noble-lower requires a path".to_string())?;
                opts.noble_lower = Some(PathBuf::from(val));
                i += 2;
            }
            "--check" => {
                opts.check = true;
                i += 1;
            }
            "--strict-release-claim" => {
                opts.strict_release_claim = true;
                i += 1;
            }
            "--strict-route-ledger" => {
                opts.strict_route_ledger = true;
                i += 1;
            }
            "--fuzz" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--fuzz requires an integer".to_string())?;
                opts.fuzz = val
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --fuzz integer `{val}`"))?;
                i += 2;
            }
            "--json" => {
                opts.json = true;
                i += 1;
            }
            "--keep" => {
                opts.keep = true;
                i += 1;
            }
            "--module" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--module requires a path".to_string())?;
                opts.module = Some(PathBuf::from(val));
                i += 2;
            }
            "--release-script" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--release-script requires a path".to_string())?;
                opts.release_script = Some(PathBuf::from(val));
                i += 2;
            }
            "--transport-script" => {
                let val = args
                    .get(i + 1)
                    .ok_or_else(|| "--transport-script requires a path".to_string())?;
                opts.transport_script = Some(PathBuf::from(val));
                i += 2;
            }
            other => {
                return Err(format!("unknown argument: {other}"));
            }
        }
    }

    let tmp_dir = crate::create_private_temp_dir("noble-full-parser")?;

    let res = run_full_parser_inner(repo_root, &opts, &tmp_dir);

    if opts.keep {
        eprintln!("[full-parser] kept temporary directory: {}", tmp_dir.display());
    } else if let Err(cleanup_err) = crate::remove_dir_all_checked(&tmp_dir) {
        if res.is_ok() {
            return Err(cleanup_err);
        }
        eprintln!("[full-parser] warning: {cleanup_err}");
    }

    res
}

fn run_full_parser_inner(
    repo_root: &Path,
    opts: &FullParserOpts,
    tmp_dir: &Path,
) -> Result<(), String> {
    let mut failures: Vec<FailureRecord> = Vec::new();
    let log = |msg: &str| {
        if !opts.json {
            eprintln!("{msg}");
        }
    };

    log(&format!("[full-parser] repo: {}", repo_root.display()));
    let lower = resolve_noble_lower(opts.noble_lower.clone(), repo_root)?;
    log(&format!("[full-parser] compiler: {}", lower.display()));

    let module_path = match opts.module {
        Some(ref p) => p.clone(),
        None => repo_root.join(MODULE_REL),
    };
    let module_label = match opts.module {
        Some(ref p) => p.display().to_string(),
        None => MODULE_REL.to_string(),
    };
    if !module_path.is_file() {
        return Err(format!("missing {module_label}"));
    }
    let module_src = fs::read_to_string(&module_path)
        .map_err(|e| format!("failed reading {module_label}: {e}"))?;

    let comp_http1 = compile_parser(&lower, repo_root, &HTTP1_PIN, tmp_dir)?;
    let comp_dns = compile_parser(&lower, repo_root, &DNS_PIN, tmp_dir)?;

    let mut artifacts = serde_json::Map::new();
    for (pin, comp) in [(&HTTP1_PIN, &comp_http1), (&DNS_PIN, &comp_dns)] {
        let digest = blake3::hash(&comp.bytes).to_hex().to_string();
        let ssa_digest = comp
            .meta
            .get("ssa_blake3")
            .and_then(Value::as_str)
            .unwrap_or("")
            .to_string();
        let stack_bound = comp
            .meta
            .get("static_stack_bound_bytes")
            .and_then(Value::as_u64);
        let embedded = extract_uint8_list(&module_src, &format!("{}ShippedBytes", pin.key))?;
        let embedded_digest = blake3::hash(&embedded).to_hex().to_string();

        artifacts.insert(
            pin.key.to_string(),
            json!({
                "symbol": pin.symbol,
                "lean_def": pin.lean_def,
                "nssa": pin.nssa,
                "text_len": comp.bytes.len(),
                "text_blake3": digest,
                "ssa_blake3": ssa_digest,
                "static_stack_bound_bytes": stack_bound,
                "embedded_len": embedded.len(),
                "embedded_blake3": embedded_digest,
            }),
        );

        if comp.bytes.len() != pin.text_len {
            failures.push(FailureRecord {
                code: "E_ARTIFACT_LENGTH_DRIFT".to_string(),
                message: format!(
                    "{}: compiled {} B != pinned {} B",
                    pin.key,
                    comp.bytes.len(),
                    pin.text_len
                ),
                detail: None,
            });
        }
        if digest != pin.raw_text_blake3 {
            failures.push(FailureRecord {
                code: "E_ARTIFACT_DIGEST_DRIFT".to_string(),
                message: format!(
                    "{}: compiled blake3 {digest} != pinned {}",
                    pin.key, pin.raw_text_blake3
                ),
                detail: None,
            });
        }
        if ssa_digest != pin.ssa_blake3 {
            failures.push(FailureRecord {
                code: "E_SSA_DIGEST_DRIFT".to_string(),
                message: format!(
                    "{}: .nssa blake3 {ssa_digest} != pinned {}",
                    pin.key, pin.ssa_blake3
                ),
                detail: None,
            });
        }
        if stack_bound != Some(pin.stack_bound) {
            failures.push(FailureRecord {
                code: "E_STACK_BOUND_DRIFT".to_string(),
                message: format!(
                    "{}: static stack bound {stack_bound:?} B != pinned {} B",
                    pin.key, pin.stack_bound
                ),
                detail: None,
            });
        }
        if embedded.len() != comp.bytes.len() || embedded_digest != digest {
            failures.push(FailureRecord {
                code: "E_MODULE_BYTES_DRIFT".to_string(),
                message: format!(
                    "{}: embedded {} B (blake3 {embedded_digest}) != compiled {} B (blake3 {digest}); regenerate {}ShippedBytes in {module_label}",
                    pin.key,
                    embedded.len(),
                    comp.bytes.len(),
                    pin.key
                ),
                detail: None,
            });
        }
        if embedded.len() == pin.gate_bytes {
            failures.push(FailureRecord {
                code: "E_PARSER_IS_GATE_BYTES".to_string(),
                message: format!(
                    "{}: shipped bytes length equals the {}-byte gate proof",
                    pin.key, pin.gate_bytes
                ),
                detail: None,
            });
        }
    }

    let http1_depth = extract_depth(&module_src, "http1ProofDepth")?;
    let dns_depth = extract_depth(&module_src, "dnsProofDepth")?;
    for (key, depth) in [("http1", &http1_depth), ("dns", &dns_depth)] {
        if depth != "observedBytesKAT" {
            failures.push(FailureRecord {
                code: "E_MODULE_PROOF_STATUS_CHANGED".to_string(),
                message: format!(
                    "{key}: module depth is {depth}, expected observedBytesKAT; review and update the release-claim wiring before changing it"
                ),
                detail: None,
            });
        }
    }

    let harness = build_harness(tmp_dir)?;
    let (kats_http, kats_dns) = kat_vectors();
    run_comparator_self_test(&kats_http, &mut failures)?;

    let (gen_http, gen_dns) = generated_vectors(opts.fuzz, 0x00c0_ffee);
    let mut http_vectors = kats_http.clone();
    http_vectors.extend(gen_http.clone());
    let mut dns_vectors = kats_dns.clone();
    dns_vectors.extend(gen_dns.clone());

    let mut outcome_stats_map = serde_json::Map::new();
    let mut dependent_vectors_map = serde_json::Map::new();

    struct ParserRun<'a> {
        label: &'a str,
        vectors: &'a [TestVector],
        bin_path: &'a Path,
        parser: fn(u32, &[u8]) -> Option<SpecOutput>,
    }
    let runs = [
        ParserRun {
            label: "http1",
            vectors: &http_vectors,
            bin_path: &comp_http1.bin_path,
            parser: http1_outputs,
        },
        ParserRun {
            label: "dns",
            vectors: &dns_vectors,
            bin_path: &comp_dns.bin_path,
            parser: dns_outputs,
        },
    ];

    for run in runs {
        let label = run.label;
        let vectors = run.vectors;
        let bin_path = run.bin_path;
        let parser = run.parser;
        let corpus_path = tmp_dir.join(format!("{label}.corpus"));
        write_corpus(&corpus_path, vectors)?;
        let observed = run_corpus(&harness, bin_path, &corpus_path, vectors.len(), 0x00)?;
        let observed_tail = run_corpus(&harness, bin_path, &corpus_path, vectors.len(), 0x5a)?;
        let mut tail_dependent = Vec::new();
        for idx in 0..vectors.len() {
            let a = observed[idx];
            let b = observed_tail[idx];
            if a != b {
                tail_dependent.push(json!({
                    "label": vectors[idx].label,
                    "op": vectors[idx].op,
                    "len": vectors[idx].bytes.len(),
                    "bytes_hex": bytes_to_hex(&vectors[idx].bytes),
                    "tail_0x00": {
                        "rc": a.rc,
                        "ctx": a.words.iter().map(ToString::to_string).collect::<Vec<_>>(),
                    },
                    "tail_0x5a": {
                        "rc": b.rc,
                        "ctx": b.words.iter().map(ToString::to_string).collect::<Vec<_>>(),
                    },
                }));
            }
        }
        if !tail_dependent.is_empty() {
            failures.push(FailureRecord {
                code: "E_PARSER_READS_BEYOND_LEN".to_string(),
                message: format!(
                    "{label}: {} vectors changed result when bytes past the declared `len` changed; the parser read outside its input length",
                    tail_dependent.len()
                ),
                detail: Some(Value::Array(tail_dependent.iter().take(8).cloned().collect())),
            });
        }
        let mut stats = compare_rows(label, vectors, &observed, parser, &mut failures);
        stats.tail_dependent = tail_dependent.len();
        log(&format!(
            "[full-parser] {label}: executed {} vectors against exact compiled bytes (accept={} reject={} no-outputs={})",
            vectors.len(),
            stats.accepted,
            stats.rejected,
            stats.no_outputs
        ));
        dependent_vectors_map.insert(label.to_string(), json!(stats.tail_dependent));
        outcome_stats_map.insert(
            label.to_string(),
            serde_json::to_value(stats).unwrap_or(Value::Null),
        );
    }

    // KAT oracle cross-check
    let mut kat_oracle_mismatches = Vec::new();
    let exp_http = kat_expected_http1();
    for v in &kats_http {
        let spec = http1_outputs(v.op, &v.bytes);
        match exp_http.get(v.label.as_str()) {
            None => kat_oracle_mismatches.push(json!({
                "parser": "http1",
                "label": v.label,
                "reason": "missing KAT_EXPECTED row"
            })),
            Some(&expected) if spec != expected => kat_oracle_mismatches.push(json!({
                "parser": "http1",
                "label": v.label,
                "spec": spec,
                "expected": expected
            })),
            Some(_) => {}
        }
    }
    let exp_dns = kat_expected_dns();
    for v in &kats_dns {
        let spec = dns_outputs(v.op, &v.bytes);
        match exp_dns.get(v.label.as_str()) {
            None => kat_oracle_mismatches.push(json!({
                "parser": "dns",
                "label": v.label,
                "reason": "missing KAT_EXPECTED row"
            })),
            Some(&expected) if spec != expected => kat_oracle_mismatches.push(json!({
                "parser": "dns",
                "label": v.label,
                "spec": spec,
                "expected": expected
            })),
            Some(_) => {}
        }
    }
    if !kat_oracle_mismatches.is_empty() {
        failures.push(FailureRecord {
            code: "E_KAT_ORACLE_DRIFT".to_string(),
            message: "script oracle no longer matches the Lean KAT literals".to_string(),
            detail: Some(Value::Array(kat_oracle_mismatches)),
        });
    }

    // Route ledger check
    let route_ledger = match check_route_ledger(
        repo_root,
        comp_http1.bytes.len(),
        comp_dns.bytes.len(),
        &mut failures,
    ) {
        Ok((rl, drift)) => {
            if !drift.is_empty() {
                let message = "PCC route verdicts for the shipped parser bytes changed";
                let drift_val = Value::Array(drift);
                log(&format!(
                    "[full-parser] {}: {message}: {drift_val}",
                    if opts.strict_route_ledger { "FAIL" } else { "WARNING" }
                ));
                failures.push(FailureRecord {
                    code: "E_ROUTE_LEDGER_CHANGED".to_string(),
                    message: message.to_string(),
                    detail: Some(drift_val),
                });
            }
            rl
        }
        Err(e) => {
            failures.push(FailureRecord {
                code: "E_ROUTE_LEDGER_UNREADABLE".to_string(),
                message: e,
                detail: None,
            });
            Value::Null
        }
    };

    // Release claim check
    let release_claim = match check_release_claim(
        repo_root,
        opts.release_script.as_deref(),
        opts.transport_script.as_deref(),
        &http1_depth,
        &dns_depth,
    ) {
        Ok((rc_json, unsupported)) => {
            if unsupported {
                let message = "release metadata overstates the HTTP/DNS parser evidence: the module records observedBytesKAT and the route ledger has no certificate for the shipped leaf bytes (http1 leaf rejected E_PCC_REGALLOC_ALLOC_MAP_INVALID, linked skipped E_COVERAGE_RESOURCE_BUDGET; dns leaf rejected E_PCC_REGALLOC_UNSUPPORTED_OP, linked verified only for the 1,992-byte lowering). Expected per-symbol tier AUTHENTICATED_BYTES with evidence_scope spec_only_no_compiled_byte_refinement and manifest semantic_admission:false; otherwise require universal executable refinement of the 3,682/1,180-byte artifacts.";
                log(&format!(
                    "[full-parser] {}: {message}",
                    if opts.strict_release_claim || opts.check {
                        "FAIL"
                    } else {
                        "P1 FINDING"
                    }
                ));
                failures.push(FailureRecord {
                    code: "E_FULL_PARSER_T1_CLAIM_UNSUPPORTED".to_string(),
                    message: message.to_string(),
                    detail: Some(rc_json.clone()),
                });
            } else {
                let mt = rc_json
                    .get("manifest_tier")
                    .and_then(Value::as_str)
                    .unwrap_or("null");
                let ms = rc_json
                    .get("manifest_evidence_scope")
                    .and_then(Value::as_str)
                    .unwrap_or("null");
                log(&format!(
                    "[full-parser] release claim: tier={mt} scope={ms} symbols=spec_only_no_compiled_byte_refinement (authenticated-bytes metadata, not a parser refinement claim)"
                ));
            }
            rc_json
        }
        Err(e) => {
            failures.push(FailureRecord {
                code: "E_RELEASE_SCRIPT_UNREADABLE".to_string(),
                message: e,
                detail: None,
            });
            Value::Null
        }
    };

    let always_fatal = [
        "E_FULL_PARSER_SPEC_DIVERGENCE",
        "E_PARSER_READS_BEYOND_LEN",
        "E_ARTIFACT_LENGTH_DRIFT",
        "E_ARTIFACT_DIGEST_DRIFT",
        "E_SSA_DIGEST_DRIFT",
        "E_STACK_BOUND_DRIFT",
        "E_MODULE_BYTES_DRIFT",
        "E_PARSER_IS_GATE_BYTES",
        "E_MODULE_PROOF_STATUS_CHANGED",
        "E_KAT_ORACLE_DRIFT",
        "E_ROUTE_LEDGER_STALE",
        "E_ROUTE_LEDGER_UNREADABLE",
        "E_RELEASE_SCRIPT_UNREADABLE",
    ];

    let is_fatal = |f: &FailureRecord| -> bool {
        if f.code == "E_ROUTE_LEDGER_CHANGED" {
            opts.strict_route_ledger
        } else if f.code == "E_FULL_PARSER_T1_CLAIM_UNSUPPORTED" {
            // Soundness fix vs JS: honor explicit `--strict-release-claim` even without `--check`.
            opts.check || opts.strict_release_claim
        } else {
            opts.check || always_fatal.contains(&f.code.as_str())
        }
    };

    let fatal_count = failures.iter().filter(|f| is_fatal(f)).count();
    let advisories: Vec<&FailureRecord> = failures.iter().filter(|f| !is_fatal(f)).collect();

    let summary = json!({
        "schema": "noble-full-parser-refinement-check/v1",
        "trust": "execution-test-not-proof",
        "compiler": lower.display().to_string(),
        "artifacts": artifacts,
        "kats": { "http1": kats_http.len(), "dns": kats_dns.len() },
        "generated": { "http1": gen_http.len(), "dns": gen_dns.len() },
        "outcomes": outcome_stats_map,
        "abi_probe": {
            "tail_a": "0x00",
            "tail_b": "0x5a",
            "dependent_vectors": dependent_vectors_map,
        },
        "module_depths": { "http1": http1_depth, "dns": dns_depth },
        "route_ledger": route_ledger,
        "release_claim": release_claim,
        "result": if fatal_count == 0 { "pass" } else { "fail" },
        "failures": failures,
        "advisories": advisories,
    });

    if opts.json {
        let pretty = serde_json::to_string_pretty(&summary)
            .map_err(|e| format!("failed serializing summary: {e}"))?;
        println!("{pretty}");
    } else {
        let h_hash = blake3::hash(&comp_http1.bytes).to_hex().to_string();
        let d_hash = blake3::hash(&comp_dns.bytes).to_hex().to_string();
        log(&format!(
            "[full-parser] status: {} http1={}B/{}… dns={}B/{}… depth={http1_depth}/{dns_depth}",
            if failures.is_empty() {
                "PASS (execution agreement)"
            } else {
                "FAIL"
            },
            comp_http1.bytes.len(),
            &h_hash[..16],
            comp_dns.bytes.len(),
            &d_hash[..16],
        ));
        log("[full-parser] note: agreement is corpus-tested, not a ∀-input refinement theorem; T1 requires universalBytesExecution");
        for f in &failures {
            log(&format!("[full-parser] FAIL {}: {}", f.code, f.message));
        }
    }

    if fatal_count > 0 {
        Err(format!(
            "full-parser refinement gate failed with {fatal_count} fatal failure(s)"
        ))
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kat_oracles_match_all_lean_literals() {
        let (kats_http, kats_dns) = kat_vectors();
        let exp_http = kat_expected_http1();
        for v in &kats_http {
            assert_eq!(
                http1_outputs(v.op, &v.bytes),
                *exp_http.get(v.label.as_str()).expect("http1 kat expected"),
                "mismatch on {}",
                v.label
            );
        }
        let exp_dns = kat_expected_dns();
        for v in &kats_dns {
            assert_eq!(
                dns_outputs(v.op, &v.bytes),
                *exp_dns.get(v.label.as_str()).expect("dns kat expected"),
                "mismatch on {}",
                v.label
            );
        }
    }

    #[test]
    fn extractors_parse_bytes_and_depth_and_reject_missing() {
        let src = "def http1ShippedBytes : List UInt8 := [\n  0x55, 0x48, 0xff\n]\ndef http1ProofDepth : ParserProofDepth := .observedBytesKAT\n";
        assert_eq!(
            extract_uint8_list(src, "http1ShippedBytes").expect("bytes"),
            vec![0x55, 0x48, 0xff]
        );
        assert_eq!(
            extract_depth(src, "http1ProofDepth").expect("depth"),
            "observedBytesKAT"
        );
        assert!(extract_uint8_list(src, "missingBytes").is_err());
        assert!(extract_depth(src, "missingDepth").is_err());
    }

    #[test]
    fn release_claim_fails_closed_when_transport_file_missing_or_corrupted() {
        let tmp = crate::create_private_temp_dir("noble-fpr-transport-unit")
            .expect("create private temp dir");
        let rel_path = tmp.join("release_bundle.rs");
        fs::write(
            &rel_path,
            r#"
pub const PARSE_MANIFEST_VERIFICATION_TIER: &str = AUTHENTICATED_BYTES_TIER;
pub const PARSE_MANIFEST_EVIDENCE_SCOPE: &str = "authenticated_bytes_only";
pub const PARSE_MANIFEST_SEMANTIC_ADMISSION: bool = false;
symbol: "noble_http1_req_parse", verification_tier: AUTHENTICATED_BYTES_TIER, evidence_scope: "spec_only_no_compiled_byte_refinement"
symbol: "noble_dns_wire_parse", verification_tier: AUTHENTICATED_BYTES_TIER, evidence_scope: "spec_only_no_compiled_byte_refinement"
"#,
        )
        .expect("write release fixture");

        // 1. Missing transport file MUST fail closed (never default to AUTHENTICATED_BYTES)
        let missing = tmp.join("missing_transport.rs");
        let err_missing = check_release_claim(
            &tmp,
            Some(&rel_path),
            Some(&missing),
            "observedBytesKAT",
            "observedBytesKAT",
        )
        .expect_err("missing transport file must fail closed");
        assert!(
            err_missing.contains("E_TRANSPORT_SCRIPT_UNREADABLE"),
            "unexpected err: {err_missing}"
        );

        // 2. Corrupted / tierless transport file MUST fail closed
        let corrupt = tmp.join("corrupt_transport.rs");
        fs::write(&corrupt, "// no tier declaration here\n").expect("write corrupt fixture");
        let err_corrupt = check_release_claim(
            &tmp,
            Some(&rel_path),
            Some(&corrupt),
            "observedBytesKAT",
            "observedBytesKAT",
        )
        .expect_err("transport file without AUTHENTICATED_BYTES_TIER must fail closed");
        assert!(
            err_corrupt.contains("E_TRANSPORT_TIER_MISSING"),
            "unexpected err: {err_corrupt}"
        );

        // 3. Valid transport file succeeds cleanly
        let valid = tmp.join("valid_transport.rs");
        fs::write(
            &valid,
            "pub const AUTHENTICATED_BYTES_TIER: &str = \"AUTHENTICATED_BYTES\";\n",
        )
        .expect("write valid fixture");
        let (_, unsupported) = check_release_claim(
            &tmp,
            Some(&rel_path),
            Some(&valid),
            "observedBytesKAT",
            "observedBytesKAT",
        )
        .expect("valid transport fixture must pass");
        assert!(!unsupported);

        crate::remove_dir_all_checked(&tmp).expect("cleanup temp dir");
    }
}
