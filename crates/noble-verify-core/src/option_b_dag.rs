#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Option B C1 AST/DAG parser and verifier.
//!
//! Parses raw Lean 4.35 `leanexport` NDJSON (`&[u8]`) with ZERO `serde`, ZERO OS/POSIX calls,
//! ZERO `unsafe`, and ZERO `#[allow(...)]`. Enforces:
//! - Strict JSON syntax, duplicate-key rejection, UTF-8 validity, and bounded nesting depth.
//! - Transitive Merkle declaration digests bit-exact with `noble-pcc`'s `OPTB_BASE_DECL_DIGEST_DOMAIN`
//!   (`"noble-pcc-optb-base-decl/v1"`).
//! - Permitted kernel axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`
//!   (`E_NOSTD_OPTB_FORBIDDEN_AXIOM`).
//! - Exact monomorphic theorem root presence & structural AST equality (`E_NOSTD_OPTB_STMT_MISMATCH`).
//! - C1 value-binding closure over all reachable non-base constants (`ExactDefValueAst` and
//!   `ByteListMatchingBlake3`, rejecting any unbound non-base constant with
//!   `E_NOSTD_OPTB_UNBOUND_CONST`).
//! - Pinned base declaration Merkle digests & protected-namespace anti-injection
//!   (`E_NOSTD_OPTB_BASE_DIGEST_MISMATCH`).

use alloc::{
    borrow::Cow,
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    rc::Rc,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::{cmp::Ordering, fmt};

use noble_pcc_elf_core::dag_scc_core::{
    validate_ind_block_membership, IndBlockMemberDesc, IndBlockMemberKind,
};
use noble_pcc_elf_core::tcb_parsers::export_dag_parse_core::{
    check_export_id_insert, check_export_json_depth, check_ndjson_record_eof,
    check_parent_ref_strictly_prior, decode_hex32_nostd, is_canonical_nat_val_bytes,
    validate_export_str_segment, validate_ndjson_line_len,
};
use noble_pcc_elf_core::tcb_parsers::strict_json_core::{parse_hex4_at, skip_json_ws};

/// Domain separation tag for Option B pinned base declaration structural digests
/// (bit-exact with `crates/noble-pcc/src/release/option_b_sandbox.rs`).
pub const OPTB_BASE_DECL_DIGEST_DOMAIN: &str = "noble-pcc-optb-base-decl/v1";

/// Exact set of permitted kernel axioms in canonical Noble Option B exports.
pub const NOSTD_PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Compiled-in Lean 4.35 transitive Merkle digests for the 3 permitted axioms.
pub const NOSTD_PINNED_PERMITTED_AXIOM_PINS: [(&str, &str); 3] = [
    (
        "propext",
        "058ed42bc1c2439945697caed0a1d80585771f64ffaf84e93b7e971ff334f97a",
    ),
    (
        "Classical.choice",
        "33f85606a192824cba6fbde975f0d53a9f4641e51331fe90d80fb2fd37b65b52",
    ),
    (
        "Quot.sound",
        "a61d69833baf16308cb4655d5ee1ab263ffe73bd63f850f5f329e7b940ddd651",
    ),
];

/// Domain separation tag for pinning every `ExportDeclDetail` field (`Ind`/`Ctor`/`Rec`,
/// including all `Rec.rules` RHS expression digests) of the pinned Lean 4.35 `Init` nested
/// inductive `Lean.Syntax`.
pub(crate) const PINNED_NESTED_DETAIL_DOMAIN: &str = "noble-lean435-nested-detail/v1";

/// Compiled-in Lean 4.35 `(name, OPTB_BASE_DECL_DIGEST_DOMAIN, noble-lean435-nested-detail/v1)`
/// pins for the `Init` nested inductive `Lean.Syntax` (`num_nested = 2`, pulled in by `Init`'s
/// `autoParam` terms on `Std.LinearOrderPackage.ofLE` and `LawfulGetElem`).
///
/// Both the transitive structural digest AND every `ExportDeclDetail` field (including `Ind`
/// `ctors`/`num_nested`, `Ctor` `induct`/`cidx`/`num_fields`, and `Rec` `num_params`/`num_indices`/
/// `num_motives`/`num_minors`/`k`/`all`/`rules[ctor, nfields, rhs]`) MUST match bit-exact.
/// Any unpinned or tampered `num_nested != 0` inductive, constructor, or recursor is ALWAYS
/// rejected fail-closed.
pub(crate) const PINNED_LEAN435_NESTED_INDUCTIVE_DECLS: [(&str, &str, &str); 8] = [
    (
        "Lean.Syntax",
        "df08f23b1d5b7c72aca88e535329629800eeb3572992642ca43bc9448675be8a",
        "f028cf80c2593582e1ce36d60887b08add9d737538c4c0fe773e9ec6cd2f7650",
    ),
    (
        "Lean.Syntax.missing",
        "dff9f846f1f0144c4b12df1d75a28b357942cd8f356a746865416e6b6ca4b544",
        "b9cc873a15f34ea928788ca4f742e51b89e788b31f5d8458c7742360b5f77aa6",
    ),
    (
        "Lean.Syntax.node",
        "fafe74df159d179b93950ad7eee3d384c1b69278e3c669976ae21a7c03461fbf",
        "02694acb56d001db5766b1ec7b4434e3f22a4868912b396833e8027b5dcdfa46",
    ),
    (
        "Lean.Syntax.atom",
        "21285514b13721913f4928459c9e2f3400b761d8dbd49c12fbaa43fa2b78b26e",
        "b3ac19fd98756add6b44e1e4f2b2533ab66ade1ceb5f498f3fed7189b81888a1",
    ),
    (
        "Lean.Syntax.ident",
        "cdc51db1cd537f9973dff35e204f569be739d628635f0978f520626fe202269f",
        "c053566d96b4a576991623b8c6e2dad100eb6f0a1df7a361b8b69fe54faf799c",
    ),
    (
        "Lean.Syntax.rec",
        "d1fff1bb4e7356b94575c4a0bcededbb847cffba4be4f762eb28eed6fe65eabe",
        "05c1a3cdfbab3e93d0990dc4c2f84f249cca1907a61636dd43a05aa4fa636fb5",
    ),
    (
        "Lean.Syntax.rec_1",
        "167a457e1e1ebabe0e194d0d6ecdd109acdcc2153d2bdb2fa971786565730859",
        "59666968e2830bb527d2056aff402def52f883253b90b81e4e7c3584cc2045a7",
    ),
    (
        "Lean.Syntax.rec_2",
        "5fa54834c93551ac9dc72b5e4495fa25e24abfb4278727d44c918b868773c02c",
        "216f4be7836e541bddbafd1d9698d335afdfa24dc941e857ec0961d0737d7afd",
    ),
];

/// Hard upper bound on JSON object/array nesting depth per NDJSON line.
pub const MAX_NOSTD_JSON_DEPTH: usize = 64;

/// Hard upper bound on expression/declaration traversal depth.
pub const MAX_NOSTD_EXPR_DEPTH: usize = 2048;

/// Hard upper bound on any single NDJSON line (16 MiB).
pub const MAX_NOSTD_NDJSON_LINE_BYTES: usize = 16 * 1024 * 1024;

/// Hard upper bound on concrete bytes decoded from `ByteListMatchingBlake3` (1 MiB).
pub const MAX_NOSTD_DECODED_ARTIFACT_BYTES: usize = 1024 * 1024;

/// Denial code: malformed NDJSON, duplicate index, dangling ref, unsafe decl, or budget exceeded.
pub const E_NOSTD_OPTB_PARSE_INVALID: &str = "E_NOSTD_OPTB_PARSE_INVALID";
/// Denial code: non-canonical or malformed `natVal` decimal literal (empty, non-digit, or leading zero).
pub const E_NOSTD_OPTB_INVALID_NAT_LIT: &str = "E_NOSTD_OPTB_INVALID_NAT_LIT";
/// Denial code: export declares a forbidden axiom (e.g. `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
pub const E_NOSTD_OPTB_FORBIDDEN_AXIOM: &str = "E_NOSTD_OPTB_FORBIDDEN_AXIOM";
/// Denial code: required target theorem is absent or universe-polymorphic.
pub const E_NOSTD_OPTB_THEOREM_MISSING: &str = "E_NOSTD_OPTB_THEOREM_MISSING";
/// Denial code: exported theorem type AST disagrees with consumer-owned expected statement.
pub const E_NOSTD_OPTB_STMT_MISMATCH: &str = "E_NOSTD_OPTB_STMT_MISMATCH";
/// Denial code: target theorem or bound def references an unbound non-base constant.
pub const E_NOSTD_OPTB_UNBOUND_CONST: &str = "E_NOSTD_OPTB_UNBOUND_CONST";
/// Denial code: pinned base declaration missing, Merkle digest mismatch, or injected protected-namespace decl.
pub const E_NOSTD_OPTB_BASE_DIGEST_MISMATCH: &str = "E_NOSTD_OPTB_BASE_DIGEST_MISMATCH";
/// Denial code: consumer-bound `def` is missing, polymorphic, or disagrees with `ExactDefValueAst`.
pub const E_NOSTD_OPTB_DEF_VALUE_MISMATCH: &str = "E_NOSTD_OPTB_DEF_VALUE_MISMATCH";
/// Denial code: `ByteListMatchingBlake3` decode failure, length mismatch, or BLAKE3 digest mismatch.
pub const E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH: &str = "E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH";

/// Fail-closed error emitted by the `#![no_std]` Option B DAG parser and C1 auditor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBNoStdError {
    pub code: &'static str,
    pub message: String,
}

impl OptionBNoStdError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for OptionBNoStdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

pub(crate) fn is_canonical_decimal_nat(s: &str) -> bool {
    is_canonical_nat_val_bytes(s.as_bytes())
}

fn encode_hex32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

/// Decode a 64-char hex string into a 32-byte digest (fail-closed, Verus-verified).
pub fn decode_hex32_strict(hex: &str) -> Result<[u8; 32], OptionBNoStdError> {
    decode_hex32_nostd(hex.as_bytes()).map_err(|_| {
        OptionBNoStdError::new(
            E_NOSTD_OPTB_PARSE_INVALID,
            format!("invalid 64-char hex digest (len={})", hex.len()),
        )
    })
}

// ============================================================================
// 1. Strict Zero-Serde #![no_std] Streaming JSON Cursor
// ============================================================================

struct NdjsonCursor<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line_no: usize,
}

impl<'a> NdjsonCursor<'a> {
    fn new(src: &'a str, line_no: usize) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            line_no,
        }
    }

    fn err(&self, msg: &str) -> OptionBNoStdError {
        OptionBNoStdError::new(
            E_NOSTD_OPTB_PARSE_INVALID,
            format!("NDJSON line {} col {}: {msg}", self.line_no, self.pos),
        )
    }

    #[inline]
    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn skip_ws(&mut self) {
        self.pos = skip_json_ws(self.bytes, self.pos);
    }

    fn expect_byte(&mut self, expected: u8) -> Result<(), OptionBNoStdError> {
        self.skip_ws();
        match self.peek() {
            Some(b) if b == expected => {
                self.pos = self.pos.saturating_add(1);
                Ok(())
            }
            Some(_) | None => Err(self.err(&format!("expected `{}`", expected as char))),
        }
    }

    fn expect_eof(&mut self) -> Result<(), OptionBNoStdError> {
        check_ndjson_record_eof(self.bytes, self.pos)
            .map_err(|_| self.err("trailing tokens after NDJSON record"))?;
        self.pos = self.bytes.len();
        Ok(())
    }

    fn parse_hex4(&mut self) -> Result<u16, OptionBNoStdError> {
        let val = parse_hex4_at(self.bytes, self.pos)
            .map_err(|_| self.err("invalid or truncated \\uXXXX escape"))?;
        self.pos = self.pos.saturating_add(4);
        Ok(val)
    }

    fn parse_string_cow(&mut self) -> Result<Cow<'a, str>, OptionBNoStdError> {
        self.skip_ws();
        self.expect_byte(b'"')?;
        let start = self.pos;
        while let Some(&b) = self.bytes.get(self.pos) {
            if b == b'"' {
                let s = &self.src[start..self.pos];
                self.pos = self.pos.saturating_add(1);
                return Ok(Cow::Borrowed(s));
            }
            if b == b'\\' {
                break;
            }
            if b < 0x20 {
                return Err(self.err("unescaped control character in JSON string"));
            }
            self.pos = self.pos.saturating_add(1);
        }
        let mut out = String::from(&self.src[start..self.pos]);
        while let Some(&b) = self.bytes.get(self.pos) {
            match b {
                b'"' => {
                    self.pos = self.pos.saturating_add(1);
                    return Ok(Cow::Owned(out));
                }
                b'\\' => {
                    self.pos = self.pos.saturating_add(1);
                    let esc = self.peek().ok_or_else(|| self.err("truncated escape"))?;
                    self.pos = self.pos.saturating_add(1);
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        b'u' => {
                            let code = self.parse_hex4()?;
                            let cp = if (0xD800..=0xDBFF).contains(&code) {
                                if self.bytes.get(self.pos..self.pos.saturating_add(2))
                                    != Some(b"\\u")
                                {
                                    return Err(self.err("lone high surrogate"));
                                }
                                self.pos = self.pos.saturating_add(2);
                                let lo = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&lo) {
                                    return Err(self.err("invalid low surrogate"));
                                }
                                u32::saturating_add(
                                    0x10000,
                                    ((code as u32).saturating_sub(0xD800) << 10)
                                        | (lo as u32).saturating_sub(0xDC00),
                                )
                            } else if (0xDC00..=0xDFFF).contains(&code) {
                                return Err(self.err("lone low surrogate"));
                            } else {
                                code as u32
                            };
                            let ch = char::from_u32(cp)
                                .ok_or_else(|| self.err("invalid unicode scalar"))?;
                            out.push(ch);
                        }
                        _ => return Err(self.err("invalid JSON string escape")),
                    }
                }
                c if c < 0x20 => {
                    return Err(self.err("unescaped control character in JSON string"));
                }
                _ => {
                    let ch = self.src[self.pos..]
                        .chars()
                        .next()
                        .ok_or_else(|| self.err("invalid UTF-8"))?;
                    self.pos = self.pos.saturating_add(ch.len_utf8());
                    out.push(ch);
                }
            }
        }
        Err(self.err("unterminated JSON string"))
    }

    fn parse_u64(&mut self) -> Result<u64, OptionBNoStdError> {
        self.skip_ws();
        let start = self.pos;
        match self.peek() {
            Some(b'0') => {
                self.pos = self.pos.saturating_add(1);
                if self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    return Err(self.err("leading zero in integer"));
                }
            }
            Some(b'1'..=b'9') => {
                self.pos = self.pos.saturating_add(1);
                while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    self.pos = self.pos.saturating_add(1);
                }
            }
            Some(_) | None => return Err(self.err("expected unsigned JSON integer")),
        }
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err(self.err("expected integer, found float/exponent"));
        }
        self.src[start..self.pos]
            .parse::<u64>()
            .map_err(|_| self.err("u64 overflow"))
    }

    fn parse_bool(&mut self) -> Result<bool, OptionBNoStdError> {
        self.skip_ws();
        if self.bytes.get(self.pos..self.pos.saturating_add(4)) == Some(b"true") {
            self.pos = self.pos.saturating_add(4);
            Ok(true)
        } else if self.bytes.get(self.pos..self.pos.saturating_add(5)) == Some(b"false") {
            self.pos = self.pos.saturating_add(5);
            Ok(false)
        } else {
            Err(self.err("expected JSON boolean"))
        }
    }

    fn parse_object<F: FnMut(&mut Self, &str) -> Result<(), OptionBNoStdError>>(
        &mut self,
        depth: usize,
        mut on_field: F,
    ) -> Result<usize, OptionBNoStdError> {
        if check_export_json_depth(depth).is_err() && depth > MAX_NOSTD_JSON_DEPTH {
            return Err(self.err("JSON nesting depth limit exceeded"));
        }
        self.skip_ws();
        self.expect_byte(b'{')?;
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos = self.pos.saturating_add(1);
            return Ok(0);
        }
        let mut seen: Vec<Cow<'a, str>> = Vec::with_capacity(6);
        loop {
            let key = self.parse_string_cow()?;
            if seen.iter().any(|k| k.as_ref() == key.as_ref()) {
                return Err(self.err(&format!("duplicate JSON key `{key}`")));
            }
            seen.push(key);
            self.skip_ws();
            self.expect_byte(b':')?;
            let key_ref = seen[seen.len().saturating_sub(1)].as_ref();
            on_field(self, key_ref)?;
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos = self.pos.saturating_add(1);
                    self.skip_ws();
                }
                Some(b'}') => {
                    self.pos = self.pos.saturating_add(1);
                    return Ok(seen.len());
                }
                Some(_) | None => return Err(self.err("expected `,` or `}` in JSON object")),
            }
        }
    }

    fn parse_array<F: FnMut(&mut Self, usize) -> Result<(), OptionBNoStdError>>(
        &mut self,
        depth: usize,
        mut on_elem: F,
    ) -> Result<usize, OptionBNoStdError> {
        if depth > MAX_NOSTD_JSON_DEPTH {
            return Err(self.err("JSON nesting depth limit exceeded"));
        }
        self.skip_ws();
        self.expect_byte(b'[')?;
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos = self.pos.saturating_add(1);
            return Ok(0);
        }
        let mut idx = 0usize;
        loop {
            on_elem(self, idx)?;
            idx = idx.saturating_add(1);
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos = self.pos.saturating_add(1);
                    self.skip_ws();
                }
                Some(b']') => {
                    self.pos = self.pos.saturating_add(1);
                    return Ok(idx);
                }
                Some(_) | None => return Err(self.err("expected `,` or `]` in JSON array")),
            }
        }
    }

    fn parse_u64_pair(&mut self, depth: usize) -> Result<(u64, u64), OptionBNoStdError> {
        let mut pair = [0u64; 2];
        let n = self.parse_array(depth, |c, i| {
            if i >= 2 {
                return Err(c.err("expected 2-element integer array"));
            }
            pair[i] = c.parse_u64()?;
            Ok(())
        })?;
        if n != 2 {
            return Err(self.err("expected 2-element integer array"));
        }
        Ok((pair[0], pair[1]))
    }

    fn parse_u64_vec(&mut self, depth: usize) -> Result<Vec<u64>, OptionBNoStdError> {
        let mut out = Vec::new();
        self.parse_array(depth, |c, _| {
            out.push(c.parse_u64()?);
            Ok(())
        })?;
        Ok(out)
    }

    fn skip_value(&mut self, depth: usize) -> Result<(), OptionBNoStdError> {
        if depth > MAX_NOSTD_JSON_DEPTH {
            return Err(self.err("JSON nesting depth limit exceeded"));
        }
        self.skip_ws();
        match self.peek() {
            Some(b'{') => {
                self.parse_object(depth.saturating_add(1), |c, _| {
                    c.skip_value(depth.saturating_add(1))
                })?;
                Ok(())
            }
            Some(b'[') => {
                self.parse_array(depth.saturating_add(1), |c, _| {
                    c.skip_value(depth.saturating_add(1))
                })?;
                Ok(())
            }
            Some(b'"') => {
                let _ = self.parse_string_cow()?;
                Ok(())
            }
            Some(b't' | b'f') => {
                let _ = self.parse_bool()?;
                Ok(())
            }
            Some(b'n')
                if self.bytes.get(self.pos..self.pos.saturating_add(4)) == Some(b"null") =>
            {
                self.pos = self.pos.saturating_add(4);
                Ok(())
            }
            Some(b'-' | b'0'..=b'9') => {
                if self.peek() == Some(b'-') {
                    self.pos = self.pos.saturating_add(1);
                }
                match self.peek() {
                    Some(b'0') => {
                        self.pos = self.pos.saturating_add(1);
                        if self.peek().is_some_and(|b| b.is_ascii_digit()) {
                            return Err(self.err("leading zero"));
                        }
                    }
                    Some(b'1'..=b'9') => {
                        self.pos = self.pos.saturating_add(1);
                        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                            self.pos = self.pos.saturating_add(1);
                        }
                    }
                    Some(_) | None => return Err(self.err("malformed JSON number")),
                }
                if self.peek() == Some(b'.') {
                    self.pos = self.pos.saturating_add(1);
                    if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
                        return Err(self.err("malformed JSON fraction"));
                    }
                    while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                        self.pos = self.pos.saturating_add(1);
                    }
                }
                if matches!(self.peek(), Some(b'e' | b'E')) {
                    self.pos = self.pos.saturating_add(1);
                    if matches!(self.peek(), Some(b'+' | b'-')) {
                        self.pos = self.pos.saturating_add(1);
                    }
                    if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
                        return Err(self.err("malformed JSON exponent"));
                    }
                    while self.peek().is_some_and(|b| b.is_ascii_digit()) {
                        self.pos = self.pos.saturating_add(1);
                    }
                }
                Ok(())
            }
            Some(_) | None => Err(self.err("unexpected token in JSON value")),
        }
    }
}

// ============================================================================
// 2. Interned Lean Name Arena (Exact Parity with option_b_sandbox.rs)
// ============================================================================

const SEG_ANON: u8 = 0;
const SEG_STR: u8 = 1;
const SEG_NUM: u8 = 2;

#[derive(Clone, Copy, Debug)]
struct NameEntry {
    parent: u32,
    seg_kind: u8,
    depth: u16,
    seg_off: u32,
    seg_len: u32,
    num_val: u64,
}

fn fnv1a_name_key(parent: u32, seg_kind: u8, bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in parent
        .to_le_bytes()
        .into_iter()
        .chain(core::iter::once(seg_kind))
        .chain(bytes.iter().copied())
    {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// Compact interned Lean hierarchical name arena (`Name.anonymous` = `0`).
#[derive(Clone, Debug)]
pub struct ExportNameArena {
    entries: Vec<NameEntry>,
    str_slab: Vec<u8>,
    intern_table: Vec<u32>,
    dense_ids: Vec<u32>,
    sparse_ids: BTreeMap<u64, u32>,
}

impl ExportNameArena {
    fn new() -> Self {
        Self {
            entries: vec![NameEntry {
                parent: 0,
                seg_kind: SEG_ANON,
                depth: 0,
                seg_off: 0,
                seg_len: 0,
                num_val: 0,
            }],
            str_slab: Vec::new(),
            intern_table: vec![u32::MAX; 1024],
            dense_ids: vec![0],
            sparse_ids: BTreeMap::new(),
        }
    }

    fn seg_str(&self, e: NameEntry) -> &str {
        let start = e.seg_off as usize;
        let end = start.saturating_add(e.seg_len as usize);
        core::str::from_utf8(&self.str_slab[start..end]).unwrap_or("")
    }

    fn rehash(&mut self) {
        let new_cap = self.intern_table.len().saturating_mul(2);
        let mask = new_cap.saturating_sub(1);
        let mut table = vec![u32::MAX; new_cap];
        for (idx, &e) in self.entries.iter().enumerate().skip(1) {
            let h = if e.seg_kind == SEG_STR {
                fnv1a_name_key(e.parent, SEG_STR, self.seg_str(e).as_bytes())
            } else {
                fnv1a_name_key(e.parent, SEG_NUM, &e.num_val.to_le_bytes())
            };
            let mut slot = (h as usize) & mask;
            while table[slot] != u32::MAX {
                slot = slot.saturating_add(1) & mask;
            }
            if let Ok(idx_u32) = u32::try_from(idx) {
                table[slot] = idx_u32;
            }
        }
        self.intern_table = table;
    }

    fn probe(&self, parent: u32, seg_kind: u8, bytes: &[u8], num_val: u64) -> (usize, Option<u32>) {
        let mask = self.intern_table.len().saturating_sub(1);
        let mut slot = (fnv1a_name_key(parent, seg_kind, bytes) as usize) & mask;
        loop {
            let cur = self.intern_table[slot];
            if cur == u32::MAX {
                return (slot, None);
            }
            let e = self.entries[cur as usize];
            if e.parent == parent
                && e.seg_kind == seg_kind
                && ((seg_kind == SEG_STR && self.seg_str(e).as_bytes() == bytes)
                    || (seg_kind == SEG_NUM && e.num_val == num_val))
            {
                return (slot, Some(cur));
            }
            slot = slot.saturating_add(1) & mask;
        }
    }

    fn intern(
        &mut self,
        parent: u32,
        seg_kind: u8,
        seg_bytes: &[u8],
        num_val: u64,
    ) -> Result<u32, OptionBNoStdError> {
        let key_bytes = if seg_kind == SEG_STR {
            seg_bytes
        } else {
            &num_val.to_le_bytes()
        };
        if let (_, Some(id)) = self.probe(parent, seg_kind, key_bytes, num_val) {
            return Ok(id);
        }
        if self.entries.len().saturating_mul(2) >= self.intern_table.len() {
            self.rehash();
        }
        let depth = self.entries[parent as usize]
            .depth
            .checked_add(1)
            .ok_or_else(|| {
                OptionBNoStdError::new(
                    E_NOSTD_OPTB_PARSE_INVALID,
                    "Lean name segment depth overflow",
                )
            })?;
        let (seg_off, seg_len) = if seg_kind == SEG_STR {
            let off = u32::try_from(self.str_slab.len()).map_err(|_| {
                OptionBNoStdError::new(E_NOSTD_OPTB_PARSE_INVALID, "name string slab overflow")
            })?;
            let len = u32::try_from(seg_bytes.len()).map_err(|_| {
                OptionBNoStdError::new(E_NOSTD_OPTB_PARSE_INVALID, "name segment length overflow")
            })?;
            self.str_slab.extend_from_slice(seg_bytes);
            (off, len)
        } else {
            (0, 0)
        };
        let id = u32::try_from(self.entries.len()).map_err(|_| {
            OptionBNoStdError::new(E_NOSTD_OPTB_PARSE_INVALID, "name count overflow")
        })?;
        self.entries.push(NameEntry {
            parent,
            seg_kind,
            depth,
            seg_off,
            seg_len,
            num_val,
        });
        let (slot, _) = self.probe(parent, seg_kind, key_bytes, num_val);
        self.intern_table[slot] = id;
        Ok(id)
    }

    pub fn get_by_export_id(&self, export_id: u64) -> Option<u32> {
        usize::try_from(export_id)
            .ok()
            .and_then(|i| self.dense_ids.get(i).copied())
            .or_else(|| self.sparse_ids.get(&export_id).copied())
    }

    fn bind_export_id(
        &mut self,
        export_id: u64,
        canon: u32,
        line_no: usize,
    ) -> Result<(), OptionBNoStdError> {
        let is_dense = check_export_id_insert(
            export_id,
            self.dense_ids.len(),
            !self.sparse_ids.is_empty(),
            self.get_by_export_id(export_id).is_some(),
        )
        .map_err(|_| {
            OptionBNoStdError::new(
                E_NOSTD_OPTB_PARSE_INVALID,
                format!("duplicate name index `in`: {export_id} at line {line_no}"),
            )
        })?;
        if is_dense {
            self.dense_ids.push(canon);
        } else {
            self.sparse_ids.insert(export_id, canon);
        }
        Ok(())
    }

    pub fn lookup_dotted(&self, dotted: &str) -> Option<u32> {
        if dotted.is_empty() {
            return Some(0);
        }
        let mut cur = 0u32;
        for seg in dotted.split('.') {
            cur = self.probe(cur, SEG_STR, seg.as_bytes(), 0).1?;
        }
        Some(cur)
    }

    pub fn matches_dotted_str(&self, mut cur: u32, expected: &str) -> bool {
        if expected.is_empty() {
            return cur == 0;
        }
        for seg in expected.rsplit('.') {
            if cur == 0 {
                return false;
            }
            let e = self.entries[cur as usize];
            if e.seg_kind != SEG_STR || self.seg_str(e) != seg {
                return false;
            }
            cur = e.parent;
        }
        cur == 0
    }

    pub fn in_protected_namespace(&self, canon: u32, prefix: &str) -> bool {
        let trimmed = prefix.trim_end_matches('.');
        if trimmed.is_empty() {
            return false;
        }
        let prefix_len = trimmed
            .bytes()
            .filter(|&b| b == b'.')
            .count()
            .saturating_add(1);
        let depth = self.entries[canon as usize].depth as usize;
        if depth < prefix_len {
            return false;
        }
        let mut cur = canon;
        for _ in 0..depth.saturating_sub(prefix_len) {
            cur = self.entries[cur as usize].parent;
        }
        for seg in trimmed.rsplit('.') {
            let e = self.entries[cur as usize];
            if e.seg_kind != SEG_STR || self.seg_str(e) != seg {
                return false;
            }
            cur = e.parent;
        }
        true
    }

    fn collect_chain(&self, mut canon: u32) -> Vec<u32> {
        let mut buf = Vec::with_capacity(self.entries[canon as usize].depth as usize);
        while canon != 0 {
            buf.push(canon);
            canon = self.entries[canon as usize].parent;
        }
        buf.reverse();
        buf
    }

    pub fn cmp_names(&self, a: u32, b: u32) -> Ordering {
        if a == b {
            return Ordering::Equal;
        }
        let (ca, cb) = (self.collect_chain(a), self.collect_chain(b));
        for (&ia, &ib) in ca.iter().zip(cb.iter()) {
            let (ea, eb) = (self.entries[ia as usize], self.entries[ib as usize]);
            let ord = match (ea.seg_kind, eb.seg_kind) {
                (SEG_STR, SEG_STR) => self.seg_str(ea).cmp(self.seg_str(eb)),
                (SEG_NUM, SEG_NUM) => ea.num_val.cmp(&eb.num_val),
                (SEG_STR, SEG_NUM) => Ordering::Less,
                (SEG_NUM, SEG_STR) => Ordering::Greater,
                _ => Ordering::Equal,
            };
            if ord != Ordering::Equal {
                return ord;
            }
        }
        ca.len().cmp(&cb.len())
    }

    pub fn hash_into(&self, canon: u32, hasher: &mut blake3::Hasher) {
        let chain = self.collect_chain(canon);
        hasher.update(&(chain.len() as u64).to_le_bytes());
        for id in chain {
            let e = self.entries[id as usize];
            if e.seg_kind == SEG_STR {
                let s = self.seg_str(e);
                hasher.update(&[1u8]);
                hasher.update(&(s.len() as u64).to_le_bytes());
                hasher.update(s.as_bytes());
            } else {
                hasher.update(&[2u8]);
                hasher.update(&e.num_val.to_le_bytes());
            }
        }
    }

    pub fn display(&self, canon: u32) -> String {
        let mut out = String::new();
        for (i, id) in self.collect_chain(canon).into_iter().enumerate() {
            if i > 0 {
                out.push('.');
            }
            let e = self.entries[id as usize];
            if e.seg_kind == SEG_STR {
                out.push_str(self.seg_str(e));
            } else {
                out.push('#');
                out.push_str(&e.num_val.to_string());
            }
        }
        out
    }
}

// ============================================================================
// 3. ExportDag Representation (Levels, Expressions, Declarations)
// ============================================================================

/// Lean 4.35 universe level AST node (`il`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportLevel {
    Zero,
    Succ(u64),
    Max(u64, u64),
    IMax(u64, u64),
    Param(u32),
}

#[derive(Clone, Copy, Debug)]
struct LevelRecord {
    level: ExportLevel,
    digest: [u8; 32],
    nat_val: u32,
}

/// Lean 4.35 binder annotation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

/// Lean 4.35 literal (`natVal` / `strVal`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportLit {
    NatVal(String),
    StrVal(String),
}

/// Lean 4.35 expression AST node (`ie`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportExpr {
    BVar(u64),
    Sort(u64),
    Const {
        name: u32,
        us: Vec<u64>,
    },
    App {
        fn_expr: u64,
        arg_expr: u64,
    },
    Lam {
        binder_name: u32,
        binder_info: BinderInfo,
        ty: u64,
        body: u64,
    },
    ForallE {
        binder_name: u32,
        binder_info: BinderInfo,
        ty: u64,
        body: u64,
    },
    LetE {
        decl_name: u32,
        ty: u64,
        val: u64,
        body: u64,
        nondep: bool,
    },
    Lit(ExportLit),
    Proj {
        type_name: u32,
        idx: u64,
        struct_expr: u64,
    },
    MData {
        inner: u64,
    },
}

#[derive(Clone, Debug)]
struct ExprRecord {
    expr: ExportExpr,
    digest: [u8; 32],
}

/// Declaration kind in a Lean 4.35 export DAG.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportDeclKind {
    Axiom,
    Def,
    Thm,
    Opaque,
    Quot,
    Ind,
    Ctor,
    Rec,
}

impl ExportDeclKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Axiom => "axiom",
            Self::Def => "def",
            Self::Thm => "thm",
            Self::Opaque => "opaque",
            Self::Quot => "quot",
            Self::Ind => "ind",
            Self::Ctor => "ctor",
            Self::Rec => "rec",
        }
    }
}

/// Lean 4.35 definition reducibility hints (`def.hints`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReducibilityHint {
    Opaque,
    Abbrev,
    Regular(u32),
}

/// Lean 4.35 quotient declaration kind (`quot.kind`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

/// Single constructor reduction rule inside an inductive recursor (`rec.rules`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExportRecRule {
    pub ctor: u32,
    pub nfields: u64,
    pub rhs: u64,
}

/// Kind-specific metadata attached to an [`ExportDecl`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportDeclDetail {
    Axiom,
    Def {
        hints: ReducibilityHint,
    },
    Thm,
    Opaque,
    Quot {
        quot_kind: QuotKind,
    },
    Ind {
        num_params: u64,
        num_indices: u64,
        all: Vec<u32>,
        ctors: Vec<u32>,
        is_rec: bool,
        is_reflexive: bool,
        num_nested: u64,
    },
    Ctor {
        induct: u32,
        cidx: u64,
        num_params: u64,
        num_fields: u64,
    },
    Rec {
        all: Vec<u32>,
        num_params: u64,
        num_indices: u64,
        num_motives: u64,
        num_minors: u64,
        rules: Vec<ExportRecRule>,
        k: bool,
    },
}

/// Parsed declaration inside an [`ExportDag`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportDecl {
    pub name: u32,
    pub kind: ExportDeclKind,
    pub level_params: Vec<u32>,
    pub type_expr: u64,
    pub value_expr: Option<u64>,
    pub detail: ExportDeclDetail,
}

/// Complete `#![no_std]` parsed Lean 4.35 `leanexport` DAG.
#[derive(Clone, Debug)]
pub struct ExportDag {
    names: ExportNameArena,
    levels: BTreeMap<u64, LevelRecord>,
    exprs: BTreeMap<u64, ExprRecord>,
    decls: BTreeMap<u32, ExportDecl>,
    decl_order: Vec<u32>,
    inductive_siblings: BTreeMap<u32, Vec<u32>>,
    axioms: BTreeSet<u32>,
    format_version: Option<String>,
    top_level_decl_count: usize,
    raw_blake3: [u8; 32],
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DeclValuePolicy {
    Absent,
    Required,
    RequiredSafeDef,
}

fn parse_binder_info(s: &str) -> Result<BinderInfo, OptionBNoStdError> {
    match s {
        "default" => Ok(BinderInfo::Default),
        "implicit" => Ok(BinderInfo::Implicit),
        "strictImplicit" => Ok(BinderInfo::StrictImplicit),
        "instImplicit" => Ok(BinderInfo::InstImplicit),
        _ => Err(OptionBNoStdError::new(
            E_NOSTD_OPTB_PARSE_INVALID,
            format!("unrecognized binderInfo `{s}`"),
        )),
    }
}

fn parse_hints(c: &mut NdjsonCursor<'_>, depth: usize) -> Result<ReducibilityHint, OptionBNoStdError> {
    c.skip_ws();
    match c.peek() {
        Some(b'"') => {
            let s = c.parse_string_cow()?;
            match s.as_ref() {
                "abbrev" => Ok(ReducibilityHint::Abbrev),
                "opaque" => Ok(ReducibilityHint::Opaque),
                _ => Err(c.err(&format!("unrecognized def hints `{s}`"))),
            }
        }
        Some(b'{') => {
            let mut height: Option<u32> = None;
            c.parse_object(depth, |hc, hk| match hk {
                "regular" => {
                    let v = hc.parse_u64()?;
                    let h = u32::try_from(v)
                        .map_err(|_| hc.err("def hints.regular height exceeds u32"))?;
                    height = Some(h);
                    Ok(())
                }
                _ => hc.skip_value(depth.saturating_add(1)),
            })?;
            Ok(ReducibilityHint::Regular(height.ok_or_else(|| {
                c.err("def hints object missing `regular` height")
            })?))
        }
        Some(_) | None => Err(c.err("malformed def `hints` field")),
    }
}

fn parse_decl_record(
    cur: &mut NdjsonCursor<'_>,
    kind: ExportDeclKind,
    names: &ExportNameArena,
    val_policy: DeclValuePolicy,
    depth: usize,
) -> Result<(u32, ExportDecl), OptionBNoStdError> {
    let line_no = cur.line_no;
    let inv = |msg: String| OptionBNoStdError::new(E_NOSTD_OPTB_PARSE_INVALID, msg);

    let mut is_unsafe = false;
    let mut safety_ok = false;
    let mut safety_seen: Option<String> = None;
    let mut name_id: Option<u64> = None;
    let mut type_expr: Option<u64> = None;
    let mut value_expr: Option<u64> = None;
    let mut lp_ids: Option<Vec<u64>> = None;
    let mut hints = ReducibilityHint::Regular(0);
    let mut quot_kind: Option<QuotKind> = None;

    // Inductive / Ctor / Rec fields
    let mut num_params: u64 = 0;
    let mut num_indices: u64 = 0;
    let mut num_fields: u64 = 0;
    let mut num_motives: u64 = 0;
    let mut num_minors: u64 = 0;
    let mut num_nested: u64 = 0;
    let mut cidx: u64 = 0;
    let mut induct_id: Option<u64> = None;
    let mut all_ids: Vec<u64> = Vec::new();
    let mut ctor_ids: Vec<u64> = Vec::new();
    let mut is_rec = false;
    let mut is_reflexive = false;
    let mut k_flag = false;
    let mut rules: Vec<ExportRecRule> = Vec::new();

    cur.parse_object(depth, |c, key| match key {
        "isUnsafe" => {
            is_unsafe = c.parse_bool()?;
            Ok(())
        }
        "safety" => {
            let s = c.parse_string_cow()?;
            safety_ok = s.as_ref() == "safe";
            safety_seen = Some(s.into_owned());
            Ok(())
        }
        "name" => {
            name_id = Some(c.parse_u64()?);
            Ok(())
        }
        "type" => {
            type_expr = Some(c.parse_u64()?);
            Ok(())
        }
        "value" => {
            value_expr = Some(c.parse_u64()?);
            Ok(())
        }
        "levelParams" => {
            lp_ids = Some(c.parse_u64_vec(depth.saturating_add(1))?);
            Ok(())
        }
        "hints" => {
            hints = parse_hints(c, depth.saturating_add(1))?;
            Ok(())
        }
        "kind" => {
            let s = c.parse_string_cow()?;
            quot_kind = Some(match s.as_ref() {
                "type" => QuotKind::Type,
                "ctor" => QuotKind::Ctor,
                "lift" => QuotKind::Lift,
                "ind" => QuotKind::Ind,
                _ => return Err(c.err(&format!("unrecognized quot kind `{s}`"))),
            });
            Ok(())
        }
        "numParams" => {
            num_params = c.parse_u64()?;
            Ok(())
        }
        "numIndices" => {
            num_indices = c.parse_u64()?;
            Ok(())
        }
        "numFields" => {
            num_fields = c.parse_u64()?;
            Ok(())
        }
        "numMotives" => {
            num_motives = c.parse_u64()?;
            Ok(())
        }
        "numMinors" => {
            num_minors = c.parse_u64()?;
            Ok(())
        }
        "numNested" => {
            num_nested = c.parse_u64()?;
            Ok(())
        }
        "cidx" => {
            cidx = c.parse_u64()?;
            Ok(())
        }
        "induct" => {
            induct_id = Some(c.parse_u64()?);
            Ok(())
        }
        "all" => {
            all_ids = c.parse_u64_vec(depth.saturating_add(1))?;
            Ok(())
        }
        "ctors" => {
            ctor_ids = c.parse_u64_vec(depth.saturating_add(1))?;
            Ok(())
        }
        "isRec" => {
            is_rec = c.parse_bool()?;
            Ok(())
        }
        "isReflexive" => {
            is_reflexive = c.parse_bool()?;
            Ok(())
        }
        "k" => {
            k_flag = c.parse_bool()?;
            Ok(())
        }
        "rules" => {
            c.parse_array(depth.saturating_add(1), |rc, _| {
                let mut r_ctor: Option<u64> = None;
                let mut r_nfields: Option<u64> = None;
                let mut r_rhs: Option<u64> = None;
                rc.parse_object(depth.saturating_add(2), |fc, fk| match fk {
                    "ctor" => {
                        r_ctor = Some(fc.parse_u64()?);
                        Ok(())
                    }
                    "nfields" => {
                        r_nfields = Some(fc.parse_u64()?);
                        Ok(())
                    }
                    "rhs" => {
                        r_rhs = Some(fc.parse_u64()?);
                        Ok(())
                    }
                    _ => fc.skip_value(depth.saturating_add(3)),
                })?;
                let cid = r_ctor.ok_or_else(|| inv(format!("rec rule missing `ctor` at line {line_no}")))?;
                let ctor = names.get_by_export_id(cid).ok_or_else(|| {
                    inv(format!("rec rule references unknown ctor name id {cid} at line {line_no}"))
                })?;
                let nfields = r_nfields
                    .ok_or_else(|| inv(format!("rec rule missing `nfields` at line {line_no}")))?;
                let rhs = r_rhs
                    .ok_or_else(|| inv(format!("rec rule missing `rhs` at line {line_no}")))?;
                rules.push(ExportRecRule { ctor, nfields, rhs });
                Ok(())
            })?;
            Ok(())
        }
        _ => c.skip_value(depth.saturating_add(1)),
    })?;

    if is_unsafe {
        return Err(inv(format!(
            "unsafe `{}` declaration forbidden at line {line_no}",
            kind.as_str()
        )));
    }
    if val_policy == DeclValuePolicy::RequiredSafeDef && !safety_ok {
        return Err(inv(format!(
            "def at line {line_no} has forbidden or missing safety `{safety_seen:?}` (required `safe`)"
        )));
    }

    let kstr = kind.as_str();
    let nid = name_id.ok_or_else(|| inv(format!("{kstr} missing integer `name` at line {line_no}")))?;
    let nm = names
        .get_by_export_id(nid)
        .ok_or_else(|| inv(format!("{kstr} references unknown name id {nid} at line {line_no}")))?;
    let ty = type_expr
        .ok_or_else(|| inv(format!("{kstr} missing integer `type` at line {line_no}")))?;
    let val = match val_policy {
        DeclValuePolicy::Absent => None,
        DeclValuePolicy::Required | DeclValuePolicy::RequiredSafeDef => Some(
            value_expr
                .ok_or_else(|| inv(format!("{kstr} missing integer `value` at line {line_no}")))?,
        ),
    };
    let lps_raw = lp_ids
        .ok_or_else(|| inv(format!("{kstr} missing `levelParams` array at line {line_no}")))?;
    let mut level_params = Vec::with_capacity(lps_raw.len());
    for lp_id in lps_raw {
        level_params.push(names.get_by_export_id(lp_id).ok_or_else(|| {
            inv(format!(
                "{kstr} references unknown levelParam name id {lp_id} at line {line_no}"
            ))
        })?);
    }

    let resolve_names = |ids: &[u64], label: &str| -> Result<Vec<u32>, OptionBNoStdError> {
        let mut out = Vec::with_capacity(ids.len());
        for &id in ids {
            out.push(names.get_by_export_id(id).ok_or_else(|| {
                inv(format!(
                    "{kstr}.{label} references unknown name id {id} at line {line_no}"
                ))
            })?);
        }
        Ok(out)
    };

    let detail = match kind {
        ExportDeclKind::Axiom => ExportDeclDetail::Axiom,
        ExportDeclKind::Def => ExportDeclDetail::Def { hints },
        ExportDeclKind::Thm => ExportDeclDetail::Thm,
        ExportDeclKind::Opaque => ExportDeclDetail::Opaque,
        ExportDeclKind::Quot => ExportDeclDetail::Quot {
            quot_kind: quot_kind.ok_or_else(|| {
                inv(format!("quot declaration missing `kind` at line {line_no}"))
            })?,
        },
        ExportDeclKind::Ind => ExportDeclDetail::Ind {
            num_params,
            num_indices,
            all: resolve_names(&all_ids, "all")?,
            ctors: resolve_names(&ctor_ids, "ctors")?,
            is_rec,
            is_reflexive,
            num_nested,
        },
        ExportDeclKind::Ctor => {
            let ind_raw = induct_id.ok_or_else(|| {
                inv(format!("ctor declaration missing `induct` at line {line_no}"))
            })?;
            let induct = names.get_by_export_id(ind_raw).ok_or_else(|| {
                inv(format!(
                    "ctor references unknown induct name id {ind_raw} at line {line_no}"
                ))
            })?;
            ExportDeclDetail::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            }
        }
        ExportDeclKind::Rec => ExportDeclDetail::Rec {
            all: resolve_names(&all_ids, "all")?,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k: k_flag,
        },
    };

    Ok((
        nm,
        ExportDecl {
            name: nm,
            kind,
            level_params,
            type_expr: ty,
            value_expr: val,
            detail,
        },
    ))
}

/// Memoization state for transitive Merkle declaration digests.
struct DeclDigestCtx {
    visiting: BTreeSet<u32>,
    decl_memo: BTreeMap<u32, [u8; 32]>,
    authorized: BTreeSet<u32>,
}

impl DeclDigestCtx {
    fn new() -> Self {
        Self {
            visiting: BTreeSet::new(),
            decl_memo: BTreeMap::new(),
            authorized: BTreeSet::new(),
        }
    }
}

#[derive(Clone)]
struct ByteEvalEnv {
    val_id: u64,
    val_env: Option<Rc<ByteEvalEnv>>,
    parent: Option<Rc<ByteEvalEnv>>,
}

type ByteEvalTerm = (u64, Option<Rc<ByteEvalEnv>>);

impl ExportDag {
    /// Parse a raw Lean 4.35 `leanexport` NDJSON byte slice into a verified [`ExportDag`].
    pub fn parse_ndjson(raw_ndjson: &[u8], max_bytes: usize) -> Result<Self, OptionBNoStdError> {
        let inv = |msg: String| OptionBNoStdError::new(E_NOSTD_OPTB_PARSE_INVALID, msg);
        if raw_ndjson.is_empty() {
            return Err(inv("Option B export NDJSON is empty".to_string()));
        }
        if raw_ndjson.len() > max_bytes {
            return Err(inv(format!(
                "Option B export NDJSON size {} exceeds strict cap {max_bytes}",
                raw_ndjson.len()
            )));
        }
        let raw_blake3 = *blake3::hash(raw_ndjson).as_bytes();

        let mut names = ExportNameArena::new();
        let mut levels: BTreeMap<u64, LevelRecord> = BTreeMap::new();
        {
            let mut h = blake3::Hasher::new();
            h.update(b"noble-pcc-optb-level/v1\0zero");
            levels.insert(
                0,
                LevelRecord {
                    level: ExportLevel::Zero,
                    digest: *h.finalize().as_bytes(),
                    nat_val: 0,
                },
            );
        }
        let mut exprs: BTreeMap<u64, ExprRecord> = BTreeMap::new();
        let mut decls: BTreeMap<u32, ExportDecl> = BTreeMap::new();
        let mut decl_order: Vec<u32> = Vec::new();
        let mut inductive_siblings: BTreeMap<u32, Vec<u32>> = BTreeMap::new();
        let mut axioms: BTreeSet<u32> = BTreeSet::new();
        let mut format_version: Option<String> = None;
        let mut top_level_decl_count: usize = 0;

        let mut any_non_empty = false;
        let mut line_no: usize = 0;

        for raw_line in raw_ndjson.split(|&b| b == b'\n') {
            line_no = line_no.saturating_add(1);
            if validate_ndjson_line_len(raw_line).is_err() {
                return Err(inv(format!(
                    "NDJSON line {line_no} exceeded {MAX_NOSTD_NDJSON_LINE_BYTES}-byte limit"
                )));
            }
            let line_str = core::str::from_utf8(raw_line)
                .map_err(|_| inv(format!("NDJSON line {line_no} is not valid UTF-8")))?;
            let trimmed = line_str.trim();
            if trimmed.is_empty() {
                continue;
            }
            any_non_empty = true;

            let mut cur = NdjsonCursor::new(trimmed, line_no);
            let mut has_meta = false;
            let mut decl_matched = false;
            let mut in_id: Option<u64> = None;
            let mut in_name: Option<u32> = None;
            let mut il_id: Option<u64> = None;
            let mut il_val: Option<LevelRecord> = None;
            let mut ie_id: Option<u64> = None;
            let mut ie_rec: Option<ExprRecord> = None;

            let top_keys = cur.parse_object(0, |c, key| match key {
                "meta" => {
                    has_meta = true;
                    let mut ver: Option<String> = None;
                    c.parse_object(1, |mc, mk| {
                        if mk == "format" {
                            mc.parse_object(2, |fc, fk| {
                                if fk == "version" {
                                    ver = Some(fc.parse_string_cow()?.into_owned());
                                    Ok(())
                                } else {
                                    fc.skip_value(3)
                                }
                            })?;
                            Ok(())
                        } else {
                            mc.skip_value(2)
                        }
                    })?;
                    format_version = Some(ver.ok_or_else(|| {
                        inv(format!(
                            "malformed meta record missing meta.format.version at line {line_no}"
                        ))
                    })?);
                    Ok(())
                }
                "in" => {
                    in_id = Some(c.parse_u64()?);
                    Ok(())
                }
                "str" => {
                    let mut pre_id = None;
                    let mut tail = None;
                    c.parse_object(1, |sc, sk| match sk {
                        "pre" => {
                            pre_id = Some(sc.parse_u64()?);
                            Ok(())
                        }
                        "str" => {
                            tail = Some(sc.parse_string_cow()?.into_owned());
                            Ok(())
                        }
                        _ => sc.skip_value(2),
                    })?;
                    let pid = pre_id.ok_or_else(|| {
                        inv(format!("name str record missing `pre` at line {line_no}"))
                    })?;
                    let parent_opt = names.get_by_export_id(pid);
                    check_parent_ref_strictly_prior(in_id.unwrap_or(0), pid, parent_opt.is_some())
                        .map_err(|_| {
                            inv(format!(
                                "name str record references unknown or out-of-order prefix id {pid} at line {line_no}"
                            ))
                        })?;
                    let parent = parent_opt.ok_or_else(|| {
                        inv(format!(
                            "name str record references unknown prefix id {pid} at line {line_no}"
                        ))
                    })?;
                    let ts = tail.ok_or_else(|| {
                        inv(format!("name str record missing `str` at line {line_no}"))
                    })?;
                    if validate_export_str_segment(ts.as_bytes()).is_err() {
                        return Err(inv(format!(
                            "export contains illegal name segment `{ts}` at line {line_no}"
                        )));
                    }
                    in_name = Some(names.intern(parent, SEG_STR, ts.as_bytes(), 0)?);
                    Ok(())
                }
                "num" => {
                    let mut pre_id = None;
                    let mut num_i = None;
                    c.parse_object(1, |nc, nk| match nk {
                        "pre" => {
                            pre_id = Some(nc.parse_u64()?);
                            Ok(())
                        }
                        "i" => {
                            num_i = Some(nc.parse_u64()?);
                            Ok(())
                        }
                        _ => nc.skip_value(2),
                    })?;
                    let pid = pre_id.ok_or_else(|| {
                        inv(format!("name num record missing `pre` at line {line_no}"))
                    })?;
                    let parent = names.get_by_export_id(pid).ok_or_else(|| {
                        inv(format!(
                            "name num record references unknown prefix id {pid} at line {line_no}"
                        ))
                    })?;
                    let n = num_i.ok_or_else(|| {
                        inv(format!("name num record missing `i` at line {line_no}"))
                    })?;
                    in_name = Some(names.intern(parent, SEG_NUM, &[], n)?);
                    Ok(())
                }
                "il" => {
                    il_id = Some(c.parse_u64()?);
                    Ok(())
                }
                "succ" => {
                    let a = c.parse_u64()?;
                    let al = levels.get(&a).copied().ok_or_else(|| {
                        inv(format!(
                            "dangling universe level reference id {a} at line {line_no}"
                        ))
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-level/v1\0succ:");
                    h.update(&al.digest);
                    let nat_val = if al.nat_val < u32::MAX.saturating_sub(1) {
                        al.nat_val.saturating_add(1)
                    } else {
                        u32::MAX
                    };
                    il_val = Some(LevelRecord {
                        level: ExportLevel::Succ(a),
                        digest: *h.finalize().as_bytes(),
                        nat_val,
                    });
                    Ok(())
                }
                "max" | "imax" => {
                    let (a, b) = c.parse_u64_pair(1)?;
                    let al = levels.get(&a).copied().ok_or_else(|| {
                        inv(format!(
                            "dangling universe level reference id {a} at line {line_no}"
                        ))
                    })?;
                    let bl = levels.get(&b).copied().ok_or_else(|| {
                        inv(format!(
                            "dangling universe level reference id {b} at line {line_no}"
                        ))
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(if key == "max" {
                        b"noble-pcc-optb-level/v1\0max:"
                    } else {
                        b"noble-pcc-optb-level/v1\0imax:"
                    });
                    h.update(&al.digest);
                    h.update(&bl.digest);
                    let level = if key == "max" {
                        ExportLevel::Max(a, b)
                    } else {
                        ExportLevel::IMax(a, b)
                    };
                    il_val = Some(LevelRecord {
                        level,
                        digest: *h.finalize().as_bytes(),
                        nat_val: u32::MAX,
                    });
                    Ok(())
                }
                "param" => {
                    let p = c.parse_u64()?;
                    let nm = names.get_by_export_id(p).ok_or_else(|| {
                        inv(format!(
                            "universe level param references unknown name id {p} at line {line_no}"
                        ))
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-level/v1\0param:");
                    names.hash_into(nm, &mut h);
                    il_val = Some(LevelRecord {
                        level: ExportLevel::Param(nm),
                        digest: *h.finalize().as_bytes(),
                        nat_val: u32::MAX,
                    });
                    Ok(())
                }
                "ie" => {
                    ie_id = Some(c.parse_u64()?);
                    Ok(())
                }
                "bvar" => {
                    let v = c.parse_u64()?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0bvar:");
                    h.update(&v.to_le_bytes());
                    ie_rec = Some(ExprRecord {
                        expr: ExportExpr::BVar(v),
                        digest: *h.finalize().as_bytes(),
                    });
                    Ok(())
                }
                "sort" => {
                    let lid = c.parse_u64()?;
                    let lh = levels
                        .get(&lid)
                        .ok_or_else(|| {
                            inv(format!(
                                "dangling universe level reference id {lid} at line {line_no}"
                            ))
                        })?
                        .digest;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0sort:");
                    h.update(&lh);
                    ie_rec = Some(ExprRecord {
                        expr: ExportExpr::Sort(lid),
                        digest: *h.finalize().as_bytes(),
                    });
                    Ok(())
                }
                "const" => {
                    let mut nopt = None;
                    let mut uopt = None;
                    c.parse_object(1, |cc, ck| match ck {
                        "name" => {
                            nopt = Some(cc.parse_u64()?);
                            Ok(())
                        }
                        "us" => {
                            uopt = Some(cc.parse_u64_vec(2)?);
                            Ok(())
                        }
                        _ => cc.skip_value(2),
                    })?;
                    let nid = nopt
                        .ok_or_else(|| inv(format!("malformed `ie.const` at line {line_no}")))?;
                    let us = uopt
                        .ok_or_else(|| inv(format!("malformed `ie.const` at line {line_no}")))?;
                    let nm = names.get_by_export_id(nid).ok_or_else(|| {
                        inv(format!(
                            "const references unknown name id {nid} at line {line_no}"
                        ))
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0const:");
                    names.hash_into(nm, &mut h);
                    h.update(&(us.len() as u64).to_le_bytes());
                    for &u in &us {
                        let ld = levels
                            .get(&u)
                            .ok_or_else(|| {
                                inv(format!(
                                    "dangling universe level reference id {u} at line {line_no}"
                                ))
                            })?
                            .digest;
                        h.update(&ld);
                    }
                    ie_rec = Some(ExprRecord {
                        expr: ExportExpr::Const { name: nm, us },
                        digest: *h.finalize().as_bytes(),
                    });
                    Ok(())
                }
                "app" => {
                    let mut fn_id = None;
                    let mut arg_id = None;
                    c.parse_object(1, |ac, ak| match ak {
                        "fn" => {
                            fn_id = Some(ac.parse_u64()?);
                            Ok(())
                        }
                        "arg" => {
                            arg_id = Some(ac.parse_u64()?);
                            Ok(())
                        }
                        _ => ac.skip_value(2),
                    })?;
                    let (Some(f), Some(a)) = (fn_id, arg_id) else {
                        return Err(inv(format!("malformed `ie.app` at line {line_no}")));
                    };
                    let fh = exprs
                        .get(&f)
                        .ok_or_else(|| {
                            inv(format!(
                                "dangling expression reference id {f} at line {line_no}"
                            ))
                        })?
                        .digest;
                    let ah = exprs
                        .get(&a)
                        .ok_or_else(|| {
                            inv(format!(
                                "dangling expression reference id {a} at line {line_no}"
                            ))
                        })?
                        .digest;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0app:");
                    h.update(&fh);
                    h.update(&ah);
                    ie_rec = Some(ExprRecord {
                        expr: ExportExpr::App {
                            fn_expr: f,
                            arg_expr: a,
                        },
                        digest: *h.finalize().as_bytes(),
                    });
                    Ok(())
                }
                "lam" | "forallE" => {
                    let mut bname_id: Option<u64> = None;
                    let mut binfo = BinderInfo::Default;
                    let mut ty_id: Option<u64> = None;
                    let mut body_id: Option<u64> = None;
                    c.parse_object(1, |xc, xk| match xk {
                        "name" => {
                            bname_id = Some(xc.parse_u64()?);
                            Ok(())
                        }
                        "binderInfo" => {
                            let s = xc.parse_string_cow()?;
                            binfo = parse_binder_info(s.as_ref())?;
                            Ok(())
                        }
                        "type" => {
                            ty_id = Some(xc.parse_u64()?);
                            Ok(())
                        }
                        "body" => {
                            body_id = Some(xc.parse_u64()?);
                            Ok(())
                        }
                        _ => xc.skip_value(2),
                    })?;
                    let (Some(t), Some(b)) = (ty_id, body_id) else {
                        return Err(inv(format!("malformed `ie.{key}` at line {line_no}")));
                    };
                    let binder_name = match bname_id {
                        Some(nid) => names.get_by_export_id(nid).ok_or_else(|| {
                            inv(format!(
                                "{key} references unknown binder name id {nid} at line {line_no}"
                            ))
                        })?,
                        None => 0,
                    };
                    let th = exprs
                        .get(&t)
                        .ok_or_else(|| {
                            inv(format!(
                                "dangling expression reference id {t} at line {line_no}"
                            ))
                        })?
                        .digest;
                    let bh = exprs
                        .get(&b)
                        .ok_or_else(|| {
                            inv(format!(
                                "dangling expression reference id {b} at line {line_no}"
                            ))
                        })?
                        .digest;
                    let mut h = blake3::Hasher::new();
                    h.update(if key == "lam" {
                        b"noble-pcc-optb-expr/v2\0lam:"
                    } else {
                        b"noble-pcc-optb-expr/v2\0forall:"
                    });
                    h.update(&th);
                    h.update(&bh);
                    let expr = if key == "lam" {
                        ExportExpr::Lam {
                            binder_name,
                            binder_info: binfo,
                            ty: t,
                            body: b,
                        }
                    } else {
                        ExportExpr::ForallE {
                            binder_name,
                            binder_info: binfo,
                            ty: t,
                            body: b,
                        }
                    };
                    ie_rec = Some(ExprRecord {
                        expr,
                        digest: *h.finalize().as_bytes(),
                    });
                    Ok(())
                }
                "letE" => {
                    let mut dname_id: Option<u64> = None;
                    let mut ty_id: Option<u64> = None;
                    let mut val_id: Option<u64> = None;
                    let mut body_id: Option<u64> = None;
                    let mut nondep = false;
                    c.parse_object(1, |lc, lk| match lk {
                        "name" => {
                            dname_id = Some(lc.parse_u64()?);
                            Ok(())
                        }
                        "type" => {
                            ty_id = Some(lc.parse_u64()?);
                            Ok(())
                        }
                        "value" => {
                            val_id = Some(lc.parse_u64()?);
                            Ok(())
                        }
                        "body" => {
                            body_id = Some(lc.parse_u64()?);
                            Ok(())
                        }
                        "nondep" => {
                            nondep = lc.parse_bool()?;
                            Ok(())
                        }
                        _ => lc.skip_value(2),
                    })?;
                    let (Some(t), Some(v), Some(b)) = (ty_id, val_id, body_id) else {
                        return Err(inv(format!("malformed `ie.letE` at line {line_no}")));
                    };
                    let decl_name = match dname_id {
                        Some(nid) => names.get_by_export_id(nid).ok_or_else(|| {
                            inv(format!(
                                "letE references unknown decl name id {nid} at line {line_no}"
                            ))
                        })?,
                        None => 0,
                    };
                    let th = exprs
                        .get(&t)
                        .ok_or_else(|| {
                            inv(format!(
                                "dangling expression reference id {t} at line {line_no}"
                            ))
                        })?
                        .digest;
                    let vh = exprs
                        .get(&v)
                        .ok_or_else(|| {
                            inv(format!(
                                "dangling expression reference id {v} at line {line_no}"
                            ))
                        })?
                        .digest;
                    let bh = exprs
                        .get(&b)
                        .ok_or_else(|| {
                            inv(format!(
                                "dangling expression reference id {b} at line {line_no}"
                            ))
                        })?
                        .digest;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0let:");
                    h.update(&th);
                    h.update(&vh);
                    h.update(&bh);
                    ie_rec = Some(ExprRecord {
                        expr: ExportExpr::LetE {
                            decl_name,
                            ty: t,
                            val: v,
                            body: b,
                            nondep,
                        },
                        digest: *h.finalize().as_bytes(),
                    });
                    Ok(())
                }
                "proj" => {
                    let mut tno = None;
                    let mut ixo = None;
                    let mut sio = None;
                    c.parse_object(1, |pc, pk| match pk {
                        "typeName" => {
                            tno = Some(pc.parse_u64()?);
                            Ok(())
                        }
                        "idx" => {
                            ixo = Some(pc.parse_u64()?);
                            Ok(())
                        }
                        "struct" => {
                            sio = Some(pc.parse_u64()?);
                            Ok(())
                        }
                        _ => pc.skip_value(2),
                    })?;
                    let (Some(tn_id), Some(pidx), Some(sid)) = (tno, ixo, sio) else {
                        return Err(inv(format!("malformed `ie.proj` at line {line_no}")));
                    };
                    let tn = names.get_by_export_id(tn_id).ok_or_else(|| {
                        inv(format!(
                            "proj references unknown typeName id {tn_id} at line {line_no}"
                        ))
                    })?;
                    let sh = exprs
                        .get(&sid)
                        .ok_or_else(|| {
                            inv(format!(
                                "dangling expression reference id {sid} at line {line_no}"
                            ))
                        })?
                        .digest;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0proj:");
                    names.hash_into(tn, &mut h);
                    h.update(&pidx.to_le_bytes());
                    h.update(&sh);
                    ie_rec = Some(ExprRecord {
                        expr: ExportExpr::Proj {
                            type_name: tn,
                            idx: pidx,
                            struct_expr: sid,
                        },
                        digest: *h.finalize().as_bytes(),
                    });
                    Ok(())
                }
                "natVal" | "strVal" => {
                    let s = c.parse_string_cow()?.into_owned();
                    let mut h = blake3::Hasher::new();
                    h.update(if key == "natVal" {
                        b"noble-pcc-optb-expr/v2\0nat:"
                    } else {
                        b"noble-pcc-optb-expr/v2\0str:"
                    });
                    h.update(&(s.len() as u64).to_le_bytes());
                    h.update(s.as_bytes());
                    let lit = if key == "natVal" {
                        if !is_canonical_decimal_nat(&s) {
                            return Err(OptionBNoStdError::new(
                                E_NOSTD_OPTB_INVALID_NAT_LIT,
                                format!(
                                    "non-canonical or invalid natVal literal `{s}` at line {line_no}"
                                ),
                            ));
                        }
                        ExportLit::NatVal(s)
                    } else {
                        ExportLit::StrVal(s)
                    };
                    ie_rec = Some(ExprRecord {
                        expr: ExportExpr::Lit(lit),
                        digest: *h.finalize().as_bytes(),
                    });
                    Ok(())
                }
                "mdata" => {
                    let mut inner = None;
                    c.parse_object(1, |mc, mk| {
                        if mk == "expr" {
                            inner = Some(mc.parse_u64()?);
                            Ok(())
                        } else {
                            mc.skip_value(2)
                        }
                    })?;
                    let eid = inner
                        .ok_or_else(|| inv(format!("malformed `ie.mdata` at line {line_no}")))?;
                    let eh = exprs
                        .get(&eid)
                        .ok_or_else(|| {
                            inv(format!(
                                "dangling expression reference id {eid} at line {line_no}"
                            ))
                        })?
                        .digest;
                    ie_rec = Some(ExprRecord {
                        expr: ExportExpr::MData { inner: eid },
                        digest: eh,
                    });
                    Ok(())
                }
                "inductive" => {
                    decl_matched = true;
                    let mut is_block = false;
                    let mut is_unsafe = false;
                    let mut block_types: Vec<u32> = Vec::new();
                    let mut block_members: Vec<u32> = Vec::new();
                    let mut single_name: Option<u64> = None;
                    let mut single_ty: Option<u64> = None;
                    let mut single_lps: Option<Vec<u64>> = None;
                    let mut single_num_params: u64 = 0;
                    let mut single_num_indices: u64 = 0;
                    let mut single_num_nested: u64 = 0;
                    let mut single_is_rec = false;
                    let mut single_is_reflexive = false;
                    let mut single_all: Vec<u64> = Vec::new();
                    let mut single_ctors: Vec<u64> = Vec::new();

                    c.parse_object(1, |ic, ik| match ik {
                        "types" | "recs" => {
                            is_block = true;
                            let dkind = if ik == "types" {
                                ExportDeclKind::Ind
                            } else {
                                ExportDeclKind::Rec
                            };
                            ic.parse_array(2, |ac, _| {
                                let (nm, decl) = parse_decl_record(
                                    ac,
                                    dkind,
                                    &names,
                                    DeclValuePolicy::Absent,
                                    3,
                                )?;
                                if decls.insert(nm, decl).is_some() {
                                    return Err(inv(format!(
                                        "duplicate declaration `{}` in Option B export NDJSON",
                                        names.display(nm)
                                    )));
                                }
                                decl_order.push(nm);
                                if ik == "types" {
                                    block_types.push(nm);
                                }
                                block_members.push(nm);
                                Ok(())
                            })?;
                            Ok(())
                        }
                        "ctors" => {
                            ic.parse_array(2, |ac, _| {
                                ac.skip_ws();
                                if ac.peek() == Some(b'{') {
                                    is_block = true;
                                    let (nm, decl) = parse_decl_record(
                                        ac,
                                        ExportDeclKind::Ctor,
                                        &names,
                                        DeclValuePolicy::Absent,
                                        3,
                                    )?;
                                    if decls.insert(nm, decl).is_some() {
                                        return Err(inv(format!(
                                            "duplicate declaration `{}` in Option B export NDJSON",
                                            names.display(nm)
                                        )));
                                    }
                                    decl_order.push(nm);
                                    block_members.push(nm);
                                } else {
                                    single_ctors.push(ac.parse_u64()?);
                                }
                                Ok(())
                            })?;
                            Ok(())
                        }
                        "isUnsafe" => {
                            is_unsafe = ic.parse_bool()?;
                            Ok(())
                        }
                        "name" => {
                            single_name = Some(ic.parse_u64()?);
                            Ok(())
                        }
                        "type" => {
                            single_ty = Some(ic.parse_u64()?);
                            Ok(())
                        }
                        "levelParams" => {
                            single_lps = Some(ic.parse_u64_vec(2)?);
                            Ok(())
                        }
                        "numParams" => {
                            single_num_params = ic.parse_u64()?;
                            Ok(())
                        }
                        "numIndices" => {
                            single_num_indices = ic.parse_u64()?;
                            Ok(())
                        }
                        "numNested" => {
                            single_num_nested = ic.parse_u64()?;
                            Ok(())
                        }
                        "isRec" => {
                            single_is_rec = ic.parse_bool()?;
                            Ok(())
                        }
                        "isReflexive" => {
                            single_is_reflexive = ic.parse_bool()?;
                            Ok(())
                        }
                        "all" => {
                            single_all = ic.parse_u64_vec(2)?;
                            Ok(())
                        }
                        _ => ic.skip_value(2),
                    })?;

                    if is_unsafe {
                        return Err(inv(format!(
                            "unsafe `ind` declaration forbidden at line {line_no}"
                        )));
                    }
                    if is_block {
                        let mut member_descs: Vec<IndBlockMemberDesc> =
                            Vec::with_capacity(block_members.len());
                        let mut all_pool: Vec<u32> = Vec::new();
                        for &member_name in &block_members {
                            let Some(member_decl) = decls.get(&member_name) else {
                                return Err(inv(format!(
                                    "inductive block member `{}` missing declaration at line {line_no}",
                                    names.display(member_name)
                                )));
                            };
                            let desc = match &member_decl.detail {
                                ExportDeclDetail::Ind {
                                    num_params: _,
                                    num_indices: _,
                                    all,
                                    ctors: _,
                                    is_rec: _,
                                    is_reflexive: _,
                                    num_nested: _,
                                } => {
                                    let all_start = all_pool.len();
                                    all_pool.extend_from_slice(all);
                                    IndBlockMemberDesc {
                                        kind: IndBlockMemberKind::Ind,
                                        name: member_name,
                                        induct: 0,
                                        all_start,
                                        all_len: all.len(),
                                        listed_in_parent_ctors: false,
                                    }
                                }
                                ExportDeclDetail::Ctor {
                                    induct,
                                    cidx: _,
                                    num_params: _,
                                    num_fields: _,
                                } => {
                                    let listed_in_parent_ctors =
                                        decls.get(induct).is_some_and(|pd| {
                                            matches!(
                                                &pd.detail,
                                                ExportDeclDetail::Ind {
                                                    num_params: _,
                                                    num_indices: _,
                                                    all: _,
                                                    ctors,
                                                    is_rec: _,
                                                    is_reflexive: _,
                                                    num_nested: _,
                                                } if ctors.contains(&member_name)
                                            )
                                        });
                                    IndBlockMemberDesc {
                                        kind: IndBlockMemberKind::Ctor,
                                        name: member_name,
                                        induct: *induct,
                                        all_start: 0,
                                        all_len: 0,
                                        listed_in_parent_ctors,
                                    }
                                }
                                ExportDeclDetail::Rec {
                                    all,
                                    num_params: _,
                                    num_indices: _,
                                    num_motives: _,
                                    num_minors: _,
                                    rules: _,
                                    k: _,
                                } => {
                                    let all_start = all_pool.len();
                                    all_pool.extend_from_slice(all);
                                    IndBlockMemberDesc {
                                        kind: IndBlockMemberKind::Rec,
                                        name: member_name,
                                        induct: 0,
                                        all_start,
                                        all_len: all.len(),
                                        listed_in_parent_ctors: false,
                                    }
                                }
                                ExportDeclDetail::Axiom
                                | ExportDeclDetail::Def { hints: _ }
                                | ExportDeclDetail::Thm
                                | ExportDeclDetail::Opaque
                                | ExportDeclDetail::Quot { quot_kind: _ } => IndBlockMemberDesc {
                                    kind: IndBlockMemberKind::NonInductive,
                                    name: member_name,
                                    induct: 0,
                                    all_start: 0,
                                    all_len: 0,
                                    listed_in_parent_ctors: false,
                                },
                            };
                            member_descs.push(desc);
                        }
                        validate_ind_block_membership(&block_types, &member_descs, &all_pool)
                            .map_err(|err| {
                                inv(format!(
                                    "inductive block membership check failed ({err:?}) at line {line_no}"
                                ))
                            })?;
                        top_level_decl_count = top_level_decl_count.saturating_add(1);
                        for ty_name in block_types {
                            inductive_siblings.insert(ty_name, block_members.clone());
                        }
                    } else {
                        let nid = single_name
                            .ok_or_else(|| inv(format!("ind missing `name` at line {line_no}")))?;
                        let nm = names.get_by_export_id(nid).ok_or_else(|| {
                            inv(format!("ind unknown name id {nid} at line {line_no}"))
                        })?;
                        let ty = single_ty
                            .ok_or_else(|| inv(format!("ind missing `type` at line {line_no}")))?;
                        let lps_raw = single_lps.ok_or_else(|| {
                            inv(format!("ind missing `levelParams` at line {line_no}"))
                        })?;
                        let mut level_params = Vec::with_capacity(lps_raw.len());
                        for lp in lps_raw {
                            level_params.push(names.get_by_export_id(lp).ok_or_else(|| {
                                inv(format!("ind unknown levelParam id {lp} at line {line_no}"))
                            })?);
                        }
                        let mut all = Vec::with_capacity(single_all.len());
                        for a in single_all {
                            all.push(names.get_by_export_id(a).ok_or_else(|| {
                                inv(format!("ind unknown all id {a} at line {line_no}"))
                            })?);
                        }
                        let mut ctors = Vec::with_capacity(single_ctors.len());
                        for ct in single_ctors {
                            ctors.push(names.get_by_export_id(ct).ok_or_else(|| {
                                inv(format!("ind unknown ctor id {ct} at line {line_no}"))
                            })?);
                        }
                        let decl = ExportDecl {
                            name: nm,
                            kind: ExportDeclKind::Ind,
                            level_params,
                            type_expr: ty,
                            value_expr: None,
                            detail: ExportDeclDetail::Ind {
                                num_params: single_num_params,
                                num_indices: single_num_indices,
                                all,
                                ctors,
                                is_rec: single_is_rec,
                                is_reflexive: single_is_reflexive,
                                num_nested: single_num_nested,
                            },
                        };
                        if decls.insert(nm, decl).is_some() {
                            return Err(inv(format!(
                                "duplicate declaration `{}` in Option B export NDJSON",
                                names.display(nm)
                            )));
                        }
                        decl_order.push(nm);
                        top_level_decl_count = top_level_decl_count.saturating_add(1);
                    }
                    Ok(())
                }
                "axiom" | "thm" | "def" | "opaque" | "quot" | "ctor" | "rec" => {
                    decl_matched = true;
                    let (dkind, val_policy) = match key {
                        "axiom" => (ExportDeclKind::Axiom, DeclValuePolicy::Absent),
                        "thm" => (ExportDeclKind::Thm, DeclValuePolicy::Required),
                        "def" => (ExportDeclKind::Def, DeclValuePolicy::RequiredSafeDef),
                        "opaque" => (ExportDeclKind::Opaque, DeclValuePolicy::Required),
                        "quot" => (ExportDeclKind::Quot, DeclValuePolicy::Absent),
                        "ctor" => (ExportDeclKind::Ctor, DeclValuePolicy::Absent),
                        _ => (ExportDeclKind::Rec, DeclValuePolicy::Absent),
                    };
                    let (nm, decl) = parse_decl_record(c, dkind, &names, val_policy, 1)?;
                    if dkind == ExportDeclKind::Axiom {
                        axioms.insert(nm);
                    }
                    if decls.insert(nm, decl).is_some() {
                        return Err(inv(format!(
                            "duplicate declaration `{}` in Option B export NDJSON",
                            names.display(nm)
                        )));
                    }
                    decl_order.push(nm);
                    top_level_decl_count = top_level_decl_count.saturating_add(1);
                    Ok(())
                }
                _ => Err(inv(format!(
                    "unrecognized Option B export NDJSON key `{key}` at line {line_no}"
                ))),
            })?;
            cur.expect_eof()?;

            if has_meta {
                if top_keys != 1 {
                    return Err(inv(format!(
                        "meta record at line {line_no} has unexpected extra keys"
                    )));
                }
            } else if let Some(idx) = in_id {
                if top_keys != 2 {
                    return Err(inv(format!(
                        "`in` record at line {line_no} must have exactly 2 top-level keys"
                    )));
                }
                let canon = in_name
                    .ok_or_else(|| inv(format!("malformed `in` record at line {line_no}")))?;
                names.bind_export_id(idx, canon, line_no)?;
            } else if let Some(idx) = il_id {
                if top_keys != 2 {
                    return Err(inv(format!(
                        "`il` record at line {line_no} must have exactly 2 top-level keys"
                    )));
                }
                let lvl = il_val
                    .ok_or_else(|| inv(format!("malformed `il` record at line {line_no}")))?;
                if levels.insert(idx, lvl).is_some() {
                    return Err(inv(format!(
                        "duplicate universe level index `il`: {idx} at line {line_no}"
                    )));
                }
            } else if let Some(idx) = ie_id {
                if top_keys != 2 {
                    return Err(inv(format!(
                        "`ie` record at line {line_no} must have exactly 2 top-level keys"
                    )));
                }
                let rec = ie_rec
                    .ok_or_else(|| inv(format!("malformed `ie` record at line {line_no}")))?;
                if exprs.insert(idx, rec).is_some() {
                    return Err(inv(format!(
                        "duplicate expression index `ie`: {idx} at line {line_no}"
                    )));
                }
            } else if decl_matched {
                if top_keys != 1 {
                    return Err(inv(format!(
                        "declaration record at line {line_no} must have exactly 1 top-level key"
                    )));
                }
            } else {
                return Err(inv(format!(
                    "unrecognized Option B export NDJSON record at line {line_no}"
                )));
            }
        }

        if !any_non_empty {
            return Err(inv("Option B export NDJSON is empty".to_string()));
        }

        Ok(Self {
            names,
            levels,
            exprs,
            decls,
            decl_order,
            inductive_siblings,
            axioms,
            format_version,
            top_level_decl_count,
            raw_blake3,
        })
    }

    pub fn names(&self) -> &ExportNameArena {
        &self.names
    }

    pub fn get_level(&self, id: u64) -> Option<ExportLevel> {
        self.levels.get(&id).map(|r| r.level)
    }

    pub fn get_expr(&self, id: u64) -> Option<&ExportExpr> {
        self.exprs.get(&id).map(|r| &r.expr)
    }

    #[cfg(test)]
    pub(crate) fn debug_override_nat_lit(&mut self, expr_id: u64, raw: String) -> bool {
        if let Some(rec) = self.exprs.get_mut(&expr_id) {
            rec.expr = ExportExpr::Lit(ExportLit::NatVal(raw));
            true
        } else {
            false
        }
    }

    #[cfg(test)]
    pub(crate) fn debug_find_first_nat_lit_expr_id(&self) -> Option<u64> {
        self.exprs.iter().find_map(|(&id, rec)| match rec.expr {
            ExportExpr::Lit(ExportLit::NatVal(_)) => Some(id),
            _ => None,
        })
    }

    pub fn expr_merkle_digest(&self, id: u64) -> Result<[u8; 32], OptionBNoStdError> {
        self.exprs.get(&id).map(|r| r.digest).ok_or_else(|| {
            OptionBNoStdError::new(
                E_NOSTD_OPTB_PARSE_INVALID,
                format!("dangling expression reference id {id}"),
            )
        })
    }

    pub fn get_decl(&self, name: u32) -> Option<&ExportDecl> {
        self.decls.get(&name)
    }

    pub fn get_decl_by_str(&self, name: &str) -> Option<&ExportDecl> {
        self.names
            .lookup_dotted(name)
            .and_then(|k| self.decls.get(&k))
    }

    pub fn decl_count(&self) -> usize {
        self.decls.len()
    }

    pub fn top_level_decl_count(&self) -> usize {
        self.top_level_decl_count
    }

    pub fn decl_order(&self) -> &[u32] {
        &self.decl_order
    }

    pub fn axioms(&self) -> &BTreeSet<u32> {
        &self.axioms
    }

    pub fn inductive_siblings(&self, ty_name: u32) -> Option<&[u32]> {
        self.inductive_siblings.get(&ty_name).map(Vec::as_slice)
    }

    pub fn format_version(&self) -> Option<&str> {
        self.format_version.as_deref()
    }

    pub const fn raw_blake3(&self) -> [u8; 32] {
        self.raw_blake3
    }

    fn strip_mdata(&self, mut id: u64) -> Result<u64, OptionBNoStdError> {
        for _ in 0..64 {
            match self.exprs.get(&id) {
                Some(rec) => match rec.expr {
                    ExportExpr::MData { inner } => id = inner,
                    _ => break,
                },
                None => break,
            }
        }
        Ok(id)
    }

    fn level_matches_nat(&self, id: u64, expected: u64) -> bool {
        self.levels
            .get(&id)
            .is_some_and(|l| l.nat_val != u32::MAX && (l.nat_val as u64) == expected)
    }

    pub(crate) fn collect_expr_deps(
        &self,
        root_id: u64,
        deps: &mut BTreeSet<u32>,
    ) -> Result<(), OptionBNoStdError> {
        let mut stack: Vec<u64> = vec![root_id];
        let mut visited: BTreeSet<u64> = BTreeSet::new();
        while let Some(raw_id) = stack.pop() {
            let id = self.strip_mdata(raw_id)?;
            if !visited.insert(id) {
                continue;
            }
            let rec = self.exprs.get(&id).ok_or_else(|| {
                OptionBNoStdError::new(
                    E_NOSTD_OPTB_PARSE_INVALID,
                    format!("dangling expression reference id {id}"),
                )
            })?;
            match &rec.expr {
                ExportExpr::Const { name, us: _ } => {
                    deps.insert(*name);
                }
                ExportExpr::App { fn_expr, arg_expr } => {
                    stack.push(*fn_expr);
                    stack.push(*arg_expr);
                }
                ExportExpr::Lam {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                }
                | ExportExpr::ForallE {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                } => {
                    stack.push(*ty);
                    stack.push(*body);
                }
                ExportExpr::LetE {
                    decl_name: _,
                    ty,
                    val,
                    body,
                    nondep: _,
                } => {
                    stack.push(*ty);
                    stack.push(*val);
                    stack.push(*body);
                }
                ExportExpr::Proj {
                    type_name,
                    idx: _,
                    struct_expr,
                } => {
                    deps.insert(*type_name);
                    stack.push(*struct_expr);
                }
                ExportExpr::MData { inner } => {
                    stack.push(*inner);
                }
                ExportExpr::BVar(_) | ExportExpr::Sort(_) | ExportExpr::Lit(_) => {}
            }
        }
        Ok(())
    }

    /// Compute the canonical transitive Merkle structural digest (`OPTB_BASE_DECL_DIGEST_DOMAIN`)
    /// for `decl_name`, bit-exact with `crates/noble-pcc/src/release/option_b_sandbox.rs`.
    pub fn compute_transitive_decl_digest(
        &self,
        decl_name: &str,
    ) -> Result<[u8; 32], OptionBNoStdError> {
        let key = self.names.lookup_dotted(decl_name).ok_or_else(|| {
            OptionBNoStdError::new(
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                format!("declaration `{decl_name}` absent from Option B export DAG"),
            )
        })?;
        let mut ctx = DeclDigestCtx::new();
        let (digest, _) = self.compute_transitive_decl_digest_inner(key, &mut ctx, 0)?;
        Ok(digest)
    }

    /// Compute the exact canonical digest (`PINNED_NESTED_DETAIL_DOMAIN`) covering every
    /// `ExportDeclDetail` field (`Ind`/`Ctor`/`Rec`, including all `Rec.rules` RHS expression
    /// digests and metadata) so no recursor rule, `k` flag, or inductive/ctor metadata can be
    /// mutated on a pinned Lean 4.35 nested-inductive declaration.
    pub(crate) fn compute_nested_detail_digest(
        &self,
        decl_id: u32,
    ) -> Result<[u8; 32], OptionBNoStdError> {
        let decl = self.decls.get(&decl_id).ok_or_else(|| {
            OptionBNoStdError::new(
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                format!(
                    "declaration `{}` absent from Option B export DAG",
                    self.names.display(decl_id)
                ),
            )
        })?;
        let ExportDecl {
            name: _,
            kind,
            ref level_params,
            type_expr,
            value_expr,
            ref detail,
        } = *decl;
        let mut h = blake3::Hasher::new();
        h.update(PINNED_NESTED_DETAIL_DOMAIN.as_bytes());
        h.update(&[0u8]);
        h.update(kind.as_str().as_bytes());
        h.update(&[0u8]);
        self.names.hash_into(decl_id, &mut h);
        h.update(&(level_params.len() as u64).to_le_bytes());
        for &lp in level_params {
            self.names.hash_into(lp, &mut h);
        }
        h.update(&self.expr_merkle_digest(type_expr)?);
        match value_expr {
            Some(v) => {
                h.update(&[1u8]);
                h.update(&self.expr_merkle_digest(v)?);
            }
            None => {
                h.update(&[0u8]);
            }
        }
        match *detail {
            ExportDeclDetail::Ind {
                num_params,
                num_indices,
                ref all,
                ref ctors,
                is_rec,
                is_reflexive,
                num_nested,
            } => {
                h.update(b"detail:ind\0");
                h.update(&num_params.to_le_bytes());
                h.update(&num_indices.to_le_bytes());
                h.update(&[u8::from(is_rec), u8::from(is_reflexive)]);
                h.update(&num_nested.to_le_bytes());
                h.update(&(all.len() as u64).to_le_bytes());
                for &nm in all {
                    self.names.hash_into(nm, &mut h);
                }
                h.update(&(ctors.len() as u64).to_le_bytes());
                for &nm in ctors {
                    self.names.hash_into(nm, &mut h);
                }
            }
            ExportDeclDetail::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => {
                h.update(b"detail:ctor\0");
                self.names.hash_into(induct, &mut h);
                h.update(&cidx.to_le_bytes());
                h.update(&num_params.to_le_bytes());
                h.update(&num_fields.to_le_bytes());
            }
            ExportDeclDetail::Rec {
                ref all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                ref rules,
                k,
            } => {
                h.update(b"detail:rec\0");
                h.update(&num_params.to_le_bytes());
                h.update(&num_indices.to_le_bytes());
                h.update(&num_motives.to_le_bytes());
                h.update(&num_minors.to_le_bytes());
                h.update(&[u8::from(k)]);
                h.update(&(all.len() as u64).to_le_bytes());
                for &nm in all {
                    self.names.hash_into(nm, &mut h);
                }
                h.update(&(rules.len() as u64).to_le_bytes());
                for &ExportRecRule {
                    ctor,
                    nfields,
                    rhs,
                } in rules
                {
                    self.names.hash_into(ctor, &mut h);
                    h.update(&nfields.to_le_bytes());
                    h.update(&self.expr_merkle_digest(rhs)?);
                }
            }
            ExportDeclDetail::Axiom
            | ExportDeclDetail::Def { hints: _ }
            | ExportDeclDetail::Thm
            | ExportDeclDetail::Opaque
            | ExportDeclDetail::Quot { quot_kind: _ } => {
                return Err(OptionBNoStdError::new(
                    E_NOSTD_OPTB_PARSE_INVALID,
                    format!(
                        "pinned nested-inductive detail check requires Ind/Ctor/Rec for `{}`",
                        self.names.display(decl_id)
                    ),
                ));
            }
        }
        Ok(*h.finalize().as_bytes())
    }

    /// Returns `true` ONLY when `decl_id` matches the exact dotted name, the compiled-in
    /// Lean 4.35 `OPTB_BASE_DECL_DIGEST_DOMAIN` transitive Merkle digest, AND the compiled-in
    /// `PINNED_NESTED_DETAIL_DOMAIN` full `ExportDeclDetail` digest (covering every `Rec.rules`
    /// RHS, `k`, `num_*`, `all`, `ctors`, `induct`, `cidx`, and `num_fields`).
    pub(crate) fn is_pinned_lean435_nested_decl(&self, decl_id: u32) -> bool {
        let mut expected_pair: Option<(&str, &str)> = None;
        for &(name, merkle_hex, detail_hex) in &PINNED_LEAN435_NESTED_INDUCTIVE_DECLS {
            if self.names.matches_dotted_str(decl_id, name) {
                expected_pair = Some((merkle_hex, detail_hex));
                break;
            }
        }
        let Some((expected_merkle_hex, expected_detail_hex)) = expected_pair else {
            return false;
        };
        let (Ok(expected_merkle), Ok(expected_detail)) = (
            decode_hex32_strict(expected_merkle_hex),
            decode_hex32_strict(expected_detail_hex),
        ) else {
            return false;
        };
        let mut ctx = DeclDigestCtx::new();
        let merkle_ok = match self.compute_transitive_decl_digest_inner(decl_id, &mut ctx, 0) {
            Ok((actual, _)) => actual == expected_merkle,
            Err(_) => false,
        };
        if !merkle_ok {
            return false;
        }
        match self.compute_nested_detail_digest(decl_id) {
            Ok(actual_detail) => actual_detail == expected_detail,
            Err(_) => false,
        }
    }

    fn compute_transitive_decl_digest_inner(
        &self,
        name: u32,
        ctx: &mut DeclDigestCtx,
        decl_depth: usize,
    ) -> Result<([u8; 32], bool), OptionBNoStdError> {
        if decl_depth > MAX_NOSTD_EXPR_DEPTH {
            return Err(OptionBNoStdError::new(
                E_NOSTD_OPTB_PARSE_INVALID,
                "declaration dependency depth limit exceeded while hashing base closure",
            ));
        }
        if ctx.visiting.contains(&name) {
            let mut cyc = blake3::Hasher::new();
            cyc.update(b"noble-pcc-optb-cycle/v1\0");
            self.names.hash_into(name, &mut cyc);
            return Ok((*cyc.finalize().as_bytes(), true));
        }
        if let Some(&cached) = ctx.decl_memo.get(&name) {
            ctx.authorized.insert(name);
            return Ok((cached, false));
        }
        let decl = self.decls.get(&name).ok_or_else(|| {
            OptionBNoStdError::new(
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                format!(
                    "declaration `{}` absent from Option B export DAG",
                    self.names.display(name)
                ),
            )
        })?;
        let ExportDecl {
            name: _,
            kind,
            ref level_params,
            type_expr,
            value_expr,
            detail: _,
        } = *decl;

        ctx.visiting.insert(name);
        ctx.authorized.insert(name);

        let mut hasher = blake3::Hasher::new();
        hasher.update(OPTB_BASE_DECL_DIGEST_DOMAIN.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(kind.as_str().as_bytes());
        hasher.update(&[0u8]);
        self.names.hash_into(name, &mut hasher);
        hasher.update(&(level_params.len() as u64).to_le_bytes());
        for &lp in level_params {
            self.names.hash_into(lp, &mut hasher);
        }

        let mut deps = BTreeSet::new();
        let ty_hash = self.expr_merkle_digest(type_expr)?;
        hasher.update(&ty_hash);
        self.collect_expr_deps(type_expr, &mut deps)?;
        match value_expr {
            Some(v) => {
                hasher.update(&[1u8]);
                hasher.update(&self.expr_merkle_digest(v)?);
                self.collect_expr_deps(v, &mut deps)?;
            }
            None => {
                hasher.update(&[0u8]);
            }
        }

        if let Some(siblings) = self.inductive_siblings.get(&name) {
            for &sib in siblings {
                ctx.authorized.insert(sib);
                if sib == name {
                    continue;
                }
                if let Some(sdecl) = self.decls.get(&sib) {
                    let ExportDecl {
                        name: _,
                        kind: skind,
                        level_params: ref slps,
                        type_expr: s_ty,
                        value_expr: _,
                        detail: _,
                    } = *sdecl;
                    hasher.update(b"ind-sib:");
                    hasher.update(skind.as_str().as_bytes());
                    hasher.update(&[0u8]);
                    self.names.hash_into(sib, &mut hasher);
                    hasher.update(&(slps.len() as u64).to_le_bytes());
                    for &lp in slps {
                        self.names.hash_into(lp, &mut hasher);
                    }
                    hasher.update(&self.expr_merkle_digest(s_ty)?);
                    self.collect_expr_deps(s_ty, &mut deps)?;
                }
            }
            for &sib in siblings {
                deps.remove(&sib);
            }
        }

        let mut ordered_deps: Vec<u32> = deps.into_iter().collect();
        ordered_deps.sort_by(|&a, &b| self.names.cmp_names(a, b));
        let mut hit_cycle = false;
        hasher.update(&(ordered_deps.len() as u64).to_le_bytes());
        for dep in ordered_deps {
            if self.decls.contains_key(&dep) {
                let (dep_digest, dep_cyc) = self.compute_transitive_decl_digest_inner(
                    dep,
                    ctx,
                    decl_depth.saturating_add(1),
                )?;
                hit_cycle |= dep_cyc;
                hasher.update(b"dep:");
                self.names.hash_into(dep, &mut hasher);
                hasher.update(&dep_digest);
            } else {
                hasher.update(b"ext:");
                self.names.hash_into(dep, &mut hasher);
            }
        }

        ctx.visiting.remove(&name);
        let digest = *hasher.finalize().as_bytes();
        if !hit_cycle {
            ctx.decl_memo.insert(name, digest);
        }
        Ok((digest, hit_cycle))
    }

    fn level_matches_ast(&self, id: u64, expected: &OptionBNoStdLevelAst, depth: usize) -> bool {
        if depth > MAX_NOSTD_EXPR_DEPTH {
            return false;
        }
        match (self.levels.get(&id).map(|r| r.level), expected) {
            (Some(ExportLevel::Zero), OptionBNoStdLevelAst::Zero) => true,
            (Some(ExportLevel::Succ(a)), OptionBNoStdLevelAst::Succ(e)) => {
                self.level_matches_ast(a, e, depth.saturating_add(1))
            }
            (Some(ExportLevel::Max(a1, a2)), OptionBNoStdLevelAst::Max(e1, e2))
            | (Some(ExportLevel::IMax(a1, a2)), OptionBNoStdLevelAst::IMax(e1, e2)) => {
                self.level_matches_ast(a1, e1, depth.saturating_add(1))
                    && self.level_matches_ast(a2, e2, depth.saturating_add(1))
            }
            (Some(ExportLevel::Param(nm)), OptionBNoStdLevelAst::Param(exp_nm)) => {
                self.names.matches_dotted_str(nm, exp_nm)
            }
            _ => false,
        }
    }

    fn verify_exact_ast(
        &self,
        expr_id: u64,
        expected: &OptionBNoStdExprAst,
        err_code: &'static str,
        depth: usize,
    ) -> Result<(), OptionBNoStdError> {
        let mis = |msg: String| OptionBNoStdError::new(err_code, msg);
        if depth > MAX_NOSTD_EXPR_DEPTH {
            return Err(mis(
                "expression depth limit exceeded during exact AST verification".to_string(),
            ));
        }
        let id = self.strip_mdata(expr_id)?;
        let actual = &self
            .exprs
            .get(&id)
            .ok_or_else(|| mis(format!("dangling expression id {id}")))?
            .expr;
        match (actual, expected) {
            (ExportExpr::BVar(a), OptionBNoStdExprAst::BVar(e)) if a == e => Ok(()),
            (ExportExpr::Sort(lid), OptionBNoStdExprAst::Sort(exp_lvl))
                if self.level_matches_nat(*lid, *exp_lvl) =>
            {
                Ok(())
            }
            (ExportExpr::Const { name, us: _ }, OptionBNoStdExprAst::Const(exp_name)) => {
                if self.names.matches_dotted_str(*name, exp_name) {
                    Ok(())
                } else {
                    Err(mis(format!(
                        "constant mismatch: expected `{exp_name}`, found `{}`",
                        self.names.display(*name)
                    )))
                }
            }
            (
                ExportExpr::Const { name, us },
                OptionBNoStdExprAst::ConstLevels(exp_name, exp_us),
            ) => {
                if !self.names.matches_dotted_str(*name, exp_name) {
                    return Err(mis(format!(
                        "constant mismatch: expected `{exp_name}`, found `{}`",
                        self.names.display(*name)
                    )));
                }
                if us.len() != exp_us.len() {
                    return Err(mis(format!(
                        "constant `{exp_name}` universe arity mismatch: expected {}, found {}",
                        exp_us.len(),
                        us.len()
                    )));
                }
                for (&actual_lvl, exp_lvl) in us.iter().zip(exp_us.iter()) {
                    if !self.level_matches_ast(actual_lvl, exp_lvl, 0) {
                        return Err(mis(format!(
                            "constant `{exp_name}` universe level mismatch: expected `{exp_lvl:?}`"
                        )));
                    }
                }
                Ok(())
            }
            (
                ExportExpr::App { fn_expr, arg_expr },
                OptionBNoStdExprAst::App(exp_fn, exp_arg),
            ) => {
                self.verify_exact_ast(*fn_expr, exp_fn, err_code, depth.saturating_add(1))?;
                self.verify_exact_ast(*arg_expr, exp_arg, err_code, depth.saturating_add(1))
            }
            (
                ExportExpr::Lam {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                },
                OptionBNoStdExprAst::Lam {
                    ty: exp_ty,
                    body: exp_body,
                },
            )
            | (
                ExportExpr::ForallE {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                },
                OptionBNoStdExprAst::ForallE {
                    ty: exp_ty,
                    body: exp_body,
                },
            ) => {
                self.verify_exact_ast(*ty, exp_ty, err_code, depth.saturating_add(1))?;
                self.verify_exact_ast(*body, exp_body, err_code, depth.saturating_add(1))
            }
            (
                ExportExpr::LetE {
                    decl_name: _,
                    ty,
                    val,
                    body,
                    nondep: _,
                },
                OptionBNoStdExprAst::LetE {
                    ty: exp_ty,
                    val: exp_val,
                    body: exp_body,
                },
            ) => {
                self.verify_exact_ast(*ty, exp_ty, err_code, depth.saturating_add(1))?;
                self.verify_exact_ast(*val, exp_val, err_code, depth.saturating_add(1))?;
                self.verify_exact_ast(*body, exp_body, err_code, depth.saturating_add(1))
            }
            (
                ExportExpr::Proj {
                    type_name,
                    idx,
                    struct_expr,
                },
                OptionBNoStdExprAst::Proj {
                    type_name: exp_tn,
                    idx: exp_idx,
                    struct_expr: exp_struct,
                },
            ) => {
                if !self.names.matches_dotted_str(*type_name, exp_tn) || idx != exp_idx {
                    return Err(mis(format!(
                        "proj mismatch: expected `{exp_tn}.{exp_idx}`, found `{}.{idx}`",
                        self.names.display(*type_name)
                    )));
                }
                self.verify_exact_ast(*struct_expr, exp_struct, err_code, depth.saturating_add(1))
            }
            (ExportExpr::Lit(ExportLit::NatVal(a)), OptionBNoStdExprAst::NatVal(e)) => {
                if a == e {
                    Ok(())
                } else {
                    Err(mis(format!("nat mismatch: expected `{e}`, found `{a}`")))
                }
            }
            (ExportExpr::Lit(ExportLit::StrVal(a)), OptionBNoStdExprAst::StrVal(e)) => {
                if a == e {
                    Ok(())
                } else {
                    Err(mis(format!("str mismatch: expected `{e}`, found `{a}`")))
                }
            }
            _ => Err(mis(format!(
                "structural AST mismatch at depth {depth}: actual `{actual:?}` != expected `{expected:?}`"
            ))),
        }
    }

    fn resolve_lexical(
        &self,
        mut id: u64,
        mut env: Option<Rc<ByteEvalEnv>>,
    ) -> Result<(u64, Option<Rc<ByteEvalEnv>>), OptionBNoStdError> {
        for _ in 0..=MAX_NOSTD_EXPR_DEPTH {
            id = self.strip_mdata(id)?;
            let Some(rec) = self.exprs.get(&id) else {
                return Ok((id, env));
            };
            match &rec.expr {
                ExportExpr::BVar(idx) => {
                    let mut steps = usize::try_from(*idx).map_err(|_| {
                        OptionBNoStdError::new(
                            E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                            "BVar index overflow while decoding byte list",
                        )
                    })?;
                    let mut cur = env.as_ref();
                    while steps > 0 {
                        cur = cur.and_then(|n| n.parent.as_ref());
                        steps = steps.saturating_sub(1);
                    }
                    let node = cur.ok_or_else(|| {
                        OptionBNoStdError::new(
                            E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                            format!("unbound BVar({idx}) while decoding byte list"),
                        )
                    })?;
                    id = node.val_id;
                    env = node.val_env.clone();
                }
                ExportExpr::LetE {
                    decl_name: _,
                    ty: _,
                    val,
                    body,
                    nondep: _,
                } => {
                    let next_env = Rc::new(ByteEvalEnv {
                        val_id: *val,
                        val_env: env.clone(),
                        parent: env,
                    });
                    id = *body;
                    env = Some(next_env);
                }
                _ => return Ok((id, env)),
            }
        }
        Err(OptionBNoStdError::new(
            E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
            "lexical resolution depth exceeded while decoding byte list",
        ))
    }

    fn collect_app_spine(
        &self,
        mut id: u64,
        mut env: Option<Rc<ByteEvalEnv>>,
    ) -> Result<(u64, Vec<ByteEvalTerm>), OptionBNoStdError> {
        let mut args = Vec::with_capacity(8);
        for _ in 0..=MAX_NOSTD_EXPR_DEPTH {
            (id, env) = self.resolve_lexical(id, env)?;
            if let Some(rec) = self.exprs.get(&id) {
                if let ExportExpr::App { fn_expr, arg_expr } = rec.expr {
                    args.push((arg_expr, env.clone()));
                    id = fn_expr;
                    continue;
                }
            }
            args.reverse();
            return Ok((id, args));
        }
        Err(OptionBNoStdError::new(
            E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
            "App spine depth exceeded while decoding byte list",
        ))
    }

    fn require_authorized_prelude(
        &self,
        nm: u32,
        authorized_base: &BTreeSet<u32>,
        context: &str,
    ) -> Result<(), OptionBNoStdError> {
        if authorized_base.contains(&nm) {
            Ok(())
        } else {
            Err(OptionBNoStdError::new(
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                format!(
                    "unpinned Lean prelude constant `{}` encountered in {context}",
                    self.names.display(nm)
                ),
            ))
        }
    }

    fn resolve_zero_arg_const(&self, term: &ByteEvalTerm) -> Result<u32, OptionBNoStdError> {
        let (head, args) = self.collect_app_spine(term.0, term.1.clone())?;
        if !args.is_empty() {
            return Err(OptionBNoStdError::new(
                E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                format!(
                    "expected zero-arg constant while decoding byte list, got {} args",
                    args.len()
                ),
            ));
        }
        match self.exprs.get(&head) {
            Some(ExprRecord {
                expr: ExportExpr::Const { name, us: _ },
                digest: _,
            }) => Ok(*name),
            Some(_) | None => Err(OptionBNoStdError::new(
                E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                format!("expected constant expression id {head} while decoding byte list"),
            )),
        }
    }

    fn verify_elem_type_term(
        &self,
        term: &ByteEvalTerm,
        layout: ByteListLayout,
        authorized_base: &BTreeSet<u32>,
    ) -> Result<(), OptionBNoStdError> {
        match layout {
            ByteListLayout::FlatU8 => {
                let nm = self.resolve_zero_arg_const(term)?;
                if !self.names.matches_dotted_str(nm, "UInt8") {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        format!(
                            "expected byte element type `UInt8`, found `{}`",
                            self.names.display(nm)
                        ),
                    ));
                }
                self.require_authorized_prelude(nm, authorized_base, "byte element type")
            }
            ByteListLayout::ChunkedListU8 => {
                self.verify_list_type_term(term, ByteListLayout::FlatU8, authorized_base)
            }
        }
    }

    fn verify_list_type_term(
        &self,
        term: &ByteEvalTerm,
        layout: ByteListLayout,
        authorized_base: &BTreeSet<u32>,
    ) -> Result<(), OptionBNoStdError> {
        let (head, args) = self.collect_app_spine(term.0, term.1.clone())?;
        let nm = match self.exprs.get(&head) {
            Some(ExprRecord {
                expr: ExportExpr::Const { name, us: _ },
                digest: _,
            }) => *name,
            Some(_) | None => {
                return Err(OptionBNoStdError::new(
                    E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                    format!("expected `List` type application head id {head}"),
                ));
            }
        };
        if !self.names.matches_dotted_str(nm, "List") || args.len() != 1 {
            return Err(OptionBNoStdError::new(
                E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                format!(
                    "expected `List _` type argument, found `{}` (arity {})",
                    self.names.display(nm),
                    args.len()
                ),
            ));
        }
        self.require_authorized_prelude(nm, authorized_base, "byte list type")?;
        self.verify_elem_type_term(&args[0], layout, authorized_base)
    }

    fn decode_exact_nat_lit(
        &self,
        term: &ByteEvalTerm,
        authorized_base: &BTreeSet<u32>,
    ) -> Result<String, OptionBNoStdError> {
        let (nid, _) = self.resolve_lexical(term.0, term.1.clone())?;
        match self.exprs.get(&nid) {
            Some(ExprRecord {
                expr: ExportExpr::Lit(ExportLit::NatVal(s)),
                digest: _,
            }) => Ok(s.clone()),
            Some(ExprRecord {
                expr: ExportExpr::Const { name, us: _ },
                digest: _,
            }) => {
                if self.names.matches_dotted_str(*name, "Nat.zero") {
                    self.require_authorized_prelude(*name, authorized_base, "Nat.zero literal")?;
                    Ok("0".to_string())
                } else {
                    Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        format!(
                            "expected Nat literal, found constant `{}`",
                            self.names.display(*name)
                        ),
                    ))
                }
            }
            Some(_) | None => Err(OptionBNoStdError::new(
                E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                format!("expected Nat literal at expression id {nid}"),
            )),
        }
    }

    fn verify_bitvec_width_8(
        &self,
        term: &ByteEvalTerm,
        authorized_base: &BTreeSet<u32>,
    ) -> Result<(), OptionBNoStdError> {
        let (head, args) = self.collect_app_spine(term.0, term.1.clone())?;
        if args.is_empty() {
            if let Some(ExprRecord {
                expr: ExportExpr::Lit(ExportLit::NatVal(s)),
                digest: _,
            }) = self.exprs.get(&head)
            {
                if s == "8" {
                    return Ok(());
                }
            }
            return Err(OptionBNoStdError::new(
                E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                format!("BitVec.ofNat width must be literal 8 (expr id {head})"),
            ));
        }
        if args.len() == 3 {
            if let Some(ExprRecord {
                expr: ExportExpr::Const { name, us: _ },
                digest: _,
            }) = self.exprs.get(&head)
            {
                if self.names.matches_dotted_str(*name, "OfNat.ofNat") {
                    self.require_authorized_prelude(
                        *name,
                        authorized_base,
                        "BitVec.ofNat width OfNat.ofNat",
                    )?;
                    let ty_nm = self.resolve_zero_arg_const(&args[0])?;
                    if !self.names.matches_dotted_str(ty_nm, "Nat") {
                        return Err(OptionBNoStdError::new(
                            E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                            format!(
                                "BitVec.ofNat width OfNat target must be `Nat`, found `{}`",
                                self.names.display(ty_nm)
                            ),
                        ));
                    }
                    self.require_authorized_prelude(ty_nm, authorized_base, "BitVec.ofNat Nat")?;
                    let lit = self.decode_exact_nat_lit(&args[1], authorized_base)?;
                    let (ih, ia) = self.collect_app_spine(args[2].0, args[2].1.clone())?;
                    if let Some(ExprRecord {
                        expr: ExportExpr::Const { name: inm, us: _ },
                        digest: _,
                    }) = self.exprs.get(&ih)
                    {
                        if self.names.matches_dotted_str(*inm, "instOfNatNat") && ia.len() == 1 {
                            self.require_authorized_prelude(
                                *inm,
                                authorized_base,
                                "BitVec.ofNat instOfNatNat",
                            )?;
                            if lit == "8"
                                && self.decode_exact_nat_lit(&ia[0], authorized_base)? == "8"
                            {
                                return Ok(());
                            }
                        }
                    }
                }
            }
        }
        Err(OptionBNoStdError::new(
            E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
            "BitVec.ofNat width argument must be exact 8",
        ))
    }

    fn decode_u8_expr(
        &self,
        expr_id: u64,
        init_env: Option<Rc<ByteEvalEnv>>,
        authorized_base: &BTreeSet<u32>,
    ) -> Result<u8, OptionBNoStdError> {
        let mut cur = (expr_id, init_env);
        for _ in 0..16 {
            cur = self.resolve_lexical(cur.0, cur.1)?;
            if let Some(ExprRecord {
                expr: ExportExpr::Lit(ExportLit::NatVal(s)),
                digest: _,
            }) = self.exprs.get(&cur.0)
            {
                return s.parse::<u8>().map_err(|_| {
                    OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        format!("byte literal `{s}` out of u8 range"),
                    )
                });
            }
            let (head, args) = self.collect_app_spine(cur.0, cur.1)?;
            let Some(ExprRecord {
                expr: ExportExpr::Const { name: nm, us: _ },
                digest: _,
            }) = self.exprs.get(&head)
            else {
                break;
            };
            let nm = *nm;
            if self.names.matches_dotted_str(nm, "OfNat.ofNat") && args.len() == 3 {
                self.require_authorized_prelude(nm, authorized_base, "OfNat.ofNat")?;
                let ty_nm = self.resolve_zero_arg_const(&args[0])?;
                let expected_inst_name = if self.names.matches_dotted_str(ty_nm, "UInt8") {
                    "UInt8.instOfNat"
                } else if self.names.matches_dotted_str(ty_nm, "Nat") {
                    "instOfNatNat"
                } else {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        format!(
                            "unsupported OfNat.ofNat target type `{}` in byte literal",
                            self.names.display(ty_nm)
                        ),
                    ));
                };
                self.require_authorized_prelude(ty_nm, authorized_base, "OfNat target type")?;
                let lit_str = self.decode_exact_nat_lit(&args[1], authorized_base)?;
                let (inst_head, inst_args) =
                    self.collect_app_spine(args[2].0, args[2].1.clone())?;
                let Some(ExprRecord {
                    expr: ExportExpr::Const { name: inst_nm, us: _ },
                    digest: _,
                }) = self.exprs.get(&inst_head)
                else {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        format!("OfNat.ofNat instance must be `{expected_inst_name} {lit_str}`"),
                    ));
                };
                let inst_nm = *inst_nm;
                if !self.names.matches_dotted_str(inst_nm, expected_inst_name)
                    || inst_args.len() != 1
                {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        format!(
                            "forged or non-canonical OfNat instance `{}` (arity {})",
                            self.names.display(inst_nm),
                            inst_args.len()
                        ),
                    ));
                }
                self.require_authorized_prelude(inst_nm, authorized_base, "OfNat instance")?;
                let inst_lit = self.decode_exact_nat_lit(&inst_args[0], authorized_base)?;
                if inst_lit != lit_str {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        format!(
                            "OfNat instance literal `{inst_lit}` disagrees with value literal `{lit_str}`"
                        ),
                    ));
                }
                cur = args[1].clone();
                continue;
            }
            if (self.names.matches_dotted_str(nm, "UInt8.ofNat")
                || self.names.matches_dotted_str(nm, "UInt8.mk"))
                && args.len() == 1
            {
                self.require_authorized_prelude(nm, authorized_base, "UInt8 ctor")?;
                cur = args[0].clone();
                continue;
            }
            if self.names.matches_dotted_str(nm, "BitVec.ofNat") && args.len() == 2 {
                self.require_authorized_prelude(nm, authorized_base, "BitVec.ofNat")?;
                self.verify_bitvec_width_8(&args[0], authorized_base)?;
                cur = args[1].clone();
                continue;
            }
            if self.names.matches_dotted_str(nm, "Nat.zero") && args.is_empty() {
                self.require_authorized_prelude(nm, authorized_base, "Nat.zero")?;
                return Ok(0);
            }
            if args.is_empty() {
                if let Some(def) = self.decls.get(&nm).filter(|d| d.kind == ExportDeclKind::Def) {
                    if def.level_params.is_empty() {
                        if let Some(v) = def.value_expr {
                            cur = (v, None);
                            continue;
                        }
                    }
                }
            }
            break;
        }
        Err(OptionBNoStdError::new(
            E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
            format!("unable to decode UInt8 literal from expression id {expr_id}"),
        ))
    }

    fn decode_bytes_expr(
        &self,
        root_id: u64,
        layout: ByteListLayout,
        authorized_base: &BTreeSet<u32>,
    ) -> Result<Vec<u8>, OptionBNoStdError> {
        const MAX_DECODE_STEPS: usize = 4_000_000;
        let mut out: Vec<u8> = Vec::new();
        let mut stack: Vec<(u64, Option<Rc<ByteEvalEnv>>, ByteListLayout)> =
            vec![(root_id, None, layout)];
        let mut steps: usize = 0;

        while let Some((raw_id, raw_env, cur_layout)) = stack.pop() {
            steps = steps.saturating_add(1);
            if steps > MAX_DECODE_STEPS {
                return Err(OptionBNoStdError::new(
                    E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                    "step limit exceeded while decoding exported byte list",
                ));
            }
            let (head, args) = self.collect_app_spine(raw_id, raw_env)?;
            let Some(ExprRecord {
                expr: ExportExpr::Const { name: nm, us: _ },
                digest: _,
            }) = self.exprs.get(&head)
            else {
                return Err(OptionBNoStdError::new(
                    E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                    format!("unexpected non-const head id {head} while decoding byte list"),
                ));
            };
            let nm = *nm;
            if self.names.matches_dotted_str(nm, "List.nil") && args.len() == 1 {
                self.require_authorized_prelude(nm, authorized_base, "List.nil")?;
                self.verify_elem_type_term(&args[0], cur_layout, authorized_base)?;
                continue;
            }
            if self.names.matches_dotted_str(nm, "List.cons") && args.len() == 3 {
                self.require_authorized_prelude(nm, authorized_base, "List.cons")?;
                self.verify_elem_type_term(&args[0], cur_layout, authorized_base)?;
                stack.push((args[2].0, args[2].1.clone(), cur_layout));
                match cur_layout {
                    ByteListLayout::ChunkedListU8 => {
                        stack.push((args[1].0, args[1].1.clone(), ByteListLayout::FlatU8));
                    }
                    ByteListLayout::FlatU8 => {
                        if out.len() >= MAX_NOSTD_DECODED_ARTIFACT_BYTES {
                            return Err(OptionBNoStdError::new(
                                E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                                "decoded byte list exceeds 1 MiB limit",
                            ));
                        }
                        out.push(self.decode_u8_expr(
                            args[1].0,
                            args[1].1.clone(),
                            authorized_base,
                        )?);
                    }
                }
                continue;
            }
            if self.names.matches_dotted_str(nm, "List.flatten")
                && args.len() == 2
                && cur_layout == ByteListLayout::FlatU8
            {
                self.require_authorized_prelude(nm, authorized_base, "List.flatten")?;
                self.verify_elem_type_term(&args[0], ByteListLayout::FlatU8, authorized_base)?;
                stack.push((
                    args[1].0,
                    args[1].1.clone(),
                    ByteListLayout::ChunkedListU8,
                ));
                continue;
            }
            if self.names.matches_dotted_str(nm, "List.append") && args.len() == 3 {
                self.require_authorized_prelude(nm, authorized_base, "List.append")?;
                self.verify_elem_type_term(&args[0], cur_layout, authorized_base)?;
                stack.push((args[2].0, args[2].1.clone(), cur_layout));
                stack.push((args[1].0, args[1].1.clone(), cur_layout));
                continue;
            }
            if self.names.matches_dotted_str(nm, "HAppend.hAppend") && args.len() == 6 {
                self.require_authorized_prelude(nm, authorized_base, "HAppend.hAppend")?;
                self.verify_list_type_term(&args[0], cur_layout, authorized_base)?;
                self.verify_list_type_term(&args[1], cur_layout, authorized_base)?;
                self.verify_list_type_term(&args[2], cur_layout, authorized_base)?;
                let (inst_head, inst_args) =
                    self.collect_app_spine(args[3].0, args[3].1.clone())?;
                let Some(ExprRecord {
                    expr: ExportExpr::Const { name: inst_nm, us: _ },
                    digest: _,
                }) = self.exprs.get(&inst_head)
                else {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        "HAppend.hAppend instance must be `instHAppendOfAppend _ (List.instAppend _)`",
                    ));
                };
                let inst_nm = *inst_nm;
                if !self.names.matches_dotted_str(inst_nm, "instHAppendOfAppend")
                    || inst_args.len() != 2
                {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        format!(
                            "forged HAppend instance `{}` (arity {})",
                            self.names.display(inst_nm),
                            inst_args.len()
                        ),
                    ));
                }
                self.require_authorized_prelude(
                    inst_nm,
                    authorized_base,
                    "HAppend instHAppendOfAppend",
                )?;
                self.verify_list_type_term(&inst_args[0], cur_layout, authorized_base)?;
                let (la_head, la_args) =
                    self.collect_app_spine(inst_args[1].0, inst_args[1].1.clone())?;
                let Some(ExprRecord {
                    expr: ExportExpr::Const { name: la_nm, us: _ },
                    digest: _,
                }) = self.exprs.get(&la_head)
                else {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        "instHAppendOfAppend Append argument must be `List.instAppend _`",
                    ));
                };
                let la_nm = *la_nm;
                if !self.names.matches_dotted_str(la_nm, "List.instAppend") || la_args.len() != 1 {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        format!(
                            "forged Append instance `{}` (arity {})",
                            self.names.display(la_nm),
                            la_args.len()
                        ),
                    ));
                }
                self.require_authorized_prelude(
                    la_nm,
                    authorized_base,
                    "HAppend List.instAppend",
                )?;
                self.verify_elem_type_term(&la_args[0], cur_layout, authorized_base)?;
                stack.push((args[5].0, args[5].1.clone(), cur_layout));
                stack.push((args[4].0, args[4].1.clone(), cur_layout));
                continue;
            }
            if args.is_empty() {
                if let Some(def) = self.decls.get(&nm).filter(|d| d.kind == ExportDeclKind::Def) {
                    if def.level_params.is_empty() {
                        if let Some(v) = def.value_expr {
                            stack.push((v, None, cur_layout));
                            continue;
                        }
                    }
                }
            }
            return Err(OptionBNoStdError::new(
                E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                format!(
                    "unsupported constructor `{}` (arity {}) while decoding exported byte list",
                    self.names.display(nm),
                    args.len()
                ),
            ));
        }
        Ok(out)
    }

    fn collect_nonbase_const_refs(
        &self,
        root_expr_id: u64,
        authorized_base: &BTreeSet<u32>,
    ) -> Result<BTreeSet<u32>, OptionBNoStdError> {
        let mut deps = BTreeSet::new();
        self.collect_expr_deps(root_expr_id, &mut deps)?;
        let mut nonbase = BTreeSet::new();
        for dep in deps {
            if !authorized_base.contains(&dep) {
                nonbase.insert(dep);
            }
        }
        Ok(nonbase)
    }
}

// ============================================================================
// 4. Consumer-Owned #![no_std] Option B Binding & C1 Audit
// ============================================================================

/// Consumer-owned exact structural Lean kernel universe level AST (`#![no_std]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBNoStdLevelAst {
    Zero,
    Succ(Box<OptionBNoStdLevelAst>),
    Max(Box<OptionBNoStdLevelAst>, Box<OptionBNoStdLevelAst>),
    IMax(Box<OptionBNoStdLevelAst>, Box<OptionBNoStdLevelAst>),
    Param(String),
}

impl OptionBNoStdLevelAst {
    /// Construct a concrete universe level `n` (`Succ^n(Zero)`).
    pub fn from_nat(n: u64) -> Self {
        let mut cur = Self::Zero;
        for _ in 0..n {
            cur = Self::Succ(Box::new(cur));
        }
        cur
    }
}

/// Consumer-owned exact structural Lean kernel expression AST (`#![no_std]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBNoStdExprAst {
    BVar(u64),
    Sort(u64),
    Const(String),
    /// Constant with consumer-pinned universe level instantiations (rejects level substitution).
    ConstLevels(String, Vec<OptionBNoStdLevelAst>),
    App(Box<OptionBNoStdExprAst>, Box<OptionBNoStdExprAst>),
    Lam {
        ty: Box<OptionBNoStdExprAst>,
        body: Box<OptionBNoStdExprAst>,
    },
    ForallE {
        ty: Box<OptionBNoStdExprAst>,
        body: Box<OptionBNoStdExprAst>,
    },
    LetE {
        ty: Box<OptionBNoStdExprAst>,
        val: Box<OptionBNoStdExprAst>,
        body: Box<OptionBNoStdExprAst>,
    },
    Proj {
        type_name: String,
        idx: u64,
        struct_expr: Box<OptionBNoStdExprAst>,
    },
    NatVal(String),
    StrVal(String),
}

impl OptionBNoStdExprAst {
    pub fn const_levels(name: impl Into<String>, levels: Vec<OptionBNoStdLevelAst>) -> Self {
        Self::ConstLevels(name.into(), levels)
    }

    pub fn app(func: Self, arg: Self) -> Self {
        Self::App(Box::new(func), Box::new(arg))
    }

    pub fn app_chain(head: Self, args: Vec<Self>) -> Self {
        let mut cur = head;
        for arg in args {
            cur = Self::app(cur, arg);
        }
        cur
    }
}

/// Closed layout enum for exported artifact byte-list definitions (`List UInt8` vs `List (List UInt8)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteListLayout {
    FlatU8,
    ChunkedListU8,
}

/// Consumer-derived value binding enforced on a named non-base declaration in an Option B export.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBNoStdExpectedDefValue {
    /// Exact structural Lean kernel AST match on a monomorphic `def`'s value expression.
    ExactDefValueAst(OptionBNoStdExprAst),
    /// Decode a concrete `List UInt8` (`FlatU8`) or `List (List UInt8)` (`ChunkedListU8`) `def`
    /// value directly from the exported DAG and enforce exact length and BLAKE3 digest equality.
    ByteListMatchingBlake3 {
        layout: ByteListLayout,
        expected_blake3: [u8; 32],
        expected_len: usize,
    },
}

/// Named consumer-derived declaration binding inside [`NoStdOptionBBinding`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBNoStdExpectedDef {
    pub name: String,
    pub expected: OptionBNoStdExpectedDefValue,
}

/// Consumer-owned `#![no_std]` Option B C1 binding specification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoStdOptionBBinding {
    pub theorem_name: String,
    pub expected_statement: OptionBNoStdExprAst,
    pub expected_defs: Vec<OptionBNoStdExpectedDef>,
    pub pinned_base_decls: BTreeMap<String, [u8; 32]>,
    pub protected_namespaces: Vec<String>,
    pub max_export_bytes: usize,
}

/// Sealed `#![no_std]` Option B C1 audit report minted ONLY by [`audit_option_b_export_nostd`].
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBNoStdAuditReport {
    export_blake3: [u8; 32],
    format_version: String,
    theorem_name: String,
    theorem_type_blake3: [u8; 32],
    decl_count: usize,
    top_level_decl_count: usize,
    axioms: Vec<String>,
    verified_base_decls: usize,
    value_bound_defs: usize,
}

impl OptionBNoStdAuditReport {
    pub const fn export_blake3(&self) -> [u8; 32] {
        self.export_blake3
    }

    pub fn format_version(&self) -> &str {
        &self.format_version
    }

    pub fn theorem_name(&self) -> &str {
        &self.theorem_name
    }

    pub const fn theorem_type_blake3(&self) -> [u8; 32] {
        self.theorem_type_blake3
    }

    pub const fn decl_count(&self) -> usize {
        self.decl_count
    }

    pub const fn top_level_decl_count(&self) -> usize {
        self.top_level_decl_count
    }

    pub fn axioms(&self) -> &[String] {
        &self.axioms
    }

    pub const fn verified_base_decls(&self) -> usize {
        self.verified_base_decls
    }

    pub const fn value_bound_defs(&self) -> usize {
        self.value_bound_defs
    }
}

/// Private-constructor newtype proving an [`ExportDag`] was parsed AND every declared axiom was
/// unconditionally verified against [`NOSTD_PINNED_PERMITTED_AXIOM_PINS`] (`propext`,
/// `Classical.choice`, `Quot.sound`).
///
/// - Private fields, ZERO `Deserialize`, ZERO `Default`.
/// - Minted SOLELY via [`AxiomPinnedExportDag::parse_and_pin_axioms`] so no caller holding an
///   `AxiomPinnedExportDag` can ever skip axiom Merkle pinning.
#[derive(Clone, Debug)]
pub struct AxiomPinnedExportDag {
    dag: ExportDag,
    verified_axioms: Vec<String>,
}

impl AxiomPinnedExportDag {
    /// Parse raw Lean 4.35 `leanexport` NDJSON and unconditionally verify EVERY declared axiom
    /// against `NOSTD_PINNED_PERMITTED_AXIOM_PINS`.
    pub fn parse_and_pin_axioms(
        raw_ndjson: &[u8],
        max_bytes: usize,
    ) -> Result<Self, OptionBNoStdError> {
        let dag = ExportDag::parse_ndjson(raw_ndjson, max_bytes)?;
        let mut ctx = DeclDigestCtx::new();
        for &ax in &dag.axioms {
            let Some(&(_, pinned_hex)) = NOSTD_PINNED_PERMITTED_AXIOM_PINS
                .iter()
                .find(|&&(allowed, _)| dag.names.matches_dotted_str(ax, allowed))
            else {
                return Err(OptionBNoStdError::new(
                    E_NOSTD_OPTB_FORBIDDEN_AXIOM,
                    format!(
                        "Option B export declares forbidden axiom `{}`",
                        dag.names.display(ax)
                    ),
                ));
            };
            let ax_name = dag.names.display(ax);
            let pinned_digest = decode_hex32_strict(pinned_hex)?;
            let (actual_digest, _) = dag.compute_transitive_decl_digest_inner(ax, &mut ctx, 0)?;
            if actual_digest != pinned_digest {
                return Err(OptionBNoStdError::new(
                    E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                    format!(
                        "permitted axiom `{ax_name}` Merkle digest `{}` disagrees with compiled-in Lean 4.35 pin `{pinned_hex}`",
                        encode_hex32(&actual_digest)
                    ),
                ));
            }
        }
        let verified_axioms: Vec<String> = NOSTD_PERMITTED_AXIOMS
            .iter()
            .filter(|a| {
                dag.names
                    .lookup_dotted(a)
                    .is_some_and(|id| dag.axioms.contains(&id))
            })
            .map(|a| (*a).to_string())
            .collect();
        Ok(Self {
            dag,
            verified_axioms,
        })
    }

    /// Borrow the underlying axiom-pinned [`ExportDag`].
    pub fn dag(&self) -> &ExportDag {
        &self.dag
    }

    /// Consume the wrapper and recover the underlying axiom-pinned [`ExportDag`].
    pub fn into_dag(self) -> ExportDag {
        self.dag
    }

    /// Canonical ordered list of verified permitted axioms present in this export DAG.
    pub fn verified_axioms(&self) -> &[String] {
        &self.verified_axioms
    }
}

/// Parse and perform full `#![no_std]` Option B C1 AST/DAG verification on `raw_ndjson`.
///
/// Returns both the parsed [`ExportDag`] (for immediate downstream kernel typechecking via
/// `crate::lean_kernel_nostd::check_export_dag_kernel`) and the sealed [`OptionBNoStdAuditReport`].
pub fn audit_option_b_export_nostd(
    raw_ndjson: &[u8],
    binding: &NoStdOptionBBinding,
) -> Result<(ExportDag, OptionBNoStdAuditReport), OptionBNoStdError> {
    let NoStdOptionBBinding {
        ref theorem_name,
        ref expected_statement,
        ref expected_defs,
        ref pinned_base_decls,
        ref protected_namespaces,
        max_export_bytes,
    } = *binding;

    // 1. Parse AND unconditionally pin EVERY declared axiom against
    //    `NOSTD_PINNED_PERMITTED_AXIOM_PINS` via the compile-time-sealed `AxiomPinnedExportDag`.
    let pinned_dag = AxiomPinnedExportDag::parse_and_pin_axioms(raw_ndjson, max_export_bytes)?;
    let ordered_axioms = pinned_dag.verified_axioms().to_vec();
    let dag = pinned_dag.into_dag();
    let format_version = dag
        .format_version()
        .ok_or_else(|| {
            OptionBNoStdError::new(
                E_NOSTD_OPTB_PARSE_INVALID,
                "Option B export NDJSON missing meta.format.version",
            )
        })?
        .to_string();

    // Also verify any caller-supplied pins for declared axioms in `pinned_base_decls`.
    let mut ctx = DeclDigestCtx::new();
    for &ax in &dag.axioms {
        let ax_name = dag.names.display(ax);
        if let Some(expected_digest) = pinned_base_decls.get(&ax_name) {
            let (actual_digest, _) = dag.compute_transitive_decl_digest_inner(ax, &mut ctx, 0)?;
            if actual_digest != *expected_digest {
                return Err(OptionBNoStdError::new(
                    E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                    format!(
                        "permitted axiom `{ax_name}` Merkle digest `{}` disagrees with pin `{}`",
                        encode_hex32(&actual_digest),
                        encode_hex32(expected_digest)
                    ),
                ));
            }
        }
    }

    // 2. Verify all pinned base declaration transitive Merkle digests & populate authorized_base.
    let mut verified_base_decls: usize = 0;
    for (decl_name, expected_digest) in pinned_base_decls {
        let key = dag.names.lookup_dotted(decl_name).ok_or_else(|| {
            OptionBNoStdError::new(
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                format!("pinned base declaration `{decl_name}` missing from export DAG"),
            )
        })?;
        if !dag.decls.contains_key(&key) {
            return Err(OptionBNoStdError::new(
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                format!("pinned base declaration `{decl_name}` missing from export DAG"),
            ));
        }
        let (actual_digest, _) = dag.compute_transitive_decl_digest_inner(key, &mut ctx, 0)?;
        if actual_digest != *expected_digest {
            return Err(OptionBNoStdError::new(
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                format!(
                    "pinned base declaration `{decl_name}` Merkle digest `{}` disagrees with expected `{}`",
                    encode_hex32(&actual_digest),
                    encode_hex32(expected_digest)
                ),
            ));
        }
        verified_base_decls = verified_base_decls.saturating_add(1);
    }

    let DeclDigestCtx {
        visiting: _,
        decl_memo: _,
        authorized: authorized_base,
    } = ctx;

    // 3. Protected-namespace anti-injection: reject any unpinned decl under protected prefixes.
    for &decl_id in dag.decls.keys() {
        if protected_namespaces
            .iter()
            .any(|p| dag.names.in_protected_namespace(decl_id, p))
            && !authorized_base.contains(&decl_id)
        {
            return Err(OptionBNoStdError::new(
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                format!(
                    "unpinned declaration `{}` injected inside protected base namespace",
                    dag.names.display(decl_id)
                ),
            ));
        }
    }

    // 3b. Structural validation of Quot/Ind/Ctor/Rec declarations (fail-closed against forged decls).
    for decl in dag.decls.values() {
        let ExportDecl {
            name: decl_name,
            kind: _,
            ref level_params,
            type_expr: _,
            value_expr,
            ref detail,
        } = *decl;
        match detail {
            ExportDeclDetail::Quot { quot_kind } => {
                if value_expr.is_some() {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_PARSE_INVALID,
                        format!(
                            "quot declaration `{}` unexpectedly carries a value expression",
                            dag.names.display(decl_name)
                        ),
                    ));
                }
                let valid_quot = match quot_kind {
                    QuotKind::Type => {
                        dag.names.matches_dotted_str(decl_name, "Quot") && level_params.len() == 1
                    }
                    QuotKind::Ctor => {
                        dag.names.matches_dotted_str(decl_name, "Quot.mk")
                            && level_params.len() == 1
                    }
                    QuotKind::Lift => {
                        dag.names.matches_dotted_str(decl_name, "Quot.lift")
                            && level_params.len() == 2
                    }
                    QuotKind::Ind => {
                        dag.names.matches_dotted_str(decl_name, "Quot.ind")
                            && level_params.len() == 1
                    }
                };
                if !valid_quot {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_PARSE_INVALID,
                        format!(
                            "forged or non-standard quot declaration `{}` (kind={quot_kind:?}, levelParams={})",
                            dag.names.display(decl_name),
                            level_params.len()
                        ),
                    ));
                }
            }
            ExportDeclDetail::Ind {
                num_params,
                num_indices: _,
                all,
                ctors,
                is_rec: _,
                is_reflexive: _,
                num_nested,
            } => {
                if value_expr.is_some()
                    || (*num_nested != 0 && !dag.is_pinned_lean435_nested_decl(decl_name))
                {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_PARSE_INVALID,
                        format!(
                            "invalid inductive declaration `{}` (value_expr or unsupported nested inductive)",
                            dag.names.display(decl_name)
                        ),
                    ));
                }
                if all.is_empty() || !all.contains(&decl_name) {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_PARSE_INVALID,
                        format!(
                            "inductive `{}` missing from its own `all` list",
                            dag.names.display(decl_name)
                        ),
                    ));
                }
                for &sib in all {
                    let Some(sdecl) = dag.decls.get(&sib) else {
                        return Err(OptionBNoStdError::new(
                            E_NOSTD_OPTB_PARSE_INVALID,
                            format!(
                                "inductive `{}` references missing mutual sibling `{}`",
                                dag.names.display(decl_name),
                                dag.names.display(sib)
                            ),
                        ));
                    };
                    let ExportDeclDetail::Ind {
                        num_params: s_np,
                        num_indices: _,
                        all: ref s_all,
                        ctors: _,
                        is_rec: _,
                        is_reflexive: _,
                        num_nested: s_nested,
                    } = sdecl.detail
                    else {
                        return Err(OptionBNoStdError::new(
                            E_NOSTD_OPTB_PARSE_INVALID,
                            format!(
                                "inductive `{}` mutual sibling `{}` is not an inductive",
                                dag.names.display(decl_name),
                                dag.names.display(sib)
                            ),
                        ));
                    };
                    if sdecl.level_params != *level_params
                        || s_np != *num_params
                        || s_all != all
                        || s_nested != *num_nested
                        || (s_nested != 0 && !dag.is_pinned_lean435_nested_decl(sib))
                    {
                        return Err(OptionBNoStdError::new(
                            E_NOSTD_OPTB_PARSE_INVALID,
                            format!(
                                "inductive `{}` mutual sibling `{}` metadata mismatch",
                                dag.names.display(decl_name),
                                dag.names.display(sib)
                            ),
                        ));
                    }
                }
                for (expected_cidx, &ctor_nm) in ctors.iter().enumerate() {
                    let Some(cdecl) = dag.decls.get(&ctor_nm) else {
                        return Err(OptionBNoStdError::new(
                            E_NOSTD_OPTB_PARSE_INVALID,
                            format!(
                                "inductive `{}` references missing constructor `{}`",
                                dag.names.display(decl_name),
                                dag.names.display(ctor_nm)
                            ),
                        ));
                    };
                    let ExportDeclDetail::Ctor {
                        induct: c_ind,
                        cidx: c_cidx,
                        num_params: c_np,
                        num_fields: _,
                    } = cdecl.detail
                    else {
                        return Err(OptionBNoStdError::new(
                            E_NOSTD_OPTB_PARSE_INVALID,
                            format!(
                                "inductive `{}` constructor `{}` is not a Ctor",
                                dag.names.display(decl_name),
                                dag.names.display(ctor_nm)
                            ),
                        ));
                    };
                    if c_ind != decl_name
                        || c_cidx != expected_cidx as u64
                        || c_np != *num_params
                        || cdecl.level_params != *level_params
                    {
                        return Err(OptionBNoStdError::new(
                            E_NOSTD_OPTB_PARSE_INVALID,
                            format!(
                                "inductive `{}` constructor `{}` metadata mismatch",
                                dag.names.display(decl_name),
                                dag.names.display(ctor_nm)
                            ),
                        ));
                    }
                }
            }
            ExportDeclDetail::Ctor {
                induct,
                cidx,
                num_params,
                num_fields: _,
            } => {
                if value_expr.is_some() {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_PARSE_INVALID,
                        format!(
                            "ctor `{}` unexpectedly carries a value expression",
                            dag.names.display(decl_name)
                        ),
                    ));
                }
                let Some(idecl) = dag.decls.get(induct) else {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_PARSE_INVALID,
                        format!(
                            "ctor `{}` references unknown inductive `{}`",
                            dag.names.display(decl_name),
                            dag.names.display(*induct)
                        ),
                    ));
                };
                let ExportDeclDetail::Ind {
                    num_params: i_np,
                    num_indices: _,
                    all: _,
                    ctors: ref i_ctors,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: _,
                } = idecl.detail
                else {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_PARSE_INVALID,
                        format!(
                            "ctor `{}` target `{}` is not an inductive",
                            dag.names.display(decl_name),
                            dag.names.display(*induct)
                        ),
                    ));
                };
                let cidx_usize = usize::try_from(*cidx).ok();
                let listed = cidx_usize
                    .and_then(|idx| i_ctors.get(idx))
                    .is_some_and(|&listed_nm| listed_nm == decl_name);
                if !listed || *num_params != i_np || *level_params != idecl.level_params {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_PARSE_INVALID,
                        format!(
                            "forged or inconsistent ctor `{}` for inductive `{}`",
                            dag.names.display(decl_name),
                            dag.names.display(*induct)
                        ),
                    ));
                }
            }
            ExportDeclDetail::Rec {
                all,
                num_params,
                num_indices: _,
                num_motives: _,
                num_minors: _,
                rules,
                k: _,
            } => {
                if value_expr.is_some() || all.is_empty() {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_PARSE_INVALID,
                        format!(
                            "invalid recursor `{}` (empty `all` or unexpected value)",
                            dag.names.display(decl_name)
                        ),
                    ));
                }
                let Some(first_ind) = dag.decls.get(&all[0]) else {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_PARSE_INVALID,
                        format!(
                            "recursor `{}` references missing inductive `{}`",
                            dag.names.display(decl_name),
                            dag.names.display(all[0])
                        ),
                    ));
                };
                let ExportDeclDetail::Ind {
                    num_params: i_np,
                    num_indices: _,
                    all: ref i_all,
                    ctors: _,
                    is_rec: _,
                    is_reflexive: _,
                    num_nested: i_nested,
                } = first_ind.detail
                else {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_PARSE_INVALID,
                        format!(
                            "recursor `{}` target `{}` is not an inductive",
                            dag.names.display(decl_name),
                            dag.names.display(all[0])
                        ),
                    ));
                };
                if *num_params != i_np
                    || i_all != all
                    || (i_nested != 0
                        && !(dag.is_pinned_lean435_nested_decl(decl_name)
                            && dag.is_pinned_lean435_nested_decl(all[0])))
                {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_PARSE_INVALID,
                        format!(
                            "recursor `{}` disagrees with inductive `{}` metadata",
                            dag.names.display(decl_name),
                            dag.names.display(all[0])
                        ),
                    ));
                }
                for rule in rules {
                    let ExportRecRule {
                        ctor,
                        nfields,
                        rhs: _,
                    } = *rule;
                    let Some(cdecl) = dag.decls.get(&ctor) else {
                        return Err(OptionBNoStdError::new(
                            E_NOSTD_OPTB_PARSE_INVALID,
                            format!(
                                "recursor `{}` rule references missing ctor `{}`",
                                dag.names.display(decl_name),
                                dag.names.display(ctor)
                            ),
                        ));
                    };
                    let ExportDeclDetail::Ctor {
                        induct: _,
                        cidx: _,
                        num_params: _,
                        num_fields: c_nf,
                    } = cdecl.detail
                    else {
                        return Err(OptionBNoStdError::new(
                            E_NOSTD_OPTB_PARSE_INVALID,
                            format!(
                                "recursor `{}` rule target `{}` is not a ctor",
                                dag.names.display(decl_name),
                                dag.names.display(ctor)
                            ),
                        ));
                    };
                    if nfields != c_nf {
                        return Err(OptionBNoStdError::new(
                            E_NOSTD_OPTB_PARSE_INVALID,
                            format!(
                                "recursor `{}` rule `{}` nfields ({nfields}) != ctor num_fields ({c_nf})",
                                dag.names.display(decl_name),
                                dag.names.display(ctor)
                            ),
                        ));
                    }
                }
            }
            ExportDeclDetail::Axiom
            | ExportDeclDetail::Def { hints: _ }
            | ExportDeclDetail::Thm
            | ExportDeclDetail::Opaque => {}
        }
    }

    // 4. Verify monomorphic target theorem presence & exact structural AST equality.
    let thm_key = dag.names.lookup_dotted(theorem_name).ok_or_else(|| {
        OptionBNoStdError::new(
            E_NOSTD_OPTB_THEOREM_MISSING,
            format!("target theorem `{theorem_name}` missing from Option B export DAG"),
        )
    })?;
    let thm = dag
        .decls
        .get(&thm_key)
        .filter(|d| d.kind == ExportDeclKind::Thm)
        .ok_or_else(|| {
            OptionBNoStdError::new(
                E_NOSTD_OPTB_THEOREM_MISSING,
                format!("target declaration `{theorem_name}` is absent or not a theorem"),
            )
        })?;
    if !thm.level_params.is_empty() {
        return Err(OptionBNoStdError::new(
            E_NOSTD_OPTB_THEOREM_MISSING,
            format!("target theorem `{theorem_name}` has non-empty universe levelParams"),
        ));
    }
    dag.verify_exact_ast(
        thm.type_expr,
        expected_statement,
        E_NOSTD_OPTB_STMT_MISMATCH,
        0,
    )?;
    let theorem_type_blake3 = dag.expr_merkle_digest(thm.type_expr)?;

    // 5. Verify consumer-bound expected definitions (`ExactDefValueAst` & `ByteListMatchingBlake3`).
    let mut value_bound_consts: BTreeSet<u32> = BTreeSet::new();
    let mut exact_def_val_ids: Vec<(String, u64)> = Vec::with_capacity(expected_defs.len());

    for OptionBNoStdExpectedDef { name, expected } in expected_defs {
        let key_opt = dag.names.lookup_dotted(name);
        match expected {
            OptionBNoStdExpectedDefValue::ExactDefValueAst(ast) => {
                let key = key_opt.ok_or_else(|| {
                    OptionBNoStdError::new(
                        E_NOSTD_OPTB_DEF_VALUE_MISMATCH,
                        format!("export DAG omits required consumer-bound def `{name}`"),
                    )
                })?;
                let def = dag
                    .decls
                    .get(&key)
                    .filter(|d| d.kind == ExportDeclKind::Def)
                    .ok_or_else(|| {
                        OptionBNoStdError::new(
                            E_NOSTD_OPTB_DEF_VALUE_MISMATCH,
                            format!("export DAG omits required consumer-bound def `{name}`"),
                        )
                    })?;
                if !def.level_params.is_empty() {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_DEF_VALUE_MISMATCH,
                        format!("consumer-bound def `{name}` has non-empty levelParams"),
                    ));
                }
                let val_id = def.value_expr.ok_or_else(|| {
                    OptionBNoStdError::new(
                        E_NOSTD_OPTB_DEF_VALUE_MISMATCH,
                        format!("consumer-bound def `{name}` has no value expression"),
                    )
                })?;
                dag.verify_exact_ast(val_id, ast, E_NOSTD_OPTB_DEF_VALUE_MISMATCH, 0)?;
                value_bound_consts.insert(key);
                exact_def_val_ids.push((name.clone(), val_id));
            }
            OptionBNoStdExpectedDefValue::ByteListMatchingBlake3 {
                layout,
                expected_blake3,
                expected_len,
            } => {
                let key = key_opt.ok_or_else(|| {
                    OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        format!("export DAG omits required artifact byte-list def `{name}`"),
                    )
                })?;
                let def = dag
                    .decls
                    .get(&key)
                    .filter(|d| d.kind == ExportDeclKind::Def)
                    .ok_or_else(|| {
                        OptionBNoStdError::new(
                            E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                            format!("export DAG omits required artifact byte-list def `{name}`"),
                        )
                    })?;
                if !def.level_params.is_empty() {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        format!("artifact byte-list def `{name}` has non-empty levelParams"),
                    ));
                }
                let list_u8 = OptionBNoStdExprAst::app(
                    OptionBNoStdExprAst::Const("List".to_string()),
                    OptionBNoStdExprAst::Const("UInt8".to_string()),
                );
                let expected_ty_ast = match layout {
                    ByteListLayout::FlatU8 => list_u8,
                    ByteListLayout::ChunkedListU8 => OptionBNoStdExprAst::app(
                        OptionBNoStdExprAst::Const("List".to_string()),
                        list_u8,
                    ),
                };
                dag.verify_exact_ast(
                    def.type_expr,
                    &expected_ty_ast,
                    E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                    0,
                )?;
                let list_id = dag.names.lookup_dotted("List").ok_or_else(|| {
                    OptionBNoStdError::new(
                        E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                        "unpinned Lean prelude constant `List`",
                    )
                })?;
                let u8_id = dag.names.lookup_dotted("UInt8").ok_or_else(|| {
                    OptionBNoStdError::new(
                        E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                        "unpinned Lean prelude constant `UInt8`",
                    )
                })?;
                dag.require_authorized_prelude(
                    list_id,
                    &authorized_base,
                    "ByteListMatchingBlake3 type List",
                )?;
                dag.require_authorized_prelude(
                    u8_id,
                    &authorized_base,
                    "ByteListMatchingBlake3 type UInt8",
                )?;
                let val_id = def.value_expr.ok_or_else(|| {
                    OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        format!("artifact byte-list def `{name}` has no value expression"),
                    )
                })?;
                let decoded = dag.decode_bytes_expr(val_id, *layout, &authorized_base)?;
                let actual_blake3 = *blake3::hash(&decoded).as_bytes();
                if decoded.len() != *expected_len || actual_blake3 != *expected_blake3 {
                    return Err(OptionBNoStdError::new(
                        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                        format!(
                            "artifact byte-list def `{name}` decoded {} bytes (blake3 `{}`), expected {} bytes (`{}`)",
                            decoded.len(),
                            encode_hex32(&actual_blake3),
                            expected_len,
                            encode_hex32(expected_blake3)
                        ),
                    ));
                }
                value_bound_consts.insert(key);
            }
        }
    }

    // 6. C1 value-binding closure: every reachable non-base constant in target theorem type AND
    //    bound def values MUST be explicitly pinned in `expected_defs` (zero unbound non-base consts).
    for dep in dag.collect_nonbase_const_refs(thm.type_expr, &authorized_base)? {
        if !value_bound_consts.contains(&dep) {
            return Err(OptionBNoStdError::new(
                E_NOSTD_OPTB_UNBOUND_CONST,
                format!(
                    "target theorem `{theorem_name}` references unbound non-base constant `{}`",
                    dag.names.display(dep)
                ),
            ));
        }
    }
    for (def_name, val_id) in &exact_def_val_ids {
        for dep in dag.collect_nonbase_const_refs(*val_id, &authorized_base)? {
            if !value_bound_consts.contains(&dep) {
                return Err(OptionBNoStdError::new(
                    E_NOSTD_OPTB_UNBOUND_CONST,
                    format!(
                        "consumer-bound def `{def_name}` references unbound non-base constant `{}`",
                        dag.names.display(dep)
                    ),
                ));
            }
        }
    }

    let report = OptionBNoStdAuditReport {
        export_blake3: dag.raw_blake3,
        format_version,
        theorem_name: theorem_name.clone(),
        theorem_type_blake3,
        decl_count: dag.decls.len(),
        top_level_decl_count: dag.top_level_decl_count,
        axioms: ordered_axioms,
        verified_base_decls,
        value_bound_defs: value_bound_consts.len(),
    };
    Ok((dag, report))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;
    use std::process::Command;

    const PINNED_LEAN_BIN_DIR: &str =
        "/nix/store/kwvw84h9r7w0q40d3cm5xgfz0rpv7yzc-noble-lean-release-4.35.0/bin";

    struct TempDirGuard(PathBuf);

    impl TempDirGuard {
        fn create(tag: &str) -> Self {
            let pid = std::process::id();
            let mut h = blake3::Hasher::new();
            h.update(b"noble-verify-core-test-tmp/v1\0");
            h.update(tag.as_bytes());
            h.update(&pid.to_le_bytes());
            let hex = encode_hex32(h.finalize().as_bytes());
            let dir = std::env::temp_dir().join(format!("noble-vc-{tag}-{pid}-{}", &hex[..12]));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).expect("create test temp dir");
            Self(dir)
        }
    }

    impl Drop for TempDirGuard {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn export_lean_module(tag: &str, module: &str, source: &str, roots: &[&str]) -> Vec<u8> {
        let tmp = TempDirGuard::create(tag);
        let lean_path = tmp.0.join(format!("{module}.lean"));
        let olean_path = tmp.0.join(format!("{module}.olean"));
        std::fs::write(&lean_path, source).expect("write test lean source");

        let lean_bin = format!("{PINNED_LEAN_BIN_DIR}/lean");
        let export_bin = format!("{PINNED_LEAN_BIN_DIR}/leanexport");
        let path_env = format!(
            "{PINNED_LEAN_BIN_DIR}:{}",
            std::env::var("PATH").unwrap_or_default()
        );

        let compile = Command::new(&lean_bin)
            .env("PATH", &path_env)
            .arg("-R")
            .arg(&tmp.0)
            .arg("-o")
            .arg(&olean_path)
            .arg(&lean_path)
            .output()
            .expect("invoke pinned lean 4.35");
        assert!(
            compile.status.success(),
            "pinned lean compile failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&compile.stdout),
            String::from_utf8_lossy(&compile.stderr)
        );

        let mut cmd = Command::new(&export_bin);
        cmd.env("PATH", &path_env)
            .env("LEAN_PATH", &tmp.0)
            .arg(module)
            .arg("--");
        for root in roots {
            cmd.arg(root);
        }
        let exported = cmd.output().expect("invoke pinned leanexport 4.35");
        assert!(
            exported.status.success(),
            "pinned leanexport failed:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&exported.stdout),
            String::from_utf8_lossy(&exported.stderr)
        );
        exported.stdout
    }

    #[test]
    fn merkle_digests_match_pinned_lean_435_permitted_axioms_bit_exact() {
        let src = r#"
theorem uses_all_three_axioms (p q : Prop) (h : p ↔ q)
    (α : Type) (r : α → α → Prop) (a b : α) (hr : r a b)
    (ne : Nonempty α) :
    (p = q) ∧ (Quot.mk r a = Quot.mk r b) ∧ (∃ _ : α, True) :=
  ⟨propext h, Quot.sound hr, ⟨Classical.choice ne, trivial⟩⟩
"#;
        let ndjson = export_lean_module(
            "axiom-pins",
            "AxiomPins",
            src,
            &["uses_all_three_axioms"],
        );
        let dag = ExportDag::parse_ndjson(&ndjson, 16 * 1024 * 1024)
            .expect("parse real Lean 4.35 export");
        assert_eq!(dag.format_version(), Some("3.1.0"));

        for (ax_name, expected_hex) in NOSTD_PINNED_PERMITTED_AXIOM_PINS {
            let actual = dag
                .compute_transitive_decl_digest(ax_name)
                .expect("compute permitted axiom digest");
            let expected = decode_hex32_strict(expected_hex).expect("decode pinned hex");
            assert_eq!(
                actual,
                expected,
                "Merkle digest mismatch for `{ax_name}` (got {}, expected {expected_hex})",
                encode_hex32(&actual)
            );
        }
    }

    #[test]
    fn parser_rejects_duplicate_json_keys_unsafe_and_protected_injection() {
        let dup_key = b"{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"}}}\n";
        let err = ExportDag::parse_ndjson(dup_key, 4096).expect_err("duplicate JSON key must fail");
        assert_eq!(err.code, E_NOSTD_OPTB_PARSE_INVALID);

        let unsafe_ax = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"bad\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"axiom\":{\"isUnsafe\":true,\"levelParams\":[],\"name\":1,\"type\":0}}\n"
        );
        let err = ExportDag::parse_ndjson(unsafe_ax.as_bytes(), 4096)
            .expect_err("unsafe axiom must fail");
        assert_eq!(err.code, E_NOSTD_OPTB_PARSE_INVALID);

        // Protected namespace injection check
        let injected = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"NobleMemSem\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"forged\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"t\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":2,\"safety\":\"safe\",\"type\":0,\"value\":0}}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":3,\"type\":0,\"value\":0}}\n"
        );
        let binding = NoStdOptionBBinding {
            theorem_name: "t".to_string(),
            expected_statement: OptionBNoStdExprAst::Sort(0),
            expected_defs: Vec::new(),
            pinned_base_decls: BTreeMap::new(),
            protected_namespaces: vec!["NobleMemSem".to_string()],
            max_export_bytes: 1024 * 1024,
        };
        let err = audit_option_b_export_nostd(injected.as_bytes(), &binding)
            .expect_err("injected protected namespace decl must fail closed");
        assert_eq!(err.code, E_NOSTD_OPTB_BASE_DIGEST_MISMATCH);
    }

    #[test]
    fn parser_rejects_leading_zero_natval_fail_closed() {
        let bad_00 = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"ie\":0,\"natVal\":\"00\"}\n"
        );
        let err = ExportDag::parse_ndjson(bad_00.as_bytes(), 4096)
            .expect_err("leading-zero natVal \"00\" must fail closed");
        assert_eq!(err.code, E_NOSTD_OPTB_INVALID_NAT_LIT);

        let bad_07 = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"ie\":0,\"natVal\":\"07\"}\n"
        );
        let err2 = ExportDag::parse_ndjson(bad_07.as_bytes(), 4096)
            .expect_err("leading-zero natVal \"07\" must fail closed");
        assert_eq!(err2.code, E_NOSTD_OPTB_INVALID_NAT_LIT);

        let good_0 = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"ie\":0,\"natVal\":\"0\"}\n"
        );
        ExportDag::parse_ndjson(good_0.as_bytes(), 4096)
            .expect("canonical natVal \"0\" must parse cleanly");
    }

    #[test]
    fn pinned_lean435_nested_syntax_detail_digests_and_rec_tamper_rejected() {
        let src = r#"
theorem uses_syntax_recs :
    (∀ s : Lean.Syntax, s = s) ∧
    (@Lean.Syntax.rec = @Lean.Syntax.rec) ∧
    (@Lean.Syntax.rec_1 = @Lean.Syntax.rec_1) ∧
    (@Lean.Syntax.rec_2 = @Lean.Syntax.rec_2) :=
  ⟨fun _ => rfl, rfl, rfl, rfl⟩
"#;
        let ndjson = export_lean_module(
            "syntax-detail-pins",
            "SyntaxDetailPins",
            src,
            &["uses_syntax_recs"],
        );
        let dag = ExportDag::parse_ndjson(&ndjson, 16 * 1024 * 1024)
            .expect("parse real Lean 4.35 Lean.Syntax export");
        let mut mismatches: Vec<String> = Vec::new();
        for &(decl_name, expected_merkle_hex, expected_detail_hex) in
            &PINNED_LEAN435_NESTED_INDUCTIVE_DECLS
        {
            let id = dag
                .names
                .lookup_dotted(decl_name)
                .unwrap_or_else(|| panic!("missing `{decl_name}` in export"));
            let actual_merkle = dag
                .compute_transitive_decl_digest(decl_name)
                .expect("merkle digest");
            let actual_detail = dag
                .compute_nested_detail_digest(id)
                .expect("detail digest");
            let actual_merkle_hex = encode_hex32(&actual_merkle);
            let actual_detail_hex = encode_hex32(&actual_detail);
            assert_eq!(
                actual_merkle_hex, expected_merkle_hex,
                "Merkle digest mismatch for `{decl_name}`"
            );
            if actual_detail_hex != expected_detail_hex {
                mismatches.push(format!("{decl_name}={actual_detail_hex}"));
            }
        }
        assert!(
            mismatches.is_empty(),
            "Detail digest mismatches:\n{}",
            mismatches.join("\n")
        );
        for &(decl_name, _, _) in &PINNED_LEAN435_NESTED_INDUCTIVE_DECLS {
            let id = dag.names.lookup_dotted(decl_name).expect("decl id");
            assert!(
                dag.is_pinned_lean435_nested_decl(id),
                "`{decl_name}` must be recognized as pinned"
            );
        }

        // Positive control: full `#![no_std]` kernel checks the unmodified export cleanly.
        crate::lean_kernel_nostd::check_export_dag_kernel(
            &dag,
            "uses_syntax_recs",
            &crate::lean_kernel_nostd::KernelCheckLimits::default_nostd(),
        )
        .expect("unmodified Lean.Syntax export must pass NoStdLeanKernel");

        // Negative control 1: flip `"k":false` -> `"k":true` inside `Lean.Syntax.rec`
        // (JSON keys are alphabetically ordered: `"all", ..., "k", "levelParams", "name", ...`).
        let rec_id = dag.names.lookup_dotted("Lean.Syntax.rec").expect("rec id");
        let ndjson_str = core::str::from_utf8(&ndjson).expect("utf8 ndjson");
        let rec_needle = format!("\"name\":{rec_id},");
        let mut tampered_k_lines: Vec<String> = Vec::new();
        let mut flipped_k = false;
        for line in ndjson_str.lines() {
            if line.contains("\"recs\":[") && line.contains(&rec_needle) {
                let rec_pos = line.find(&rec_needle).expect("rec pos");
                let before = &line[..rec_pos];
                let k_abs = before
                    .rfind("\"k\":false")
                    .expect("expected Lean.Syntax.rec to have k=false before its name field");
                let mut mutated = String::with_capacity(line.len());
                mutated.push_str(&line[..k_abs]);
                mutated.push_str("\"k\":true");
                mutated.push_str(&line[k_abs + "\"k\":false".len()..]);
                tampered_k_lines.push(mutated);
                flipped_k = true;
            } else {
                tampered_k_lines.push(line.to_string());
            }
        }
        assert!(flipped_k, "must locate Lean.Syntax.rec line");
        let tampered_k = format!("{}\n", tampered_k_lines.join("\n"));
        let tampered_k_dag = ExportDag::parse_ndjson(tampered_k.as_bytes(), 16 * 1024 * 1024)
            .expect("tampered k still parses structurally");
        let rec_id_k = tampered_k_dag
            .names
            .lookup_dotted("Lean.Syntax.rec")
            .expect("rec id");
        assert!(
            !tampered_k_dag.is_pinned_lean435_nested_decl(rec_id_k),
            "mutating `k` on Lean.Syntax.rec MUST invalidate nested-detail pin"
        );
        let k_err = crate::lean_kernel_nostd::check_export_dag_kernel(
            &tampered_k_dag,
            "uses_syntax_recs",
            &crate::lean_kernel_nostd::KernelCheckLimits::default_nostd(),
        )
        .expect_err("NoStdLeanKernel MUST reject mutated Lean.Syntax.rec `k` flag");
        assert_eq!(k_err.code, crate::lean_kernel_nostd::E_KERNEL_INVALID_REC);

        // Negative control 2: mutate `rhs` in a `Lean.Syntax.rec` reduction rule.
        let mut tampered_rhs_lines: Vec<String> = Vec::new();
        let mut mutated_rhs = false;
        for line in ndjson_str.lines() {
            if line.contains("\"recs\":[") && line.contains(&rec_needle) {
                let rec_pos = line.find(&rec_needle).expect("rec pos");
                let after_rec = &line[rec_pos..];
                let rhs_rel = after_rec
                    .find("\"rhs\":")
                    .expect("expected rule rhs in Lean.Syntax.rec");
                let abs_pos = rec_pos + rhs_rel + 6;
                let after = &line[abs_pos..];
                let digits_len = after.bytes().take_while(|b| b.is_ascii_digit()).count();
                assert!(digits_len > 0);
                let mut mutated = String::with_capacity(line.len());
                mutated.push_str(&line[..abs_pos]);
                mutated.push('0');
                mutated.push_str(&after[digits_len..]);
                tampered_rhs_lines.push(mutated);
                mutated_rhs = true;
            } else {
                tampered_rhs_lines.push(line.to_string());
            }
        }
        assert!(mutated_rhs, "must mutate rule rhs on Lean.Syntax.rec");
        let tampered_rhs = format!("{}\n", tampered_rhs_lines.join("\n"));
        let tampered_rhs_dag = ExportDag::parse_ndjson(tampered_rhs.as_bytes(), 16 * 1024 * 1024)
            .expect("tampered rhs still parses structurally");
        let rec_id_rhs = tampered_rhs_dag
            .names
            .lookup_dotted("Lean.Syntax.rec")
            .expect("rec id");
        assert!(
            !tampered_rhs_dag.is_pinned_lean435_nested_decl(rec_id_rhs),
            "mutating rule `rhs` on Lean.Syntax.rec MUST invalidate nested-detail pin"
        );
        let rhs_err = crate::lean_kernel_nostd::check_export_dag_kernel(
            &tampered_rhs_dag,
            "uses_syntax_recs",
            &crate::lean_kernel_nostd::KernelCheckLimits::default_nostd(),
        )
        .expect_err("NoStdLeanKernel MUST reject mutated Lean.Syntax.rec rule rhs");
        assert_eq!(rhs_err.code, crate::lean_kernel_nostd::E_KERNEL_INVALID_REC);
    }

    #[test]
    fn p1_5_forged_propext_fails_closed_even_with_empty_pinned_base_decls() {
        let forged = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"False\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"boom\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"ie\":2,\"const\":{\"name\":2,\"us\":[]}}\n",
            "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[],\"recs\":[]}}\n",
            "{\"axiom\":{\"name\":2,\"levelParams\":[],\"type\":1,\"isUnsafe\":false}}\n",
            "{\"thm\":{\"name\":3,\"levelParams\":[],\"type\":1,\"value\":2}}\n"
        );
        let binding = NoStdOptionBBinding {
            theorem_name: "boom".to_string(),
            expected_statement: OptionBNoStdExprAst::Const("False".to_string()),
            expected_defs: Vec::new(),
            pinned_base_decls: BTreeMap::new(),
            protected_namespaces: Vec::new(),
            max_export_bytes: 1024 * 1024,
        };
        let err = audit_option_b_export_nostd(forged.as_bytes(), &binding)
            .expect_err("P1-5: forged `axiom propext : False` MUST fail closed with empty pinned_base_decls");
        assert_eq!(err.code, E_NOSTD_OPTB_BASE_DIGEST_MISMATCH);
    }

    #[test]
    fn p2_6_seg_str_hash_digits_rejected_to_prevent_seg_num_collision() {
        let colliding_str = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Foo\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"#5\"}}\n"
        );
        let err = ExportDag::parse_ndjson(colliding_str.as_bytes(), 4096)
            .expect_err("P2-6: Name.str(Foo, \"#5\") MUST be rejected fail-closed");
        assert_eq!(err.code, E_NOSTD_OPTB_PARSE_INVALID);

        // Legitimate Name.num(Foo, 5) still parses cleanly.
        let valid_num = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Foo\"}}\n",
            "{\"in\":2,\"num\":{\"pre\":1,\"i\":5}}\n"
        );
        let dag = ExportDag::parse_ndjson(valid_num.as_bytes(), 4096)
            .expect("legitimate Name.num(Foo, 5) must parse cleanly");
        assert_eq!(dag.names.display(dag.names.get_by_export_id(2).unwrap()), "Foo.#5");
    }

    #[test]
    fn axiom_pinned_export_dag_rejects_forged_propext_and_forbidden_axioms() {
        // 1. Axiom-free clean export succeeds via AxiomPinnedExportDag::parse_and_pin_axioms.
        let clean = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"True\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[],\"recs\":[]}}\n"
        );
        let pinned = AxiomPinnedExportDag::parse_and_pin_axioms(clean.as_bytes(), 65_536)
            .expect("clean export without axioms must mint AxiomPinnedExportDag");
        assert!(pinned.verified_axioms().is_empty());
        assert_eq!(pinned.dag().format_version(), Some("3.1.0"));

        // 2. Forged `axiom propext : False` MUST fail closed inside parse_and_pin_axioms!
        let forged_propext = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"False\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"propext\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[],\"recs\":[]}}\n",
            "{\"axiom\":{\"name\":2,\"levelParams\":[],\"type\":1,\"isUnsafe\":false}}\n"
        );
        let err_propext = AxiomPinnedExportDag::parse_and_pin_axioms(forged_propext.as_bytes(), 65_536)
            .expect_err("forged propext MUST fail closed in AxiomPinnedExportDag::parse_and_pin_axioms");
        assert_eq!(err_propext.code, E_NOSTD_OPTB_BASE_DIGEST_MISMATCH);

        // 3. Forbidden axiom (`sorryAx`) MUST fail closed inside parse_and_pin_axioms!
        let forbidden_sorry = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"False\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"sorryAx\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"inductive\":{\"types\":[{\"name\":1,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":[1],\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isUnsafe\":false,\"isReflexive\":false}],\"ctors\":[],\"recs\":[]}}\n",
            "{\"axiom\":{\"name\":2,\"levelParams\":[],\"type\":1,\"isUnsafe\":false}}\n"
        );
        let err_sorry = AxiomPinnedExportDag::parse_and_pin_axioms(forbidden_sorry.as_bytes(), 65_536)
            .expect_err("sorryAx MUST fail closed in AxiomPinnedExportDag::parse_and_pin_axioms");
        assert_eq!(err_sorry.code, E_NOSTD_OPTB_FORBIDDEN_AXIOM);
    }
}
