#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Option B C1 AST/DAG parser and verifier.
//!
//! Parses raw Lean 4.35 `leanexport` NDJSON (`&[u8]`) with zero `serde`, zero OS/POSIX calls,
//! zero `unsafe`, and zero `#[allow(...)]`. Enforces strict JSON syntax, duplicate-key rejection,
//! bounded nesting depth, transitive Merkle declaration digests bit-exact with
//! `OPTB_BASE_DECL_DIGEST_DOMAIN`, permitted axioms `⊆ ["propext", "Classical.choice", "Quot.sound"]`,
//! monomorphic theorem root & structural AST equality, C1 value-binding closure, and pinned base
//! declaration digests + protected-namespace anti-injection.

use alloc::{
    borrow::Cow,
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    rc::Rc,
    string::{String, ToString},
    sync::Arc,
    vec,
    vec::Vec,
};
use core::{cmp::Ordering, fmt};

use noble_pcc_elf_core::dag_scc_core::{
    validate_ind_block_membership, IndBlockMemberDesc, IndBlockMemberKind,
};
use noble_pcc_elf_core::lean_kernel_ind_core::check_quot_decl_header_and_arity;
use noble_pcc_elf_core::tcb_parsers::export_dag_parse_core::{
    check_axiom_name_and_type_pin_sound, check_export_dag_axiom_whitelist_complete,
    check_export_dag_decl_kind_and_binding, check_export_dag_level_param_count_and_unique,
    check_export_dag_node_acyclic_ref, check_export_id_insert, check_export_json_depth,
    check_ndjson_record_eof, check_parent_ref_strictly_prior, decode_hex32_nostd,
    is_canonical_nat_val_bytes, validate_export_str_segment, validate_ndjson_line_len,
    ExportDagParseCoreError,
};
use noble_pcc_elf_core::tcb_parsers::strict_json_core::{
    parse_hex4_at, scan_json_int_token, skip_json_ws, StrictJsonCoreError,
};

pub const OPTB_BASE_DECL_DIGEST_DOMAIN: &str = "noble-pcc-optb-base-decl/v1";
pub const NOSTD_PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

pub const NOSTD_PINNED_PERMITTED_AXIOM_PINS: [(&str, &str); 3] = [
    ("propext", "058ed42bc1c2439945697caed0a1d80585771f64ffaf84e93b7e971ff334f97a"),
    ("Classical.choice", "33f85606a192824cba6fbde975f0d53a9f4641e51331fe90d80fb2fd37b65b52"),
    ("Quot.sound", "a61d69833baf16308cb4655d5ee1ab263ffe73bd63f850f5f329e7b940ddd651"),
];

pub(crate) const PINNED_NESTED_DETAIL_DOMAIN: &str = "noble-lean435-nested-detail/v1";

pub(crate) const PINNED_LEAN435_NESTED_INDUCTIVE_DECLS: [(&str, &str, &str); 8] = [
    ("Lean.Syntax", "df08f23b1d5b7c72aca88e535329629800eeb3572992642ca43bc9448675be8a", "f028cf80c2593582e1ce36d60887b08add9d737538c4c0fe773e9ec6cd2f7650"),
    ("Lean.Syntax.missing", "dff9f846f1f0144c4b12df1d75a28b357942cd8f356a746865416e6b6ca4b544", "b9cc873a15f34ea928788ca4f742e51b89e788b31f5d8458c7742360b5f77aa6"),
    ("Lean.Syntax.node", "fafe74df159d179b93950ad7eee3d384c1b69278e3c669976ae21a7c03461fbf", "02694acb56d001db5766b1ec7b4434e3f22a4868912b396833e8027b5dcdfa46"),
    ("Lean.Syntax.atom", "21285514b13721913f4928459c9e2f3400b761d8dbd49c12fbaa43fa2b78b26e", "b3ac19fd98756add6b44e1e4f2b2533ab66ade1ceb5f498f3fed7189b81888a1"),
    ("Lean.Syntax.ident", "cdc51db1cd537f9973dff35e204f569be739d628635f0978f520626fe202269f", "c053566d96b4a576991623b8c6e2dad100eb6f0a1df7a361b8b69fe54faf799c"),
    ("Lean.Syntax.rec", "d1fff1bb4e7356b94575c4a0bcededbb847cffba4be4f762eb28eed6fe65eabe", "05c1a3cdfbab3e93d0990dc4c2f84f249cca1907a61636dd43a05aa4fa636fb5"),
    ("Lean.Syntax.rec_1", "167a457e1e1ebabe0e194d0d6ecdd109acdcc2153d2bdb2fa971786565730859", "59666968e2830bb527d2056aff402def52f883253b90b81e4e7c3584cc2045a7"),
    ("Lean.Syntax.rec_2", "5fa54834c93551ac9dc72b5e4495fa25e24abfb4278727d44c918b868773c02c", "216f4be7836e541bddbafd1d9698d335afdfa24dc941e857ec0961d0737d7afd"),
];

pub const MAX_NOSTD_JSON_DEPTH: usize = 64;
pub const MAX_NOSTD_EXPR_DEPTH: usize = 2048;
pub const MAX_NOSTD_NDJSON_LINE_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_NOSTD_DECODED_ARTIFACT_BYTES: usize = 1024 * 1024;

pub const E_NOSTD_OPTB_PARSE_INVALID: &str = "E_NOSTD_OPTB_PARSE_INVALID";
pub const E_NOSTD_OPTB_INVALID_NAT_LIT: &str = "E_NOSTD_OPTB_INVALID_NAT_LIT";
pub const E_NOSTD_OPTB_FORBIDDEN_AXIOM: &str = "E_NOSTD_OPTB_FORBIDDEN_AXIOM";
pub const E_NOSTD_OPTB_THEOREM_MISSING: &str = "E_NOSTD_OPTB_THEOREM_MISSING";
pub const E_NOSTD_OPTB_STMT_MISMATCH: &str = "E_NOSTD_OPTB_STMT_MISMATCH";
pub const E_NOSTD_OPTB_UNBOUND_CONST: &str = "E_NOSTD_OPTB_UNBOUND_CONST";
pub const E_NOSTD_OPTB_BASE_DIGEST_MISMATCH: &str = "E_NOSTD_OPTB_BASE_DIGEST_MISMATCH";
pub const E_NOSTD_OPTB_DEF_VALUE_MISMATCH: &str = "E_NOSTD_OPTB_DEF_VALUE_MISMATCH";
pub const E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH: &str = "E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH";

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBNoStdError {
    pub code: &'static str,
    pub message: String,
}

impl OptionBNoStdError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self { code, message: message.into() }
    }
}

impl fmt::Display for OptionBNoStdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

#[inline]
fn fail<T>(code: &'static str, msg: impl Into<String>) -> Result<T, OptionBNoStdError> {
    Err(OptionBNoStdError::new(code, msg))
}

#[inline]
fn optb_parse_err(msg: impl Into<String>) -> OptionBNoStdError {
    OptionBNoStdError::new(E_NOSTD_OPTB_PARSE_INVALID, msg)
}

#[inline]
fn art_err<T>(msg: impl Into<String>) -> Result<T, OptionBNoStdError> {
    fail(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, msg)
}

pub fn is_canonical_decimal_nat(s: &str) -> bool {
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

pub fn decode_hex32_strict(hex: &str) -> Result<[u8; 32], OptionBNoStdError> {
    decode_hex32_nostd(hex.as_bytes()).map_err(|_| {
        optb_parse_err(format!("invalid 64-char hex digest (len={})", hex.len()))
    })
}

// ============================================================================
// 1. Strict Zero-Serde #![no_std] Streaming JSON Cursor
// ============================================================================

pub struct NdjsonCursor<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line_no: usize,
}

impl<'a> NdjsonCursor<'a> {
    pub fn new(src: &'a str, line_no: usize) -> Self {
        Self { src, bytes: src.as_bytes(), pos: 0, line_no }
    }

    pub fn line_no(&self) -> usize { self.line_no }

    pub fn err(&self, msg: &str) -> OptionBNoStdError {
        optb_parse_err(format!("NDJSON line {} col {}: {msg}", self.line_no, self.pos))
    }

    #[inline]
    pub fn peek(&self) -> Option<u8> { self.bytes.get(self.pos).copied() }

    pub fn skip_ws(&mut self) { self.pos = skip_json_ws(self.bytes, self.pos); }

    pub fn expect_byte(&mut self, expected: u8) -> Result<(), OptionBNoStdError> {
        self.skip_ws();
        match self.peek() {
            Some(b) if b == expected => {
                self.pos = self.pos.saturating_add(1);
                Ok(())
            }
            Some(_) | None => Err(self.err(&format!("expected `{}`", expected as char))),
        }
    }

    pub fn expect_eof(&mut self) -> Result<(), OptionBNoStdError> {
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

    fn skip_digit_run(&mut self, err_msg: &str) -> Result<(), OptionBNoStdError> {
        if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
            return Err(self.err(err_msg));
        }
        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.pos = self.pos.saturating_add(1);
        }
        Ok(())
    }

    fn skip_json_uint_digits(&mut self) -> Result<(), OptionBNoStdError> {
        match self.peek() {
            Some(b'0') => {
                self.pos = self.pos.saturating_add(1);
                if self.peek().is_some_and(|b| b.is_ascii_digit()) {
                    return Err(self.err("leading zero in integer"));
                }
                Ok(())
            }
            Some(b'1'..=b'9') => self.skip_digit_run("malformed integer"),
            Some(_) | None => Err(self.err("expected unsigned JSON integer")),
        }
    }

    fn consume_lit(&mut self, lit: &[u8]) -> bool {
        if self.bytes.get(self.pos..self.pos.saturating_add(lit.len())) == Some(lit) {
            self.pos = self.pos.saturating_add(lit.len());
            true
        } else {
            false
        }
    }

    pub fn parse_string_cow(&mut self) -> Result<Cow<'a, str>, OptionBNoStdError> {
        self.skip_ws();
        self.expect_byte(b'"')?;
        let start = self.pos;
        while let Some(&b) = self.bytes.get(self.pos) {
            if b == b'"' {
                let s = &self.src[start..self.pos];
                self.pos = self.pos.saturating_add(1);
                return Ok(Cow::Borrowed(s));
            }
            if b == b'\\' { break; }
            if b < 0x20 { return Err(self.err("unescaped control character in JSON string")); }
            self.pos = self.pos.saturating_add(1);
        }
        let mut out = String::from(&self.src[start..self.pos]);
        while let Some(&b) = self.bytes.get(self.pos) {
            match b {
                b'"' => { self.pos = self.pos.saturating_add(1); return Ok(Cow::Owned(out)); }
                b'\\' => {
                    self.pos = self.pos.saturating_add(1);
                    let esc = self.peek().ok_or_else(|| self.err("truncated escape"))?;
                    self.pos = self.pos.saturating_add(1);
                    let ch = match esc {
                        b'"' => '"', b'\\' => '\\', b'/' => '/', b'b' => '\u{0008}',
                        b'f' => '\u{000C}', b'n' => '\n', b'r' => '\r', b't' => '\t',
                        b'u' => {
                            let code = self.parse_hex4()?;
                            let cp = if (0xD800..=0xDBFF).contains(&code) {
                                if !self.consume_lit(b"\\u") { return Err(self.err("lone high surrogate")); }
                                let lo = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&lo) { return Err(self.err("invalid low surrogate")); }
                                0x10000u32.saturating_add(
                                    ((code as u32).saturating_sub(0xD800) << 10)
                                        | (lo as u32).saturating_sub(0xDC00),
                                )
                            } else if (0xDC00..=0xDFFF).contains(&code) {
                                return Err(self.err("lone low surrogate"));
                            } else {
                                code as u32
                            };
                            char::from_u32(cp).ok_or_else(|| self.err("invalid unicode scalar"))?
                        }
                        _ => return Err(self.err("invalid JSON string escape")),
                    };
                    out.push(ch);
                }
                c if c < 0x20 => return Err(self.err("unescaped control character in JSON string")),
                _ => {
                    let ch = self.src[self.pos..].chars().next().ok_or_else(|| self.err("invalid UTF-8"))?;
                    self.pos = self.pos.saturating_add(ch.len_utf8());
                    out.push(ch);
                }
            }
        }
        Err(self.err("unterminated JSON string"))
    }

    pub fn parse_u64(&mut self) -> Result<u64, OptionBNoStdError> {
        self.skip_ws();
        let start = self.pos;
        self.skip_json_uint_digits()?;
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err(self.err("expected integer, found float/exponent"));
        }
        self.src[start..self.pos].parse::<u64>().map_err(|_| self.err("u64 overflow"))
    }

    pub fn parse_bool(&mut self) -> Result<bool, OptionBNoStdError> {
        self.skip_ws();
        if self.consume_lit(b"true") { Ok(true) }
        else if self.consume_lit(b"false") { Ok(false) }
        else { Err(self.err("expected JSON boolean")) }
    }

    pub fn parse_null(&mut self) -> Result<(), OptionBNoStdError> {
        self.skip_ws();
        if self.consume_lit(b"null") { Ok(()) } else { Err(self.err("expected JSON null")) }
    }

    pub fn parse_int_raw_token(&mut self) -> Result<&'a str, StrictJsonCoreError> {
        self.skip_ws();
        let start = self.pos;
        let (end, _is_neg) = scan_json_int_token(self.bytes, start)?;
        self.pos = end;
        Ok(&self.src[start..end])
    }

    pub fn parse_object_with<E, F, M>(
        &mut self,
        depth: usize,
        map_err: &M,
        mut on_field: F,
    ) -> Result<usize, E>
    where
        F: FnMut(&mut Self, &str) -> Result<(), E>,
        M: Fn(OptionBNoStdError) -> E,
    {
        if check_export_json_depth(depth).is_err() && depth > MAX_NOSTD_JSON_DEPTH {
            return Err(map_err(self.err("JSON nesting depth limit exceeded")));
        }
        self.skip_ws();
        self.expect_byte(b'{').map_err(map_err)?;
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos = self.pos.saturating_add(1);
            return Ok(0);
        }
        let mut seen: Vec<Cow<'a, str>> = Vec::with_capacity(6);
        loop {
            let key = self.parse_string_cow().map_err(map_err)?;
            if seen.iter().any(|k| k.as_ref() == key.as_ref()) {
                return Err(map_err(self.err(&format!("DuplicateKey: duplicate JSON key `{key}`"))));
            }
            seen.push(key);
            self.skip_ws();
            self.expect_byte(b':').map_err(map_err)?;
            let key_ref = seen[seen.len().saturating_sub(1)].as_ref();
            on_field(self, key_ref)?;
            self.skip_ws();
            match self.peek() {
                Some(b',') => { self.pos = self.pos.saturating_add(1); self.skip_ws(); }
                Some(b'}') => { self.pos = self.pos.saturating_add(1); return Ok(seen.len()); }
                Some(_) | None => return Err(map_err(self.err("expected `,` or `}` in JSON object"))),
            }
        }
    }

    pub fn parse_object<F: FnMut(&mut Self, &str) -> Result<(), OptionBNoStdError>>(
        &mut self,
        depth: usize,
        on_field: F,
    ) -> Result<usize, OptionBNoStdError> {
        self.parse_object_with(depth, &|e| e, on_field)
    }

    pub fn parse_array_with<E, F, M>(
        &mut self,
        depth: usize,
        map_err: &M,
        mut on_elem: F,
    ) -> Result<usize, E>
    where
        F: FnMut(&mut Self, usize) -> Result<(), E>,
        M: Fn(OptionBNoStdError) -> E,
    {
        if depth > MAX_NOSTD_JSON_DEPTH {
            return Err(map_err(self.err("JSON nesting depth limit exceeded")));
        }
        self.skip_ws();
        self.expect_byte(b'[').map_err(map_err)?;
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
                Some(b',') => { self.pos = self.pos.saturating_add(1); self.skip_ws(); }
                Some(b']') => { self.pos = self.pos.saturating_add(1); return Ok(idx); }
                Some(_) | None => return Err(map_err(self.err("expected `,` or `]` in JSON array"))),
            }
        }
    }

    pub fn parse_array<F: FnMut(&mut Self, usize) -> Result<(), OptionBNoStdError>>(
        &mut self,
        depth: usize,
        on_elem: F,
    ) -> Result<usize, OptionBNoStdError> {
        self.parse_array_with(depth, &|e| e, on_elem)
    }

    pub fn parse_u64_pair(&mut self, depth: usize) -> Result<(u64, u64), OptionBNoStdError> {
        let mut pair = [0u64; 2];
        let n = self.parse_array(depth, |c, i| {
            if i >= 2 { return Err(c.err("expected 2-element integer array")); }
            pair[i] = c.parse_u64()?;
            Ok(())
        })?;
        if n != 2 { return Err(self.err("expected 2-element integer array")); }
        Ok((pair[0], pair[1]))
    }

    pub fn parse_u64_vec(&mut self, depth: usize) -> Result<Vec<u64>, OptionBNoStdError> {
        let mut out = Vec::new();
        self.parse_array(depth, |c, _| { out.push(c.parse_u64()?); Ok(()) })?;
        Ok(out)
    }

    pub fn skip_value(&mut self, depth: usize) -> Result<(), OptionBNoStdError> {
        if depth > MAX_NOSTD_JSON_DEPTH {
            return Err(self.err("JSON nesting depth limit exceeded"));
        }
        self.skip_ws();
        let next_d = depth.saturating_add(1);
        match self.peek() {
            Some(b'{') => { self.parse_object(next_d, |c, _| c.skip_value(next_d))?; Ok(()) }
            Some(b'[') => { self.parse_array(next_d, |c, _| c.skip_value(next_d))?; Ok(()) }
            Some(b'"') => { let _ = self.parse_string_cow()?; Ok(()) }
            Some(b't' | b'f') => { let _ = self.parse_bool()?; Ok(()) }
            Some(b'n') => self.parse_null(),
            Some(b'-' | b'0'..=b'9') => {
                if self.peek() == Some(b'-') { self.pos = self.pos.saturating_add(1); }
                self.skip_json_uint_digits()?;
                if self.peek() == Some(b'.') {
                    self.pos = self.pos.saturating_add(1);
                    self.skip_digit_run("malformed JSON fraction")?;
                }
                if matches!(self.peek(), Some(b'e' | b'E')) {
                    self.pos = self.pos.saturating_add(1);
                    if matches!(self.peek(), Some(b'+' | b'-')) { self.pos = self.pos.saturating_add(1); }
                    self.skip_digit_run("malformed JSON exponent")?;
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
    for b in parent.to_le_bytes().into_iter().chain(core::iter::once(seg_kind)).chain(bytes.iter().copied()) {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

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
            entries: vec![NameEntry { parent: 0, seg_kind: SEG_ANON, depth: 0, seg_off: 0, seg_len: 0, num_val: 0 }],
            str_slab: Vec::new(),
            intern_table: vec![u32::MAX; 1024],
            dense_ids: vec![0],
            sparse_ids: BTreeMap::new(),
        }
    }

    fn seg_str(&self, e: NameEntry) -> &str {
        let start = e.seg_off as usize;
        core::str::from_utf8(&self.str_slab[start..start.saturating_add(e.seg_len as usize)]).unwrap_or("")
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
            if cur == u32::MAX { return (slot, None); }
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

    fn intern(&mut self, parent: u32, seg_kind: u8, seg_bytes: &[u8], num_val: u64) -> Result<u32, OptionBNoStdError> {
        let key_bytes = if seg_kind == SEG_STR { seg_bytes } else { &num_val.to_le_bytes() };
        if let (_, Some(id)) = self.probe(parent, seg_kind, key_bytes, num_val) {
            return Ok(id);
        }
        if self.entries.len().saturating_mul(2) >= self.intern_table.len() {
            self.rehash();
        }
        let depth = self.entries[parent as usize].depth.checked_add(1)
            .ok_or_else(|| optb_parse_err("Lean name segment depth overflow"))?;
        let (seg_off, seg_len) = if seg_kind == SEG_STR {
            let off = u32::try_from(self.str_slab.len()).map_err(|_| optb_parse_err("name string slab overflow"))?;
            let len = u32::try_from(seg_bytes.len()).map_err(|_| optb_parse_err("name segment length overflow"))?;
            self.str_slab.extend_from_slice(seg_bytes);
            (off, len)
        } else {
            (0, 0)
        };
        let id = u32::try_from(self.entries.len()).map_err(|_| optb_parse_err("name count overflow"))?;
        self.entries.push(NameEntry { parent, seg_kind, depth, seg_off, seg_len, num_val });
        let (slot, _) = self.probe(parent, seg_kind, key_bytes, num_val);
        self.intern_table[slot] = id;
        Ok(id)
    }

    pub fn get_by_export_id(&self, export_id: u64) -> Option<u32> {
        usize::try_from(export_id).ok().and_then(|i| self.dense_ids.get(i).copied())
            .or_else(|| self.sparse_ids.get(&export_id).copied())
    }

    fn bind_export_id(&mut self, export_id: u64, canon: u32, line_no: usize) -> Result<(), OptionBNoStdError> {
        let is_dense = check_export_id_insert(
            export_id, self.dense_ids.len(), !self.sparse_ids.is_empty(), self.get_by_export_id(export_id).is_some(),
        ).map_err(|_| optb_parse_err(format!("duplicate name index `in`: {export_id} at line {line_no}")))?;
        if is_dense { self.dense_ids.push(canon); } else { self.sparse_ids.insert(export_id, canon); }
        Ok(())
    }

    pub fn lookup_dotted(&self, dotted: &str) -> Option<u32> {
        if dotted.is_empty() { return Some(0); }
        let mut cur = 0u32;
        for seg in dotted.split('.') { cur = self.probe(cur, SEG_STR, seg.as_bytes(), 0).1?; }
        Some(cur)
    }

    pub fn matches_dotted_str(&self, mut cur: u32, expected: &str) -> bool {
        if expected.is_empty() { return cur == 0; }
        for seg in expected.rsplit('.') {
            if cur == 0 { return false; }
            let e = self.entries[cur as usize];
            if e.seg_kind != SEG_STR || self.seg_str(e) != seg { return false; }
            cur = e.parent;
        }
        cur == 0
    }

    pub fn in_protected_namespace(&self, canon: u32, prefix: &str) -> bool {
        let trimmed = prefix.trim_end_matches('.');
        if trimmed.is_empty() { return false; }
        let prefix_len = trimmed.bytes().filter(|&b| b == b'.').count().saturating_add(1);
        let depth = self.entries[canon as usize].depth as usize;
        if depth < prefix_len { return false; }
        let mut cur = canon;
        for _ in 0..depth.saturating_sub(prefix_len) { cur = self.entries[cur as usize].parent; }
        for seg in trimmed.rsplit('.') {
            let e = self.entries[cur as usize];
            if e.seg_kind != SEG_STR || self.seg_str(e) != seg { return false; }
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
        if a == b { return Ordering::Equal; }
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
            if ord != Ordering::Equal { return ord; }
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
            if i > 0 { out.push('.'); }
            let e = self.entries[id as usize];
            if e.seg_kind == SEG_STR { out.push_str(self.seg_str(e)); }
            else { out.push('#'); out.push_str(&e.num_val.to_string()); }
        }
        out
    }
}

// ============================================================================
// 3. ExportDag Representation (Levels, Expressions, Declarations)
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportLevel { Zero, Succ(u64), Max(u64, u64), IMax(u64, u64), Param(u32) }

#[derive(Clone, Copy, Debug)]
struct LevelRecord { level: ExportLevel, digest: [u8; 32], nat_val: u32 }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderInfo { Default, Implicit, StrictImplicit, InstImplicit }

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportLit { NatVal(String), StrVal(String) }

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportExpr {
    BVar(u64),
    Sort(u64),
    Const { name: u32, us: Vec<u64> },
    App { fn_expr: u64, arg_expr: u64 },
    Lam { binder_name: u32, binder_info: BinderInfo, ty: u64, body: u64 },
    ForallE { binder_name: u32, binder_info: BinderInfo, ty: u64, body: u64 },
    LetE { decl_name: u32, ty: u64, val: u64, body: u64, nondep: bool },
    Lit(ExportLit),
    Proj { type_name: u32, idx: u64, struct_expr: u64 },
    MData { inner: u64 },
}

#[derive(Clone, Debug)]
struct ExprRecord { expr: ExportExpr, digest: [u8; 32] }

const EXPR_CHUNK_SHIFT: usize = 16;
const EXPR_CHUNK_SIZE: usize = 1 << EXPR_CHUNK_SHIFT;
const MAX_DENSE_EXPR_ID: u64 = 16_777_216;

#[derive(Clone, Debug)]
struct ChunkedExprMap {
    dense_chunks: Vec<Arc<Vec<Option<ExprRecord>>>>,
    sparse: BTreeMap<u64, ExprRecord>,
}

impl ChunkedExprMap {
    fn new() -> Self { Self { dense_chunks: Vec::new(), sparse: BTreeMap::new() } }

    fn get(&self, id: &u64) -> Option<&ExprRecord> {
        let raw = *id;
        if raw < MAX_DENSE_EXPR_ID {
            let (ci, si) = ((raw as usize) >> EXPR_CHUNK_SHIFT, (raw as usize) & (EXPR_CHUNK_SIZE - 1));
            if let Some(rec) = self.dense_chunks.get(ci).and_then(|c| c.get(si)).and_then(Option::as_ref) {
                return Some(rec);
            }
        }
        self.sparse.get(id)
    }

    fn insert(&mut self, id: u64, rec: ExprRecord) -> Option<ExprRecord> {
        if id < MAX_DENSE_EXPR_ID {
            let (ci, si) = ((id as usize) >> EXPR_CHUNK_SHIFT, (id as usize) & (EXPR_CHUNK_SIZE - 1));
            if ci <= self.dense_chunks.len() {
                if ci == self.dense_chunks.len() {
                    let mut v = Vec::with_capacity(EXPR_CHUNK_SIZE);
                    v.resize_with(EXPR_CHUNK_SIZE, || None);
                    self.dense_chunks.push(Arc::new(v));
                }
                return Arc::make_mut(&mut self.dense_chunks[ci])[si].replace(rec);
            }
        }
        self.sparse.insert(id, rec)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportDeclKind { Axiom, Def, Thm, Opaque, Quot, Ind, Ctor, Rec }

impl ExportDeclKind {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Axiom => "axiom", Self::Def => "def", Self::Thm => "thm", Self::Opaque => "opaque",
            Self::Quot => "quot", Self::Ind => "ind", Self::Ctor => "ctor", Self::Rec => "rec",
        }
    }
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Axiom => 0, Self::Def => 1, Self::Thm => 2, Self::Opaque => 3,
            Self::Quot => 4, Self::Ind => 5, Self::Ctor => 6, Self::Rec => 7,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReducibilityHint { Opaque, Abbrev, Regular(u32) }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotKind { Type, Ctor, Lift, Ind }

impl QuotKind {
    pub(crate) const fn tag(self) -> u8 {
        match self { Self::Type => 0, Self::Ctor => 1, Self::Lift => 2, Self::Ind => 3 }
    }
    pub(crate) const fn expected_name(self) -> &'static str {
        match self { Self::Type => "Quot", Self::Ctor => "Quot.mk", Self::Lift => "Quot.lift", Self::Ind => "Quot.ind" }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExportRecRule { pub ctor: u32, pub nfields: u64, pub rhs: u64 }

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportDeclDetail {
    Axiom,
    Def { hints: ReducibilityHint },
    Thm,
    Opaque,
    Quot { quot_kind: QuotKind },
    Ind { num_params: u64, num_indices: u64, all: Vec<u32>, ctors: Vec<u32>, is_rec: bool, is_reflexive: bool, num_nested: u64 },
    Ctor { induct: u32, cidx: u64, num_params: u64, num_fields: u64 },
    Rec { all: Vec<u32>, num_params: u64, num_indices: u64, num_motives: u64, num_minors: u64, rules: Vec<ExportRecRule>, k: bool },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportDecl {
    pub name: u32,
    pub kind: ExportDeclKind,
    pub level_params: Vec<u32>,
    pub type_expr: u64,
    pub value_expr: Option<u64>,
    pub detail: ExportDeclDetail,
}

#[derive(Clone, Debug)]
pub struct ExportDag {
    names: ExportNameArena,
    levels: BTreeMap<u64, LevelRecord>,
    exprs: ChunkedExprMap,
    decls: BTreeMap<u32, ExportDecl>,
    decl_order: Vec<u32>,
    inductive_siblings: BTreeMap<u32, Vec<u32>>,
    axioms: BTreeSet<u32>,
    format_version: Option<String>,
    top_level_decl_count: usize,
    raw_blake3: [u8; 32],
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DeclValuePolicy { Absent, Required, RequiredSafeDef }

fn parse_binder_info(s: &str) -> Result<BinderInfo, OptionBNoStdError> {
    match s {
        "default" => Ok(BinderInfo::Default),
        "implicit" => Ok(BinderInfo::Implicit),
        "strictImplicit" => Ok(BinderInfo::StrictImplicit),
        "instImplicit" => Ok(BinderInfo::InstImplicit),
        _ => Err(optb_parse_err(format!("unrecognized binderInfo `{s}`"))),
    }
}

fn parse_hints(c: &mut NdjsonCursor<'_>, depth: usize) -> Result<ReducibilityHint, OptionBNoStdError> {
    c.skip_ws();
    match c.peek() {
        Some(b'"') => match c.parse_string_cow()?.as_ref() {
            "abbrev" => Ok(ReducibilityHint::Abbrev),
            "opaque" => Ok(ReducibilityHint::Opaque),
            s => Err(c.err(&format!("unrecognized def hints `{s}`"))),
        },
        Some(b'{') => {
            let mut height: Option<u32> = None;
            c.parse_object(depth, |hc, hk| match hk {
                "regular" => {
                    let v = hc.parse_u64()?;
                    height = Some(u32::try_from(v).map_err(|_| hc.err("def hints.regular height exceeds u32"))?);
                    Ok(())
                }
                _ => hc.skip_value(depth.saturating_add(1)),
            })?;
            Ok(ReducibilityHint::Regular(height.ok_or_else(|| c.err("def hints object missing `regular` height"))?))
        }
        Some(_) | None => Err(c.err("malformed def `hints` field")),
    }
}

fn req_field<T>(v: Option<T>, what: &str, line_no: usize) -> Result<T, OptionBNoStdError> {
    v.ok_or_else(|| optb_parse_err(format!("{what} at line {line_no}")))
}

fn resolve_export_name(names: &ExportNameArena, id: u64, ctx: &str, line_no: usize) -> Result<u32, OptionBNoStdError> {
    names.get_by_export_id(id).ok_or_else(|| optb_parse_err(format!("{ctx} references unknown name id {id} at line {line_no}")))
}

fn resolve_opt_name(names: &ExportNameArena, id: Option<u64>, ctx: &str, line_no: usize) -> Result<u32, OptionBNoStdError> {
    match id { Some(nid) => resolve_export_name(names, nid, ctx, line_no), None => Ok(0) }
}

fn resolve_export_names(names: &ExportNameArena, ids: &[u64], ctx: &str, line_no: usize) -> Result<Vec<u32>, OptionBNoStdError> {
    let mut out = Vec::with_capacity(ids.len());
    for &id in ids { out.push(resolve_export_name(names, id, ctx, line_no)?); }
    Ok(out)
}

fn lookup_level_acyclic(levels: &BTreeMap<u64, LevelRecord>, node_id: u64, ref_id: u64, line_no: usize) -> Result<LevelRecord, OptionBNoStdError> {
    let rec = levels.get(&ref_id).copied();
    check_export_dag_node_acyclic_ref(node_id, ref_id, rec.is_some())
        .map_err(|_| optb_parse_err(format!("dangling or cyclic universe level reference id {ref_id} at line {line_no}")))?;
    rec.ok_or_else(|| optb_parse_err(format!("dangling universe level reference id {ref_id} at line {line_no}")))
}

fn lookup_expr_digest_acyclic(exprs: &ChunkedExprMap, node_id: u64, ref_id: u64, line_no: usize) -> Result<[u8; 32], OptionBNoStdError> {
    let rec = exprs.get(&ref_id);
    check_export_dag_node_acyclic_ref(node_id, ref_id, rec.is_some())
        .map_err(|_| optb_parse_err(format!("dangling or cyclic expression reference id {ref_id} at line {line_no}")))?;
    rec.map(|r| r.digest).ok_or_else(|| optb_parse_err(format!("dangling expression reference id {ref_id} at line {line_no}")))
}

fn hash_tagged_digests(tag: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(tag);
    for p in parts { h.update(p); }
    *h.finalize().as_bytes()
}

fn insert_unique_decl(
    decls: &mut BTreeMap<u32, ExportDecl>,
    decl_order: &mut Vec<u32>,
    names: &ExportNameArena,
    nm: u32,
    decl: ExportDecl,
) -> Result<(), OptionBNoStdError> {
    if decls.insert(nm, decl).is_some() {
        return Err(optb_parse_err(format!("duplicate declaration `{}` in Option B export NDJSON", names.display(nm))));
    }
    decl_order.push(nm);
    Ok(())
}

fn parse_decl_record(
    cur: &mut NdjsonCursor<'_>,
    kind: ExportDeclKind,
    names: &ExportNameArena,
    val_policy: DeclValuePolicy,
    depth: usize,
) -> Result<(u32, ExportDecl), OptionBNoStdError> {
    let (line_no, kstr, d1) = (cur.line_no, kind.as_str(), depth.saturating_add(1));
    let (mut is_unsafe, mut safety_ok, mut safety_seen) = (false, false, None::<String>);
    let (mut name_id, mut type_expr, mut value_expr, mut lp_ids) = (None, None, None, None);
    let (mut hints, mut quot_kind) = (ReducibilityHint::Regular(0), None);
    let (mut num_params, mut num_indices, mut num_fields, mut num_motives, mut num_minors, mut num_nested, mut cidx) =
        (0u64, 0u64, 0u64, 0u64, 0u64, 0u64, 0u64);
    let (mut induct_id, mut all_ids, mut ctor_ids) = (None, Vec::new(), Vec::new());
    let (mut is_rec, mut is_reflexive, mut k_flag, mut rules) = (false, false, false, Vec::new());

    cur.parse_object(depth, |c, key| {
        match key {
            "isUnsafe" => is_unsafe = c.parse_bool()?,
            "safety" => {
                let s = c.parse_string_cow()?;
                safety_ok = s.as_ref() == "safe";
                safety_seen = Some(s.into_owned());
            }
            "name" => name_id = Some(c.parse_u64()?),
            "type" => type_expr = Some(c.parse_u64()?),
            "value" => value_expr = Some(c.parse_u64()?),
            "levelParams" => lp_ids = Some(c.parse_u64_vec(d1)?),
            "hints" => hints = parse_hints(c, d1)?,
            "kind" => {
                let s = c.parse_string_cow()?;
                quot_kind = Some(match s.as_ref() {
                    "type" => QuotKind::Type, "ctor" => QuotKind::Ctor,
                    "lift" => QuotKind::Lift, "ind" => QuotKind::Ind,
                    _ => return Err(c.err(&format!("unrecognized quot kind `{s}`"))),
                });
            }
            "numParams" => num_params = c.parse_u64()?,
            "numIndices" => num_indices = c.parse_u64()?,
            "numFields" => num_fields = c.parse_u64()?,
            "numMotives" => num_motives = c.parse_u64()?,
            "numMinors" => num_minors = c.parse_u64()?,
            "numNested" => num_nested = c.parse_u64()?,
            "cidx" => cidx = c.parse_u64()?,
            "induct" => induct_id = Some(c.parse_u64()?),
            "all" => all_ids = c.parse_u64_vec(d1)?,
            "ctors" => ctor_ids = c.parse_u64_vec(d1)?,
            "isRec" => is_rec = c.parse_bool()?,
            "isReflexive" => is_reflexive = c.parse_bool()?,
            "k" => k_flag = c.parse_bool()?,
            "rules" => {
                c.parse_array(d1, |rc, _| {
                    let (mut r_ctor, mut r_nfields, mut r_rhs) = (None, None, None);
                    rc.parse_object(depth.saturating_add(2), |fc, fk| {
                        match fk {
                            "ctor" => r_ctor = Some(fc.parse_u64()?),
                            "nfields" => r_nfields = Some(fc.parse_u64()?),
                            "rhs" => r_rhs = Some(fc.parse_u64()?),
                            _ => fc.skip_value(depth.saturating_add(3))?,
                        }
                        Ok(())
                    })?;
                    let ctor = resolve_export_name(names, req_field(r_ctor, "rec rule missing `ctor`", line_no)?, "rec rule ctor", line_no)?;
                    rules.push(ExportRecRule {
                        ctor,
                        nfields: req_field(r_nfields, "rec rule missing `nfields`", line_no)?,
                        rhs: req_field(r_rhs, "rec rule missing `rhs`", line_no)?,
                    });
                    Ok(())
                })?;
            }
            _ => c.skip_value(d1)?,
        }
        Ok(())
    })?;

    let lps_raw = req_field(lp_ids, &format!("{kstr} missing `levelParams` array"), line_no)?;
    let val = match val_policy {
        DeclValuePolicy::Absent => None,
        DeclValuePolicy::Required | DeclValuePolicy::RequiredSafeDef => value_expr,
    };
    check_export_dag_decl_kind_and_binding(kind.tag(), is_unsafe, safety_ok, val.is_some(), lps_raw.len(), false).map_err(|_| {
        optb_parse_err(format!("invalid `{kstr}` declaration safety/value binding (unsafe={is_unsafe}, safety={safety_seen:?}, has_value={}) at line {line_no}", val.is_some()))
    })?;

    let nm = resolve_export_name(names, req_field(name_id, &format!("{kstr} missing integer `name`"), line_no)?, kstr, line_no)?;
    let ty = req_field(type_expr, &format!("{kstr} missing integer `type`"), line_no)?;
    let level_params = resolve_export_names(names, &lps_raw, kstr, line_no)?;

    let detail = match kind {
        ExportDeclKind::Axiom => ExportDeclDetail::Axiom,
        ExportDeclKind::Def => ExportDeclDetail::Def { hints },
        ExportDeclKind::Thm => ExportDeclDetail::Thm,
        ExportDeclKind::Opaque => ExportDeclDetail::Opaque,
        ExportDeclKind::Quot => ExportDeclDetail::Quot { quot_kind: req_field(quot_kind, "quot declaration missing `kind`", line_no)? },
        ExportDeclKind::Ind => ExportDeclDetail::Ind {
            num_params, num_indices,
            all: resolve_export_names(names, &all_ids, "ind.all", line_no)?,
            ctors: resolve_export_names(names, &ctor_ids, "ind.ctors", line_no)?,
            is_rec, is_reflexive, num_nested,
        },
        ExportDeclKind::Ctor => ExportDeclDetail::Ctor {
            induct: resolve_export_name(names, req_field(induct_id, "ctor declaration missing `induct`", line_no)?, "ctor.induct", line_no)?,
            cidx, num_params, num_fields,
        },
        ExportDeclKind::Rec => ExportDeclDetail::Rec {
            all: resolve_export_names(names, &all_ids, "rec.all", line_no)?,
            num_params, num_indices, num_motives, num_minors, rules, k: k_flag,
        },
    };
    Ok((nm, ExportDecl { name: nm, kind, level_params, type_expr: ty, value_expr: val, detail }))
}

pub struct ExportDeclDigestCtx {
    pub visiting: BTreeSet<u32>,
    pub decl_memo: BTreeMap<u32, [u8; 32]>,
    pub authorized: BTreeSet<u32>,
}

impl ExportDeclDigestCtx {
    pub fn new() -> Self {
        Self { visiting: BTreeSet::new(), decl_memo: BTreeMap::new(), authorized: BTreeSet::new() }
    }
}

type DeclDigestCtx = ExportDeclDigestCtx;

#[derive(Clone)]
struct ByteEvalEnv {
    val_id: u64,
    val_env: Option<Rc<ByteEvalEnv>>,
    parent: Option<Rc<ByteEvalEnv>>,
}

type ByteEvalTerm = (u64, Option<Rc<ByteEvalEnv>>);

fn validate_ind_block(
    decls: &BTreeMap<u32, ExportDecl>,
    names: &ExportNameArena,
    block_types: &[u32],
    block_members: &[u32],
    line_no: usize,
) -> Result<(), OptionBNoStdError> {
    let mut member_descs = Vec::with_capacity(block_members.len());
    let mut all_pool = Vec::new();
    for &member_name in block_members {
        let member_decl = decls.get(&member_name).ok_or_else(|| {
            optb_parse_err(format!("inductive block member `{}` missing at line {line_no}", names.display(member_name)))
        })?;
        let desc = match &member_decl.detail {
            ExportDeclDetail::Ind { num_params: _, num_indices: _, all, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ } => {
                let all_start = all_pool.len();
                all_pool.extend_from_slice(all);
                IndBlockMemberDesc { kind: IndBlockMemberKind::Ind, name: member_name, induct: 0, all_start, all_len: all.len(), listed_in_parent_ctors: false }
            }
            ExportDeclDetail::Ctor { induct, cidx: _, num_params: _, num_fields: _ } => {
                let listed_in_parent_ctors = decls.get(induct).is_some_and(|pd| {
                    matches!(&pd.detail, ExportDeclDetail::Ind { num_params: _, num_indices: _, all: _, ctors, is_rec: _, is_reflexive: _, num_nested: _ } if ctors.contains(&member_name))
                });
                IndBlockMemberDesc { kind: IndBlockMemberKind::Ctor, name: member_name, induct: *induct, all_start: 0, all_len: 0, listed_in_parent_ctors }
            }
            ExportDeclDetail::Rec { all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ } => {
                let all_start = all_pool.len();
                all_pool.extend_from_slice(all);
                IndBlockMemberDesc { kind: IndBlockMemberKind::Rec, name: member_name, induct: 0, all_start, all_len: all.len(), listed_in_parent_ctors: false }
            }
            ExportDeclDetail::Axiom | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Thm | ExportDeclDetail::Opaque | ExportDeclDetail::Quot { quot_kind: _ } => {
                IndBlockMemberDesc { kind: IndBlockMemberKind::NonInductive, name: member_name, induct: 0, all_start: 0, all_len: 0, listed_in_parent_ctors: false }
            }
        };
        member_descs.push(desc);
    }
    validate_ind_block_membership(block_types, &member_descs, &all_pool)
        .map_err(|err| optb_parse_err(format!("inductive block membership check failed ({err:?}) at line {line_no}")))
}

impl ExportDag {
    pub fn new_empty() -> Self {
        let mut levels = BTreeMap::new();
        levels.insert(0, LevelRecord {
            level: ExportLevel::Zero,
            digest: hash_tagged_digests(b"noble-pcc-optb-level/v1\0zero", &[]),
            nat_val: 0,
        });
        Self {
            names: ExportNameArena::new(), levels, exprs: ChunkedExprMap::new(), decls: BTreeMap::new(),
            decl_order: Vec::new(), inductive_siblings: BTreeMap::new(), axioms: BTreeSet::new(),
            format_version: None, top_level_decl_count: 0, raw_blake3: [0u8; 32],
        }
    }

    pub fn finish_raw_blake3(&mut self, raw_blake3: [u8; 32]) { self.raw_blake3 = raw_blake3; }

    pub fn parse_ndjson(raw_ndjson: &[u8], max_bytes: usize) -> Result<Self, OptionBNoStdError> {
        if raw_ndjson.is_empty() { return Err(optb_parse_err("Option B export NDJSON is empty")); }
        if raw_ndjson.len() > max_bytes {
            return Err(optb_parse_err(format!("Option B export NDJSON size {} exceeds strict cap {max_bytes}", raw_ndjson.len())));
        }
        let mut dag = Self::new_empty();
        let mut any_non_empty = false;
        for (idx, raw_line) in raw_ndjson.split(|&b| b == b'\n').enumerate() {
            if dag.ingest_ndjson_line(raw_line, idx.saturating_add(1))? { any_non_empty = true; }
        }
        if !any_non_empty { return Err(optb_parse_err("Option B export NDJSON is empty")); }
        dag.finish_raw_blake3(*blake3::hash(raw_ndjson).as_bytes());
        Ok(dag)
    }

    pub fn ingest_ndjson_line(&mut self, raw_line: &[u8], line_no: usize) -> Result<bool, OptionBNoStdError> {
        if validate_ndjson_line_len(raw_line).is_err() {
            return Err(optb_parse_err(format!("NDJSON line {line_no} exceeded {MAX_NOSTD_NDJSON_LINE_BYTES}-byte limit")));
        }
        let trimmed = core::str::from_utf8(raw_line)
            .map_err(|_| optb_parse_err(format!("NDJSON line {line_no} is not valid UTF-8")))?.trim();
        if trimmed.is_empty() { return Ok(false); }

        let Self { names, levels, exprs, decls, decl_order, inductive_siblings, axioms, format_version, top_level_decl_count, raw_blake3: _ } = self;
        let mut cur = NdjsonCursor::new(trimmed, line_no);
        let (mut has_meta, mut decl_matched) = (false, false);
        let (mut in_id, mut in_name) = (None, None);
        let (mut il_id, mut il_val) = (None, None);
        let (mut ie_id, mut ie_rec) = (None, None);

        let top_keys = cur.parse_object(0, |c, key| match key {
            "meta" => {
                has_meta = true;
                let mut ver = None;
                c.parse_object(1, |mc, mk| if mk == "format" {
                    mc.parse_object(2, |fc, fk| if fk == "version" {
                        ver = Some(fc.parse_string_cow()?.into_owned());
                        Ok(())
                    } else { fc.skip_value(3) })?;
                    Ok(())
                } else { mc.skip_value(2) })?;
                *format_version = Some(req_field(ver, "malformed meta record missing meta.format.version", line_no)?);
                Ok(())
            }
            "in" => { in_id = Some(c.parse_u64()?); Ok(()) }
            "str" => {
                let (mut pre_id, mut tail) = (None, None);
                c.parse_object(1, |sc, sk| {
                    match sk { "pre" => pre_id = Some(sc.parse_u64()?), "str" => tail = Some(sc.parse_string_cow()?.into_owned()), _ => sc.skip_value(2)? }
                    Ok(())
                })?;
                let pid = req_field(pre_id, "name str record missing `pre`", line_no)?;
                let parent_opt = names.get_by_export_id(pid);
                check_parent_ref_strictly_prior(in_id.unwrap_or(0), pid, parent_opt.is_some())
                    .map_err(|_| optb_parse_err(format!("name str record references unknown or out-of-order prefix id {pid} at line {line_no}")))?;
                let parent = req_field(parent_opt, &format!("name str record references unknown prefix id {pid}"), line_no)?;
                let ts = req_field(tail, "name str record missing `str`", line_no)?;
                if validate_export_str_segment(ts.as_bytes()).is_err() {
                    return Err(optb_parse_err(format!("export contains illegal name segment `{ts}` at line {line_no}")));
                }
                in_name = Some(names.intern(parent, SEG_STR, ts.as_bytes(), 0)?);
                Ok(())
            }
            "num" => {
                let (mut pre_id, mut num_i) = (None, None);
                c.parse_object(1, |nc, nk| {
                    match nk { "pre" => pre_id = Some(nc.parse_u64()?), "i" => num_i = Some(nc.parse_u64()?), _ => nc.skip_value(2)? }
                    Ok(())
                })?;
                let parent = resolve_export_name(names, req_field(pre_id, "name num record missing `pre`", line_no)?, "name num pre", line_no)?;
                let n = req_field(num_i, "name num record missing `i`", line_no)?;
                in_name = Some(names.intern(parent, SEG_NUM, &[], n)?);
                Ok(())
            }
            "il" => { il_id = Some(c.parse_u64()?); Ok(()) }
            "succ" => {
                let a = c.parse_u64()?;
                let al = lookup_level_acyclic(levels, il_id.unwrap_or(0), a, line_no)?;
                let nat_val = if al.nat_val < u32::MAX.saturating_sub(1) { al.nat_val.saturating_add(1) } else { u32::MAX };
                il_val = Some(LevelRecord { level: ExportLevel::Succ(a), digest: hash_tagged_digests(b"noble-pcc-optb-level/v1\0succ:", &[&al.digest]), nat_val });
                Ok(())
            }
            "max" | "imax" => {
                let (a, b) = c.parse_u64_pair(1)?;
                let node_id = il_id.unwrap_or(0);
                let (al, bl) = (lookup_level_acyclic(levels, node_id, a, line_no)?, lookup_level_acyclic(levels, node_id, b, line_no)?);
                let (tag, level): (&[u8], ExportLevel) = if key == "max" {
                    (b"noble-pcc-optb-level/v1\0max:", ExportLevel::Max(a, b))
                } else {
                    (b"noble-pcc-optb-level/v1\0imax:", ExportLevel::IMax(a, b))
                };
                il_val = Some(LevelRecord { level, digest: hash_tagged_digests(tag, &[&al.digest, &bl.digest]), nat_val: u32::MAX });
                Ok(())
            }
            "param" => {
                let nm = resolve_export_name(names, c.parse_u64()?, "universe level param", line_no)?;
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-level/v1\0param:");
                names.hash_into(nm, &mut h);
                il_val = Some(LevelRecord { level: ExportLevel::Param(nm), digest: *h.finalize().as_bytes(), nat_val: u32::MAX });
                Ok(())
            }
            "ie" => { ie_id = Some(c.parse_u64()?); Ok(()) }
            "bvar" => {
                let v = c.parse_u64()?;
                ie_rec = Some(ExprRecord { expr: ExportExpr::BVar(v), digest: hash_tagged_digests(b"noble-pcc-optb-expr/v2\0bvar:", &[&v.to_le_bytes()]) });
                Ok(())
            }
            "sort" => {
                let lid = c.parse_u64()?;
                let lh = lookup_level_acyclic(levels, 0, lid, line_no)?.digest;
                ie_rec = Some(ExprRecord { expr: ExportExpr::Sort(lid), digest: hash_tagged_digests(b"noble-pcc-optb-expr/v2\0sort:", &[&lh]) });
                Ok(())
            }
            "const" => {
                let (mut nopt, mut uopt) = (None, None);
                c.parse_object(1, |cc, ck| {
                    match ck { "name" => nopt = Some(cc.parse_u64()?), "us" => uopt = Some(cc.parse_u64_vec(2)?), _ => cc.skip_value(2)? }
                    Ok(())
                })?;
                let (Some(nid), Some(us)) = (nopt, uopt) else { return Err(optb_parse_err(format!("malformed `ie.const` at line {line_no}"))); };
                let nm = resolve_export_name(names, nid, "const", line_no)?;
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-expr/v2\0const:");
                names.hash_into(nm, &mut h);
                h.update(&(us.len() as u64).to_le_bytes());
                for &u in &us { h.update(&lookup_level_acyclic(levels, 0, u, line_no)?.digest); }
                ie_rec = Some(ExprRecord { expr: ExportExpr::Const { name: nm, us }, digest: *h.finalize().as_bytes() });
                Ok(())
            }
            "app" => {
                let (mut fn_id, mut arg_id) = (None, None);
                c.parse_object(1, |ac, ak| {
                    match ak { "fn" => fn_id = Some(ac.parse_u64()?), "arg" => arg_id = Some(ac.parse_u64()?), _ => ac.skip_value(2)? }
                    Ok(())
                })?;
                let (Some(f), Some(a)) = (fn_id, arg_id) else { return Err(optb_parse_err(format!("malformed `ie.app` at line {line_no}"))); };
                let nid = ie_id.unwrap_or(0);
                let (fh, ah) = (lookup_expr_digest_acyclic(exprs, nid, f, line_no)?, lookup_expr_digest_acyclic(exprs, nid, a, line_no)?);
                ie_rec = Some(ExprRecord { expr: ExportExpr::App { fn_expr: f, arg_expr: a }, digest: hash_tagged_digests(b"noble-pcc-optb-expr/v2\0app:", &[&fh, &ah]) });
                Ok(())
            }
            "lam" | "forallE" => {
                let (mut bname_id, mut binfo, mut ty_id, mut body_id) = (None, BinderInfo::Default, None, None);
                c.parse_object(1, |xc, xk| {
                    match xk {
                        "name" => bname_id = Some(xc.parse_u64()?),
                        "binderInfo" => binfo = parse_binder_info(xc.parse_string_cow()?.as_ref())?,
                        "type" => ty_id = Some(xc.parse_u64()?),
                        "body" => body_id = Some(xc.parse_u64()?),
                        _ => xc.skip_value(2)?,
                    }
                    Ok(())
                })?;
                let (Some(t), Some(b)) = (ty_id, body_id) else { return Err(optb_parse_err(format!("malformed `ie.{key}` at line {line_no}"))); };
                let binder_name = resolve_opt_name(names, bname_id, key, line_no)?;
                let cur_id = ie_id.unwrap_or(0);
                let (th, bh) = (lookup_expr_digest_acyclic(exprs, cur_id, t, line_no)?, lookup_expr_digest_acyclic(exprs, cur_id, b, line_no)?);
                let (tag, expr): (&[u8], ExportExpr) = if key == "lam" {
                    (b"noble-pcc-optb-expr/v2\0lam:", ExportExpr::Lam { binder_name, binder_info: binfo, ty: t, body: b })
                } else {
                    (b"noble-pcc-optb-expr/v2\0forall:", ExportExpr::ForallE { binder_name, binder_info: binfo, ty: t, body: b })
                };
                ie_rec = Some(ExprRecord { expr, digest: hash_tagged_digests(tag, &[&th, &bh]) });
                Ok(())
            }
            "letE" => {
                let (mut dname_id, mut ty_id, mut val_id, mut body_id, mut nondep) = (None, None, None, None, false);
                c.parse_object(1, |lc, lk| {
                    match lk {
                        "name" => dname_id = Some(lc.parse_u64()?),
                        "type" => ty_id = Some(lc.parse_u64()?),
                        "value" => val_id = Some(lc.parse_u64()?),
                        "body" => body_id = Some(lc.parse_u64()?),
                        "nondep" => nondep = lc.parse_bool()?,
                        _ => lc.skip_value(2)?,
                    }
                    Ok(())
                })?;
                let (Some(t), Some(v), Some(b)) = (ty_id, val_id, body_id) else { return Err(optb_parse_err(format!("malformed `ie.letE` at line {line_no}"))); };
                let decl_name = resolve_opt_name(names, dname_id, "letE", line_no)?;
                let cur_id = ie_id.unwrap_or(0);
                let (th, vh, bh) = (
                    lookup_expr_digest_acyclic(exprs, cur_id, t, line_no)?,
                    lookup_expr_digest_acyclic(exprs, cur_id, v, line_no)?,
                    lookup_expr_digest_acyclic(exprs, cur_id, b, line_no)?,
                );
                ie_rec = Some(ExprRecord {
                    expr: ExportExpr::LetE { decl_name, ty: t, val: v, body: b, nondep },
                    digest: hash_tagged_digests(b"noble-pcc-optb-expr/v2\0let:", &[&th, &vh, &bh]),
                });
                Ok(())
            }
            "proj" => {
                let (mut tno, mut ixo, mut sio) = (None, None, None);
                c.parse_object(1, |pc, pk| {
                    match pk {
                        "typeName" => tno = Some(pc.parse_u64()?),
                        "idx" => ixo = Some(pc.parse_u64()?),
                        "struct" => sio = Some(pc.parse_u64()?),
                        _ => pc.skip_value(2)?,
                    }
                    Ok(())
                })?;
                let (Some(tn_id), Some(pidx), Some(sid)) = (tno, ixo, sio) else { return Err(optb_parse_err(format!("malformed `ie.proj` at line {line_no}"))); };
                let tn = resolve_export_name(names, tn_id, "proj.typeName", line_no)?;
                let sh = lookup_expr_digest_acyclic(exprs, ie_id.unwrap_or(0), sid, line_no)?;
                let mut h = blake3::Hasher::new();
                h.update(b"noble-pcc-optb-expr/v2\0proj:");
                names.hash_into(tn, &mut h);
                h.update(&pidx.to_le_bytes());
                h.update(&sh);
                ie_rec = Some(ExprRecord { expr: ExportExpr::Proj { type_name: tn, idx: pidx, struct_expr: sid }, digest: *h.finalize().as_bytes() });
                Ok(())
            }
            "natVal" | "strVal" => {
                let s = c.parse_string_cow()?.into_owned();
                let is_nat = key == "natVal";
                let tag: &[u8] = if is_nat { b"noble-pcc-optb-expr/v2\0nat:" } else { b"noble-pcc-optb-expr/v2\0str:" };
                let digest = hash_tagged_digests(tag, &[&(s.len() as u64).to_le_bytes(), s.as_bytes()]);
                let lit = if is_nat {
                    if !is_canonical_decimal_nat(&s) {
                        return fail(E_NOSTD_OPTB_INVALID_NAT_LIT, format!("non-canonical or invalid natVal literal `{s}` at line {line_no}"));
                    }
                    ExportLit::NatVal(s)
                } else { ExportLit::StrVal(s) };
                ie_rec = Some(ExprRecord { expr: ExportExpr::Lit(lit), digest });
                Ok(())
            }
            "mdata" => {
                let mut inner = None;
                c.parse_object(1, |mc, mk| if mk == "expr" { inner = Some(mc.parse_u64()?); Ok(()) } else { mc.skip_value(2) })?;
                let eid = req_field(inner, "malformed `ie.mdata`", line_no)?;
                let eh = lookup_expr_digest_acyclic(exprs, ie_id.unwrap_or(0), eid, line_no)?;
                ie_rec = Some(ExprRecord { expr: ExportExpr::MData { inner: eid }, digest: eh });
                Ok(())
            }
            "inductive" => {
                decl_matched = true;
                let (mut is_block, mut is_unsafe) = (false, false);
                let (mut block_types, mut block_members) = (Vec::new(), Vec::new());
                let (mut single_name, mut single_ty, mut single_lps) = (None, None, None);
                let (mut single_num_params, mut single_num_indices, mut single_num_nested) = (0u64, 0u64, 0u64);
                let (mut single_is_rec, mut single_is_reflexive) = (false, false);
                let (mut single_all, mut single_ctors) = (Vec::new(), Vec::new());

                c.parse_object(1, |ic, ik| {
                    match ik {
                        "types" | "recs" => {
                            is_block = true;
                            let dkind = if ik == "types" { ExportDeclKind::Ind } else { ExportDeclKind::Rec };
                            ic.parse_array(2, |ac, _| {
                                let (nm, decl) = parse_decl_record(ac, dkind, names, DeclValuePolicy::Absent, 3)?;
                                insert_unique_decl(decls, decl_order, names, nm, decl)?;
                                if ik == "types" { block_types.push(nm); }
                                block_members.push(nm);
                                Ok(())
                            })?;
                        }
                        "ctors" => {
                            ic.parse_array(2, |ac, _| {
                                ac.skip_ws();
                                if ac.peek() == Some(b'{') {
                                    is_block = true;
                                    let (nm, decl) = parse_decl_record(ac, ExportDeclKind::Ctor, names, DeclValuePolicy::Absent, 3)?;
                                    insert_unique_decl(decls, decl_order, names, nm, decl)?;
                                    block_members.push(nm);
                                } else {
                                    single_ctors.push(ac.parse_u64()?);
                                }
                                Ok(())
                            })?;
                        }
                        "isUnsafe" => is_unsafe = ic.parse_bool()?,
                        "name" => single_name = Some(ic.parse_u64()?),
                        "type" => single_ty = Some(ic.parse_u64()?),
                        "levelParams" => single_lps = Some(ic.parse_u64_vec(2)?),
                        "numParams" => single_num_params = ic.parse_u64()?,
                        "numIndices" => single_num_indices = ic.parse_u64()?,
                        "numNested" => single_num_nested = ic.parse_u64()?,
                        "isRec" => single_is_rec = ic.parse_bool()?,
                        "isReflexive" => single_is_reflexive = ic.parse_bool()?,
                        "all" => single_all = ic.parse_u64_vec(2)?,
                        _ => ic.skip_value(2)?,
                    }
                    Ok(())
                })?;

                check_export_dag_decl_kind_and_binding(
                    ExportDeclKind::Ind.tag(), is_unsafe, false, false, single_lps.as_ref().map_or(0, Vec::len), false,
                ).map_err(|_| optb_parse_err(format!("unsafe `ind` declaration forbidden at line {line_no}")))?;

                if is_block {
                    validate_ind_block(decls, names, &block_types, &block_members, line_no)?;
                    for ty_name in block_types { inductive_siblings.insert(ty_name, block_members.clone()); }
                } else {
                    let nm = resolve_export_name(names, req_field(single_name, "ind missing `name`", line_no)?, "ind", line_no)?;
                    let ty = req_field(single_ty, "ind missing `type`", line_no)?;
                    let lps_raw = req_field(single_lps, "ind missing `levelParams`", line_no)?;
                    let decl = ExportDecl {
                        name: nm, kind: ExportDeclKind::Ind,
                        level_params: resolve_export_names(names, &lps_raw, "ind.levelParams", line_no)?,
                        type_expr: ty, value_expr: None,
                        detail: ExportDeclDetail::Ind {
                            num_params: single_num_params, num_indices: single_num_indices,
                            all: resolve_export_names(names, &single_all, "ind.all", line_no)?,
                            ctors: resolve_export_names(names, &single_ctors, "ind.ctors", line_no)?,
                            is_rec: single_is_rec, is_reflexive: single_is_reflexive, num_nested: single_num_nested,
                        },
                    };
                    insert_unique_decl(decls, decl_order, names, nm, decl)?;
                }
                *top_level_decl_count = top_level_decl_count.saturating_add(1);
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
                let (nm, decl) = parse_decl_record(c, dkind, names, val_policy, 1)?;
                if dkind == ExportDeclKind::Axiom { axioms.insert(nm); }
                insert_unique_decl(decls, decl_order, names, nm, decl)?;
                *top_level_decl_count = top_level_decl_count.saturating_add(1);
                Ok(())
            }
            _ => Err(optb_parse_err(format!("unrecognized Option B export NDJSON key `{key}` at line {line_no}"))),
        })?;
        cur.expect_eof()?;

        if has_meta {
            if top_keys != 1 { return Err(optb_parse_err(format!("meta record at line {line_no} has unexpected extra keys"))); }
        } else if let Some(idx) = in_id {
            if top_keys != 2 { return Err(optb_parse_err(format!("`in` record at line {line_no} must have exactly 2 top-level keys"))); }
            names.bind_export_id(idx, req_field(in_name, "malformed `in` record", line_no)?, line_no)?;
        } else if let Some(idx) = il_id {
            if top_keys != 2 { return Err(optb_parse_err(format!("`il` record at line {line_no} must have exactly 2 top-level keys"))); }
            if levels.insert(idx, req_field(il_val, "malformed `il` record", line_no)?).is_some() {
                return Err(optb_parse_err(format!("duplicate universe level index `il`: {idx} at line {line_no}")));
            }
        } else if let Some(idx) = ie_id {
            if top_keys != 2 { return Err(optb_parse_err(format!("`ie` record at line {line_no} must have exactly 2 top-level keys"))); }
            if exprs.insert(idx, req_field(ie_rec, "malformed `ie` record", line_no)?).is_some() {
                return Err(optb_parse_err(format!("duplicate expression index `ie`: {idx} at line {line_no}")));
            }
        } else if decl_matched {
            if top_keys != 1 { return Err(optb_parse_err(format!("declaration record at line {line_no} must have exactly 1 top-level key"))); }
        } else {
            return Err(optb_parse_err(format!("unrecognized Option B export NDJSON record at line {line_no}")));
        }
        Ok(true)
    }

    pub fn names(&self) -> &ExportNameArena { &self.names }
    pub fn get_level(&self, id: u64) -> Option<ExportLevel> { self.levels.get(&id).map(|r| r.level) }
    pub fn level_nat_val(&self, id: u64) -> Option<u64> {
        self.levels.get(&id).and_then(|l| (l.nat_val != u32::MAX).then_some(l.nat_val as u64))
    }
    pub fn get_expr(&self, id: u64) -> Option<&ExportExpr> { self.exprs.get(&id).map(|r| &r.expr) }
    pub fn strip_mdata_id(&self, id: u64) -> Result<u64, OptionBNoStdError> { self.strip_mdata(id) }
    pub fn decls(&self) -> &BTreeMap<u32, ExportDecl> { &self.decls }
    pub fn get_decl(&self, name: u32) -> Option<&ExportDecl> { self.decls.get(&name) }
    pub fn get_decl_by_str(&self, name: &str) -> Option<&ExportDecl> { self.names.lookup_dotted(name).and_then(|k| self.decls.get(&k)) }
    pub fn decl_count(&self) -> usize { self.decls.len() }
    pub fn top_level_decl_count(&self) -> usize { self.top_level_decl_count }
    pub fn decl_order(&self) -> &[u32] { &self.decl_order }
    pub fn axioms(&self) -> &BTreeSet<u32> { &self.axioms }
    pub fn inductive_siblings(&self, ty_name: u32) -> Option<&[u32]> { self.inductive_siblings.get(&ty_name).map(Vec::as_slice) }
    pub fn format_version(&self) -> Option<&str> { self.format_version.as_deref() }
    pub const fn raw_blake3(&self) -> [u8; 32] { self.raw_blake3 }

    pub fn expr_references_const(&self, root_id: u64, target_const: &str) -> Result<bool, OptionBNoStdError> {
        let mut deps = BTreeSet::new();
        self.collect_expr_deps(root_id, &mut deps)?;
        Ok(self.names.lookup_dotted(target_const).is_some_and(|cid| deps.contains(&cid)))
    }

    pub fn decode_bytes_def_with_base(
        &self,
        def_name: &str,
        layout: ByteListLayout,
        authorized_base: &BTreeSet<u32>,
    ) -> Result<Vec<u8>, OptionBNoStdError> {
        let decl = self.get_decl_by_str(def_name).filter(|d| d.kind == ExportDeclKind::Def)
            .ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, format!("Option B export missing byte-list def `{def_name}`")))?;
        if !decl.level_params.is_empty() {
            return art_err(format!("byte-list def `{def_name}` must have empty levelParams"));
        }
        self.verify_list_type_term(&(decl.type_expr, None), layout, authorized_base)?;
        let val_id = decl.value_expr.ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, format!("byte-list def `{def_name}` has no value")))?;
        self.decode_bytes_expr(val_id, layout, authorized_base)
    }

    pub fn expr_merkle_digest(&self, id: u64) -> Result<[u8; 32], OptionBNoStdError> {
        self.exprs.get(&id).map(|r| r.digest).ok_or_else(|| optb_parse_err(format!("dangling expression reference id {id}")))
    }

    pub fn collect_expr_deps_public(&self, root_expr_id: u64, out: &mut BTreeSet<u32>) -> Result<(), OptionBNoStdError> {
        self.collect_expr_deps(root_expr_id, out)
    }
    pub fn verify_exact_ast_public(&self, expr_id: u64, expected: &OptionBNoStdExprAst, err_code: &'static str) -> Result<(), OptionBNoStdError> {
        self.verify_exact_ast(expr_id, expected, err_code, 0)
    }
    pub fn decode_bytes_expr_public(&self, root_id: u64, layout: ByteListLayout, authorized_base: &BTreeSet<u32>) -> Result<Vec<u8>, OptionBNoStdError> {
        self.decode_bytes_expr(root_id, layout, authorized_base)
    }
    pub fn require_authorized_prelude_public(&self, nm: u32, authorized_base: &BTreeSet<u32>, role: &str) -> Result<(), OptionBNoStdError> {
        self.require_authorized_prelude(nm, authorized_base, role)
    }
    pub fn compute_transitive_decl_digest_with_detail(&self, name: u32, ctx: &mut ExportDeclDigestCtx, decl_depth: usize) -> Result<([u8; 32], bool), OptionBNoStdError> {
        self.compute_transitive_decl_digest_mode(name, ctx, decl_depth, true)
    }

    fn strip_mdata(&self, mut id: u64) -> Result<u64, OptionBNoStdError> {
        for _ in 0..64 {
            match self.exprs.get(&id) {
                Some(ExprRecord { expr: ExportExpr::MData { inner }, digest: _ }) => id = *inner,
                _ => break,
            }
        }
        Ok(id)
    }

    fn level_matches_nat(&self, id: u64, expected: u64) -> bool {
        self.levels.get(&id).is_some_and(|l| l.nat_val != u32::MAX && (l.nat_val as u64) == expected)
    }

    pub(crate) fn collect_expr_deps(&self, root_id: u64, deps: &mut BTreeSet<u32>) -> Result<(), OptionBNoStdError> {
        collect_expr_deps_in_env(self, root_id, false, deps)
    }

    pub fn compute_transitive_decl_digest(&self, decl_name: &str) -> Result<[u8; 32], OptionBNoStdError> {
        let key = self.names.lookup_dotted(decl_name).ok_or_else(|| {
            OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("declaration `{decl_name}` absent from Option B export DAG"))
        })?;
        let mut ctx = DeclDigestCtx::new();
        Ok(self.compute_transitive_decl_digest_inner(key, &mut ctx, 0)?.0)
    }

    fn hash_name_list(&self, ids: &[u32], hasher: &mut blake3::Hasher) {
        hasher.update(&(ids.len() as u64).to_le_bytes());
        for &id in ids { self.names.hash_into(id, hasher); }
    }

    fn hash_decl_header_into(
        &self,
        domain: &str,
        decl_id: u32,
        decl: &ExportDecl,
        hasher: &mut blake3::Hasher,
        mut deps: Option<&mut BTreeSet<u32>>,
    ) -> Result<(), OptionBNoStdError> {
        let ExportDecl { name: _, kind, ref level_params, type_expr, value_expr, detail: _ } = *decl;
        hasher.update(domain.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(kind.as_str().as_bytes());
        hasher.update(&[0u8]);
        self.names.hash_into(decl_id, hasher);
        self.hash_name_list(level_params, hasher);
        hasher.update(&self.expr_merkle_digest(type_expr)?);
        if let Some(d) = deps.as_deref_mut() { self.collect_expr_deps(type_expr, d)?; }
        match value_expr {
            Some(v) => {
                hasher.update(&[1u8]);
                hasher.update(&self.expr_merkle_digest(v)?);
                if let Some(d) = deps { self.collect_expr_deps(v, d)?; }
            }
            None => { hasher.update(&[0u8]); }
        }
        Ok(())
    }

    fn hash_decl_detail_into(
        &self,
        detail: &ExportDeclDetail,
        hasher: &mut blake3::Hasher,
        mut deps: Option<&mut BTreeSet<u32>>,
    ) -> Result<(), OptionBNoStdError> {
        match detail {
            ExportDeclDetail::Axiom | ExportDeclDetail::Thm | ExportDeclDetail::Opaque => {
                hasher.update(b"detail:none\0");
            }
            ExportDeclDetail::Def { hints } => {
                hasher.update(b"detail:def\0");
                match hints {
                    ReducibilityHint::Opaque => { hasher.update(b"opaque\0"); }
                    ReducibilityHint::Abbrev => { hasher.update(b"abbrev\0"); }
                    ReducibilityHint::Regular(h) => { hasher.update(b"regular\0"); hasher.update(&h.to_le_bytes()); }
                }
            }
            ExportDeclDetail::Quot { quot_kind } => {
                hasher.update(b"detail:quot\0");
                hasher.update(match quot_kind {
                    QuotKind::Type => b"type\0", QuotKind::Ctor => b"ctor\0",
                    QuotKind::Lift => b"lift\0", QuotKind::Ind => b"ind\0",
                });
            }
            ExportDeclDetail::Ind { num_params, num_indices, all, ctors, is_rec, is_reflexive, num_nested } => {
                hasher.update(b"detail:ind\0");
                hasher.update(&num_params.to_le_bytes());
                hasher.update(&num_indices.to_le_bytes());
                hasher.update(&[u8::from(*is_rec), u8::from(*is_reflexive)]);
                hasher.update(&num_nested.to_le_bytes());
                self.hash_name_list(all, hasher);
                self.hash_name_list(ctors, hasher);
            }
            ExportDeclDetail::Ctor { induct, cidx, num_params, num_fields } => {
                hasher.update(b"detail:ctor\0");
                self.names.hash_into(*induct, hasher);
                for v in [*cidx, *num_params, *num_fields] { hasher.update(&v.to_le_bytes()); }
            }
            ExportDeclDetail::Rec { all, num_params, num_indices, num_motives, num_minors, rules, k } => {
                hasher.update(b"detail:rec\0");
                for v in [*num_params, *num_indices, *num_motives, *num_minors] { hasher.update(&v.to_le_bytes()); }
                hasher.update(&[u8::from(*k)]);
                self.hash_name_list(all, hasher);
                hasher.update(&(rules.len() as u64).to_le_bytes());
                for &ExportRecRule { ctor, nfields, rhs } in rules {
                    self.names.hash_into(ctor, hasher);
                    hasher.update(&nfields.to_le_bytes());
                    hasher.update(&self.expr_merkle_digest(rhs)?);
                    if let Some(d) = deps.as_deref_mut() { self.collect_expr_deps(rhs, d)?; }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn compute_nested_detail_digest(&self, decl_id: u32) -> Result<[u8; 32], OptionBNoStdError> {
        let decl = self.decls.get(&decl_id).ok_or_else(|| {
            OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("declaration `{}` absent from Option B export DAG", self.names.display(decl_id)))
        })?;
        match decl.detail {
            ExportDeclDetail::Ind { num_params: _, num_indices: _, all: _, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ }
            | ExportDeclDetail::Ctor { induct: _, cidx: _, num_params: _, num_fields: _ }
            | ExportDeclDetail::Rec { all: _, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ } => {}
            ExportDeclDetail::Axiom | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Thm | ExportDeclDetail::Opaque | ExportDeclDetail::Quot { quot_kind: _ } => {
                return Err(optb_parse_err(format!("pinned nested-inductive detail check requires Ind/Ctor/Rec for `{}`", self.names.display(decl_id))));
            }
        }
        let mut h = blake3::Hasher::new();
        self.hash_decl_header_into(PINNED_NESTED_DETAIL_DOMAIN, decl_id, decl, &mut h, None)?;
        self.hash_decl_detail_into(&decl.detail, &mut h, None)?;
        Ok(*h.finalize().as_bytes())
    }

    pub(crate) fn is_pinned_lean435_nested_decl(&self, decl_id: u32) -> bool {
        let Some(&(_, merkle_hex, detail_hex)) = PINNED_LEAN435_NESTED_INDUCTIVE_DECLS
            .iter().find(|&&(name, _, _)| self.names.matches_dotted_str(decl_id, name))
        else { return false };
        let (Ok(expected_merkle), Ok(expected_detail)) = (decode_hex32_strict(merkle_hex), decode_hex32_strict(detail_hex)) else {
            return false;
        };
        let mut ctx = DeclDigestCtx::new();
        self.compute_transitive_decl_digest_inner(decl_id, &mut ctx, 0).is_ok_and(|(actual, _)| actual == expected_merkle)
            && self.compute_nested_detail_digest(decl_id).is_ok_and(|actual_detail| actual_detail == expected_detail)
    }

    fn compute_transitive_decl_digest_inner(&self, name: u32, ctx: &mut DeclDigestCtx, decl_depth: usize) -> Result<([u8; 32], bool), OptionBNoStdError> {
        self.compute_transitive_decl_digest_mode(name, ctx, decl_depth, false)
    }

    fn compute_transitive_decl_digest_mode(
        &self,
        name: u32,
        ctx: &mut DeclDigestCtx,
        decl_depth: usize,
        include_detail: bool,
    ) -> Result<([u8; 32], bool), OptionBNoStdError> {
        if decl_depth > MAX_NOSTD_EXPR_DEPTH {
            return Err(optb_parse_err("declaration dependency depth limit exceeded while hashing base closure"));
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
            OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("declaration `{}` absent from Option B export DAG", self.names.display(name)))
        })?;
        ctx.visiting.insert(name);
        ctx.authorized.insert(name);

        let mut hasher = blake3::Hasher::new();
        let mut deps = BTreeSet::new();
        self.hash_decl_header_into(OPTB_BASE_DECL_DIGEST_DOMAIN, name, decl, &mut hasher, Some(&mut deps))?;
        if include_detail {
            self.hash_decl_detail_into(&decl.detail, &mut hasher, Some(&mut deps))?;
        }

        if let Some(siblings) = self.inductive_siblings.get(&name) {
            for &sib in siblings {
                ctx.authorized.insert(sib);
                if sib == name { continue; }
                if let Some(sdecl) = self.decls.get(&sib) {
                    let ExportDecl { name: _, kind: skind, level_params: ref slps, type_expr: s_ty, value_expr: _, detail: ref sdetail } = *sdecl;
                    hasher.update(b"ind-sib:");
                    hasher.update(skind.as_str().as_bytes());
                    hasher.update(&[0u8]);
                    self.names.hash_into(sib, &mut hasher);
                    self.hash_name_list(slps, &mut hasher);
                    hasher.update(&self.expr_merkle_digest(s_ty)?);
                    self.collect_expr_deps(s_ty, &mut deps)?;
                    if include_detail { self.hash_decl_detail_into(sdetail, &mut hasher, Some(&mut deps))?; }
                }
            }
            for &sib in siblings { deps.remove(&sib); }
        }
        if include_detail { deps.remove(&name); }

        let mut ordered_deps: Vec<u32> = deps.into_iter().collect();
        ordered_deps.sort_by(|&a, &b| self.names.cmp_names(a, b));
        let mut hit_cycle = false;
        hasher.update(&(ordered_deps.len() as u64).to_le_bytes());
        for dep in ordered_deps {
            if self.decls.contains_key(&dep) {
                let (dep_digest, dep_cyc) = self.compute_transitive_decl_digest_mode(dep, ctx, decl_depth.saturating_add(1), include_detail)?;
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
        if !hit_cycle { ctx.decl_memo.insert(name, digest); }
        Ok((digest, hit_cycle))
    }

    fn verify_exact_ast(&self, expr_id: u64, expected: &OptionBNoStdExprAst, err_code: &'static str, depth: usize) -> Result<(), OptionBNoStdError> {
        verify_exact_ast_in_env(self, expr_id, expected, err_code, depth)
    }

    fn resolve_lexical(&self, mut id: u64, mut env: Option<Rc<ByteEvalEnv>>) -> Result<ByteEvalTerm, OptionBNoStdError> {
        for _ in 0..=MAX_NOSTD_EXPR_DEPTH {
            id = self.strip_mdata(id)?;
            let Some(rec) = self.exprs.get(&id) else { return Ok((id, env)); };
            match &rec.expr {
                ExportExpr::BVar(idx) => {
                    let mut steps = usize::try_from(*idx).map_err(|_| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "BVar index overflow while decoding byte list"))?;
                    let mut cur = env.as_ref();
                    while steps > 0 { cur = cur.and_then(|n| n.parent.as_ref()); steps = steps.saturating_sub(1); }
                    let node = cur.ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, format!("unbound BVar({idx}) while decoding byte list")))?;
                    id = node.val_id;
                    env = node.val_env.clone();
                }
                ExportExpr::LetE { decl_name: _, ty: _, val, body, nondep: _ } => {
                    env = Some(Rc::new(ByteEvalEnv { val_id: *val, val_env: env.clone(), parent: env }));
                    id = *body;
                }
                _ => return Ok((id, env)),
            }
        }
        art_err("lexical resolution depth exceeded while decoding byte list")
    }

    fn collect_app_spine(&self, mut id: u64, mut env: Option<Rc<ByteEvalEnv>>) -> Result<(u64, Vec<ByteEvalTerm>), OptionBNoStdError> {
        let mut args = Vec::with_capacity(8);
        for _ in 0..=MAX_NOSTD_EXPR_DEPTH {
            (id, env) = self.resolve_lexical(id, env)?;
            if let Some(ExprRecord { expr: ExportExpr::App { fn_expr, arg_expr }, digest: _ }) = self.exprs.get(&id) {
                args.push((*arg_expr, env.clone()));
                id = *fn_expr;
                continue;
            }
            args.reverse();
            return Ok((id, args));
        }
        art_err("App spine depth exceeded while decoding byte list")
    }

    fn require_authorized_prelude(&self, nm: u32, authorized_base: &BTreeSet<u32>, context: &str) -> Result<(), OptionBNoStdError> {
        if authorized_base.contains(&nm) { Ok(()) }
        else { fail(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("unpinned Lean prelude constant `{}` encountered in {context}", self.names.display(nm))) }
    }

    fn const_name_at(&self, id: u64) -> Option<u32> {
        match self.exprs.get(&id) {
            Some(ExprRecord { expr: ExportExpr::Const { name, us: _ }, digest: _ }) => Some(*name),
            _ => None,
        }
    }

    fn expect_const_app(
        &self,
        term: &ByteEvalTerm,
        expected: &str,
        arity: usize,
        authorized_base: &BTreeSet<u32>,
        role: &str,
    ) -> Result<Vec<ByteEvalTerm>, OptionBNoStdError> {
        let (head, args) = self.collect_app_spine(term.0, term.1.clone())?;
        let nm = self.const_name_at(head).ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, format!("expected `{expected}` head id {head} in {role}")))?;
        if !self.names.matches_dotted_str(nm, expected) || args.len() != arity {
            return art_err(format!("expected `{expected}` (arity {arity}) in {role}, found `{}` (arity {})", self.names.display(nm), args.len()));
        }
        self.require_authorized_prelude(nm, authorized_base, role)?;
        Ok(args)
    }

    fn monomorphic_def_value(&self, nm: u32) -> Option<u64> {
        self.decls.get(&nm).filter(|d| d.kind == ExportDeclKind::Def && d.level_params.is_empty()).and_then(|d| d.value_expr)
    }

    fn resolve_zero_arg_const(&self, term: &ByteEvalTerm) -> Result<u32, OptionBNoStdError> {
        let (head, args) = self.collect_app_spine(term.0, term.1.clone())?;
        if !args.is_empty() { return art_err(format!("expected zero-arg constant while decoding byte list, got {} args", args.len())); }
        self.const_name_at(head).ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, format!("expected constant expression id {head} while decoding byte list")))
    }

    fn verify_elem_type_term(&self, term: &ByteEvalTerm, layout: ByteListLayout, authorized_base: &BTreeSet<u32>) -> Result<(), OptionBNoStdError> {
        match layout {
            ByteListLayout::FlatU8 => {
                let _ = self.expect_const_app(term, "UInt8", 0, authorized_base, "byte element type")?;
                Ok(())
            }
            ByteListLayout::ChunkedListU8 => self.verify_list_type_term(term, ByteListLayout::FlatU8, authorized_base),
        }
    }

    fn verify_list_type_term(&self, term: &ByteEvalTerm, layout: ByteListLayout, authorized_base: &BTreeSet<u32>) -> Result<(), OptionBNoStdError> {
        let args = self.expect_const_app(term, "List", 1, authorized_base, "byte list type")?;
        self.verify_elem_type_term(&args[0], layout, authorized_base)
    }

    fn decode_exact_nat_lit(&self, term: &ByteEvalTerm, authorized_base: &BTreeSet<u32>) -> Result<String, OptionBNoStdError> {
        let (nid, _) = self.resolve_lexical(term.0, term.1.clone())?;
        match self.exprs.get(&nid) {
            Some(ExprRecord { expr: ExportExpr::Lit(ExportLit::NatVal(s)), digest: _ }) => Ok(s.clone()),
            Some(ExprRecord { expr: ExportExpr::Const { name, us: _ }, digest: _ }) if self.names.matches_dotted_str(*name, "Nat.zero") => {
                self.require_authorized_prelude(*name, authorized_base, "Nat.zero literal")?;
                Ok("0".to_string())
            }
            _ => art_err(format!("expected Nat literal at expression id {nid}")),
        }
    }

    fn verify_bitvec_width_8(&self, term: &ByteEvalTerm, authorized_base: &BTreeSet<u32>) -> Result<(), OptionBNoStdError> {
        let (head, args) = self.collect_app_spine(term.0, term.1.clone())?;
        if args.is_empty() {
            if matches!(self.exprs.get(&head), Some(ExprRecord { expr: ExportExpr::Lit(ExportLit::NatVal(s)), digest: _ }) if s == "8") {
                return Ok(());
            }
            return art_err(format!("BitVec.ofNat width must be literal 8 (expr id {head})"));
        }
        let ofnat_args = self.expect_const_app(term, "OfNat.ofNat", 3, authorized_base, "BitVec.ofNat width OfNat.ofNat")?;
        let _ = self.expect_const_app(&ofnat_args[0], "Nat", 0, authorized_base, "BitVec.ofNat Nat")?;
        let lit = self.decode_exact_nat_lit(&ofnat_args[1], authorized_base)?;
        let inst_args = self.expect_const_app(&ofnat_args[2], "instOfNatNat", 1, authorized_base, "BitVec.ofNat instOfNatNat")?;
        if lit == "8" && self.decode_exact_nat_lit(&inst_args[0], authorized_base)? == "8" { Ok(()) }
        else { art_err("BitVec.ofNat width argument must be exact 8") }
    }

    fn decode_u8_expr(&self, expr_id: u64, init_env: Option<Rc<ByteEvalEnv>>, authorized_base: &BTreeSet<u32>) -> Result<u8, OptionBNoStdError> {
        let mut cur = (expr_id, init_env);
        for _ in 0..16 {
            cur = self.resolve_lexical(cur.0, cur.1)?;
            if let Some(ExprRecord { expr: ExportExpr::Lit(ExportLit::NatVal(s)), digest: _ }) = self.exprs.get(&cur.0) {
                return s.parse::<u8>().map_err(|_| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, format!("byte literal `{s}` out of u8 range")));
            }
            let (head, args) = self.collect_app_spine(cur.0, cur.1)?;
            let Some(nm) = self.const_name_at(head) else { break };
            if self.names.matches_dotted_str(nm, "OfNat.ofNat") && args.len() == 3 {
                self.require_authorized_prelude(nm, authorized_base, "OfNat.ofNat")?;
                let ty_nm = self.resolve_zero_arg_const(&args[0])?;
                let expected_inst = if self.names.matches_dotted_str(ty_nm, "UInt8") { "UInt8.instOfNat" }
                    else if self.names.matches_dotted_str(ty_nm, "Nat") { "instOfNatNat" }
                    else { return art_err(format!("unsupported OfNat.ofNat target type `{}` in byte literal", self.names.display(ty_nm))); };
                self.require_authorized_prelude(ty_nm, authorized_base, "OfNat target type")?;
                let lit_str = self.decode_exact_nat_lit(&args[1], authorized_base)?;
                let inst_args = self.expect_const_app(&args[2], expected_inst, 1, authorized_base, "OfNat instance")?;
                let inst_lit = self.decode_exact_nat_lit(&inst_args[0], authorized_base)?;
                if inst_lit != lit_str {
                    return art_err(format!("OfNat instance literal `{inst_lit}` disagrees with value literal `{lit_str}`"));
                }
                cur = args[1].clone();
                continue;
            }
            if (self.names.matches_dotted_str(nm, "UInt8.ofNat")
                || self.names.matches_dotted_str(nm, "UInt8.mk")
                || self.names.matches_dotted_str(nm, "UInt8.ofBitVec")) && args.len() == 1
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
                if let Some(v) = self.monomorphic_def_value(nm) { cur = (v, None); continue; }
            }
            break;
        }
        art_err(format!("unable to decode UInt8 literal from expression id {expr_id}"))
    }

    fn decode_bytes_expr(&self, root_id: u64, layout: ByteListLayout, authorized_base: &BTreeSet<u32>) -> Result<Vec<u8>, OptionBNoStdError> {
        const MAX_DECODE_STEPS: usize = 4_000_000;
        let mut out = Vec::new();
        let mut stack = vec![(root_id, None, layout)];
        let mut steps: usize = 0;

        while let Some((raw_id, raw_env, cur_layout)) = stack.pop() {
            steps = steps.saturating_add(1);
            if steps > MAX_DECODE_STEPS { return art_err("step limit exceeded while decoding exported byte list"); }
            let (head, args) = self.collect_app_spine(raw_id, raw_env)?;
            let nm = self.const_name_at(head).ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, format!("unexpected non-const head id {head} while decoding byte list")))?;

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
                    ByteListLayout::ChunkedListU8 => stack.push((args[1].0, args[1].1.clone(), ByteListLayout::FlatU8)),
                    ByteListLayout::FlatU8 => {
                        if out.len() >= MAX_NOSTD_DECODED_ARTIFACT_BYTES { return art_err("decoded byte list exceeds 1 MiB limit"); }
                        out.push(self.decode_u8_expr(args[1].0, args[1].1.clone(), authorized_base)?);
                    }
                }
                continue;
            }
            if self.names.matches_dotted_str(nm, "List.flatten") && args.len() == 2 && cur_layout == ByteListLayout::FlatU8 {
                self.require_authorized_prelude(nm, authorized_base, "List.flatten")?;
                self.verify_elem_type_term(&args[0], ByteListLayout::FlatU8, authorized_base)?;
                stack.push((args[1].0, args[1].1.clone(), ByteListLayout::ChunkedListU8));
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
                for a in &args[0..3] { self.verify_list_type_term(a, cur_layout, authorized_base)?; }
                let inst_args = self.expect_const_app(&args[3], "instHAppendOfAppend", 2, authorized_base, "HAppend instHAppendOfAppend")?;
                self.verify_list_type_term(&inst_args[0], cur_layout, authorized_base)?;
                let la_args = self.expect_const_app(&inst_args[1], "List.instAppend", 1, authorized_base, "HAppend List.instAppend")?;
                self.verify_elem_type_term(&la_args[0], cur_layout, authorized_base)?;
                stack.push((args[5].0, args[5].1.clone(), cur_layout));
                stack.push((args[4].0, args[4].1.clone(), cur_layout));
                continue;
            }
            if args.is_empty() {
                if let Some(v) = self.monomorphic_def_value(nm) { stack.push((v, None, cur_layout)); continue; }
            }
            return art_err(format!("unsupported constructor `{}` (arity {}) while decoding exported byte list", self.names.display(nm), args.len()));
        }
        Ok(out)
    }

    fn collect_nonbase_const_refs(&self, root_expr_id: u64, authorized_base: &BTreeSet<u32>) -> Result<BTreeSet<u32>, OptionBNoStdError> {
        let mut deps = BTreeSet::new();
        self.collect_expr_deps(root_expr_id, &mut deps)?;
        Ok(deps.into_iter().filter(|d| !authorized_base.contains(d)).collect())
    }
}

// ============================================================================
// 4. Consumer-Owned #![no_std] Option B Binding & C1 Audit
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBNoStdLevelAst {
    Zero,
    Succ(Box<OptionBNoStdLevelAst>),
    Max(Box<OptionBNoStdLevelAst>, Box<OptionBNoStdLevelAst>),
    IMax(Box<OptionBNoStdLevelAst>, Box<OptionBNoStdLevelAst>),
    Param(String),
}

impl OptionBNoStdLevelAst {
    pub fn from_nat(n: u64) -> Self {
        let mut cur = Self::Zero;
        for _ in 0..n { cur = Self::Succ(Box::new(cur)); }
        cur
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBNoStdExprAst {
    BVar(u64),
    Sort(u64),
    Const(String),
    ConstLevels(String, Vec<OptionBNoStdLevelAst>),
    App(Box<OptionBNoStdExprAst>, Box<OptionBNoStdExprAst>),
    Lam { ty: Box<OptionBNoStdExprAst>, body: Box<OptionBNoStdExprAst> },
    ForallE { ty: Box<OptionBNoStdExprAst>, body: Box<OptionBNoStdExprAst> },
    LetE { ty: Box<OptionBNoStdExprAst>, val: Box<OptionBNoStdExprAst>, body: Box<OptionBNoStdExprAst> },
    Proj { type_name: String, idx: u64, struct_expr: Box<OptionBNoStdExprAst> },
    NatVal(String),
    StrVal(String),
}

impl OptionBNoStdExprAst {
    pub fn const_levels(name: impl Into<String>, levels: Vec<OptionBNoStdLevelAst>) -> Self {
        Self::ConstLevels(name.into(), levels)
    }
    pub fn app(func: Self, arg: Self) -> Self { Self::App(Box::new(func), Box::new(arg)) }
    pub fn app_chain(head: Self, args: Vec<Self>) -> Self {
        args.into_iter().fold(head, Self::app)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteListLayout { FlatU8, ChunkedListU8 }

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBNoStdExpectedDefValue {
    ExactDefValueAst(OptionBNoStdExprAst),
    ByteListMatchingBlake3 { layout: ByteListLayout, expected_blake3: [u8; 32], expected_len: usize },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBNoStdExpectedDef {
    pub name: String,
    pub expected: OptionBNoStdExpectedDefValue,
}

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
    pub const fn export_blake3(&self) -> [u8; 32] { self.export_blake3 }
    pub fn format_version(&self) -> &str { &self.format_version }
    pub fn theorem_name(&self) -> &str { &self.theorem_name }
    pub const fn theorem_type_blake3(&self) -> [u8; 32] { self.theorem_type_blake3 }
    pub const fn decl_count(&self) -> usize { self.decl_count }
    pub const fn top_level_decl_count(&self) -> usize { self.top_level_decl_count }
    pub fn axioms(&self) -> &[String] { &self.axioms }
    pub const fn verified_base_decls(&self) -> usize { self.verified_base_decls }
    pub const fn value_bound_defs(&self) -> usize { self.value_bound_defs }
}

mod axiom_witness {
    use alloc::string::String;
    use super::{check_axiom_name_and_type_pin_sound, ExportDagParseCoreError};
    /// Private-constructor witness minted ONLY via Verus `check_axiom_name_and_type_pin_sound`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct VerifiedPinnedAxiom { name: String, digest: [u8; 32] }
    impl VerifiedPinnedAxiom {
        pub fn verify(name: String, digest: [u8; 32], is_permitted_name: bool, type_digest_matches_pinned_spec: bool) -> Result<Self, ExportDagParseCoreError> {
            check_axiom_name_and_type_pin_sound(is_permitted_name, type_digest_matches_pinned_spec)?;
            Ok(Self { name, digest })
        }
        pub fn name(&self) -> &str { &self.name }
        pub const fn digest(&self) -> &[u8; 32] { &self.digest }
    }
}
pub use axiom_witness::VerifiedPinnedAxiom;

#[derive(Clone, Debug)]
pub struct AxiomPinnedExportDag {
    dag: ExportDag,
    verified_axioms: Vec<String>,
    verified_witnesses: Vec<VerifiedPinnedAxiom>,
}

impl AxiomPinnedExportDag {
    pub fn parse_and_pin_axioms(raw_ndjson: &[u8], max_bytes: usize) -> Result<Self, OptionBNoStdError> {
        let dag = ExportDag::parse_ndjson(raw_ndjson, max_bytes)?;
        let mut ctx = DeclDigestCtx::new();
        let mut verified_mask: u8 = 0;
        let mut verified_witnesses = Vec::with_capacity(dag.axioms.len());
        for &ax in &dag.axioms {
            let ax_name = dag.names.display(ax);
            let pinned_opt = NOSTD_PINNED_PERMITTED_AXIOM_PINS.iter().find(|&&(allowed, _)| dag.names.matches_dotted_str(ax, allowed));
            let (actual_digest, bit_opt) = match pinned_opt {
                Some(&(_, pinned_hex)) => {
                    let pinned_digest = decode_hex32_strict(pinned_hex)?;
                    let (actual, _) = dag.compute_transitive_decl_digest_inner(ax, &mut ctx, 0)?;
                    (actual, check_export_dag_axiom_whitelist_complete(ax_name.as_bytes(), &actual, &pinned_digest).ok())
                }
                None => ([0u8; 32], None),
            };
            let witness = VerifiedPinnedAxiom::verify(ax_name, actual_digest, pinned_opt.is_some(), bit_opt.is_some()).map_err(|err| match err {
                ExportDagParseCoreError::InvalidRecordEnvelope => OptionBNoStdError::new(E_NOSTD_OPTB_FORBIDDEN_AXIOM, format!("Option B export declares forbidden axiom `{}`", dag.names.display(ax))),
                _ => OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("permitted axiom `{}` Merkle digest `{}` disagrees with compiled-in Lean 4.35 pin", dag.names.display(ax), encode_hex32(&actual_digest))),
            })?;
            if let Some(bit) = bit_opt { verified_mask |= bit; }
            verified_witnesses.push(witness);
        }
        let verified_axioms = NOSTD_PERMITTED_AXIOMS.iter().enumerate()
            .filter(|&(idx, _)| (verified_mask & (1u8 << idx)) != 0).map(|(_, a)| (*a).to_string()).collect();
        Ok(Self { dag, verified_axioms, verified_witnesses })
    }
    pub fn dag(&self) -> &ExportDag { &self.dag }
    pub fn into_dag(self) -> ExportDag { self.dag }
    pub fn verified_axioms(&self) -> &[String] { &self.verified_axioms }
    pub fn verified_axiom_witnesses(&self) -> &[VerifiedPinnedAxiom] { &self.verified_witnesses }
}

pub(crate) trait AstEnvView {
    fn get_level_view(&self, id: u64) -> Option<ExportLevel>;
    fn get_expr_view(&self, id: u64) -> Option<&ExportExpr>;
    fn name_matches_dotted(&self, name: u32, expected: &str) -> bool;
    fn display_name_view(&self, name: u32) -> String;
    fn lookup_dotted_view(&self, dotted: &str) -> Option<u32>;
    fn level_matches_nat_view(&self, mut id: u64, mut rem: u64) -> bool {
        for _ in 0..=MAX_NOSTD_EXPR_DEPTH {
            match self.get_level_view(id) {
                Some(ExportLevel::Zero) => return rem == 0,
                Some(ExportLevel::Succ(inner)) if rem > 0 => { rem = rem.saturating_sub(1); id = inner; }
                _ => return false,
            }
        }
        false
    }
}

impl AstEnvView for ExportDag {
    fn get_level_view(&self, id: u64) -> Option<ExportLevel> { self.levels.get(&id).map(|r| r.level) }
    fn get_expr_view(&self, id: u64) -> Option<&ExportExpr> { self.exprs.get(&id).map(|r| &r.expr) }
    fn name_matches_dotted(&self, name: u32, expected: &str) -> bool { self.names.matches_dotted_str(name, expected) }
    fn display_name_view(&self, name: u32) -> String { self.names.display(name) }
    fn lookup_dotted_view(&self, dotted: &str) -> Option<u32> { self.names.lookup_dotted(dotted) }
    fn level_matches_nat_view(&self, id: u64, expected: u64) -> bool { self.level_matches_nat(id, expected) }
}

fn strip_mdata_in_env<E: AstEnvView + ?Sized>(env: &E, mut id: u64) -> u64 {
    for _ in 0..64 {
        if let Some(ExportExpr::MData { inner }) = env.get_expr_view(id) { id = *inner; } else { break; }
    }
    id
}

pub(crate) fn collect_expr_deps_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    root_id: u64,
    include_lit_types: bool,
    deps: &mut BTreeSet<u32>,
) -> Result<(), OptionBNoStdError> {
    let mut stack = vec![root_id];
    let mut visited = BTreeSet::new();
    while let Some(raw_id) = stack.pop() {
        let id = strip_mdata_in_env(env, raw_id);
        if !visited.insert(id) { continue; }
        let expr = env.get_expr_view(id).ok_or_else(|| optb_parse_err(format!("dangling expression reference id 0x{id:x}")))?;
        match expr {
            ExportExpr::Const { name, us: _ } => { deps.insert(*name); }
            ExportExpr::App { fn_expr, arg_expr } => { stack.push(*fn_expr); stack.push(*arg_expr); }
            ExportExpr::Lam { binder_name: _, binder_info: _, ty, body }
            | ExportExpr::ForallE { binder_name: _, binder_info: _, ty, body } => { stack.push(*ty); stack.push(*body); }
            ExportExpr::LetE { decl_name: _, ty, val, body, nondep: _ } => { stack.push(*ty); stack.push(*val); stack.push(*body); }
            ExportExpr::Proj { type_name, idx: _, struct_expr } => { deps.insert(*type_name); stack.push(*struct_expr); }
            ExportExpr::MData { inner } => stack.push(*inner),
            ExportExpr::Lit(ExportLit::NatVal(_)) if include_lit_types => {
                if let Some(nm) = env.lookup_dotted_view("Nat") { deps.insert(nm); }
            }
            ExportExpr::Lit(ExportLit::StrVal(_)) if include_lit_types => {
                if let Some(nm) = env.lookup_dotted_view("String") { deps.insert(nm); }
            }
            ExportExpr::BVar(_) | ExportExpr::Sort(_) | ExportExpr::Lit(_) => {}
        }
    }
    Ok(())
}

fn level_matches_ast_in_env<E: AstEnvView + ?Sized>(env: &E, id: u64, expected: &OptionBNoStdLevelAst, depth: usize) -> bool {
    if depth > MAX_NOSTD_EXPR_DEPTH { return false; }
    let nd = depth.saturating_add(1);
    match (env.get_level_view(id), expected) {
        (Some(ExportLevel::Zero), OptionBNoStdLevelAst::Zero) => true,
        (Some(ExportLevel::Succ(a)), OptionBNoStdLevelAst::Succ(e)) => level_matches_ast_in_env(env, a, e, nd),
        (Some(ExportLevel::Max(a1, a2)), OptionBNoStdLevelAst::Max(e1, e2))
        | (Some(ExportLevel::IMax(a1, a2)), OptionBNoStdLevelAst::IMax(e1, e2)) => {
            level_matches_ast_in_env(env, a1, e1, nd) && level_matches_ast_in_env(env, a2, e2, nd)
        }
        (Some(ExportLevel::Param(nm)), OptionBNoStdLevelAst::Param(exp_nm)) => env.name_matches_dotted(nm, exp_nm),
        _ => false,
    }
}

pub(crate) fn verify_exact_ast_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    expr_id: u64,
    expected: &OptionBNoStdExprAst,
    err_code: &'static str,
    depth: usize,
) -> Result<(), OptionBNoStdError> {
    let mis = |msg: String| OptionBNoStdError::new(err_code, msg);
    if depth > MAX_NOSTD_EXPR_DEPTH {
        return Err(mis("expression depth limit exceeded during exact AST verification".to_string()));
    }
    let expr_id = strip_mdata_in_env(env, expr_id);
    let actual = env.get_expr_view(expr_id).ok_or_else(|| mis(format!("dangling expression id 0x{expr_id:x}")))?;
    let next_d = depth.saturating_add(1);
    match (actual, expected) {
        (ExportExpr::BVar(a), OptionBNoStdExprAst::BVar(e)) if a == e => Ok(()),
        (ExportExpr::Sort(lid), OptionBNoStdExprAst::Sort(exp_lvl)) if env.level_matches_nat_view(*lid, *exp_lvl) => Ok(()),
        (ExportExpr::Const { name, us: _ }, OptionBNoStdExprAst::Const(exp_name)) => {
            if env.name_matches_dotted(*name, exp_name) { Ok(()) }
            else { Err(mis(format!("constant mismatch: expected `{exp_name}`, found `{}`", env.display_name_view(*name)))) }
        }
        (ExportExpr::Const { name, us }, OptionBNoStdExprAst::ConstLevels(exp_name, exp_us)) => {
            if !env.name_matches_dotted(*name, exp_name) {
                return Err(mis(format!("constant mismatch: expected `{exp_name}`, found `{}`", env.display_name_view(*name))));
            }
            if us.len() != exp_us.len() {
                return Err(mis(format!("constant `{exp_name}` universe arity mismatch: expected {}, found {}", exp_us.len(), us.len())));
            }
            for (&actual_lvl, exp_lvl) in us.iter().zip(exp_us.iter()) {
                if !level_matches_ast_in_env(env, actual_lvl, exp_lvl, 0) {
                    return Err(mis(format!("constant `{exp_name}` universe level mismatch: expected `{exp_lvl:?}`")));
                }
            }
            Ok(())
        }
        (ExportExpr::App { fn_expr, arg_expr }, OptionBNoStdExprAst::App(exp_fn, exp_arg)) => {
            verify_exact_ast_in_env(env, *fn_expr, exp_fn, err_code, next_d)?;
            verify_exact_ast_in_env(env, *arg_expr, exp_arg, err_code, next_d)
        }
        (ExportExpr::Lam { binder_name: _, binder_info: _, ty, body }, OptionBNoStdExprAst::Lam { ty: exp_ty, body: exp_body })
        | (ExportExpr::ForallE { binder_name: _, binder_info: _, ty, body }, OptionBNoStdExprAst::ForallE { ty: exp_ty, body: exp_body }) => {
            verify_exact_ast_in_env(env, *ty, exp_ty, err_code, next_d)?;
            verify_exact_ast_in_env(env, *body, exp_body, err_code, next_d)
        }
        (ExportExpr::LetE { decl_name: _, ty, val, body, nondep: _ }, OptionBNoStdExprAst::LetE { ty: exp_ty, val: exp_val, body: exp_body }) => {
            verify_exact_ast_in_env(env, *ty, exp_ty, err_code, next_d)?;
            verify_exact_ast_in_env(env, *val, exp_val, err_code, next_d)?;
            verify_exact_ast_in_env(env, *body, exp_body, err_code, next_d)
        }
        (ExportExpr::Proj { type_name, idx, struct_expr }, OptionBNoStdExprAst::Proj { type_name: exp_tn, idx: exp_idx, struct_expr: exp_struct }) => {
            if !env.name_matches_dotted(*type_name, exp_tn) || idx != exp_idx {
                return Err(mis(format!("proj mismatch: expected `{exp_tn}.{exp_idx}`, found `{}.{idx}`", env.display_name_view(*type_name))));
            }
            verify_exact_ast_in_env(env, *struct_expr, exp_struct, err_code, next_d)
        }
        (ExportExpr::Lit(ExportLit::NatVal(a)), OptionBNoStdExprAst::NatVal(e)) if a == e => Ok(()),
        (ExportExpr::Lit(ExportLit::StrVal(a)), OptionBNoStdExprAst::StrVal(e)) if a == e => Ok(()),
        _ => Err(mis(format!("structural AST mismatch at depth {depth}: actual `{actual:?}` != expected `{expected:?}`"))),
    }
}

fn resolve_monomorphic_def<'a>(dag: &'a ExportDag, name: &str, err_code: &'static str) -> Result<(u32, &'a ExportDecl, u64), OptionBNoStdError> {
    let key = dag.names.lookup_dotted(name)
        .ok_or_else(|| OptionBNoStdError::new(err_code, format!("export DAG omits required consumer-bound def `{name}`")))?;
    let def = dag.decls.get(&key).filter(|d| d.kind == ExportDeclKind::Def)
        .ok_or_else(|| OptionBNoStdError::new(err_code, format!("export DAG omits required consumer-bound def `{name}`")))?;
    check_export_dag_decl_kind_and_binding(def.kind.tag(), false, true, def.value_expr.is_some(), def.level_params.len(), true)
        .map_err(|_| OptionBNoStdError::new(err_code, format!("consumer-bound def `{name}` must be monomorphic with a value expression")))?;
    let val_id = def.value_expr
        .ok_or_else(|| OptionBNoStdError::new(err_code, format!("consumer-bound def `{name}` has no value expression")))?;
    Ok((key, def, val_id))
}

fn check_decl_structural_integrity(dag: &ExportDag, decl: &ExportDecl) -> Result<(), OptionBNoStdError> {
    let ExportDecl { name: decl_name, kind: _, ref level_params, type_expr: _, value_expr, ref detail } = *decl;
    let disp = || dag.names.display(decl_name);
    let lp_count = check_export_dag_level_param_count_and_unique(level_params, MAX_NOSTD_EXPR_DEPTH)
        .map_err(|_| optb_parse_err(format!("declaration `{}` has duplicate or excessive levelParams", disp())))?;

    match detail {
        ExportDeclDetail::Quot { quot_kind } => {
            check_quot_decl_header_and_arity(quot_kind.tag(), dag.names.matches_dotted_str(decl_name, quot_kind.expected_name()), lp_count, value_expr.is_some())
                .map_err(|_| optb_parse_err(format!("forged or non-standard quot declaration `{}` (kind={quot_kind:?}, levelParams={lp_count})", disp())))?;
        }
        ExportDeclDetail::Ind { num_params, num_indices: _, all, ctors, is_rec: _, is_reflexive: _, num_nested } => {
            if value_expr.is_some() || (*num_nested != 0 && !dag.is_pinned_lean435_nested_decl(decl_name)) {
                return Err(optb_parse_err(format!("invalid inductive declaration `{}` (value_expr or unsupported nested inductive)", disp())));
            }
            if all.is_empty() || !all.contains(&decl_name) {
                return Err(optb_parse_err(format!("inductive `{}` missing from its own `all` list", disp())));
            }
            for &sib in all {
                let sdecl = dag.decls.get(&sib).ok_or_else(|| optb_parse_err(format!("inductive `{}` references missing mutual sibling `{}`", disp(), dag.names.display(sib))))?;
                let ExportDeclDetail::Ind { num_params: s_np, num_indices: _, all: ref s_all, ctors: _, is_rec: _, is_reflexive: _, num_nested: s_nested } = sdecl.detail else {
                    return Err(optb_parse_err(format!("inductive `{}` mutual sibling `{}` is not an inductive", disp(), dag.names.display(sib))));
                };
                if sdecl.level_params != *level_params || s_np != *num_params || s_all != all || s_nested != *num_nested
                    || (s_nested != 0 && !dag.is_pinned_lean435_nested_decl(sib))
                {
                    return Err(optb_parse_err(format!("inductive `{}` mutual sibling `{}` metadata mismatch", disp(), dag.names.display(sib))));
                }
            }
            for (expected_cidx, &ctor_nm) in ctors.iter().enumerate() {
                let cdecl = dag.decls.get(&ctor_nm).ok_or_else(|| optb_parse_err(format!("inductive `{}` references missing constructor `{}`", disp(), dag.names.display(ctor_nm))))?;
                let ExportDeclDetail::Ctor { induct: c_ind, cidx: c_cidx, num_params: c_np, num_fields: _ } = cdecl.detail else {
                    return Err(optb_parse_err(format!("inductive `{}` constructor `{}` is not a Ctor", disp(), dag.names.display(ctor_nm))));
                };
                if c_ind != decl_name || c_cidx != expected_cidx as u64 || c_np != *num_params || cdecl.level_params != *level_params {
                    return Err(optb_parse_err(format!("inductive `{}` constructor `{}` metadata mismatch", disp(), dag.names.display(ctor_nm))));
                }
            }
        }
        ExportDeclDetail::Ctor { induct, cidx, num_params, num_fields: _ } => {
            if value_expr.is_some() { return Err(optb_parse_err(format!("ctor `{}` unexpectedly carries a value expression", disp()))); }
            let idecl = dag.decls.get(induct).ok_or_else(|| optb_parse_err(format!("ctor `{}` references unknown inductive `{}`", disp(), dag.names.display(*induct))))?;
            let ExportDeclDetail::Ind { num_params: i_np, num_indices: _, all: _, ctors: ref i_ctors, is_rec: _, is_reflexive: _, num_nested: _ } = idecl.detail else {
                return Err(optb_parse_err(format!("ctor `{}` target `{}` is not an inductive", disp(), dag.names.display(*induct))));
            };
            let listed = usize::try_from(*cidx).ok().and_then(|idx| i_ctors.get(idx)).is_some_and(|&nm| nm == decl_name);
            if !listed || *num_params != i_np || *level_params != idecl.level_params {
                return Err(optb_parse_err(format!("forged or inconsistent ctor `{}` for inductive `{}`", disp(), dag.names.display(*induct))));
            }
        }
        ExportDeclDetail::Rec { all, num_params, num_indices: _, num_motives: _, num_minors: _, rules, k: _ } => {
            if value_expr.is_some() || all.is_empty() { return Err(optb_parse_err(format!("invalid recursor `{}` (empty `all` or unexpected value)", disp()))); }
            let first_ind = dag.decls.get(&all[0]).ok_or_else(|| optb_parse_err(format!("recursor `{}` references missing inductive `{}`", disp(), dag.names.display(all[0]))))?;
            let ExportDeclDetail::Ind { num_params: i_np, num_indices: _, all: ref i_all, ctors: _, is_rec: _, is_reflexive: _, num_nested: i_nested } = first_ind.detail else {
                return Err(optb_parse_err(format!("recursor `{}` target `{}` is not an inductive", disp(), dag.names.display(all[0]))));
            };
            if *num_params != i_np || i_all != all
                || (i_nested != 0 && !(dag.is_pinned_lean435_nested_decl(decl_name) && dag.is_pinned_lean435_nested_decl(all[0])))
            {
                return Err(optb_parse_err(format!("recursor `{}` disagrees with inductive `{}` metadata", disp(), dag.names.display(all[0]))));
            }
            for &ExportRecRule { ctor, nfields, rhs: _ } in rules {
                let cdecl = dag.decls.get(&ctor).ok_or_else(|| optb_parse_err(format!("recursor `{}` rule references missing ctor `{}`", disp(), dag.names.display(ctor))))?;
                let ExportDeclDetail::Ctor { induct: _, cidx: _, num_params: _, num_fields: c_nf } = cdecl.detail else {
                    return Err(optb_parse_err(format!("recursor `{}` rule target `{}` is not a ctor", disp(), dag.names.display(ctor))));
                };
                if nfields != c_nf {
                    return Err(optb_parse_err(format!("recursor `{}` rule `{}` nfields ({nfields}) != ctor num_fields ({c_nf})", disp(), dag.names.display(ctor))));
                }
            }
        }
        ExportDeclDetail::Axiom | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Thm | ExportDeclDetail::Opaque => {}
    }
    Ok(())
}

pub fn audit_option_b_export_nostd(
    raw_ndjson: &[u8],
    binding: &NoStdOptionBBinding,
) -> Result<(ExportDag, OptionBNoStdAuditReport), OptionBNoStdError> {
    let NoStdOptionBBinding {
        ref theorem_name, ref expected_statement, ref expected_defs,
        ref pinned_base_decls, ref protected_namespaces, max_export_bytes,
    } = *binding;

    // 1. Parse AND unconditionally pin EVERY declared axiom via `AxiomPinnedExportDag`.
    let pinned_dag = AxiomPinnedExportDag::parse_and_pin_axioms(raw_ndjson, max_export_bytes)?;
    let ordered_axioms = pinned_dag.verified_axioms().to_vec();
    let dag = pinned_dag.into_dag();
    let format_version = dag.format_version()
        .ok_or_else(|| optb_parse_err("Option B export NDJSON missing meta.format.version"))?.to_string();

    let mut ctx = DeclDigestCtx::new();
    for &ax in &dag.axioms {
        let ax_name = dag.names.display(ax);
        if let Some(expected_digest) = pinned_base_decls.get(&ax_name) {
            let (actual_digest, _) = dag.compute_transitive_decl_digest_inner(ax, &mut ctx, 0)?;
            let is_perm = NOSTD_PERMITTED_AXIOMS.iter().any(|&a| a == ax_name);
            let digest_ok = check_export_dag_axiom_whitelist_complete(ax_name.as_bytes(), &actual_digest, expected_digest).is_ok();
            let _verified = VerifiedPinnedAxiom::verify(ax_name.clone(), actual_digest, is_perm, digest_ok).map_err(|err| match err {
                ExportDagParseCoreError::InvalidRecordEnvelope => OptionBNoStdError::new(E_NOSTD_OPTB_FORBIDDEN_AXIOM, format!("unrecognized axiom `{ax_name}`")),
                _ => OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("permitted axiom `{ax_name}` Merkle digest `{}` disagrees with pin `{}`", encode_hex32(&actual_digest), encode_hex32(expected_digest))),
            })?;
        }
    }

    // 2. Verify all pinned base declaration transitive Merkle digests & populate authorized_base.
    let mut verified_base_decls: usize = 0;
    for (decl_name, expected_digest) in pinned_base_decls {
        let key = dag.names.lookup_dotted(decl_name).filter(|k| dag.decls.contains_key(k)).ok_or_else(|| {
            OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("pinned base declaration `{decl_name}` missing from export DAG"))
        })?;
        let (actual_digest, _) = dag.compute_transitive_decl_digest_inner(key, &mut ctx, 0)?;
        if actual_digest != *expected_digest {
            return fail(
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                format!("pinned base declaration `{decl_name}` Merkle digest `{}` disagrees with expected `{}`", encode_hex32(&actual_digest), encode_hex32(expected_digest)),
            );
        }
        verified_base_decls = verified_base_decls.saturating_add(1);
    }
    let DeclDigestCtx { visiting: _, decl_memo: _, authorized: authorized_base } = ctx;

    // 3. Protected-namespace anti-injection + structural validation of Quot/Ind/Ctor/Rec decls.
    for (&decl_id, decl) in &dag.decls {
        if protected_namespaces.iter().any(|p| dag.names.in_protected_namespace(decl_id, p)) && !authorized_base.contains(&decl_id) {
            return fail(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("unpinned declaration `{}` injected inside protected base namespace", dag.names.display(decl_id)));
        }
        check_decl_structural_integrity(&dag, decl)?;
    }

    // 4. Verify monomorphic target theorem presence & exact structural AST equality.
    let thm = dag.names.lookup_dotted(theorem_name).and_then(|k| dag.decls.get(&k)).filter(|d| d.kind == ExportDeclKind::Thm)
        .ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_THEOREM_MISSING, format!("target declaration `{theorem_name}` is absent or not a theorem")))?;
    check_export_dag_decl_kind_and_binding(thm.kind.tag(), false, true, thm.value_expr.is_some(), thm.level_params.len(), true)
        .map_err(|_| OptionBNoStdError::new(E_NOSTD_OPTB_THEOREM_MISSING, format!("target theorem `{theorem_name}` has non-empty universe levelParams or missing proof value")))?;
    dag.verify_exact_ast(thm.type_expr, expected_statement, E_NOSTD_OPTB_STMT_MISMATCH, 0)?;
    let theorem_type_blake3 = dag.expr_merkle_digest(thm.type_expr)?;

    // 5. Verify consumer-bound expected definitions (`ExactDefValueAst` & `ByteListMatchingBlake3`).
    let mut value_bound_consts: BTreeSet<u32> = BTreeSet::new();
    let mut exact_def_val_ids: Vec<(String, u64)> = Vec::with_capacity(expected_defs.len());

    for OptionBNoStdExpectedDef { name, expected } in expected_defs {
        match expected {
            OptionBNoStdExpectedDefValue::ExactDefValueAst(ast) => {
                let (key, _, val_id) = resolve_monomorphic_def(&dag, name, E_NOSTD_OPTB_DEF_VALUE_MISMATCH)?;
                dag.verify_exact_ast(val_id, ast, E_NOSTD_OPTB_DEF_VALUE_MISMATCH, 0)?;
                value_bound_consts.insert(key);
                exact_def_val_ids.push((name.clone(), val_id));
            }
            OptionBNoStdExpectedDefValue::ByteListMatchingBlake3 { layout, expected_blake3, expected_len } => {
                let (key, def, val_id) = resolve_monomorphic_def(&dag, name, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH)?;
                let list_u8 = OptionBNoStdExprAst::app(OptionBNoStdExprAst::Const("List".to_string()), OptionBNoStdExprAst::Const("UInt8".to_string()));
                let expected_ty_ast = match layout {
                    ByteListLayout::FlatU8 => list_u8,
                    ByteListLayout::ChunkedListU8 => OptionBNoStdExprAst::app(OptionBNoStdExprAst::Const("List".to_string()), list_u8),
                };
                dag.verify_exact_ast(def.type_expr, &expected_ty_ast, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, 0)?;
                for (prelude_nm, ctx_label) in [("List", "ByteListMatchingBlake3 type List"), ("UInt8", "ByteListMatchingBlake3 type UInt8")] {
                    let pid = dag.names.lookup_dotted(prelude_nm)
                        .ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("unpinned Lean prelude constant `{prelude_nm}`")))?;
                    dag.require_authorized_prelude(pid, &authorized_base, ctx_label)?;
                }
                let decoded = dag.decode_bytes_expr(val_id, *layout, &authorized_base)?;
                let actual_blake3 = *blake3::hash(&decoded).as_bytes();
                if decoded.len() != *expected_len || actual_blake3 != *expected_blake3 {
                    return art_err(format!("artifact byte-list def `{name}` decoded {} bytes (blake3 `{}`), expected {} bytes (`{}`)", decoded.len(), encode_hex32(&actual_blake3), expected_len, encode_hex32(expected_blake3)));
                }
                value_bound_consts.insert(key);
            }
        }
    }

    // 6. C1 value-binding closure: zero unbound non-base constants in theorem type or bound defs.
    let check_closure = |expr_id: u64, label: &str| -> Result<(), OptionBNoStdError> {
        for dep in dag.collect_nonbase_const_refs(expr_id, &authorized_base)? {
            if !value_bound_consts.contains(&dep) {
                return fail(E_NOSTD_OPTB_UNBOUND_CONST, format!("{label} references unbound non-base constant `{}`", dag.names.display(dep)));
            }
        }
        Ok(())
    };
    check_closure(thm.type_expr, &format!("target theorem `{theorem_name}`"))?;
    for (def_name, val_id) in &exact_def_val_ids {
        check_closure(*val_id, &format!("consumer-bound def `{def_name}`"))?;
    }

    let report = OptionBNoStdAuditReport {
        export_blake3: dag.raw_blake3, format_version, theorem_name: theorem_name.clone(),
        theorem_type_blake3, decl_count: dag.decls.len(), top_level_decl_count: dag.top_level_decl_count,
        axioms: ordered_axioms, verified_base_decls, value_bound_defs: value_bound_consts.len(),
    };
    Ok((dag, report))
}
