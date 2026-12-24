#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Option B C1 AST/DAG parser and verifier.

use alloc::{borrow::Cow, boxed::Box, collections::{BTreeMap, BTreeSet}, format, rc::Rc, string::{String, ToString}, sync::Arc, vec, vec::Vec};
use core::{cmp::Ordering, fmt};
use noble_pcc_elf_core::dag_scc_core::{validate_ind_block_membership, IndBlockMemberDesc, IndBlockMemberKind};
use noble_pcc_elf_core::lean_kernel_ind_core::check_quot_decl_header_and_arity;
use noble_pcc_elf_core::tcb_parsers::export_dag_parse_core::{
    check_axiom_name_and_type_pin_sound, check_export_dag_axiom_whitelist_complete,
    check_export_dag_decl_kind_and_binding, check_export_dag_level_param_count_and_unique,
    check_export_dag_node_acyclic_ref, check_export_id_insert, check_export_json_depth,
    check_ndjson_record_eof, check_parent_ref_strictly_prior, decode_hex32_nostd,
    is_canonical_nat_val_bytes, validate_export_str_segment, validate_ndjson_line_len, ExportDagParseCoreError,
};
use noble_pcc_elf_core::tcb_parsers::strict_json_core::{parse_hex4_at, scan_json_int_token, skip_json_ws, StrictJsonCoreError};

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
pub struct OptionBNoStdError { pub code: &'static str, pub message: String }
impl OptionBNoStdError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self { Self { code, message: message.into() } }
}
impl fmt::Display for OptionBNoStdError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}: {}", self.code, self.message) }
}
#[inline]
fn fail<T>(code: &'static str, msg: impl Into<String>) -> Result<T, OptionBNoStdError> { Err(OptionBNoStdError::new(code, msg)) }
#[inline]
fn optb_parse_err(msg: impl Into<String>) -> OptionBNoStdError { OptionBNoStdError::new(E_NOSTD_OPTB_PARSE_INVALID, msg) }
#[inline]
fn art_err<T>(msg: impl Into<String>) -> Result<T, OptionBNoStdError> { fail(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, msg) }
macro_rules! req_optb { ($c:expr, $code:expr, $msg:expr) => { if !$c { return fail($code, $msg); } }; }

pub fn is_canonical_decimal_nat(s: &str) -> bool { is_canonical_nat_val_bytes(s.as_bytes()) }
fn encode_hex32(bytes: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in bytes { out.push(HEX[(b >> 4) as usize] as char); out.push(HEX[(b & 0x0f) as usize] as char); }
    out
}
pub fn decode_hex32_strict(hex: &str) -> Result<[u8; 32], OptionBNoStdError> {
    decode_hex32_nostd(hex.as_bytes()).map_err(|_| optb_parse_err(format!("invalid 64-char hex digest (len={})", hex.len())))
}
pub(crate) fn hash_tagged_digests(tag: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(tag);
    for p in parts { h.update(p); }
    *h.finalize().as_bytes()
}
pub(crate) fn push_export_expr_children(expr: &ExportExpr, stack: &mut Vec<u64>) {
    match expr {
        ExportExpr::App { fn_expr: a, arg_expr: b } | ExportExpr::Lam { binder_name: _, binder_info: _, ty: a, body: b }
        | ExportExpr::ForallE { binder_name: _, binder_info: _, ty: a, body: b } => { stack.push(*a); stack.push(*b); }
        ExportExpr::LetE { decl_name: _, ty, val, body, nondep: _ } => { stack.push(*ty); stack.push(*val); stack.push(*body); }
        ExportExpr::Proj { type_name: _, idx: _, struct_expr: inner } | ExportExpr::MData { inner } => stack.push(*inner),
        ExportExpr::BVar(_) | ExportExpr::Sort(_) | ExportExpr::Const { name: _, us: _ } | ExportExpr::Lit(_) => {}
    }
}

// ============================================================================
// 1. Strict Zero-Serde #![no_std] Streaming JSON Cursor
// ============================================================================

pub struct NdjsonCursor<'a> { src: &'a str, bytes: &'a [u8], pos: usize, line_no: usize }
impl<'a> NdjsonCursor<'a> {
    pub fn new(src: &'a str, line_no: usize) -> Self { Self { src, bytes: src.as_bytes(), pos: 0, line_no } }
    pub fn line_no(&self) -> usize { self.line_no }
    pub fn err(&self, msg: &str) -> OptionBNoStdError { optb_parse_err(format!("NDJSON line {} col {}: {msg}", self.line_no, self.pos)) }
    #[inline]
    pub fn peek(&self) -> Option<u8> { self.bytes.get(self.pos).copied() }
    pub fn skip_ws(&mut self) { self.pos = skip_json_ws(self.bytes, self.pos); }
    pub fn expect_byte(&mut self, expected: u8) -> Result<(), OptionBNoStdError> {
        self.skip_ws();
        if self.peek() == Some(expected) { self.pos = self.pos.saturating_add(1); Ok(()) }
        else { Err(self.err(&format!("expected `{}`", expected as char))) }
    }
    pub fn expect_eof(&mut self) -> Result<(), OptionBNoStdError> {
        check_ndjson_record_eof(self.bytes, self.pos).map_err(|_| self.err("trailing tokens"))?;
        self.pos = self.bytes.len(); Ok(())
    }
    fn parse_hex4(&mut self) -> Result<u16, OptionBNoStdError> {
        let v = parse_hex4_at(self.bytes, self.pos).map_err(|_| self.err("invalid \\uXXXX escape"))?;
        self.pos = self.pos.saturating_add(4); Ok(v)
    }
    fn skip_digit_run(&mut self, err_msg: &str) -> Result<(), OptionBNoStdError> {
        if !self.peek().is_some_and(|b| b.is_ascii_digit()) { return Err(self.err(err_msg)); }
        while self.peek().is_some_and(|b| b.is_ascii_digit()) { self.pos = self.pos.saturating_add(1); }
        Ok(())
    }
    fn skip_json_uint_digits(&mut self) -> Result<(), OptionBNoStdError> {
        match self.peek() {
            Some(b'0') => {
                self.pos = self.pos.saturating_add(1);
                match self.peek() { Some(b'0'..=b'9') => Err(self.err("leading zero")), _ => Ok(()) }
            }
            Some(b'1'..=b'9') => self.skip_digit_run("malformed integer"),
            Some(_) | None => Err(self.err("expected unsigned JSON integer")),
        }
    }
    fn consume_lit(&mut self, lit: &[u8]) -> bool {
        let ok = self.bytes.get(self.pos..self.pos.saturating_add(lit.len())) == Some(lit);
        if ok { self.pos = self.pos.saturating_add(lit.len()); }
        ok
    }
    fn parse_u_escape(&mut self) -> Result<char, OptionBNoStdError> {
        let code = self.parse_hex4()?;
        let cp = if (0xD800..=0xDBFF).contains(&code) {
            req_optb!(self.consume_lit(b"\\u"), E_NOSTD_OPTB_PARSE_INVALID, format!("lone high surrogate at line {}", self.line_no));
            let lo = self.parse_hex4()?;
            req_optb!((0xDC00..=0xDFFF).contains(&lo), E_NOSTD_OPTB_PARSE_INVALID, format!("invalid low surrogate at line {}", self.line_no));
            0x10000u32.saturating_add(((code as u32).saturating_sub(0xD800) << 10) | (lo as u32).saturating_sub(0xDC00))
        } else {
            req_optb!(!(0xDC00..=0xDFFF).contains(&code), E_NOSTD_OPTB_PARSE_INVALID, format!("lone low surrogate at line {}", self.line_no));
            code as u32
        };
        char::from_u32(cp).ok_or_else(|| self.err("invalid unicode scalar"))
    }
    fn parse_escape_char(&mut self) -> Result<char, OptionBNoStdError> {
        let esc = self.peek().ok_or_else(|| self.err("truncated escape"))?;
        self.pos = self.pos.saturating_add(1);
        match esc {
            b'"' => Ok('"'), b'\\' => Ok('\\'), b'/' => Ok('/'), b'b' => Ok('\u{0008}'),
            b'f' => Ok('\u{000C}'), b'n' => Ok('\n'), b'r' => Ok('\r'), b't' => Ok('\t'),
            b'u' => self.parse_u_escape(),
            _ => Err(self.err("invalid JSON escape")),
        }
    }
    pub fn parse_string_cow(&mut self) -> Result<Cow<'a, str>, OptionBNoStdError> {
        self.skip_ws(); self.expect_byte(b'"')?;
        let (start, mut owned) = (self.pos, Option::<String>::None);
        loop {
            let Some(&b) = self.bytes.get(self.pos) else { return Err(self.err("unterminated JSON string")); };
            if b == b'"' {
                let end = self.pos; self.pos = end.saturating_add(1);
                return Ok(match owned { Some(s) => Cow::Owned(s), None => Cow::Borrowed(&self.src[start..end]) });
            }
            if b <= 0x1f { return Err(self.err("unescaped control char")); }
            if b == b'\\' {
                let buf = owned.get_or_insert_with(|| String::from(&self.src[start..self.pos]));
                self.pos = self.pos.saturating_add(1); buf.push(self.parse_escape_char()?);
            } else if let Some(buf) = owned.as_mut() {
                let ch = self.src[self.pos..].chars().next().ok_or_else(|| self.err("invalid UTF-8"))?;
                self.pos = self.pos.saturating_add(ch.len_utf8()); buf.push(ch);
            } else {
                self.pos = self.pos.saturating_add(1);
            }
        }
    }
    pub fn parse_u64(&mut self) -> Result<u64, OptionBNoStdError> {
        self.skip_ws(); let start = self.pos; self.skip_json_uint_digits()?;
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) { return Err(self.err("expected integer")); }
        self.src[start..self.pos].parse::<u64>().map_err(|_| self.err("u64 overflow"))
    }
    pub fn parse_bool(&mut self) -> Result<bool, OptionBNoStdError> {
        self.skip_ws();
        match self.peek() {
            Some(b't') if self.consume_lit(b"true") => Ok(true),
            Some(b'f') if self.consume_lit(b"false") => Ok(false),
            _ => Err(self.err("expected bool")),
        }
    }
    pub fn parse_null(&mut self) -> Result<(), OptionBNoStdError> {
        self.skip_ws();
        self.consume_lit(b"null").then_some(()).ok_or_else(|| self.err("expected null"))
    }
    pub fn parse_int_raw_token(&mut self) -> Result<&'a str, StrictJsonCoreError> {
        self.skip_ws(); let start = self.pos; let (end, _) = scan_json_int_token(self.bytes, start)?; self.pos = end; Ok(&self.src[start..end])
    }
    fn parse_delimited_with<E, M: Fn(OptionBNoStdError) -> E, F: FnMut(&mut Self, usize) -> Result<(), E>>(
        &mut self, depth: usize, open: u8, close: u8, map_err: &M, mut on_item: F,
    ) -> Result<usize, E> {
        if check_export_json_depth(depth).is_err() && depth > MAX_NOSTD_JSON_DEPTH { return Err(map_err(self.err("JSON depth exceeded"))); }
        self.skip_ws(); self.expect_byte(open).map_err(map_err)?; self.skip_ws();
        if self.peek() == Some(close) { self.pos = self.pos.saturating_add(1); return Ok(0); }
        let mut idx = 0usize;
        loop {
            on_item(self, idx)?;
            idx = idx.saturating_add(1);
            self.skip_ws();
            match self.peek() {
                Some(b',') => { self.pos = self.pos.saturating_add(1); self.skip_ws(); }
                Some(b) if b == close => { self.pos = self.pos.saturating_add(1); return Ok(idx); }
                Some(_) | None => return Err(map_err(self.err("expected `,` or closing delimiter"))),
            }
        }
    }
    pub fn parse_object_with<E, F: FnMut(&mut Self, &str) -> Result<(), E>, M: Fn(OptionBNoStdError) -> E>(&mut self, depth: usize, map_err: &M, mut on_field: F) -> Result<usize, E> {
        let mut seen: Vec<Cow<'a, str>> = Vec::with_capacity(6);
        self.parse_delimited_with(depth, b'{', b'}', map_err, |c, _| {
            let key = c.parse_string_cow().map_err(map_err)?;
            if seen.iter().any(|k| k.as_ref() == key.as_ref()) { return Err(map_err(c.err(&format!("DuplicateKey: duplicate JSON key `{key}`")))); }
            seen.push(key);
            c.expect_byte(b':').map_err(map_err)?;
            on_field(c, seen[seen.len().saturating_sub(1)].as_ref())
        })
    }
    pub fn parse_object<F: FnMut(&mut Self, &str) -> Result<(), OptionBNoStdError>>(&mut self, depth: usize, on_field: F) -> Result<usize, OptionBNoStdError> {
        self.parse_object_with(depth, &|e| e, on_field)
    }
    pub fn parse_array_with<E, F: FnMut(&mut Self, usize) -> Result<(), E>, M: Fn(OptionBNoStdError) -> E>(&mut self, depth: usize, map_err: &M, on_elem: F) -> Result<usize, E> {
        self.parse_delimited_with(depth, b'[', b']', map_err, on_elem)
    }
    pub fn parse_array<F: FnMut(&mut Self, usize) -> Result<(), OptionBNoStdError>>(&mut self, depth: usize, on_elem: F) -> Result<usize, OptionBNoStdError> {
        self.parse_array_with(depth, &|e| e, on_elem)
    }
    pub fn parse_u64_pair(&mut self, depth: usize) -> Result<(u64, u64), OptionBNoStdError> {
        let mut pair = [0u64; 2];
        let n = self.parse_array(depth, |c, i| if i < 2 { pair[i] = c.parse_u64()?; Ok(()) } else { Err(c.err("expected 2-element array")) })?;
        if n != 2 { return Err(self.err("expected 2-element array")); }
        Ok((pair[0], pair[1]))
    }
    pub fn parse_u64_vec(&mut self, depth: usize) -> Result<Vec<u64>, OptionBNoStdError> {
        let mut out = Vec::new();
        self.parse_array(depth, |c, _| { out.push(c.parse_u64()?); Ok(()) })?;
        Ok(out)
    }
    pub fn skip_value(&mut self, depth: usize) -> Result<(), OptionBNoStdError> {
        if depth > MAX_NOSTD_JSON_DEPTH { return Err(self.err("JSON depth exceeded")); }
        self.skip_ws();
        let next_d = depth.saturating_add(1);
        match self.peek() {
            Some(b'{') => self.parse_object(next_d, |c, _| c.skip_value(next_d)).map(|_| ()),
            Some(b'[') => self.parse_array(next_d, |c, _| c.skip_value(next_d)).map(|_| ()),
            Some(b'"') => self.parse_string_cow().map(|_| ()),
            Some(b't' | b'f') => self.parse_bool().map(|_| ()),
            Some(b'n') => self.parse_null(),
            Some(b'-' | b'0'..=b'9') => {
                let _ = self.consume_lit(b"-");
                self.skip_json_uint_digits()?;
                if self.consume_lit(b".") { self.skip_digit_run("malformed fraction")?; }
                if matches!(self.peek(), Some(b'e' | b'E')) {
                    self.pos = self.pos.saturating_add(1);
                    if matches!(self.peek(), Some(b'+' | b'-')) { self.pos = self.pos.saturating_add(1); }
                    self.skip_digit_run("malformed exponent")?;
                }
                Ok(())
            }
            Some(_) | None => Err(self.err("unexpected JSON token")),
        }
    }
}

// ============================================================================
// 2. Interned Lean Name Arena
// ============================================================================

const SEG_ANON: u8 = 0; const SEG_STR: u8 = 1; const SEG_NUM: u8 = 2;
#[derive(Clone, Copy, Debug)]
struct NameEntry { parent: u32, seg_kind: u8, depth: u16, seg_off: u32, seg_len: u32, num_val: u64 }
fn fnv1a_name_key(parent: u32, seg_kind: u8, bytes: &[u8]) -> u64 {
    parent.to_le_bytes().into_iter().chain(core::iter::once(seg_kind)).chain(bytes.iter().copied())
        .fold(0xcbf2_9ce4_8422_2325u64, |h, b| (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3))
}

#[derive(Clone, Debug)]
pub struct ExportNameArena { entries: Vec<NameEntry>, str_slab: Vec<u8>, intern_table: Vec<u32>, dense_ids: Vec<u32>, sparse_ids: BTreeMap<u64, u32> }
impl ExportNameArena {
    fn new() -> Self {
        Self { entries: vec![NameEntry { parent: 0, seg_kind: SEG_ANON, depth: 0, seg_off: 0, seg_len: 0, num_val: 0 }], str_slab: Vec::new(), intern_table: vec![u32::MAX; 1024], dense_ids: vec![0], sparse_ids: BTreeMap::new() }
    }
    fn seg_str(&self, e: NameEntry) -> &str {
        core::str::from_utf8(&self.str_slab[e.seg_off as usize..(e.seg_off as usize).saturating_add(e.seg_len as usize)]).unwrap_or("")
    }
    fn rehash(&mut self) {
        let new_cap = self.intern_table.len().saturating_mul(2);
        let (mask, mut table) = (new_cap.saturating_sub(1), vec![u32::MAX; new_cap]);
        for (idx, &e) in self.entries.iter().enumerate().skip(1) {
            let h = if e.seg_kind == SEG_STR { fnv1a_name_key(e.parent, SEG_STR, self.seg_str(e).as_bytes()) } else { fnv1a_name_key(e.parent, SEG_NUM, &e.num_val.to_le_bytes()) };
            let mut slot = (h as usize) & mask;
            while table[slot] != u32::MAX { slot = slot.saturating_add(1) & mask; }
            if let Ok(u) = u32::try_from(idx) { table[slot] = u; }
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
            if e.parent == parent && e.seg_kind == seg_kind && ((seg_kind == SEG_STR && self.seg_str(e).as_bytes() == bytes) || (seg_kind == SEG_NUM && e.num_val == num_val)) {
                return (slot, Some(cur));
            }
            slot = slot.saturating_add(1) & mask;
        }
    }
    fn intern(&mut self, parent: u32, seg_kind: u8, seg_bytes: &[u8], num_val: u64) -> Result<u32, OptionBNoStdError> {
        let key_bytes = if seg_kind == SEG_STR { seg_bytes } else { &num_val.to_le_bytes() };
        if let (_, Some(id)) = self.probe(parent, seg_kind, key_bytes, num_val) { return Ok(id); }
        if self.entries.len().saturating_mul(2) >= self.intern_table.len() { self.rehash(); }
        let depth = self.entries[parent as usize].depth.checked_add(1).ok_or_else(|| optb_parse_err("name depth overflow"))?;
        let (seg_off, seg_len) = if seg_kind == SEG_STR {
            let (off, len) = (u32::try_from(self.str_slab.len()).map_err(|_| optb_parse_err("slab overflow"))?, u32::try_from(seg_bytes.len()).map_err(|_| optb_parse_err("seg overflow"))?);
            self.str_slab.extend_from_slice(seg_bytes); (off, len)
        } else { (0, 0) };
        let id = u32::try_from(self.entries.len()).map_err(|_| optb_parse_err("name count overflow"))?;
        self.entries.push(NameEntry { parent, seg_kind, depth, seg_off, seg_len, num_val });
        let (slot, _) = self.probe(parent, seg_kind, key_bytes, num_val);
        self.intern_table[slot] = id; Ok(id)
    }
    pub fn get_by_export_id(&self, export_id: u64) -> Option<u32> {
        usize::try_from(export_id).ok().and_then(|i| self.dense_ids.get(i).copied()).or_else(|| self.sparse_ids.get(&export_id).copied())
    }
    fn bind_export_id(&mut self, export_id: u64, canon: u32, line_no: usize) -> Result<(), OptionBNoStdError> {
        let is_dense = check_export_id_insert(export_id, self.dense_ids.len(), !self.sparse_ids.is_empty(), self.get_by_export_id(export_id).is_some())
            .map_err(|_| optb_parse_err(format!("duplicate name index `in`: {export_id} at line {line_no}")))?;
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
        let (plen, depth) = (trimmed.bytes().filter(|&b| b == b'.').count().saturating_add(1), self.entries[canon as usize].depth as usize);
        if depth < plen { return false; }
        let mut cur = canon;
        for _ in 0..depth.saturating_sub(plen) { cur = self.entries[cur as usize].parent; }
        self.matches_dotted_str(cur, trimmed)
    }
    fn collect_chain(&self, mut canon: u32) -> Vec<u32> {
        let mut buf = Vec::with_capacity(self.entries[canon as usize].depth as usize);
        while canon != 0 { buf.push(canon); canon = self.entries[canon as usize].parent; }
        buf.reverse(); buf
    }
    pub fn cmp_names(&self, a: u32, b: u32) -> Ordering {
        if a == b { return Ordering::Equal; }
        let (ca, cb) = (self.collect_chain(a), self.collect_chain(b));
        for (&ia, &ib) in ca.iter().zip(cb.iter()) {
            let (ea, eb) = (self.entries[ia as usize], self.entries[ib as usize]);
            let ord = match (ea.seg_kind, eb.seg_kind) {
                (SEG_STR, SEG_STR) => self.seg_str(ea).cmp(self.seg_str(eb)), (SEG_NUM, SEG_NUM) => ea.num_val.cmp(&eb.num_val),
                (SEG_STR, SEG_NUM) => Ordering::Less, (SEG_NUM, SEG_STR) => Ordering::Greater, _ => Ordering::Equal,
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
            if e.seg_kind == SEG_STR { let s = self.seg_str(e); hasher.update(&[1u8]); hasher.update(&(s.len() as u64).to_le_bytes()); hasher.update(s.as_bytes()); }
            else { hasher.update(&[2u8]); hasher.update(&e.num_val.to_le_bytes()); }
        }
    }
    pub fn display(&self, canon: u32) -> String {
        let mut out = String::new();
        for (i, id) in self.collect_chain(canon).into_iter().enumerate() {
            if i > 0 { out.push('.'); }
            let e = self.entries[id as usize];
            if e.seg_kind == SEG_STR { out.push_str(self.seg_str(e)); } else { out.push('#'); out.push_str(&e.num_val.to_string()); }
        }
        out
    }
}

// ============================================================================
// 3. ExportDag Representation & NDJSON Ingestion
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
    BVar(u64), Sort(u64), Const { name: u32, us: Vec<u64> }, App { fn_expr: u64, arg_expr: u64 },
    Lam { binder_name: u32, binder_info: BinderInfo, ty: u64, body: u64 },
    ForallE { binder_name: u32, binder_info: BinderInfo, ty: u64, body: u64 },
    LetE { decl_name: u32, ty: u64, val: u64, body: u64, nondep: bool },
    Lit(ExportLit), Proj { type_name: u32, idx: u64, struct_expr: u64 }, MData { inner: u64 },
}
#[derive(Clone, Debug)]
struct ExprRecord { expr: ExportExpr, digest: [u8; 32] }

const EXPR_CHUNK_SHIFT: usize = 16; const EXPR_CHUNK_SIZE: usize = 1 << EXPR_CHUNK_SHIFT; const MAX_DENSE_EXPR_ID: u64 = 16_777_216;
#[derive(Clone, Debug)]
struct ChunkedExprMap { dense_chunks: Vec<Arc<Vec<Option<ExprRecord>>>>, sparse: BTreeMap<u64, ExprRecord> }
impl ChunkedExprMap {
    fn new() -> Self { Self { dense_chunks: Vec::new(), sparse: BTreeMap::new() } }
    fn get(&self, id: &u64) -> Option<&ExprRecord> {
        if *id < MAX_DENSE_EXPR_ID {
            let (ci, si) = ((*id as usize) >> EXPR_CHUNK_SHIFT, (*id as usize) & (EXPR_CHUNK_SIZE - 1));
            if let Some(rec) = self.dense_chunks.get(ci).and_then(|c| c.get(si)).and_then(Option::as_ref) { return Some(rec); }
        }
        self.sparse.get(id)
    }
    fn insert(&mut self, id: u64, rec: ExprRecord) -> Option<ExprRecord> {
        let (ci, si) = ((id as usize) >> EXPR_CHUNK_SHIFT, (id as usize) & (EXPR_CHUNK_SIZE - 1));
        if id >= MAX_DENSE_EXPR_ID || ci > self.dense_chunks.len() { return self.sparse.insert(id, rec); }
        if ci == self.dense_chunks.len() { self.dense_chunks.push(Arc::new(vec![None; EXPR_CHUNK_SIZE])); }
        Arc::make_mut(&mut self.dense_chunks[ci])[si].replace(rec)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportDeclKind { Axiom, Def, Thm, Opaque, Quot, Ind, Ctor, Rec }
impl ExportDeclKind {
    pub const fn as_str(self) -> &'static str { match self { Self::Axiom => "axiom", Self::Def => "def", Self::Thm => "thm", Self::Opaque => "opaque", Self::Quot => "quot", Self::Ind => "ind", Self::Ctor => "ctor", Self::Rec => "rec" } }
    pub(crate) const fn tag(self) -> u8 { match self { Self::Axiom => 0, Self::Def => 1, Self::Thm => 2, Self::Opaque => 3, Self::Quot => 4, Self::Ind => 5, Self::Ctor => 6, Self::Rec => 7 } }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReducibilityHint { Opaque, Abbrev, Regular(u32) }
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotKind { Type, Ctor, Lift, Ind }
impl QuotKind {
    pub(crate) const fn tag(self) -> u8 { match self { Self::Type => 0, Self::Ctor => 1, Self::Lift => 2, Self::Ind => 3 } }
    pub(crate) const fn expected_name(self) -> &'static str { match self { Self::Type => "Quot", Self::Ctor => "Quot.mk", Self::Lift => "Quot.lift", Self::Ind => "Quot.ind" } }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExportRecRule { pub ctor: u32, pub nfields: u64, pub rhs: u64 }
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportDeclDetail {
    Axiom, Def { hints: ReducibilityHint }, Thm, Opaque, Quot { quot_kind: QuotKind },
    Ind { num_params: u64, num_indices: u64, all: Vec<u32>, ctors: Vec<u32>, is_rec: bool, is_reflexive: bool, num_nested: u64 },
    Ctor { induct: u32, cidx: u64, num_params: u64, num_fields: u64 },
    Rec { all: Vec<u32>, num_params: u64, num_indices: u64, num_motives: u64, num_minors: u64, rules: Vec<ExportRecRule>, k: bool },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportDecl { pub name: u32, pub kind: ExportDeclKind, pub level_params: Vec<u32>, pub type_expr: u64, pub value_expr: Option<u64>, pub detail: ExportDeclDetail }
#[derive(Clone, Debug)]
pub struct ExportDag {
    names: ExportNameArena, levels: BTreeMap<u64, LevelRecord>, exprs: ChunkedExprMap, decls: BTreeMap<u32, ExportDecl>,
    decl_order: Vec<u32>, inductive_siblings: BTreeMap<u32, Vec<u32>>, axioms: BTreeSet<u32>,
    format_version: Option<String>, top_level_decl_count: usize, raw_blake3: [u8; 32],
}

fn parse_binder_info(s: &str) -> Result<BinderInfo, OptionBNoStdError> {
    match s { "default" => Ok(BinderInfo::Default), "implicit" => Ok(BinderInfo::Implicit), "strictImplicit" => Ok(BinderInfo::StrictImplicit), "instImplicit" => Ok(BinderInfo::InstImplicit), _ => Err(optb_parse_err(format!("bad binderInfo `{s}`"))) }
}
fn parse_hints(c: &mut NdjsonCursor<'_>, depth: usize) -> Result<ReducibilityHint, OptionBNoStdError> {
    c.skip_ws();
    match c.peek() {
        Some(b'"') => match c.parse_string_cow()?.as_ref() { "abbrev" => Ok(ReducibilityHint::Abbrev), "opaque" => Ok(ReducibilityHint::Opaque), s => Err(c.err(&format!("bad hints `{s}`"))) },
        Some(b'{') => {
            let mut height = None;
            c.parse_object(depth, |hc, hk| if hk == "regular" { height = Some(u32::try_from(hc.parse_u64()?).map_err(|_| hc.err("hints.regular overflow"))?); Ok(()) } else { hc.skip_value(depth.saturating_add(1)) })?;
            Ok(ReducibilityHint::Regular(height.ok_or_else(|| c.err("hints missing `regular`"))?))
        }
        Some(_) | None => Err(c.err("malformed `hints`")),
    }
}
fn req_field<T>(v: Option<T>, what: &str, line_no: usize) -> Result<T, OptionBNoStdError> { v.ok_or_else(|| optb_parse_err(format!("{what} at line {line_no}"))) }
fn resolve_export_name(names: &ExportNameArena, id: u64, ctx: &str, line_no: usize) -> Result<u32, OptionBNoStdError> {
    names.get_by_export_id(id).ok_or_else(|| optb_parse_err(format!("{ctx} unknown name id {id} at line {line_no}")))
}
fn resolve_export_names(names: &ExportNameArena, ids: &[u64], ctx: &str, line_no: usize) -> Result<Vec<u32>, OptionBNoStdError> {
    ids.iter().map(|&id| resolve_export_name(names, id, ctx, line_no)).collect()
}
fn lookup_level_acyclic(levels: &BTreeMap<u64, LevelRecord>, node_id: u64, ref_id: u64, line_no: usize) -> Result<LevelRecord, OptionBNoStdError> {
    let rec = levels.get(&ref_id).copied();
    check_export_dag_node_acyclic_ref(node_id, ref_id, rec.is_some()).map_err(|_| optb_parse_err(format!("bad level ref {ref_id} at line {line_no}")))?;
    req_field(rec, "dangling level ref", line_no)
}
fn lookup_expr_digest_acyclic(exprs: &ChunkedExprMap, node_id: u64, ref_id: u64, line_no: usize) -> Result<[u8; 32], OptionBNoStdError> {
    let rec = exprs.get(&ref_id);
    check_export_dag_node_acyclic_ref(node_id, ref_id, rec.is_some()).map_err(|_| optb_parse_err(format!("bad expr ref {ref_id} at line {line_no}")))?;
    req_field(rec.map(|r| r.digest), "dangling expr ref", line_no)
}
fn insert_unique_decl(decls: &mut BTreeMap<u32, ExportDecl>, decl_order: &mut Vec<u32>, names: &ExportNameArena, nm: u32, decl: ExportDecl) -> Result<(), OptionBNoStdError> {
    req_optb!(decls.insert(nm, decl).is_none(), E_NOSTD_OPTB_PARSE_INVALID, format!("duplicate declaration `{}`", names.display(nm)));
    decl_order.push(nm); Ok(())
}

struct ParsedDeclFields {
    is_unsafe: bool, safety_ok: bool, name_id: Option<u64>, type_expr: Option<u64>, value_expr: Option<u64>,
    lp_ids: Option<Vec<u64>>, hints: ReducibilityHint, quot_kind: Option<QuotKind>, num_params: u64,
    num_indices: u64, num_fields: u64, num_motives: u64, num_minors: u64, num_nested: u64, cidx: u64,
    induct_id: Option<u64>, all_ids: Vec<u64>, ctor_ids: Vec<u64>, is_rec: bool, is_reflexive: bool, k_flag: bool, rules: Vec<ExportRecRule>,
}
impl ParsedDeclFields {
    fn new() -> Self {
        Self { is_unsafe: false, safety_ok: false, name_id: None, type_expr: None, value_expr: None, lp_ids: None, hints: ReducibilityHint::Regular(0), quot_kind: None, num_params: 0, num_indices: 0, num_fields: 0, num_motives: 0, num_minors: 0, num_nested: 0, cidx: 0, induct_id: None, all_ids: Vec::new(), ctor_ids: Vec::new(), is_rec: false, is_reflexive: false, k_flag: false, rules: Vec::new() }
    }
    fn parse_field(&mut self, c: &mut NdjsonCursor<'_>, key: &str, names: &ExportNameArena, depth: usize, line_no: usize) -> Result<(), OptionBNoStdError> {
        let d1 = depth.saturating_add(1);
        match key {
            "isUnsafe" => { self.is_unsafe = c.parse_bool()?; Ok(()) }
            "safety" => { self.safety_ok = c.parse_string_cow()?.as_ref() == "safe"; Ok(()) }
            "name" => { self.name_id = Some(c.parse_u64()?); Ok(()) }
            "type" => { self.type_expr = Some(c.parse_u64()?); Ok(()) }
            "value" => { self.value_expr = Some(c.parse_u64()?); Ok(()) }
            "levelParams" => { self.lp_ids = Some(c.parse_u64_vec(d1)?); Ok(()) }
            "hints" => { self.hints = parse_hints(c, d1)?; Ok(()) }
            "kind" => {
                let s = c.parse_string_cow()?;
                self.quot_kind = Some(match s.as_ref() { "type" => QuotKind::Type, "ctor" => QuotKind::Ctor, "lift" => QuotKind::Lift, "ind" => QuotKind::Ind, _ => return Err(c.err("bad quot kind")) });
                Ok(())
            }
            "numParams" => { self.num_params = c.parse_u64()?; Ok(()) }
            "numIndices" => { self.num_indices = c.parse_u64()?; Ok(()) }
            "numFields" => { self.num_fields = c.parse_u64()?; Ok(()) }
            "numMotives" => { self.num_motives = c.parse_u64()?; Ok(()) }
            "numMinors" => { self.num_minors = c.parse_u64()?; Ok(()) }
            "numNested" => { self.num_nested = c.parse_u64()?; Ok(()) }
            "cidx" => { self.cidx = c.parse_u64()?; Ok(()) }
            "induct" => { self.induct_id = Some(c.parse_u64()?); Ok(()) }
            "all" => { self.all_ids = c.parse_u64_vec(d1)?; Ok(()) }
            "ctors" => { self.ctor_ids = c.parse_u64_vec(d1)?; Ok(()) }
            "isRec" => { self.is_rec = c.parse_bool()?; Ok(()) }
            "isReflexive" => { self.is_reflexive = c.parse_bool()?; Ok(()) }
            "k" => { self.k_flag = c.parse_bool()?; Ok(()) }
            "rules" => c.parse_array(d1, |rc, _| {
                let [r_ctor, r_nf, r_rhs] = parse_u64_fields(rc, depth.saturating_add(2), ["ctor", "nfields", "rhs"])?;
                let ctor = resolve_export_name(names, req_field(r_ctor, "rec rule missing ctor", line_no)?, "rec rule ctor", line_no)?;
                self.rules.push(ExportRecRule { ctor, nfields: req_field(r_nf, "rec rule missing nfields", line_no)?, rhs: req_field(r_rhs, "rec rule missing rhs", line_no)? });
                Ok(())
            }).map(|_| ()),
            _ => c.skip_value(d1),
        }
    }
    fn finish(self, kind: ExportDeclKind, names: &ExportNameArena, has_val: bool, line_no: usize) -> Result<(u32, ExportDecl), OptionBNoStdError> {
        let kstr = kind.as_str();
        let lps_raw = req_field(self.lp_ids, &format!("{kstr} missing levelParams"), line_no)?;
        let val = if has_val { self.value_expr } else { None };
        check_export_dag_decl_kind_and_binding(kind.tag(), self.is_unsafe, self.safety_ok, val.is_some(), lps_raw.len(), false)
            .map_err(|_| optb_parse_err(format!("{} `{kstr}` safety/value binding at line {line_no}", if self.is_unsafe { "unsafe" } else { "invalid" })))?;
        let nm = resolve_export_name(names, req_field(self.name_id, &format!("{kstr} missing name"), line_no)?, kstr, line_no)?;
        let ty = req_field(self.type_expr, &format!("{kstr} missing type"), line_no)?;
        let level_params = resolve_export_names(names, &lps_raw, kstr, line_no)?;
        let detail = match kind {
            ExportDeclKind::Axiom => ExportDeclDetail::Axiom,
            ExportDeclKind::Def => ExportDeclDetail::Def { hints: self.hints },
            ExportDeclKind::Thm => ExportDeclDetail::Thm,
            ExportDeclKind::Opaque => ExportDeclDetail::Opaque,
            ExportDeclKind::Quot => ExportDeclDetail::Quot { quot_kind: req_field(self.quot_kind, "quot missing kind", line_no)? },
            ExportDeclKind::Ind => ExportDeclDetail::Ind { num_params: self.num_params, num_indices: self.num_indices, all: resolve_export_names(names, &self.all_ids, "ind.all", line_no)?, ctors: resolve_export_names(names, &self.ctor_ids, "ind.ctors", line_no)?, is_rec: self.is_rec, is_reflexive: self.is_reflexive, num_nested: self.num_nested },
            ExportDeclKind::Ctor => ExportDeclDetail::Ctor { induct: resolve_export_name(names, req_field(self.induct_id, "ctor missing induct", line_no)?, "ctor.induct", line_no)?, cidx: self.cidx, num_params: self.num_params, num_fields: self.num_fields },
            ExportDeclKind::Rec => ExportDeclDetail::Rec { all: resolve_export_names(names, &self.all_ids, "rec.all", line_no)?, num_params: self.num_params, num_indices: self.num_indices, num_motives: self.num_motives, num_minors: self.num_minors, rules: self.rules, k: self.k_flag },
        };
        Ok((nm, ExportDecl { name: nm, kind, level_params, type_expr: ty, value_expr: val, detail }))
    }
}

fn parse_u64_fields<const N: usize>(cur: &mut NdjsonCursor<'_>, depth: usize, keys: [&str; N]) -> Result<[Option<u64>; N], OptionBNoStdError> {
    let mut vals = [None; N];
    cur.parse_object(depth, |fc, fk| match keys.iter().position(|&k| k == fk) {
        Some(pos) => { vals[pos] = Some(fc.parse_u64()?); Ok(()) }
        None => fc.skip_value(depth.saturating_add(1)),
    })?;
    Ok(vals)
}
fn resolve_opt_export_name(names: &ExportNameArena, opt: Option<u64>, ctx: &str, line_no: usize) -> Result<u32, OptionBNoStdError> {
    match opt { Some(n) => resolve_export_name(names, n, ctx, line_no), None => Ok(0) }
}
fn parse_decl_record(cur: &mut NdjsonCursor<'_>, kind: ExportDeclKind, names: &ExportNameArena, has_val: bool, depth: usize) -> Result<(u32, ExportDecl), OptionBNoStdError> {
    let (line_no, mut f) = (cur.line_no, ParsedDeclFields::new());
    cur.parse_object(depth, |c, k| f.parse_field(c, k, names, depth, line_no))?;
    f.finish(kind, names, has_val, line_no)
}

pub struct ExportDeclDigestCtx { pub visiting: BTreeSet<u32>, pub decl_memo: BTreeMap<u32, [u8; 32]>, pub authorized: BTreeSet<u32> }
impl ExportDeclDigestCtx { pub fn new() -> Self { Self { visiting: BTreeSet::new(), decl_memo: BTreeMap::new(), authorized: BTreeSet::new() } } }
type DeclDigestCtx = ExportDeclDigestCtx;

#[derive(Clone)]
struct ByteEvalEnv { val_id: u64, val_env: Option<Rc<ByteEvalEnv>>, parent: Option<Rc<ByteEvalEnv>> }
type ByteEvalTerm = (u64, Option<Rc<ByteEvalEnv>>);

fn validate_ind_block(decls: &BTreeMap<u32, ExportDecl>, names: &ExportNameArena, block_types: &[u32], block_members: &[u32], line_no: usize) -> Result<(), OptionBNoStdError> {
    let (mut descs, mut all_pool) = (Vec::with_capacity(block_members.len()), Vec::new());
    for &mn in block_members {
        let md = decls.get(&mn).ok_or_else(|| optb_parse_err(format!("ind block member `{}` missing at line {line_no}", names.display(mn))))?;
        let d = match &md.detail {
            ExportDeclDetail::Ind { num_params: _, num_indices: _, all, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ }
            | ExportDeclDetail::Rec { all, num_params: _, num_indices: _, num_motives: _, num_minors: _, rules: _, k: _ } => {
                let kind = if matches!(md.detail, ExportDeclDetail::Ind { num_params: _, num_indices: _, all: _, ctors: _, is_rec: _, is_reflexive: _, num_nested: _ }) { IndBlockMemberKind::Ind } else { IndBlockMemberKind::Rec };
                let s = all_pool.len(); all_pool.extend_from_slice(all);
                IndBlockMemberDesc { kind, name: mn, induct: 0, all_start: s, all_len: all.len(), listed_in_parent_ctors: false }
            }
            ExportDeclDetail::Ctor { induct, cidx: _, num_params: _, num_fields: _ } => {
                let listed = decls.get(induct).is_some_and(|pd| matches!(&pd.detail, ExportDeclDetail::Ind { num_params: _, num_indices: _, all: _, ctors, is_rec: _, is_reflexive: _, num_nested: _ } if ctors.contains(&mn)));
                IndBlockMemberDesc { kind: IndBlockMemberKind::Ctor, name: mn, induct: *induct, all_start: 0, all_len: 0, listed_in_parent_ctors: listed }
            }
            ExportDeclDetail::Axiom | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Thm | ExportDeclDetail::Opaque | ExportDeclDetail::Quot { quot_kind: _ } => IndBlockMemberDesc { kind: IndBlockMemberKind::NonInductive, name: mn, induct: 0, all_start: 0, all_len: 0, listed_in_parent_ctors: false },
        };
        descs.push(d);
    }
    validate_ind_block_membership(block_types, &descs, &all_pool).map_err(|e| optb_parse_err(format!("ind block check failed ({e:?}) at line {line_no}")))
}

impl ExportDag {
    pub fn new_empty() -> Self {
        let mut levels = BTreeMap::new();
        levels.insert(0, LevelRecord { level: ExportLevel::Zero, digest: hash_tagged_digests(b"noble-pcc-optb-level/v1\0zero", &[]), nat_val: 0 });
        Self { names: ExportNameArena::new(), levels, exprs: ChunkedExprMap::new(), decls: BTreeMap::new(), decl_order: Vec::new(), inductive_siblings: BTreeMap::new(), axioms: BTreeSet::new(), format_version: None, top_level_decl_count: 0, raw_blake3: [0u8; 32] }
    }
    pub fn finish_raw_blake3(&mut self, raw_blake3: [u8; 32]) { self.raw_blake3 = raw_blake3; }
    pub fn parse_ndjson(raw_ndjson: &[u8], max_bytes: usize) -> Result<Self, OptionBNoStdError> {
        req_optb!(!raw_ndjson.is_empty() && raw_ndjson.len() <= max_bytes, E_NOSTD_OPTB_PARSE_INVALID, "NDJSON empty or exceeds size cap");
        let (mut dag, mut any) = (Self::new_empty(), false);
        for (idx, line) in raw_ndjson.split(|&b| b == b'\n').enumerate() { if dag.ingest_ndjson_line(line, idx.saturating_add(1))? { any = true; } }
        req_optb!(any, E_NOSTD_OPTB_PARSE_INVALID, "NDJSON is empty");
        dag.finish_raw_blake3(*blake3::hash(raw_ndjson).as_bytes());
        Ok(dag)
    }

    pub fn ingest_ndjson_line(&mut self, raw_line: &[u8], line_no: usize) -> Result<bool, OptionBNoStdError> {
        req_optb!(validate_ndjson_line_len(raw_line).is_ok(), E_NOSTD_OPTB_PARSE_INVALID, format!("NDJSON line {line_no} exceeded limit"));
        let trimmed = core::str::from_utf8(raw_line).map_err(|_| optb_parse_err(format!("NDJSON line {line_no} invalid UTF-8")))?.trim();
        if trimmed.is_empty() { return Ok(false); }

        let Self { names, levels, exprs, decls, decl_order, inductive_siblings, axioms, format_version, top_level_decl_count, raw_blake3: _ } = self;
        let mut cur = NdjsonCursor::new(trimmed, line_no);
        let (mut has_meta, mut decl_matched) = (false, false);
        let (mut in_id, mut in_name, mut il_id, mut il_val, mut ie_id, mut ie_rec) = (None, None, None, None, None, None);

        let top_keys = cur.parse_object(0, |c, key| match key {
            "meta" => {
                has_meta = true; let mut ver = None;
                c.parse_object(1, |mc, mk| match mk {
                    "format" => mc.parse_object(2, |fc, fk| match fk { "version" => { ver = Some(fc.parse_string_cow()?.into_owned()); Ok(()) } _ => fc.skip_value(3) }).map(|_| ()),
                    _ => mc.skip_value(2),
                })?;
                *format_version = Some(req_field(ver, "missing meta.format.version", line_no)?); Ok(())
            }
            "in" => { in_id = Some(c.parse_u64()?); Ok(()) }
            "str" => {
                let (mut pre, mut tail) = (None, None);
                c.parse_object(1, |sc, sk| match sk {
                    "pre" => { pre = Some(sc.parse_u64()?); Ok(()) }
                    "str" => { tail = Some(sc.parse_string_cow()?.into_owned()); Ok(()) }
                    _ => sc.skip_value(2),
                })?;
                let pid = req_field(pre, "name str missing pre", line_no)?;
                let parent_opt = names.get_by_export_id(pid);
                check_parent_ref_strictly_prior(in_id.unwrap_or(0), pid, parent_opt.is_some()).map_err(|_| optb_parse_err(format!("bad prefix id {pid} at line {line_no}")))?;
                let ts = req_field(tail, "name str missing str", line_no)?;
                req_optb!(validate_export_str_segment(ts.as_bytes()).is_ok(), E_NOSTD_OPTB_PARSE_INVALID, format!("illegal name segment `{ts}` at line {line_no}"));
                in_name = Some(names.intern(req_field(parent_opt, "unknown prefix id", line_no)?, SEG_STR, ts.as_bytes(), 0)?); Ok(())
            }
            "num" => {
                let [pre, ni] = parse_u64_fields(c, 1, ["pre", "i"])?;
                in_name = Some(names.intern(resolve_export_name(names, req_field(pre, "num missing pre", line_no)?, "num pre", line_no)?, SEG_NUM, &[], req_field(ni, "num missing i", line_no)?)?); Ok(())
            }
            "il" => { il_id = Some(c.parse_u64()?); Ok(()) }
            "succ" => {
                let a = c.parse_u64()?; let al = lookup_level_acyclic(levels, il_id.unwrap_or(0), a, line_no)?;
                il_val = Some(LevelRecord { level: ExportLevel::Succ(a), digest: hash_tagged_digests(b"noble-pcc-optb-level/v1\0succ:", &[&al.digest]), nat_val: if al.nat_val < u32::MAX.saturating_sub(1) { al.nat_val.saturating_add(1) } else { u32::MAX } }); Ok(())
            }
            "max" | "imax" => {
                let ((a, b), nid) = (c.parse_u64_pair(1)?, il_id.unwrap_or(0));
                let (al, bl) = (lookup_level_acyclic(levels, nid, a, line_no)?, lookup_level_acyclic(levels, nid, b, line_no)?);
                let (tag, level): (&[u8], ExportLevel) = if key == "max" { (b"noble-pcc-optb-level/v1\0max:", ExportLevel::Max(a, b)) } else { (b"noble-pcc-optb-level/v1\0imax:", ExportLevel::IMax(a, b)) };
                il_val = Some(LevelRecord { level, digest: hash_tagged_digests(tag, &[&al.digest, &bl.digest]), nat_val: u32::MAX }); Ok(())
            }
            "param" => {
                let nm = resolve_export_name(names, c.parse_u64()?, "level param", line_no)?;
                let mut h = blake3::Hasher::new(); h.update(b"noble-pcc-optb-level/v1\0param:"); names.hash_into(nm, &mut h);
                il_val = Some(LevelRecord { level: ExportLevel::Param(nm), digest: *h.finalize().as_bytes(), nat_val: u32::MAX }); Ok(())
            }
            "ie" => { ie_id = Some(c.parse_u64()?); Ok(()) }
            "bvar" => { let v = c.parse_u64()?; ie_rec = Some(ExprRecord { expr: ExportExpr::BVar(v), digest: hash_tagged_digests(b"noble-pcc-optb-expr/v2\0bvar:", &[&v.to_le_bytes()]) }); Ok(()) }
            "sort" => { let lid = c.parse_u64()?; ie_rec = Some(ExprRecord { expr: ExportExpr::Sort(lid), digest: hash_tagged_digests(b"noble-pcc-optb-expr/v2\0sort:", &[&lookup_level_acyclic(levels, 0, lid, line_no)?.digest]) }); Ok(()) }
            "const" => {
                let (mut nopt, mut uopt) = (None, None);
                c.parse_object(1, |cc, ck| match ck {
                    "name" => { nopt = Some(cc.parse_u64()?); Ok(()) }
                    "us" => { uopt = Some(cc.parse_u64_vec(2)?); Ok(()) }
                    _ => cc.skip_value(2),
                })?;
                let (Some(nid), Some(us)) = (nopt, uopt) else { return Err(optb_parse_err(format!("malformed `ie.const` at line {line_no}"))); };
                let nm = resolve_export_name(names, nid, "const", line_no)?;
                let mut h = blake3::Hasher::new(); h.update(b"noble-pcc-optb-expr/v2\0const:"); names.hash_into(nm, &mut h); h.update(&(us.len() as u64).to_le_bytes());
                for &u in &us { h.update(&lookup_level_acyclic(levels, 0, u, line_no)?.digest); }
                ie_rec = Some(ExprRecord { expr: ExportExpr::Const { name: nm, us }, digest: *h.finalize().as_bytes() }); Ok(())
            }
            "app" => {
                let [fid, aid] = parse_u64_fields(c, 1, ["fn", "arg"])?;
                let (Some(f), Some(a)) = (fid, aid) else { return Err(optb_parse_err(format!("malformed `ie.app` at line {line_no}"))); };
                let nid = ie_id.unwrap_or(0);
                ie_rec = Some(ExprRecord { expr: ExportExpr::App { fn_expr: f, arg_expr: a }, digest: hash_tagged_digests(b"noble-pcc-optb-expr/v2\0app:", &[&lookup_expr_digest_acyclic(exprs, nid, f, line_no)?, &lookup_expr_digest_acyclic(exprs, nid, a, line_no)?]) }); Ok(())
            }
            "lam" | "forallE" | "letE" => {
                let (mut bn, mut bi, mut ty, mut val, mut body, mut nondep) = (None, BinderInfo::Default, None, None, None, false);
                c.parse_object(1, |xc, xk| match xk {
                    "name" => { bn = Some(xc.parse_u64()?); Ok(()) } "binderInfo" => { bi = parse_binder_info(xc.parse_string_cow()?.as_ref())?; Ok(()) }
                    "type" => { ty = Some(xc.parse_u64()?); Ok(()) } "value" => { val = Some(xc.parse_u64()?); Ok(()) }
                    "body" => { body = Some(xc.parse_u64()?); Ok(()) } "nondep" => { nondep = xc.parse_bool()?; Ok(()) }
                    _ => xc.skip_value(2),
                })?;
                let (Some(t), Some(b), cid) = (ty, body, ie_id.unwrap_or(0)) else { return Err(optb_parse_err(format!("malformed `ie.{key}` at line {line_no}"))); };
                let bname = resolve_opt_export_name(names, bn, key, line_no)?;
                ie_rec = Some(if key == "letE" {
                    let v = req_field(val, "malformed `ie.letE`", line_no)?;
                    ExprRecord { expr: ExportExpr::LetE { decl_name: bname, ty: t, val: v, body: b, nondep }, digest: hash_tagged_digests(b"noble-pcc-optb-expr/v2\0let:", &[&lookup_expr_digest_acyclic(exprs, cid, t, line_no)?, &lookup_expr_digest_acyclic(exprs, cid, v, line_no)?, &lookup_expr_digest_acyclic(exprs, cid, b, line_no)?]) }
                } else {
                    let (tag, expr): (&[u8], ExportExpr) = if key == "lam" { (b"noble-pcc-optb-expr/v2\0lam:", ExportExpr::Lam { binder_name: bname, binder_info: bi, ty: t, body: b }) } else { (b"noble-pcc-optb-expr/v2\0forall:", ExportExpr::ForallE { binder_name: bname, binder_info: bi, ty: t, body: b }) };
                    ExprRecord { expr, digest: hash_tagged_digests(tag, &[&lookup_expr_digest_acyclic(exprs, cid, t, line_no)?, &lookup_expr_digest_acyclic(exprs, cid, b, line_no)?]) }
                }); Ok(())
            }
            "proj" => {
                let [tn, ix, se] = parse_u64_fields(c, 1, ["typeName", "idx", "struct"])?;
                let (Some(tn_id), Some(pidx), Some(sid)) = (tn, ix, se) else { return Err(optb_parse_err(format!("malformed `ie.proj` at line {line_no}"))); };
                let type_name = resolve_export_name(names, tn_id, "proj.typeName", line_no)?;
                let mut h = blake3::Hasher::new(); h.update(b"noble-pcc-optb-expr/v2\0proj:"); names.hash_into(type_name, &mut h);
                h.update(&pidx.to_le_bytes()); h.update(&lookup_expr_digest_acyclic(exprs, ie_id.unwrap_or(0), sid, line_no)?);
                ie_rec = Some(ExprRecord { expr: ExportExpr::Proj { type_name, idx: pidx, struct_expr: sid }, digest: *h.finalize().as_bytes() }); Ok(())
            }
            "natVal" | "strVal" => {
                let (s, is_nat) = (c.parse_string_cow()?.into_owned(), key == "natVal");
                let digest = hash_tagged_digests(if is_nat { b"noble-pcc-optb-expr/v2\0nat:" } else { b"noble-pcc-optb-expr/v2\0str:" }, &[&(s.len() as u64).to_le_bytes(), s.as_bytes()]);
                if is_nat { req_optb!(is_canonical_decimal_nat(&s), E_NOSTD_OPTB_INVALID_NAT_LIT, format!("invalid natVal `{s}`")); }
                ie_rec = Some(ExprRecord { expr: ExportExpr::Lit(if is_nat { ExportLit::NatVal(s) } else { ExportLit::StrVal(s) }), digest }); Ok(())
            }
            "mdata" => {
                let [inner] = parse_u64_fields(c, 1, ["expr"])?;
                let eid = req_field(inner, "malformed `ie.mdata`", line_no)?;
                ie_rec = Some(ExprRecord { expr: ExportExpr::MData { inner: eid }, digest: lookup_expr_digest_acyclic(exprs, ie_id.unwrap_or(0), eid, line_no)? }); Ok(())
            }
            "inductive" => {
                decl_matched = true;
                let (mut is_block, mut block_types, mut block_members, mut f) = (false, Vec::new(), Vec::new(), ParsedDeclFields::new());
                c.parse_object(1, |ic, ik| match ik {
                    "types" | "recs" => {
                        is_block = true;
                        let dk = if ik == "types" { ExportDeclKind::Ind } else { ExportDeclKind::Rec };
                        ic.parse_array(2, |ac, _| { let (nm, d) = parse_decl_record(ac, dk, names, false, 3)?; insert_unique_decl(decls, decl_order, names, nm, d)?; if ik == "types" { block_types.push(nm); } block_members.push(nm); Ok(()) }).map(|_| ())
                    }
                    "ctors" => ic.parse_array(2, |ac, _| {
                        ac.skip_ws();
                        if ac.peek() != Some(b'{') { f.ctor_ids.push(ac.parse_u64()?); return Ok(()); }
                        is_block = true;
                        let (nm, d) = parse_decl_record(ac, ExportDeclKind::Ctor, names, false, 3)?;
                        insert_unique_decl(decls, decl_order, names, nm, d)?; block_members.push(nm); Ok(())
                    }).map(|_| ()),
                    _ => f.parse_field(ic, ik, names, 1, line_no),
                })?;
                if is_block {
                    check_export_dag_decl_kind_and_binding(ExportDeclKind::Ind.tag(), f.is_unsafe, false, false, 0, false).map_err(|_| optb_parse_err(format!("unsafe `ind` at line {line_no}")))?;
                    validate_ind_block(decls, names, &block_types, &block_members, line_no)?;
                    for ty_name in block_types { inductive_siblings.insert(ty_name, block_members.clone()); }
                } else {
                    let (nm, d) = f.finish(ExportDeclKind::Ind, names, false, line_no)?;
                    insert_unique_decl(decls, decl_order, names, nm, d)?;
                }
                *top_level_decl_count = top_level_decl_count.saturating_add(1); Ok(())
            }
            "axiom" | "thm" | "def" | "opaque" | "quot" | "ctor" | "rec" => {
                decl_matched = true;
                let (dkind, has_val) = match key {
                    "axiom" => (ExportDeclKind::Axiom, false), "thm" => (ExportDeclKind::Thm, true), "def" => (ExportDeclKind::Def, true),
                    "opaque" => (ExportDeclKind::Opaque, true), "quot" => (ExportDeclKind::Quot, false), "ctor" => (ExportDeclKind::Ctor, false), _ => (ExportDeclKind::Rec, false),
                };
                let (nm, decl) = parse_decl_record(c, dkind, names, has_val, 1)?;
                if dkind == ExportDeclKind::Axiom { axioms.insert(nm); }
                insert_unique_decl(decls, decl_order, names, nm, decl)?;
                *top_level_decl_count = top_level_decl_count.saturating_add(1); Ok(())
            }
            _ => Err(optb_parse_err(format!("unrecognized key `{key}` at line {line_no}"))),
        })?;
        cur.expect_eof()?;

        match (has_meta || decl_matched, in_id, il_id, ie_id) {
            (true, None, None, None) => req_optb!(top_keys == 1, E_NOSTD_OPTB_PARSE_INVALID, format!("record at line {line_no} must have 1 key")),
            (false, Some(idx), None, None) => { req_optb!(top_keys == 2, E_NOSTD_OPTB_PARSE_INVALID, "in must have 2 keys"); names.bind_export_id(idx, req_field(in_name, "malformed in", line_no)?, line_no)?; }
            (false, None, Some(idx), None) => req_optb!(top_keys == 2 && levels.insert(idx, req_field(il_val, "malformed il", line_no)?).is_none(), E_NOSTD_OPTB_PARSE_INVALID, format!("invalid/duplicate il {idx}")),
            (false, None, None, Some(idx)) => req_optb!(top_keys == 2 && exprs.insert(idx, req_field(ie_rec, "malformed ie", line_no)?).is_none(), E_NOSTD_OPTB_PARSE_INVALID, format!("invalid/duplicate ie {idx}")),
            _ => return Err(optb_parse_err(format!("unrecognized NDJSON record at line {line_no}"))),
        }
        Ok(true)
    }

    pub fn names(&self) -> &ExportNameArena { &self.names }
    pub fn get_level(&self, id: u64) -> Option<ExportLevel> { self.levels.get(&id).map(|r| r.level) }
    pub fn level_nat_val(&self, id: u64) -> Option<u64> { self.levels.get(&id).and_then(|l| (l.nat_val != u32::MAX).then_some(l.nat_val as u64)) }
    pub fn get_expr(&self, id: u64) -> Option<&ExportExpr> { self.exprs.get(&id).map(|r| &r.expr) }
    pub fn strip_mdata_id(&self, id: u64) -> Result<u64, OptionBNoStdError> { Ok(strip_mdata_in_env(self, id)) }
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
    pub fn expr_merkle_digest(&self, id: u64) -> Result<[u8; 32], OptionBNoStdError> { self.exprs.get(&id).map(|r| r.digest).ok_or_else(|| optb_parse_err(format!("dangling expr id {id}"))) }
    pub fn expr_references_const(&self, root_id: u64, target_const: &str) -> Result<bool, OptionBNoStdError> {
        let mut deps = BTreeSet::new(); self.collect_expr_deps(root_id, &mut deps)?;
        Ok(self.names.lookup_dotted(target_const).is_some_and(|cid| deps.contains(&cid)))
    }
    pub fn decode_bytes_def_with_base(&self, def_name: &str, layout: ByteListLayout, authorized_base: &BTreeSet<u32>) -> Result<Vec<u8>, OptionBNoStdError> {
        let decl = self.get_decl_by_str(def_name).filter(|d| d.kind == ExportDeclKind::Def).ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, format!("missing byte-list def `{def_name}`")))?;
        req_optb!(decl.level_params.is_empty(), E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "byte-list def must be monomorphic");
        self.verify_list_type_term(&(decl.type_expr, None), layout, authorized_base)?;
        self.decode_bytes_expr(decl.value_expr.ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "byte-list def has no value"))?, layout, authorized_base)
    }
    pub fn collect_expr_deps_public(&self, root_expr_id: u64, out: &mut BTreeSet<u32>) -> Result<(), OptionBNoStdError> { self.collect_expr_deps(root_expr_id, out) }
    pub fn verify_exact_ast_public(&self, expr_id: u64, expected: &OptionBNoStdExprAst, err_code: &'static str) -> Result<(), OptionBNoStdError> { verify_exact_ast_in_env(self, expr_id, expected, err_code, 0) }
    pub fn decode_bytes_expr_public(&self, root_id: u64, layout: ByteListLayout, authorized_base: &BTreeSet<u32>) -> Result<Vec<u8>, OptionBNoStdError> { self.decode_bytes_expr(root_id, layout, authorized_base) }
    pub fn require_authorized_prelude_public(&self, nm: u32, authorized_base: &BTreeSet<u32>, role: &str) -> Result<(), OptionBNoStdError> { self.require_authorized_prelude(nm, authorized_base, role) }
    pub fn compute_transitive_decl_digest_with_detail(&self, name: u32, ctx: &mut ExportDeclDigestCtx, decl_depth: usize) -> Result<([u8; 32], bool), OptionBNoStdError> {
        self.compute_transitive_decl_digest_mode(name, ctx, decl_depth, true)
    }
    pub(crate) fn collect_expr_deps(&self, root_id: u64, deps: &mut BTreeSet<u32>) -> Result<(), OptionBNoStdError> { collect_expr_deps_in_env(self, root_id, false, deps) }
    pub fn compute_transitive_decl_digest(&self, decl_name: &str) -> Result<[u8; 32], OptionBNoStdError> {
        let key = self.names.lookup_dotted(decl_name).ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("decl `{decl_name}` absent")))?;
        Ok(self.compute_transitive_decl_digest_mode(key, &mut DeclDigestCtx::new(), 0, false)?.0)
    }
    fn hash_name_list(&self, ids: &[u32], hasher: &mut blake3::Hasher) {
        hasher.update(&(ids.len() as u64).to_le_bytes());
        ids.iter().for_each(|&id| self.names.hash_into(id, hasher));
    }
    fn maybe_collect_deps(&self, id: u64, deps: &mut Option<&mut BTreeSet<u32>>) -> Result<(), OptionBNoStdError> {
        if let Some(d) = deps.as_deref_mut() { self.collect_expr_deps(id, d)?; }
        Ok(())
    }
    fn hash_decl_header_into(&self, domain: &str, decl_id: u32, decl: &ExportDecl, hasher: &mut blake3::Hasher, mut deps: Option<&mut BTreeSet<u32>>) -> Result<(), OptionBNoStdError> {
        let ExportDecl { name: _, kind, ref level_params, type_expr, value_expr, detail: _ } = *decl;
        for b in [domain.as_bytes(), &[0u8], kind.as_str().as_bytes(), &[0u8]] { hasher.update(b); }
        self.names.hash_into(decl_id, hasher);
        self.hash_name_list(level_params, hasher);
        hasher.update(&self.expr_merkle_digest(type_expr)?);
        self.maybe_collect_deps(type_expr, &mut deps)?;
        match value_expr {
            Some(v) => { hasher.update(&[1u8]); hasher.update(&self.expr_merkle_digest(v)?); self.maybe_collect_deps(v, &mut deps)?; }
            None => { hasher.update(&[0u8]); }
        }
        Ok(())
    }
    fn hash_decl_detail_into(&self, detail: &ExportDeclDetail, hasher: &mut blake3::Hasher, mut deps: Option<&mut BTreeSet<u32>>) -> Result<(), OptionBNoStdError> {
        match detail {
            ExportDeclDetail::Axiom | ExportDeclDetail::Thm | ExportDeclDetail::Opaque => { hasher.update(b"detail:none\0"); }
            ExportDeclDetail::Def { hints } => {
                let tag: &[u8] = match hints { ReducibilityHint::Opaque => b"detail:def\0opaque\0", ReducibilityHint::Abbrev => b"detail:def\0abbrev\0", ReducibilityHint::Regular(_) => b"detail:def\0regular\0" };
                hasher.update(tag);
                if let ReducibilityHint::Regular(h) = hints { hasher.update(&h.to_le_bytes()); }
            }
            ExportDeclDetail::Quot { quot_kind } => {
                hasher.update(match quot_kind { QuotKind::Type => b"detail:quot\0type\0", QuotKind::Ctor => b"detail:quot\0ctor\0", QuotKind::Lift => b"detail:quot\0lift\0", QuotKind::Ind => b"detail:quot\0ind\0" });
            }
            ExportDeclDetail::Ind { num_params, num_indices, all, ctors, is_rec, is_reflexive, num_nested } => {
                hasher.update(b"detail:ind\0"); hasher.update(&num_params.to_le_bytes()); hasher.update(&num_indices.to_le_bytes());
                hasher.update(&[u8::from(*is_rec), u8::from(*is_reflexive)]); hasher.update(&num_nested.to_le_bytes());
                self.hash_name_list(all, hasher); self.hash_name_list(ctors, hasher);
            }
            ExportDeclDetail::Ctor { induct, cidx, num_params, num_fields } => {
                hasher.update(b"detail:ctor\0"); self.names.hash_into(*induct, hasher);
                for v in [*cidx, *num_params, *num_fields] { hasher.update(&v.to_le_bytes()); }
            }
            ExportDeclDetail::Rec { all, num_params, num_indices, num_motives, num_minors, rules, k } => {
                hasher.update(b"detail:rec\0");
                for v in [*num_params, *num_indices, *num_motives, *num_minors] { hasher.update(&v.to_le_bytes()); }
                hasher.update(&[u8::from(*k)]); self.hash_name_list(all, hasher); hasher.update(&(rules.len() as u64).to_le_bytes());
                for &ExportRecRule { ctor, nfields, rhs } in rules {
                    self.names.hash_into(ctor, hasher); hasher.update(&nfields.to_le_bytes()); hasher.update(&self.expr_merkle_digest(rhs)?);
                    self.maybe_collect_deps(rhs, &mut deps)?;
                }
            }
        }
        Ok(())
    }
    fn get_decl_for_digest(&self, id: u32) -> Result<&ExportDecl, OptionBNoStdError> {
        self.decls.get(&id).ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("decl `{}` absent", self.names.display(id))))
    }
    pub(crate) fn compute_nested_detail_digest(&self, decl_id: u32) -> Result<[u8; 32], OptionBNoStdError> {
        let decl = self.get_decl_for_digest(decl_id)?;
        req_optb!(matches!(decl.kind, ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec), E_NOSTD_OPTB_PARSE_INVALID, "nested detail requires Ind/Ctor/Rec");
        let mut h = blake3::Hasher::new();
        self.hash_decl_header_into(PINNED_NESTED_DETAIL_DOMAIN, decl_id, decl, &mut h, None)?;
        self.hash_decl_detail_into(&decl.detail, &mut h, None)?;
        Ok(*h.finalize().as_bytes())
    }
    pub(crate) fn is_pinned_lean435_nested_decl(&self, decl_id: u32) -> bool {
        let Some(&(_, m_hex, d_hex)) = PINNED_LEAN435_NESTED_INDUCTIVE_DECLS.iter().find(|&&(n, _, _)| self.names.matches_dotted_str(decl_id, n)) else { return false };
        let (Ok(em), Ok(ed)) = (decode_hex32_strict(m_hex), decode_hex32_strict(d_hex)) else { return false };
        self.compute_transitive_decl_digest_mode(decl_id, &mut DeclDigestCtx::new(), 0, false).is_ok_and(|(a, _)| a == em)
            && self.compute_nested_detail_digest(decl_id).is_ok_and(|a| a == ed)
    }
    fn compute_transitive_decl_digest_mode(&self, name: u32, ctx: &mut DeclDigestCtx, decl_depth: usize, include_detail: bool) -> Result<([u8; 32], bool), OptionBNoStdError> {
        req_optb!(decl_depth <= MAX_NOSTD_EXPR_DEPTH, E_NOSTD_OPTB_PARSE_INVALID, "decl depth exceeded");
        if ctx.visiting.contains(&name) {
            let mut cyc = blake3::Hasher::new(); cyc.update(b"noble-pcc-optb-cycle/v1\0"); self.names.hash_into(name, &mut cyc);
            return Ok((*cyc.finalize().as_bytes(), true));
        }
        if let Some(&cached) = ctx.decl_memo.get(&name) { ctx.authorized.insert(name); return Ok((cached, false)); }
        let decl = self.get_decl_for_digest(name)?;
        ctx.visiting.insert(name); ctx.authorized.insert(name);
        let (mut hasher, mut deps) = (blake3::Hasher::new(), BTreeSet::new());
        self.hash_decl_header_into(OPTB_BASE_DECL_DIGEST_DOMAIN, name, decl, &mut hasher, Some(&mut deps))?;
        if include_detail { self.hash_decl_detail_into(&decl.detail, &mut hasher, Some(&mut deps))?; }
        if let Some(siblings) = self.inductive_siblings.get(&name) {
            for &sib in siblings {
                ctx.authorized.insert(sib);
                if sib == name { continue; }
                if let Some(sd) = self.decls.get(&sib) {
                    let ExportDecl { name: _, kind: sk, level_params: ref slps, type_expr: sty, value_expr: _, detail: ref sdet } = *sd;
                    hasher.update(b"ind-sib:"); hasher.update(sk.as_str().as_bytes()); hasher.update(&[0u8]);
                    self.names.hash_into(sib, &mut hasher); self.hash_name_list(slps, &mut hasher);
                    hasher.update(&self.expr_merkle_digest(sty)?); self.collect_expr_deps(sty, &mut deps)?;
                    if include_detail { self.hash_decl_detail_into(sdet, &mut hasher, Some(&mut deps))?; }
                }
            }
            for &sib in siblings { deps.remove(&sib); }
        }
        if include_detail { deps.remove(&name); }
        let mut ordered: Vec<u32> = deps.into_iter().collect();
        ordered.sort_by(|&a, &b| self.names.cmp_names(a, b));
        let mut hit_cycle = false;
        hasher.update(&(ordered.len() as u64).to_le_bytes());
        for dep in ordered {
            if self.decls.contains_key(&dep) {
                let (dd, dc) = self.compute_transitive_decl_digest_mode(dep, ctx, decl_depth.saturating_add(1), include_detail)?;
                hit_cycle |= dc; hasher.update(b"dep:"); self.names.hash_into(dep, &mut hasher); hasher.update(&dd);
            } else { hasher.update(b"ext:"); self.names.hash_into(dep, &mut hasher); }
        }
        ctx.visiting.remove(&name);
        let digest = *hasher.finalize().as_bytes();
        if !hit_cycle { ctx.decl_memo.insert(name, digest); }
        Ok((digest, hit_cycle))
    }

    fn resolve_lexical(&self, mut id: u64, mut env: Option<Rc<ByteEvalEnv>>) -> Result<ByteEvalTerm, OptionBNoStdError> {
        for _ in 0..=MAX_NOSTD_EXPR_DEPTH {
            id = strip_mdata_in_env(self, id);
            let Some(rec) = self.exprs.get(&id) else { return Ok((id, env)); };
            match &rec.expr {
                ExportExpr::BVar(idx) => {
                    let mut steps = usize::try_from(*idx).map_err(|_| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "BVar overflow"))?;
                    let mut cur = env.as_ref();
                    while steps > 0 { cur = cur.and_then(|n| n.parent.as_ref()); steps = steps.saturating_sub(1); }
                    let node = cur.ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "unbound BVar"))?;
                    id = node.val_id; env = node.val_env.clone();
                }
                ExportExpr::LetE { decl_name: _, ty: _, val, body, nondep: _ } => { env = Some(Rc::new(ByteEvalEnv { val_id: *val, val_env: env.clone(), parent: env })); id = *body; }
                _ => return Ok((id, env)),
            }
        }
        art_err("lexical depth exceeded")
    }
    fn collect_app_spine(&self, mut id: u64, mut env: Option<Rc<ByteEvalEnv>>) -> Result<(u64, Vec<ByteEvalTerm>), OptionBNoStdError> {
        let mut args = Vec::with_capacity(8);
        for _ in 0..=MAX_NOSTD_EXPR_DEPTH {
            (id, env) = self.resolve_lexical(id, env)?;
            if let Some(ExprRecord { expr: ExportExpr::App { fn_expr, arg_expr }, digest: _ }) = self.exprs.get(&id) { args.push((*arg_expr, env.clone())); id = *fn_expr; }
            else { args.reverse(); return Ok((id, args)); }
        }
        art_err("App spine depth exceeded")
    }
    fn require_authorized_prelude(&self, nm: u32, authorized_base: &BTreeSet<u32>, ctx: &str) -> Result<(), OptionBNoStdError> {
        req_optb!(authorized_base.contains(&nm), E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("unpinned prelude `{}` in {ctx}", self.names.display(nm)));
        Ok(())
    }
    fn const_name_at(&self, id: u64) -> Option<u32> { match self.exprs.get(&id) { Some(ExprRecord { expr: ExportExpr::Const { name, us: _ }, digest: _ }) => Some(*name), _ => None } }
    fn expect_const_app(&self, term: &ByteEvalTerm, expected: &str, arity: usize, authorized_base: &BTreeSet<u32>, role: &str) -> Result<Vec<ByteEvalTerm>, OptionBNoStdError> {
        let (head, args) = self.collect_app_spine(term.0, term.1.clone())?;
        let nm = self.const_name_at(head).ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, format!("expected `{expected}` in {role}")))?;
        req_optb!(self.names.matches_dotted_str(nm, expected) && args.len() == arity, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, format!("expected `{expected}` (arity {arity})"));
        self.require_authorized_prelude(nm, authorized_base, role)?;
        Ok(args)
    }
    fn monomorphic_def_value(&self, nm: u32) -> Option<u64> {
        self.decls.get(&nm).filter(|d| d.kind == ExportDeclKind::Def && d.level_params.is_empty()).and_then(|d| d.value_expr)
    }
    fn verify_elem_type_term(&self, term: &ByteEvalTerm, layout: ByteListLayout, authorized_base: &BTreeSet<u32>) -> Result<(), OptionBNoStdError> {
        match layout {
            ByteListLayout::FlatU8 => self.expect_const_app(term, "UInt8", 0, authorized_base, "elem type").map(|_| ()),
            ByteListLayout::ChunkedListU8 => self.verify_list_type_term(term, ByteListLayout::FlatU8, authorized_base),
        }
    }
    fn verify_list_type_term(&self, term: &ByteEvalTerm, layout: ByteListLayout, authorized_base: &BTreeSet<u32>) -> Result<(), OptionBNoStdError> {
        let args = self.expect_const_app(term, "List", 1, authorized_base, "list type")?;
        self.verify_elem_type_term(&args[0], layout, authorized_base)
    }
    fn decode_exact_nat_lit(&self, term: &ByteEvalTerm, authorized_base: &BTreeSet<u32>) -> Result<String, OptionBNoStdError> {
        let (nid, _) = self.resolve_lexical(term.0, term.1.clone())?;
        match self.exprs.get(&nid) {
            Some(ExprRecord { expr: ExportExpr::Lit(ExportLit::NatVal(s)), digest: _ }) => Ok(s.clone()),
            Some(ExprRecord { expr: ExportExpr::Const { name, us: _ }, digest: _ }) if self.names.matches_dotted_str(*name, "Nat.zero") => { self.require_authorized_prelude(*name, authorized_base, "Nat.zero")?; Ok("0".to_string()) }
            _ => art_err("expected Nat literal"),
        }
    }
    fn verify_bitvec_width_8(&self, term: &ByteEvalTerm, authorized_base: &BTreeSet<u32>) -> Result<(), OptionBNoStdError> {
        let (head, args) = self.collect_app_spine(term.0, term.1.clone())?;
        if args.is_empty() {
            req_optb!(matches!(self.exprs.get(&head), Some(ExprRecord { expr: ExportExpr::Lit(ExportLit::NatVal(s)), digest: _ }) if s == "8"), E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "BitVec width != 8");
            return Ok(());
        }
        let oa = self.expect_const_app(term, "OfNat.ofNat", 3, authorized_base, "BitVec width")?;
        let _ = self.expect_const_app(&oa[0], "Nat", 0, authorized_base, "Nat")?;
        let ia = self.expect_const_app(&oa[2], "instOfNatNat", 1, authorized_base, "instOfNatNat")?;
        req_optb!(self.decode_exact_nat_lit(&oa[1], authorized_base)? == "8" && self.decode_exact_nat_lit(&ia[0], authorized_base)? == "8", E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "BitVec width != 8");
        Ok(())
    }
    fn decode_u8_expr(&self, expr_id: u64, init_env: Option<Rc<ByteEvalEnv>>, authorized_base: &BTreeSet<u32>) -> Result<u8, OptionBNoStdError> {
        let mut cur = (expr_id, init_env);
        for _ in 0..16 {
            cur = self.resolve_lexical(cur.0, cur.1)?;
            if let Some(ExprRecord { expr: ExportExpr::Lit(ExportLit::NatVal(s)), digest: _ }) = self.exprs.get(&cur.0) {
                return s.parse::<u8>().map_err(|_| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "byte literal out of u8 range"));
            }
            let (head, args) = self.collect_app_spine(cur.0, cur.1)?;
            let Some(nm) = self.const_name_at(head) else { break };
            if self.names.matches_dotted_str(nm, "OfNat.ofNat") && args.len() == 3 {
                self.require_authorized_prelude(nm, authorized_base, "OfNat.ofNat")?;
                let (th, targs) = self.collect_app_spine(args[0].0, args[0].1.clone())?;
                let ty_nm = (targs.is_empty()).then(|| self.const_name_at(th)).flatten().ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "bad OfNat target"))?;
                let exp_inst = if self.names.matches_dotted_str(ty_nm, "UInt8") { "UInt8.instOfNat" } else if self.names.matches_dotted_str(ty_nm, "Nat") { "instOfNatNat" } else { return art_err("unsupported OfNat target"); };
                self.require_authorized_prelude(ty_nm, authorized_base, "OfNat target")?;
                let lit_str = self.decode_exact_nat_lit(&args[1], authorized_base)?;
                let ia = self.expect_const_app(&args[2], exp_inst, 1, authorized_base, "OfNat instance")?;
                req_optb!(self.decode_exact_nat_lit(&ia[0], authorized_base)? == lit_str, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "OfNat literal mismatch");
                cur = args[1].clone(); continue;
            }
            if args.len() == 1 && ["UInt8.ofNat", "UInt8.mk", "UInt8.ofBitVec"].iter().any(|&c| self.names.matches_dotted_str(nm, c)) {
                self.require_authorized_prelude(nm, authorized_base, "UInt8 ctor")?; cur = args[0].clone(); continue;
            }
            if self.names.matches_dotted_str(nm, "BitVec.ofNat") && args.len() == 2 {
                self.require_authorized_prelude(nm, authorized_base, "BitVec.ofNat")?; self.verify_bitvec_width_8(&args[0], authorized_base)?; cur = args[1].clone(); continue;
            }
            if self.names.matches_dotted_str(nm, "Nat.zero") && args.is_empty() { self.require_authorized_prelude(nm, authorized_base, "Nat.zero")?; return Ok(0); }
            if args.is_empty() { if let Some(v) = self.monomorphic_def_value(nm) { cur = (v, None); continue; } }
            break;
        }
        art_err("unable to decode UInt8 literal")
    }
    fn check_list_head(&self, nm: u32, elem: &ByteEvalTerm, layout: ByteListLayout, auth: &BTreeSet<u32>, lbl: &str) -> Result<(), OptionBNoStdError> {
        self.require_authorized_prelude(nm, auth, lbl)?; self.verify_elem_type_term(elem, layout, auth)
    }
    fn decode_bytes_expr(&self, root_id: u64, layout: ByteListLayout, authorized_base: &BTreeSet<u32>) -> Result<Vec<u8>, OptionBNoStdError> {
        let (mut out, mut stack, mut steps) = (Vec::new(), vec![(root_id, None, layout)], 0usize);
        while let Some((raw_id, raw_env, cur_layout)) = stack.pop() {
            steps = steps.saturating_add(1);
            req_optb!(steps <= 4_000_000, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "byte list step limit");
            let (head, args) = self.collect_app_spine(raw_id, raw_env)?;
            let nm = self.const_name_at(head).ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "non-const head in byte list"))?;
            let disp = self.names.display(nm);
            match (disp.as_str(), args.len(), cur_layout) {
                ("List.nil", 1, _) => self.check_list_head(nm, &args[0], cur_layout, authorized_base, "List.nil")?,
                ("List.cons", 3, _) => {
                    self.check_list_head(nm, &args[0], cur_layout, authorized_base, "List.cons")?;
                    stack.push((args[2].0, args[2].1.clone(), cur_layout));
                    match cur_layout {
                        ByteListLayout::ChunkedListU8 => stack.push((args[1].0, args[1].1.clone(), ByteListLayout::FlatU8)),
                        ByteListLayout::FlatU8 => { req_optb!(out.len() < MAX_NOSTD_DECODED_ARTIFACT_BYTES, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "1 MiB cap"); out.push(self.decode_u8_expr(args[1].0, args[1].1.clone(), authorized_base)?); }
                    }
                }
                ("List.flatten", 2, ByteListLayout::FlatU8) => {
                    self.check_list_head(nm, &args[0], ByteListLayout::FlatU8, authorized_base, "List.flatten")?;
                    stack.push((args[1].0, args[1].1.clone(), ByteListLayout::ChunkedListU8));
                }
                ("List.append", 3, _) => {
                    self.check_list_head(nm, &args[0], cur_layout, authorized_base, "List.append")?;
                    stack.push((args[2].0, args[2].1.clone(), cur_layout)); stack.push((args[1].0, args[1].1.clone(), cur_layout));
                }
                ("HAppend.hAppend", 6, _) => {
                    self.require_authorized_prelude(nm, authorized_base, "HAppend.hAppend")?;
                    for a in &args[0..3] { self.verify_list_type_term(a, cur_layout, authorized_base)?; }
                    let ia = self.expect_const_app(&args[3], "instHAppendOfAppend", 2, authorized_base, "instHAppendOfAppend")?;
                    self.verify_list_type_term(&ia[0], cur_layout, authorized_base)?;
                    let la = self.expect_const_app(&ia[1], "List.instAppend", 1, authorized_base, "List.instAppend")?;
                    self.verify_elem_type_term(&la[0], cur_layout, authorized_base)?;
                    stack.push((args[5].0, args[5].1.clone(), cur_layout)); stack.push((args[4].0, args[4].1.clone(), cur_layout));
                }
                (_, 0, _) => match self.monomorphic_def_value(nm) {
                    Some(v) => stack.push((v, None, cur_layout)),
                    None => return art_err(format!("unsupported ctor `{disp}` in byte list")),
                },
                _ => return art_err(format!("unsupported ctor `{disp}` in byte list")),
            }
        }
        Ok(out)
    }
    fn collect_nonbase_const_refs(&self, root_expr_id: u64, authorized_base: &BTreeSet<u32>) -> Result<BTreeSet<u32>, OptionBNoStdError> {
        let mut deps = BTreeSet::new(); self.collect_expr_deps(root_expr_id, &mut deps)?;
        Ok(deps.into_iter().filter(|d| !authorized_base.contains(d)).collect())
    }
}

// ============================================================================
// 4. Consumer-Owned #![no_std] Option B Binding & C1 Audit
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBNoStdLevelAst { Zero, Succ(Box<OptionBNoStdLevelAst>), Max(Box<OptionBNoStdLevelAst>, Box<OptionBNoStdLevelAst>), IMax(Box<OptionBNoStdLevelAst>, Box<OptionBNoStdLevelAst>), Param(String) }
impl OptionBNoStdLevelAst {
    pub fn from_nat(n: u64) -> Self { (0..n).fold(Self::Zero, |c, _| Self::Succ(Box::new(c))) }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBNoStdExprAst {
    BVar(u64), Sort(u64), Const(String), ConstLevels(String, Vec<OptionBNoStdLevelAst>),
    App(Box<OptionBNoStdExprAst>, Box<OptionBNoStdExprAst>),
    Lam { ty: Box<OptionBNoStdExprAst>, body: Box<OptionBNoStdExprAst> },
    ForallE { ty: Box<OptionBNoStdExprAst>, body: Box<OptionBNoStdExprAst> },
    LetE { ty: Box<OptionBNoStdExprAst>, val: Box<OptionBNoStdExprAst>, body: Box<OptionBNoStdExprAst> },
    Proj { type_name: String, idx: u64, struct_expr: Box<OptionBNoStdExprAst> }, NatVal(String), StrVal(String),
}
impl OptionBNoStdExprAst {
    pub fn const_levels(name: impl Into<String>, levels: Vec<OptionBNoStdLevelAst>) -> Self { Self::ConstLevels(name.into(), levels) }
    pub fn app(func: Self, arg: Self) -> Self { let (f, a) = (Box::new(func), Box::new(arg)); Self::App(f, a) }
    pub fn app_chain(head: Self, args: Vec<Self>) -> Self { let mut cur = head; for arg in args { cur = Self::app(cur, arg); } cur }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteListLayout { FlatU8, ChunkedListU8 }
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBNoStdExpectedDefValue { ExactDefValueAst(OptionBNoStdExprAst), ByteListMatchingBlake3 { layout: ByteListLayout, expected_blake3: [u8; 32], expected_len: usize } }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBNoStdExpectedDef { pub name: String, pub expected: OptionBNoStdExpectedDefValue }
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NoStdOptionBBinding {
    pub theorem_name: String, pub expected_statement: OptionBNoStdExprAst, pub expected_defs: Vec<OptionBNoStdExpectedDef>,
    pub pinned_base_decls: BTreeMap<String, [u8; 32]>, pub protected_namespaces: Vec<String>, pub max_export_bytes: usize,
}

/// Sealed `#![no_std]` Option B C1 audit report minted ONLY by [`audit_option_b_export_nostd`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OptionBNoStdAuditReport {
    export_blake3: [u8; 32], format_version: String, theorem_name: String, theorem_type_blake3: [u8; 32],
    decl_count: usize, top_level_decl_count: usize, axioms: Vec<String>, verified_base_decls: usize, value_bound_defs: usize,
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
pub struct AxiomPinnedExportDag { dag: ExportDag, verified_axioms: Vec<String>, verified_witnesses: Vec<VerifiedPinnedAxiom> }
impl AxiomPinnedExportDag {
    pub fn parse_and_pin_axioms(raw_ndjson: &[u8], max_bytes: usize) -> Result<Self, OptionBNoStdError> {
        let (dag, mut ctx, mut mask, mut witnesses) = (ExportDag::parse_ndjson(raw_ndjson, max_bytes)?, DeclDigestCtx::new(), 0u8, Vec::new());
        for &ax in &dag.axioms {
            let ax_name = dag.names.display(ax);
            let pinned_opt = NOSTD_PINNED_PERMITTED_AXIOM_PINS.iter().find(|&&(a, _)| dag.names.matches_dotted_str(ax, a));
            let (actual, bit_opt) = match pinned_opt {
                Some(&(_, hex)) => { let pin = decode_hex32_strict(hex)?; let (a, _) = dag.compute_transitive_decl_digest_mode(ax, &mut ctx, 0, false)?; (a, check_export_dag_axiom_whitelist_complete(ax_name.as_bytes(), &a, &pin).ok()) }
                None => ([0u8; 32], None),
            };
            let w = VerifiedPinnedAxiom::verify(ax_name, actual, pinned_opt.is_some(), bit_opt.is_some()).map_err(|err| match err {
                ExportDagParseCoreError::InvalidRecordEnvelope => OptionBNoStdError::new(E_NOSTD_OPTB_FORBIDDEN_AXIOM, format!("forbidden axiom `{}`", dag.names.display(ax))),
                _ => OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("forged axiom `{}` digest `{}`", dag.names.display(ax), encode_hex32(&actual))),
            })?;
            if let Some(bit) = bit_opt { mask |= bit; }
            witnesses.push(w);
        }
        let verified_axioms = NOSTD_PERMITTED_AXIOMS.iter().enumerate().filter(|&(i, _)| (mask & (1u8 << i)) != 0).map(|(_, a)| (*a).to_string()).collect();
        Ok(Self { dag, verified_axioms, verified_witnesses: witnesses })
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
    fn lookup_dotted_view(&self, dotted: &str) -> Option<u32>;
    fn level_matches_nat_view(&self, mut id: u64, mut rem: u64) -> bool {
        if rem > MAX_NOSTD_EXPR_DEPTH as u64 { return false; }
        while rem > 0 {
            let Some(ExportLevel::Succ(inner)) = self.get_level_view(id) else { return false; };
            rem = rem.saturating_sub(1); id = inner;
        }
        self.get_level_view(id) == Some(ExportLevel::Zero)
    }
}
impl AstEnvView for ExportDag {
    fn get_level_view(&self, id: u64) -> Option<ExportLevel> { self.get_level(id) }
    fn get_expr_view(&self, id: u64) -> Option<&ExportExpr> { self.get_expr(id) }
    fn name_matches_dotted(&self, name: u32, expected: &str) -> bool { self.names.matches_dotted_str(name, expected) }
    fn lookup_dotted_view(&self, dotted: &str) -> Option<u32> { self.names.lookup_dotted(dotted) }
    fn level_matches_nat_view(&self, id: u64, expected: u64) -> bool { self.level_nat_val(id) == Some(expected) }
}

fn strip_mdata_in_env<E: AstEnvView + ?Sized>(env: &E, mut id: u64) -> u64 {
    let mut n = 0usize;
    while n < 64 {
        let Some(ExportExpr::MData { inner }) = env.get_expr_view(id) else { break };
        id = *inner; n = n.saturating_add(1);
    }
    id
}

pub(crate) fn collect_expr_deps_in_env<E: AstEnvView + ?Sized>(env: &E, root_id: u64, include_lit_types: bool, deps: &mut BTreeSet<u32>) -> Result<(), OptionBNoStdError> {
    let (mut stack, mut visited) = (vec![root_id], BTreeSet::new());
    while let Some(raw_id) = stack.pop() {
        let id = strip_mdata_in_env(env, raw_id);
        if !visited.insert(id) { continue; }
        let expr = env.get_expr_view(id).ok_or_else(|| optb_parse_err(format!("dangling expr id 0x{id:x}")))?;
        match expr {
            ExportExpr::Const { name, us: _ } => { deps.insert(*name); }
            ExportExpr::Proj { type_name, idx: _, struct_expr: _ } => { deps.insert(*type_name); }
            ExportExpr::Lit(lit) if include_lit_types => {
                let ty_name = match lit { ExportLit::NatVal(_) => "Nat", ExportLit::StrVal(_) => "String" };
                if let Some(nm) = env.lookup_dotted_view(ty_name) { deps.insert(nm); }
            }
            ExportExpr::BVar(_) | ExportExpr::Sort(_) | ExportExpr::Lit(_) | ExportExpr::App { fn_expr: _, arg_expr: _ }
            | ExportExpr::Lam { binder_name: _, binder_info: _, ty: _, body: _ } | ExportExpr::ForallE { binder_name: _, binder_info: _, ty: _, body: _ }
            | ExportExpr::LetE { decl_name: _, ty: _, val: _, body: _, nondep: _ } | ExportExpr::MData { inner: _ } => {}
        }
        push_export_expr_children(expr, &mut stack);
    }
    Ok(())
}

fn level_matches_ast_in_env<E: AstEnvView + ?Sized>(env: &E, id: u64, expected: &OptionBNoStdLevelAst, depth: usize) -> bool {
    if depth > MAX_NOSTD_EXPR_DEPTH { return false; }
    let nd = depth.saturating_add(1);
    match (env.get_level_view(id), expected) {
        (Some(ExportLevel::Zero), OptionBNoStdLevelAst::Zero) => true,
        (Some(ExportLevel::Succ(a)), OptionBNoStdLevelAst::Succ(e)) => level_matches_ast_in_env(env, a, e, nd),
        (Some(ExportLevel::Max(a1, a2)), OptionBNoStdLevelAst::Max(e1, e2)) | (Some(ExportLevel::IMax(a1, a2)), OptionBNoStdLevelAst::IMax(e1, e2)) => level_matches_ast_in_env(env, a1, e1, nd) && level_matches_ast_in_env(env, a2, e2, nd),
        (Some(ExportLevel::Param(nm)), OptionBNoStdLevelAst::Param(exp)) => env.name_matches_dotted(nm, exp),
        _ => false,
    }
}

pub(crate) fn verify_exact_ast_in_env<E: AstEnvView + ?Sized>(env: &E, expr_id: u64, expected: &OptionBNoStdExprAst, err_code: &'static str, depth: usize) -> Result<(), OptionBNoStdError> {
    req_optb!(depth <= MAX_NOSTD_EXPR_DEPTH, err_code, "AST depth exceeded");
    let expr_id = strip_mdata_in_env(env, expr_id);
    let actual = env.get_expr_view(expr_id).ok_or_else(|| OptionBNoStdError::new(err_code, format!("dangling expr 0x{expr_id:x}")))?;
    let (nd, mut kids) = (depth.saturating_add(1), [None::<(u64, &OptionBNoStdExprAst)>; 3]);
    match (actual, expected) {
        (ExportExpr::BVar(a), OptionBNoStdExprAst::BVar(e)) if a == e => {}
        (ExportExpr::Sort(lid), OptionBNoStdExprAst::Sort(el)) if env.level_matches_nat_view(*lid, *el) => {}
        (ExportExpr::Const { name, us: _ }, OptionBNoStdExprAst::Const(en)) => req_optb!(env.name_matches_dotted(*name, en), err_code, "constant mismatch"),
        (ExportExpr::Const { name, us }, OptionBNoStdExprAst::ConstLevels(en, eus)) => req_optb!(env.name_matches_dotted(*name, en) && us.len() == eus.len() && us.iter().zip(eus.iter()).all(|(&al, el)| level_matches_ast_in_env(env, al, el, 0)), err_code, "const/universe mismatch"),
        (ExportExpr::App { fn_expr: a1, arg_expr: a2 }, OptionBNoStdExprAst::App(e1, e2))
        | (ExportExpr::Lam { binder_name: _, binder_info: _, ty: a1, body: a2 }, OptionBNoStdExprAst::Lam { ty: e1, body: e2 })
        | (ExportExpr::ForallE { binder_name: _, binder_info: _, ty: a1, body: a2 }, OptionBNoStdExprAst::ForallE { ty: e1, body: e2 }) => { kids[0] = Some((*a1, e1)); kids[1] = Some((*a2, e2)); }
        (ExportExpr::LetE { decl_name: _, ty, val, body, nondep: _ }, OptionBNoStdExprAst::LetE { ty: et, val: ev, body: eb }) => { kids = [Some((*ty, et)), Some((*val, ev)), Some((*body, eb))]; }
        (ExportExpr::Proj { type_name, idx, struct_expr }, OptionBNoStdExprAst::Proj { type_name: etn, idx: eidx, struct_expr: es }) => {
            req_optb!(env.name_matches_dotted(*type_name, etn) && idx == eidx, err_code, "proj mismatch");
            kids[0] = Some((*struct_expr, es));
        }
        (ExportExpr::Lit(ExportLit::NatVal(a)), OptionBNoStdExprAst::NatVal(e)) if a == e => {}
        (ExportExpr::Lit(ExportLit::StrVal(a)), OptionBNoStdExprAst::StrVal(e)) if a == e => {}
        _ => return fail(err_code, format!("structural AST mismatch at depth {depth}")),
    }
    for (cid, cexp) in kids.into_iter().flatten() { verify_exact_ast_in_env(env, cid, cexp, err_code, nd)?; }
    Ok(())
}

fn resolve_monomorphic_def<'a>(dag: &'a ExportDag, name: &str, err_code: &'static str) -> Result<(u32, &'a ExportDecl, u64), OptionBNoStdError> {
    let key = dag.names.lookup_dotted(name).ok_or_else(|| OptionBNoStdError::new(err_code, format!("missing def `{name}`")))?;
    let def = dag.decls.get(&key).filter(|d| d.kind == ExportDeclKind::Def).ok_or_else(|| OptionBNoStdError::new(err_code, format!("missing def `{name}`")))?;
    check_export_dag_decl_kind_and_binding(def.kind.tag(), false, true, def.value_expr.is_some(), def.level_params.len(), true).map_err(|_| OptionBNoStdError::new(err_code, "def must be monomorphic"))?;
    Ok((key, def, def.value_expr.ok_or_else(|| OptionBNoStdError::new(err_code, "def has no value"))?))
}

fn check_decl_structural_integrity(dag: &ExportDag, decl: &ExportDecl) -> Result<(), OptionBNoStdError> {
    let ExportDecl { name: dn, kind: _, ref level_params, type_expr: _, value_expr, ref detail } = *decl;
    let lp_count = check_export_dag_level_param_count_and_unique(level_params, MAX_NOSTD_EXPR_DEPTH).map_err(|_| optb_parse_err("bad levelParams"))?;
    match detail {
        ExportDeclDetail::Quot { quot_kind } => check_quot_decl_header_and_arity(quot_kind.tag(), dag.names.matches_dotted_str(dn, quot_kind.expected_name()), lp_count, value_expr.is_some()).map_err(|_| optb_parse_err("forged quot")),
        ExportDeclDetail::Ind { num_params, num_indices: _, all, ctors, is_rec: _, is_reflexive: _, num_nested } => {
            req_optb!(value_expr.is_none() && (*num_nested == 0 || dag.is_pinned_lean435_nested_decl(dn)) && !all.is_empty() && all.contains(&dn), E_NOSTD_OPTB_PARSE_INVALID, "invalid Ind");
            for &sib in all {
                let Some(sd) = dag.decls.get(&sib) else { return Err(optb_parse_err("missing mutual Ind")); };
                let ExportDeclDetail::Ind { num_params: snp, num_indices: _, all: ref sall, ctors: _, is_rec: _, is_reflexive: _, num_nested: sn } = sd.detail else { return Err(optb_parse_err("sibling not Ind")); };
                req_optb!(sd.level_params == *level_params && snp == *num_params && sall == all && sn == *num_nested && (sn == 0 || dag.is_pinned_lean435_nested_decl(sib)), E_NOSTD_OPTB_PARSE_INVALID, "Ind sibling mismatch");
            }
            for (ci, &cn) in ctors.iter().enumerate() {
                let Some(cd) = dag.decls.get(&cn) else { return Err(optb_parse_err("missing ctor")); };
                let ExportDeclDetail::Ctor { induct, cidx, num_params: cnp, num_fields: _ } = cd.detail else { return Err(optb_parse_err("not Ctor")); };
                req_optb!(induct == dn && cidx == ci as u64 && cnp == *num_params && cd.level_params == *level_params, E_NOSTD_OPTB_PARSE_INVALID, "Ind ctor mismatch");
            }
            Ok(())
        }
        ExportDeclDetail::Ctor { induct, cidx, num_params, num_fields: _ } => {
            let Some(id) = dag.decls.get(induct) else { return Err(optb_parse_err("ctor unknown Ind")); };
            let ExportDeclDetail::Ind { num_params: inp, num_indices: _, all: _, ctors: ref ictors, is_rec: _, is_reflexive: _, num_nested: _ } = id.detail else { return Err(optb_parse_err("ctor target not Ind")); };
            let listed = usize::try_from(*cidx).ok().and_then(|i| ictors.get(i)) == Some(&dn);
            req_optb!(value_expr.is_none() && listed && *num_params == inp && *level_params == id.level_params, E_NOSTD_OPTB_PARSE_INVALID, "forged Ctor");
            Ok(())
        }
        ExportDeclDetail::Rec { all, num_params, num_indices: _, num_motives: _, num_minors: _, rules, k: _ } => {
            let Some(&first_id) = all.first() else { return Err(optb_parse_err("rec empty all")); };
            let Some(fi) = dag.decls.get(&first_id) else { return Err(optb_parse_err("rec missing Ind")); };
            let ExportDeclDetail::Ind { num_params: inp, num_indices: _, all: ref iall, ctors: _, is_rec: _, is_reflexive: _, num_nested: inest } = fi.detail else { return Err(optb_parse_err("rec target not Ind")); };
            req_optb!(value_expr.is_none() && *num_params == inp && iall == all && (inest == 0 || (dag.is_pinned_lean435_nested_decl(dn) && dag.is_pinned_lean435_nested_decl(first_id))), E_NOSTD_OPTB_PARSE_INVALID, "rec metadata mismatch");
            for &ExportRecRule { ctor, nfields, rhs: _ } in rules {
                let Some(cd) = dag.decls.get(&ctor) else { return Err(optb_parse_err("rec missing ctor")); };
                let ExportDeclDetail::Ctor { induct: _, cidx: _, num_params: _, num_fields: cnf } = cd.detail else { return Err(optb_parse_err("rec rule not Ctor")); };
                req_optb!(nfields == cnf, E_NOSTD_OPTB_PARSE_INVALID, "rec rule nfields mismatch");
            }
            Ok(())
        }
        ExportDeclDetail::Axiom | ExportDeclDetail::Def { hints: _ } | ExportDeclDetail::Thm | ExportDeclDetail::Opaque => Ok(()),
    }
}

pub fn audit_option_b_export_nostd(raw_ndjson: &[u8], binding: &NoStdOptionBBinding) -> Result<(ExportDag, OptionBNoStdAuditReport), OptionBNoStdError> {
    let NoStdOptionBBinding { ref theorem_name, ref expected_statement, ref expected_defs, ref pinned_base_decls, ref protected_namespaces, max_export_bytes } = *binding;
    let pinned_dag = AxiomPinnedExportDag::parse_and_pin_axioms(raw_ndjson, max_export_bytes)?;
    let (ordered_axioms, dag) = (pinned_dag.verified_axioms().to_vec(), pinned_dag.into_dag());
    let format_version = dag.format_version().ok_or_else(|| optb_parse_err("missing meta.format.version"))?.to_string();

    let mut ctx = DeclDigestCtx::new();
    for &ax in &dag.axioms {
        let ax_name = dag.names.display(ax);
        if let Some(exp) = pinned_base_decls.get(&ax_name) {
            let (actual, _) = dag.compute_transitive_decl_digest_mode(ax, &mut ctx, 0, false)?;
            let ok = check_export_dag_axiom_whitelist_complete(ax_name.as_bytes(), &actual, exp).is_ok();
            let _ = VerifiedPinnedAxiom::verify(ax_name.clone(), actual, NOSTD_PERMITTED_AXIOMS.iter().any(|&a| a == ax_name), ok).map_err(|err| match err {
                ExportDagParseCoreError::InvalidRecordEnvelope => OptionBNoStdError::new(E_NOSTD_OPTB_FORBIDDEN_AXIOM, format!("unrecognized axiom `{ax_name}`")),
                _ => OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("axiom `{ax_name}` pin mismatch")),
            })?;
        }
    }
    let mut verified_base_decls = 0usize;
    for (decl_name, exp) in pinned_base_decls {
        let key = dag.names.lookup_dotted(decl_name).filter(|k| dag.decls.contains_key(k)).ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("base decl `{decl_name}` missing")))?;
        req_optb!(dag.compute_transitive_decl_digest_mode(key, &mut ctx, 0, false)?.0 == *exp, E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("base decl `{decl_name}` digest mismatch"));
        verified_base_decls = verified_base_decls.saturating_add(1);
    }
    let DeclDigestCtx { visiting: _, decl_memo: _, authorized: authorized_base } = ctx;

    for (&decl_id, decl) in &dag.decls {
        req_optb!(!(protected_namespaces.iter().any(|p| dag.names.in_protected_namespace(decl_id, p)) && !authorized_base.contains(&decl_id)), E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, "unpinned decl in protected namespace");
        check_decl_structural_integrity(&dag, decl)?;
    }

    let thm = dag.names.lookup_dotted(theorem_name).and_then(|k| dag.decls.get(&k)).filter(|d| d.kind == ExportDeclKind::Thm).ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_THEOREM_MISSING, format!("theorem `{theorem_name}` missing")))?;
    check_export_dag_decl_kind_and_binding(thm.kind.tag(), false, true, thm.value_expr.is_some(), thm.level_params.len(), true).map_err(|_| OptionBNoStdError::new(E_NOSTD_OPTB_THEOREM_MISSING, "theorem must be monomorphic with proof"))?;
    verify_exact_ast_in_env(&dag, thm.type_expr, expected_statement, E_NOSTD_OPTB_STMT_MISMATCH, 0)?;
    let theorem_type_blake3 = dag.expr_merkle_digest(thm.type_expr)?;

    let (mut value_bound_consts, mut exact_def_val_ids) = (BTreeSet::new(), Vec::with_capacity(expected_defs.len()));
    for OptionBNoStdExpectedDef { name, expected } in expected_defs {
        match expected {
            OptionBNoStdExpectedDefValue::ExactDefValueAst(ast) => {
                let (key, _, val_id) = resolve_monomorphic_def(&dag, name, E_NOSTD_OPTB_DEF_VALUE_MISMATCH)?;
                verify_exact_ast_in_env(&dag, val_id, ast, E_NOSTD_OPTB_DEF_VALUE_MISMATCH, 0)?;
                value_bound_consts.insert(key); exact_def_val_ids.push(val_id);
            }
            OptionBNoStdExpectedDefValue::ByteListMatchingBlake3 { layout, expected_blake3, expected_len } => {
                let (key, def, val_id) = resolve_monomorphic_def(&dag, name, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH)?;
                let list_u8 = OptionBNoStdExprAst::app(OptionBNoStdExprAst::Const("List".to_string()), OptionBNoStdExprAst::Const("UInt8".to_string()));
                let ty_ast = match layout { ByteListLayout::FlatU8 => list_u8, ByteListLayout::ChunkedListU8 => OptionBNoStdExprAst::app(OptionBNoStdExprAst::Const("List".to_string()), list_u8) };
                verify_exact_ast_in_env(&dag, def.type_expr, &ty_ast, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, 0)?;
                for pnm in ["List", "UInt8"] {
                    let pid = dag.names.lookup_dotted(pnm).ok_or_else(|| OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, format!("unpinned `{pnm}`")))?;
                    dag.require_authorized_prelude(pid, &authorized_base, pnm)?;
                }
                let decoded = dag.decode_bytes_expr(val_id, *layout, &authorized_base)?;
                req_optb!(decoded.len() == *expected_len && *blake3::hash(&decoded).as_bytes() == *expected_blake3, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, format!("artifact byte-list `{name}` mismatch"));
                value_bound_consts.insert(key);
            }
        }
    }

    for eid in core::iter::once(thm.type_expr).chain(exact_def_val_ids.into_iter()) {
        for dep in dag.collect_nonbase_const_refs(eid, &authorized_base)? {
            req_optb!(value_bound_consts.contains(&dep), E_NOSTD_OPTB_UNBOUND_CONST, format!("unbound non-base constant `{}`", dag.names.display(dep)));
        }
    }
    let report = OptionBNoStdAuditReport {
        export_blake3: dag.raw_blake3, format_version, theorem_name: theorem_name.clone(), theorem_type_blake3,
        decl_count: dag.decls.len(), top_level_decl_count: dag.top_level_decl_count, axioms: ordered_axioms,
        verified_base_decls, value_bound_defs: value_bound_consts.len(),
    };
    Ok((dag, report))
}
