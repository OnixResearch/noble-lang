#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Option B C1 AST/DAG parser and verifier.
use crate::{pqc_lms::encode_hex, recipe::*};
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
use core::cmp::Ordering;
use noble_pcc_elf_core::{
    dag_scc_core::*,
    lean_kernel_ind_core::check_quot_decl_header_and_arity,
    option_b_ndjson_core::{
        check_unique_key_not_present, scan_json_string_literal_bounded, verify_ndjson_line_frame,
        NdjsonCoreError, MAX_NDJSON_LINE_BYTES,
    },
    tcb_parsers::{export_dag_parse_core::*, strict_json_core::*},
};
pub const OPTB_BASE_DECL_DIGEST_DOMAIN: &str = "noble-pcc-optb-base-decl/v1";
pub const NOSTD_PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
pub(crate) const PINNED_NESTED_DETAIL_DOMAIN: &str = "noble-lean435-nested-detail/v1";
pub const MAX_NOSTD_JSON_DEPTH: usize = 64;
pub const MAX_NOSTD_EXPR_DEPTH: usize = 2048;
pub const MAX_NOSTD_NDJSON_LINE_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_NOSTD_DECODED_ARTIFACT_BYTES: usize = 1024 * 1024;
const _: () = assert!(MAX_NOSTD_NDJSON_LINE_BYTES == MAX_NDJSON_LINE_BYTES);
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
pub_err_codes!(
    E_NOSTD_OPTB_PARSE_INVALID,
    E_NOSTD_OPTB_INVALID_NAT_LIT,
    E_NOSTD_OPTB_FORBIDDEN_AXIOM,
    E_NOSTD_OPTB_THEOREM_MISSING,
    E_NOSTD_OPTB_STMT_MISMATCH,
    E_NOSTD_OPTB_UNBOUND_CONST,
    E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
    E_NOSTD_OPTB_DEF_VALUE_MISMATCH,
    E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH
);
define_coded_error!(OptionBNoStdError);
#[inline]
fn fail<T>(code: &'static str, msg: impl Into<String>) -> Result<T, OptionBNoStdError> {
    Err(OptionBNoStdError::new(code, msg))
}
#[inline]
fn perr(msg: impl Into<String>) -> OptionBNoStdError {
    OptionBNoStdError::new(E_NOSTD_OPTB_PARSE_INVALID, msg)
}
#[inline]
fn art_err<T>(msg: impl Into<String>) -> Result<T, OptionBNoStdError> {
    fail(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, msg)
}
macro_rules! req_optb {
    ($c:expr, $code:expr, $msg:expr) => {
        if !$c {
            return fail($code, $msg);
        }
    };
}
pub fn is_canonical_decimal_nat(s: &str) -> bool {
    is_canonical_nat_val_bytes(s.as_bytes())
}
pub fn decode_hex32_strict(hex: &str) -> Result<[u8; 32], OptionBNoStdError> {
    decode_hex32_nostd(hex.as_bytes())
        .map_err(|_| perr(format!("invalid 64-char hex (len={})", hex.len())))
}
pub(crate) fn push_export_expr_children(expr: &ExportExpr, stack: &mut Vec<u64>) {
    match expr {
        ExportExpr::App {
            fn_expr: a,
            arg_expr: b,
        }
        | ExportExpr::Lam {
            binder_name: _,
            binder_info: _,
            ty: a,
            body: b,
        }
        | ExportExpr::ForallE {
            binder_name: _,
            binder_info: _,
            ty: a,
            body: b,
        } => stack.extend([*a, *b]),
        ExportExpr::LetE {
            decl_name: _,
            ty,
            val,
            body,
            nondep: _,
        } => stack.extend([*ty, *val, *body]),
        ExportExpr::Proj {
            type_name: _,
            idx: _,
            struct_expr: inner,
        }
        | ExportExpr::MData { inner } => stack.push(*inner),
        ExportExpr::BVar(_)
        | ExportExpr::Sort(_)
        | ExportExpr::Const { name: _, us: _ }
        | ExportExpr::Lit(_) => {}
    }
}
pub struct NdjsonCursor<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line_no: usize,
}
impl<'a> NdjsonCursor<'a> {
    pub fn new(src: &'a str, line_no: usize) -> Self {
        Self {
            src,
            bytes: src.as_bytes(),
            pos: 0,
            line_no,
        }
    }
    pub fn line_no(&self) -> usize {
        self.line_no
    }
    pub fn err(&self, msg: &str) -> OptionBNoStdError {
        perr(format!("NDJSON L{}:{}: {msg}", self.line_no, self.pos))
    }
    #[inline]
    pub fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }
    pub fn skip_ws(&mut self) {
        self.pos = skip_json_ws(self.bytes, self.pos);
    }
    pub fn expect_byte(&mut self, exp: u8) -> Result<(), OptionBNoStdError> {
        self.skip_ws();
        if self.peek() == Some(exp) {
            self.pos += 1;
            Ok(())
        } else {
            Err(self.err(&format!("expected `{}`", exp as char)))
        }
    }
    pub fn expect_eof(&mut self) -> Result<(), OptionBNoStdError> {
        check_ndjson_record_eof(self.bytes, self.pos).map_err(|_| self.err("trailing tokens"))?;
        self.pos = self.bytes.len();
        Ok(())
    }
    fn skip_digits(&mut self, msg: &str) -> Result<(), OptionBNoStdError> {
        if !self.peek().is_some_and(|b| b.is_ascii_digit()) {
            return Err(self.err(msg));
        }
        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.pos += 1;
        }
        Ok(())
    }
    fn skip_uint(&mut self) -> Result<(), OptionBNoStdError> {
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                if matches!(self.peek(), Some(b'0'..=b'9')) {
                    Err(self.err("leading zero"))
                } else {
                    Ok(())
                }
            }
            Some(b'1'..=b'9') => self.skip_digits("bad int"),
            _ => Err(self.err("expected uint")),
        }
    }
    fn eat(&mut self, lit: &[u8]) -> bool {
        let ok = self.bytes.get(self.pos..self.pos.saturating_add(lit.len())) == Some(lit);
        if ok {
            self.pos += lit.len();
        }
        ok
    }
    pub fn parse_string_cow(&mut self) -> Result<Cow<'a, str>, OptionBNoStdError> {
        self.skip_ws();
        let next =
            scan_json_string_literal_bounded(self.bytes, self.pos, MAX_NOSTD_NDJSON_LINE_BYTES)
                .map_err(|e| self.err(&format!("string literal: {e:?}")))?;
        let raw = &self.src[self.pos + 1..next - 1];
        self.pos = next;
        if !raw.as_bytes().contains(&b'\\') {
            return Ok(Cow::Borrowed(raw));
        }
        let (rb, mut i, mut out) = (raw.as_bytes(), 0usize, String::with_capacity(raw.len()));
        while i < rb.len() {
            if rb[i] == b'\\' {
                i += 1;
                let ch = match rb[i] {
                    b'"' => {
                        i += 1;
                        '"'
                    }
                    b'\\' => {
                        i += 1;
                        '\\'
                    }
                    b'/' => {
                        i += 1;
                        '/'
                    }
                    b'b' => {
                        i += 1;
                        '\u{0008}'
                    }
                    b'f' => {
                        i += 1;
                        '\u{000C}'
                    }
                    b'n' => {
                        i += 1;
                        '\n'
                    }
                    b'r' => {
                        i += 1;
                        '\r'
                    }
                    b't' => {
                        i += 1;
                        '\t'
                    }
                    b'u' => {
                        let c =
                            parse_hex4_at(rb, i + 1).map_err(|_| self.err("invalid \\uXXXX"))?;
                        i += 5;
                        let cp = if (0xD800..=0xDBFF).contains(&c) {
                            req_optb!(
                                rb.get(i..i + 2) == Some(b"\\u"),
                                E_NOSTD_OPTB_PARSE_INVALID,
                                "lone high surrogate"
                            );
                            let lo = parse_hex4_at(rb, i + 2)
                                .map_err(|_| self.err("invalid \\uXXXX"))?;
                            i += 6;
                            req_optb!(
                                (0xDC00..=0xDFFF).contains(&lo),
                                E_NOSTD_OPTB_PARSE_INVALID,
                                "bad low surrogate"
                            );
                            0x10000 + (((c as u32 - 0xD800) << 10) | (lo as u32 - 0xDC00))
                        } else {
                            req_optb!(
                                !(0xDC00..=0xDFFF).contains(&c),
                                E_NOSTD_OPTB_PARSE_INVALID,
                                "lone low surrogate"
                            );
                            c as u32
                        };
                        char::from_u32(cp).ok_or_else(|| self.err("bad unicode scalar"))?
                    }
                    _ => return Err(self.err("invalid escape")),
                };
                out.push(ch);
            } else {
                let ch = raw[i..]
                    .chars()
                    .next()
                    .ok_or_else(|| self.err("bad UTF-8"))?;
                i += ch.len_utf8();
                out.push(ch);
            }
        }
        Ok(Cow::Owned(out))
    }
    pub fn parse_u64(&mut self) -> Result<u64, OptionBNoStdError> {
        self.skip_ws();
        let s = self.pos;
        self.skip_uint()?;
        if matches!(self.peek(), Some(b'.' | b'e' | b'E')) {
            return Err(self.err("expected int"));
        }
        self.src[s..self.pos]
            .parse::<u64>()
            .map_err(|_| self.err("u64 overflow"))
    }
    pub fn parse_bool(&mut self) -> Result<bool, OptionBNoStdError> {
        self.skip_ws();
        match self.peek() {
            Some(b't') if self.eat(b"true") => Ok(true),
            Some(b'f') if self.eat(b"false") => Ok(false),
            _ => Err(self.err("expected bool")),
        }
    }
    pub fn parse_null(&mut self) -> Result<(), OptionBNoStdError> {
        self.skip_ws();
        self.eat(b"null")
            .then_some(())
            .ok_or_else(|| self.err("expected null"))
    }
    pub fn parse_int_raw_token(&mut self) -> Result<&'a str, StrictJsonCoreError> {
        self.skip_ws();
        let s = self.pos;
        let (e, _) = scan_json_int_token(self.bytes, s)?;
        self.pos = e;
        Ok(&self.src[s..e])
    }
    fn parse_delim<
        E,
        M: Fn(OptionBNoStdError) -> E,
        F: FnMut(&mut Self, usize) -> Result<(), E>,
    >(
        &mut self,
        d: usize,
        open: u8,
        close: u8,
        m: &M,
        mut f: F,
    ) -> Result<usize, E> {
        if check_export_json_depth(d).is_err() && d > MAX_NOSTD_JSON_DEPTH {
            return Err(m(self.err("JSON depth exceeded")));
        }
        self.skip_ws();
        self.expect_byte(open).map_err(m)?;
        self.skip_ws();
        if self.peek() == Some(close) {
            self.pos += 1;
            return Ok(0);
        }
        let mut idx = 0usize;
        loop {
            f(self, idx)?;
            idx += 1;
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.pos += 1;
                    self.skip_ws();
                }
                Some(b) if b == close => {
                    self.pos += 1;
                    return Ok(idx);
                }
                _ => return Err(m(self.err("expected `,` or close"))),
            }
        }
    }
    pub fn parse_object_with<
        E,
        F: FnMut(&mut Self, &str) -> Result<(), E>,
        M: Fn(OptionBNoStdError) -> E,
    >(
        &mut self,
        d: usize,
        m: &M,
        mut f: F,
    ) -> Result<usize, E> {
        let mut seen: Vec<[u8; 32]> = Vec::with_capacity(6);
        self.parse_delim(d, b'{', b'}', m, |c, _| {
            let k = c.parse_string_cow().map_err(m)?;
            let kh = blake3_bytes(k.as_bytes());
            check_unique_key_not_present(&seen, &kh)
                .map_err(|_| m(c.err(&format!("DuplicateKey: duplicate JSON key `{k}`"))))?;
            seen.push(kh);
            c.expect_byte(b':').map_err(m)?;
            f(c, k.as_ref())
        })
    }
    pub fn parse_object<F: FnMut(&mut Self, &str) -> Result<(), OptionBNoStdError>>(
        &mut self,
        d: usize,
        f: F,
    ) -> Result<usize, OptionBNoStdError> {
        self.parse_object_with(d, &|e| e, f)
    }
    pub fn parse_array_with<
        E,
        F: FnMut(&mut Self, usize) -> Result<(), E>,
        M: Fn(OptionBNoStdError) -> E,
    >(
        &mut self,
        d: usize,
        m: &M,
        f: F,
    ) -> Result<usize, E> {
        self.parse_delim(d, b'[', b']', m, f)
    }
    pub fn parse_array<F: FnMut(&mut Self, usize) -> Result<(), OptionBNoStdError>>(
        &mut self,
        d: usize,
        f: F,
    ) -> Result<usize, OptionBNoStdError> {
        self.parse_array_with(d, &|e| e, f)
    }
    pub fn parse_u64_pair(&mut self, d: usize) -> Result<(u64, u64), OptionBNoStdError> {
        let mut p = [0u64; 2];
        if self.parse_array(d, |c, i| {
            if i < 2 {
                p[i] = c.parse_u64()?;
                Ok(())
            } else {
                Err(c.err("expected pair"))
            }
        })? != 2
        {
            return Err(self.err("expected pair"));
        }
        Ok((p[0], p[1]))
    }
    pub fn parse_u64_vec(&mut self, d: usize) -> Result<Vec<u64>, OptionBNoStdError> {
        let mut out = Vec::new();
        self.parse_array(d, |c, _| {
            out.push(c.parse_u64()?);
            Ok(())
        })?;
        Ok(out)
    }
    pub fn skip_value(&mut self, d: usize) -> Result<(), OptionBNoStdError> {
        if d > MAX_NOSTD_JSON_DEPTH {
            return Err(self.err("JSON depth exceeded"));
        }
        self.skip_ws();
        let nd = d + 1;
        match self.peek() {
            Some(b'{') => self.parse_object(nd, |c, _| c.skip_value(nd)).map(|_| ()),
            Some(b'[') => self.parse_array(nd, |c, _| c.skip_value(nd)).map(|_| ()),
            Some(b'"') => self.parse_string_cow().map(|_| ()),
            Some(b't' | b'f') => self.parse_bool().map(|_| ()),
            Some(b'n') => self.parse_null(),
            Some(b'-' | b'0'..=b'9') => {
                let _ = self.eat(b"-");
                self.skip_uint()?;
                if self.eat(b".") {
                    self.skip_digits("bad frac")?;
                }
                if matches!(self.peek(), Some(b'e' | b'E')) {
                    self.pos += 1;
                    if matches!(self.peek(), Some(b'+' | b'-')) {
                        self.pos += 1;
                    }
                    self.skip_digits("bad exp")?;
                }
                Ok(())
            }
            _ => Err(self.err("unexpected JSON token")),
        }
    }
}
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
fn fnv1a_name_key(p: u32, k: u8, bytes: &[u8]) -> u64 {
    p.to_le_bytes()
        .into_iter()
        .chain(core::iter::once(k))
        .chain(bytes.iter().copied())
        .fold(0xcbf2_9ce4_8422_2325u64, |h, b| {
            (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3)
        })
}
pub(crate) fn cmp_name_seg(ka: u8, sa: &str, na: u64, kb: u8, sb: &str, nb: u64) -> Ordering {
    match (ka, kb) {
        (SEG_STR, SEG_STR) => sa.cmp(sb),
        (SEG_NUM, SEG_NUM) => na.cmp(&nb),
        (SEG_STR, SEG_NUM) => Ordering::Less,
        (SEG_NUM, SEG_STR) => Ordering::Greater,
        _ => Ordering::Equal,
    }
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
        core::str::from_utf8(
            &self.str_slab[e.seg_off as usize..(e.seg_off as usize) + (e.seg_len as usize)],
        )
        .unwrap_or("")
    }
    fn rehash(&mut self) {
        let cap = self.intern_table.len().saturating_mul(2);
        let (mask, mut table) = (cap - 1, vec![u32::MAX; cap]);
        for (i, &e) in self.entries.iter().enumerate().skip(1) {
            let kb = if e.seg_kind == SEG_STR {
                self.seg_str(e).as_bytes()
            } else {
                &e.num_val.to_le_bytes()
            };
            let mut s = (fnv1a_name_key(e.parent, e.seg_kind, kb) as usize) & mask;
            while table[s] != u32::MAX {
                s = (s + 1) & mask;
            }
            if let Ok(u) = u32::try_from(i) {
                table[s] = u;
            }
        }
        self.intern_table = table;
    }
    fn probe(&self, p: u32, k: u8, bytes: &[u8], nv: u64) -> (usize, Option<u32>) {
        let mask = self.intern_table.len() - 1;
        let mut s = (fnv1a_name_key(p, k, bytes) as usize) & mask;
        loop {
            let c = self.intern_table[s];
            if c == u32::MAX {
                return (s, None);
            }
            let e = self.entries[c as usize];
            if e.parent == p
                && e.seg_kind == k
                && ((k == SEG_STR && self.seg_str(e).as_bytes() == bytes)
                    || (k == SEG_NUM && e.num_val == nv))
            {
                return (s, Some(c));
            }
            s = (s + 1) & mask;
        }
    }
    fn intern(&mut self, p: u32, k: u8, sb: &[u8], nv: u64) -> Result<u32, OptionBNoStdError> {
        let kb = if k == SEG_STR { sb } else { &nv.to_le_bytes() };
        if let (_, Some(id)) = self.probe(p, k, kb, nv) {
            return Ok(id);
        }
        if self.entries.len().saturating_mul(2) >= self.intern_table.len() {
            self.rehash();
        }
        let depth = self.entries[p as usize]
            .depth
            .checked_add(1)
            .ok_or_else(|| perr("name depth overflow"))?;
        let (seg_off, seg_len) = if k == SEG_STR {
            let (o, l) = (
                u32::try_from(self.str_slab.len()).map_err(|_| perr("slab overflow"))?,
                u32::try_from(sb.len()).map_err(|_| perr("seg overflow"))?,
            );
            self.str_slab.extend_from_slice(sb);
            (o, l)
        } else {
            (0, 0)
        };
        let id = u32::try_from(self.entries.len()).map_err(|_| perr("name count overflow"))?;
        self.entries.push(NameEntry {
            parent: p,
            seg_kind: k,
            depth,
            seg_off,
            seg_len,
            num_val: nv,
        });
        let (s, _) = self.probe(p, k, kb, nv);
        self.intern_table[s] = id;
        Ok(id)
    }
    pub fn get_by_export_id(&self, id: u64) -> Option<u32> {
        usize::try_from(id)
            .ok()
            .and_then(|i| self.dense_ids.get(i).copied())
            .or_else(|| self.sparse_ids.get(&id).copied())
    }
    fn bind_export_id(
        &mut self,
        id: u64,
        canon: u32,
        line: usize,
    ) -> Result<(), OptionBNoStdError> {
        if check_export_id_insert(
            id,
            self.dense_ids.len(),
            !self.sparse_ids.is_empty(),
            self.get_by_export_id(id).is_some(),
        )
        .map_err(|_| perr(format!("dup `in` {id} L{line}")))?
        {
            self.dense_ids.push(canon);
        } else {
            self.sparse_ids.insert(id, canon);
        }
        Ok(())
    }
    pub fn lookup_dotted(&self, dotted: &str) -> Option<u32> {
        if dotted.is_empty() {
            Some(0)
        } else {
            dotted
                .split('.')
                .try_fold(0u32, |c, seg| self.probe(c, SEG_STR, seg.as_bytes(), 0).1)
        }
    }
    pub fn matches_dotted_str(&self, mut c: u32, exp: &str) -> bool {
        if exp.is_empty() {
            return c == 0;
        }
        for seg in exp.rsplit('.') {
            if c == 0 {
                return false;
            }
            let e = self.entries[c as usize];
            if e.seg_kind != SEG_STR || self.seg_str(e) != seg {
                return false;
            }
            c = e.parent;
        }
        c == 0
    }
    pub fn in_protected_namespace(&self, canon: u32, prefix: &str) -> bool {
        let t = prefix.trim_end_matches('.');
        if t.is_empty() {
            return false;
        }
        let (pl, d) = (
            t.bytes().filter(|&b| b == b'.').count() + 1,
            self.entries[canon as usize].depth as usize,
        );
        if d < pl {
            return false;
        }
        let mut c = canon;
        for _ in 0..d - pl {
            c = self.entries[c as usize].parent;
        }
        self.matches_dotted_str(c, t)
    }
    fn collect_chain(&self, mut c: u32) -> Vec<u32> {
        let mut b = Vec::with_capacity(self.entries[c as usize].depth as usize);
        while c != 0 {
            b.push(c);
            c = self.entries[c as usize].parent;
        }
        b.reverse();
        b
    }
    pub fn cmp_names(&self, a: u32, b: u32) -> Ordering {
        if a == b {
            return Ordering::Equal;
        }
        let (ca, cb) = (self.collect_chain(a), self.collect_chain(b));
        for (&ia, &ib) in ca.iter().zip(&cb) {
            let (ea, eb) = (self.entries[ia as usize], self.entries[ib as usize]);
            let o = cmp_name_seg(
                ea.seg_kind,
                self.seg_str(ea),
                ea.num_val,
                eb.seg_kind,
                self.seg_str(eb),
                eb.num_val,
            );
            if o != Ordering::Equal {
                return o;
            }
        }
        ca.len().cmp(&cb.len())
    }
    pub fn hash_into(&self, canon: u32, h: &mut blake3::Hasher) {
        let ch = self.collect_chain(canon);
        hash_u64(h, ch.len() as u64);
        for id in ch {
            let e = self.entries[id as usize];
            if e.seg_kind == SEG_STR {
                h.update(&[1]);
                hash_len_str(h, self.seg_str(e));
            } else {
                h.update(&[2]);
                hash_u64(h, e.num_val);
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportLit {
    NatVal(String),
    StrVal(String),
}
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
const EXPR_CHUNK_SHIFT: usize = 16;
const EXPR_CHUNK_SIZE: usize = 1 << EXPR_CHUNK_SHIFT;
const MAX_DENSE_EXPR_ID: u64 = 16_777_216;
#[derive(Clone, Debug)]
struct ChunkedExprMap {
    dense: Vec<Arc<Vec<Option<ExprRecord>>>>,
    sparse: BTreeMap<u64, ExprRecord>,
}
impl ChunkedExprMap {
    fn new() -> Self {
        Self {
            dense: Vec::new(),
            sparse: BTreeMap::new(),
        }
    }
    fn get(&self, id: &u64) -> Option<&ExprRecord> {
        if *id < MAX_DENSE_EXPR_ID {
            if let Some(r) = self
                .dense
                .get((*id as usize) >> EXPR_CHUNK_SHIFT)
                .and_then(|c| c.get((*id as usize) & (EXPR_CHUNK_SIZE - 1)))
                .and_then(Option::as_ref)
            {
                return Some(r);
            }
        }
        self.sparse.get(id)
    }
    fn insert(&mut self, id: u64, rec: ExprRecord) -> Option<ExprRecord> {
        let (ci, si) = (
            (id as usize) >> EXPR_CHUNK_SHIFT,
            (id as usize) & (EXPR_CHUNK_SIZE - 1),
        );
        if id >= MAX_DENSE_EXPR_ID || ci > self.dense.len() {
            return self.sparse.insert(id, rec);
        }
        if ci == self.dense.len() {
            self.dense.push(Arc::new(vec![None; EXPR_CHUNK_SIZE]));
        }
        Arc::make_mut(&mut self.dense[ci])[si].replace(rec)
    }
}
#[repr(u8)]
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
impl_str_enum!(ExportDeclKind, as_str {
    Axiom => "axiom",
    Def => "def",
    Thm => "thm",
    Opaque => "opaque",
    Quot => "quot",
    Ind => "ind",
    Ctor => "ctor",
    Rec => "rec",
});
impl ExportDeclKind {
    pub(crate) const fn tag(self) -> u8 {
        self as u8
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReducibilityHint {
    Opaque,
    Abbrev,
    Regular(u32),
}
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}
impl_str_enum!(QuotKind, expected_name {
    Type => "Quot",
    Ctor => "Quot.mk",
    Lift => "Quot.lift",
    Ind => "Quot.ind",
});
impl QuotKind {
    pub(crate) const fn tag(self) -> u8 {
        self as u8
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExportRecRule {
    pub ctor: u32,
    pub nfields: u64,
    pub rhs: u64,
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
fn req_f<T>(v: Option<T>, what: &str, line: usize) -> Result<T, OptionBNoStdError> {
    v.ok_or_else(|| perr(format!("{what} L{line}")))
}
fn res_name(
    names: &ExportNameArena,
    id: u64,
    ctx: &str,
    line: usize,
) -> Result<u32, OptionBNoStdError> {
    names
        .get_by_export_id(id)
        .ok_or_else(|| perr(format!("{ctx} unknown name {id} L{line}")))
}
fn res_names(
    names: &ExportNameArena,
    ids: &[u64],
    ctx: &str,
    line: usize,
) -> Result<Vec<u32>, OptionBNoStdError> {
    ids.iter()
        .map(|&id| res_name(names, id, ctx, line))
        .collect()
}
fn lookup_lvl(
    levels: &BTreeMap<u64, LevelRecord>,
    nid: u64,
    rid: u64,
    line: usize,
) -> Result<LevelRecord, OptionBNoStdError> {
    let r = levels.get(&rid).copied();
    check_export_dag_node_acyclic_ref(nid, rid, r.is_some())
        .map_err(|_| perr(format!("bad level {rid} L{line}")))?;
    req_f(r, "dangling level", line)
}
fn lookup_edig(
    exprs: &ChunkedExprMap,
    nid: u64,
    rid: u64,
    line: usize,
) -> Result<[u8; 32], OptionBNoStdError> {
    let r = exprs.get(&rid);
    check_export_dag_node_acyclic_ref(nid, rid, r.is_some())
        .map_err(|_| perr(format!("bad expr {rid} L{line}")))?;
    req_f(r.map(|x| x.digest), "dangling expr", line)
}
fn insert_decl(
    decls: &mut BTreeMap<u32, ExportDecl>,
    order: &mut Vec<u32>,
    names: &ExportNameArena,
    nm: u32,
    d: ExportDecl,
) -> Result<(), OptionBNoStdError> {
    req_optb!(
        decls.insert(nm, d).is_none(),
        E_NOSTD_OPTB_PARSE_INVALID,
        format!("duplicate declaration `{}`", names.display(nm))
    );
    order.push(nm);
    Ok(())
}
fn parse_u64_fields<const N: usize>(
    cur: &mut NdjsonCursor<'_>,
    d: usize,
    keys: [&str; N],
) -> Result<[Option<u64>; N], OptionBNoStdError> {
    let mut vals = [None; N];
    cur.parse_object(d, |fc, fk| match keys.iter().position(|&k| k == fk) {
        Some(p) => {
            vals[p] = Some(fc.parse_u64()?);
            Ok(())
        }
        None => fc.skip_value(d + 1),
    })?;
    Ok(vals)
}
#[derive(Default)]
struct ParsedDeclFields {
    is_unsafe: bool,
    safety_ok: bool,
    name_id: Option<u64>,
    type_expr: Option<u64>,
    value_expr: Option<u64>,
    lp_ids: Option<Vec<u64>>,
    hints: Option<ReducibilityHint>,
    quot_kind: Option<QuotKind>,
    num_params: u64,
    num_indices: u64,
    num_fields: u64,
    num_motives: u64,
    num_minors: u64,
    num_nested: u64,
    cidx: u64,
    induct_id: Option<u64>,
    all_ids: Vec<u64>,
    ctor_ids: Vec<u64>,
    is_rec: bool,
    is_reflexive: bool,
    k_flag: bool,
    rules: Vec<ExportRecRule>,
}
impl ParsedDeclFields {
    fn parse_field(
        &mut self,
        c: &mut NdjsonCursor<'_>,
        key: &str,
        names: &ExportNameArena,
        d: usize,
        line: usize,
    ) -> Result<(), OptionBNoStdError> {
        let d1 = d + 1;
        match key {
            "isUnsafe" => self.is_unsafe = c.parse_bool()?,
            "safety" => self.safety_ok = c.parse_string_cow()?.as_ref() == "safe",
            "name" => self.name_id = Some(c.parse_u64()?),
            "type" => self.type_expr = Some(c.parse_u64()?),
            "value" => self.value_expr = Some(c.parse_u64()?),
            "induct" => self.induct_id = Some(c.parse_u64()?),
            "levelParams" => self.lp_ids = Some(c.parse_u64_vec(d1)?),
            "hints" => {
                c.skip_ws();
                self.hints = Some(match c.peek() {
                    Some(b'"') => match c.parse_string_cow()?.as_ref() {
                        "abbrev" => ReducibilityHint::Abbrev,
                        "opaque" => ReducibilityHint::Opaque,
                        s => return Err(c.err(&format!("bad hints `{s}`"))),
                    },
                    Some(b'{') => {
                        let [r] = parse_u64_fields(c, d1, ["regular"])?;
                        ReducibilityHint::Regular(
                            u32::try_from(r.ok_or_else(|| c.err("hints missing `regular`"))?)
                                .map_err(|_| c.err("hints.regular overflow"))?,
                        )
                    }
                    _ => return Err(c.err("malformed `hints`")),
                });
            }
            "kind" => {
                self.quot_kind = Some(match c.parse_string_cow()?.as_ref() {
                    "type" => QuotKind::Type,
                    "ctor" => QuotKind::Ctor,
                    "lift" => QuotKind::Lift,
                    "ind" => QuotKind::Ind,
                    _ => return Err(c.err("bad quot kind")),
                })
            }
            "numParams" => self.num_params = c.parse_u64()?,
            "numIndices" => self.num_indices = c.parse_u64()?,
            "numFields" => self.num_fields = c.parse_u64()?,
            "numMotives" => self.num_motives = c.parse_u64()?,
            "numMinors" => self.num_minors = c.parse_u64()?,
            "numNested" => self.num_nested = c.parse_u64()?,
            "cidx" => self.cidx = c.parse_u64()?,
            "all" => self.all_ids = c.parse_u64_vec(d1)?,
            "ctors" => self.ctor_ids = c.parse_u64_vec(d1)?,
            "isRec" => self.is_rec = c.parse_bool()?,
            "isReflexive" => self.is_reflexive = c.parse_bool()?,
            "k" => self.k_flag = c.parse_bool()?,
            "rules" => {
                c.parse_array(d1, |rc, _| {
                    let [r_c, r_nf, r_rhs] =
                        parse_u64_fields(rc, d + 2, ["ctor", "nfields", "rhs"])?;
                    self.rules.push(ExportRecRule {
                        ctor: res_name(names, req_f(r_c, "rec ctor", line)?, "rec ctor", line)?,
                        nfields: req_f(r_nf, "rec nfields", line)?,
                        rhs: req_f(r_rhs, "rec rhs", line)?,
                    });
                    Ok(())
                })?;
            }
            _ => c.skip_value(d1)?,
        }
        Ok(())
    }
    fn finish(
        self,
        kind: ExportDeclKind,
        names: &ExportNameArena,
        has_val: bool,
        line: usize,
    ) -> Result<(u32, ExportDecl), OptionBNoStdError> {
        let (kstr, lps_raw, val) = (
            kind.as_str(),
            req_f(self.lp_ids, "missing levelParams", line)?,
            has_val.then_some(self.value_expr).flatten(),
        );
        check_export_dag_decl_kind_and_binding(
            kind.tag(),
            self.is_unsafe,
            self.safety_ok,
            val.is_some(),
            lps_raw.len(),
            false,
        )
        .map_err(|_| perr(format!("unsafe/safety violation in `{kstr}` L{line}")))?;
        let (nm, ty, level_params) = (
            res_name(
                names,
                req_f(self.name_id, "missing name", line)?,
                kstr,
                line,
            )?,
            req_f(self.type_expr, "missing type", line)?,
            res_names(names, &lps_raw, kstr, line)?,
        );
        let detail = match kind {
            ExportDeclKind::Axiom => ExportDeclDetail::Axiom,
            ExportDeclKind::Def => ExportDeclDetail::Def {
                hints: self.hints.unwrap_or(ReducibilityHint::Regular(0)),
            },
            ExportDeclKind::Thm => ExportDeclDetail::Thm,
            ExportDeclKind::Opaque => ExportDeclDetail::Opaque,
            ExportDeclKind::Quot => ExportDeclDetail::Quot {
                quot_kind: req_f(self.quot_kind, "quot kind", line)?,
            },
            ExportDeclKind::Ind => ExportDeclDetail::Ind {
                num_params: self.num_params,
                num_indices: self.num_indices,
                all: res_names(names, &self.all_ids, "ind.all", line)?,
                ctors: res_names(names, &self.ctor_ids, "ind.ctors", line)?,
                is_rec: self.is_rec,
                is_reflexive: self.is_reflexive,
                num_nested: self.num_nested,
            },
            ExportDeclKind::Ctor => ExportDeclDetail::Ctor {
                induct: res_name(
                    names,
                    req_f(self.induct_id, "ctor induct", line)?,
                    "ctor.induct",
                    line,
                )?,
                cidx: self.cidx,
                num_params: self.num_params,
                num_fields: self.num_fields,
            },
            ExportDeclKind::Rec => ExportDeclDetail::Rec {
                all: res_names(names, &self.all_ids, "rec.all", line)?,
                num_params: self.num_params,
                num_indices: self.num_indices,
                num_motives: self.num_motives,
                num_minors: self.num_minors,
                rules: self.rules,
                k: self.k_flag,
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
    fn parse(
        cur: &mut NdjsonCursor<'_>,
        kind: ExportDeclKind,
        names: &ExportNameArena,
        has_val: bool,
        d: usize,
    ) -> Result<(u32, ExportDecl), OptionBNoStdError> {
        let (line, mut f) = (cur.line_no, Self::default());
        cur.parse_object(d, |c, k| f.parse_field(c, k, names, d, line))?;
        f.finish(kind, names, has_val, line)
    }
}
pub struct ExportDeclDigestCtx {
    pub visiting: BTreeSet<u32>,
    pub decl_memo: BTreeMap<u32, [u8; 32]>,
    pub authorized: BTreeSet<u32>,
}
impl ExportDeclDigestCtx {
    pub fn new() -> Self {
        Self {
            visiting: BTreeSet::new(),
            decl_memo: BTreeMap::new(),
            authorized: BTreeSet::new(),
        }
    }
}
#[derive(Clone)]
pub(crate) struct ByteEvalEnv {
    val_id: u64,
    val_env: Option<Rc<ByteEvalEnv>>,
    parent: Option<Rc<ByteEvalEnv>>,
}
pub(crate) type ByteEvalTerm = (u64, Option<Rc<ByteEvalEnv>>);
pub(crate) fn validate_ind_block_decls(
    decls: &BTreeMap<u32, ExportDecl>,
    block_types: &[u32],
    block_members: &[u32],
) -> Result<(), String> {
    let (mut descs, mut all_pool) = (Vec::with_capacity(block_members.len()), Vec::new());
    for &mn in block_members {
        let md = decls
            .get(&mn)
            .ok_or_else(|| format!("ind member 0x{mn:x} missing"))?;
        descs.push(match &md.detail {
            ExportDeclDetail::Ind {
                num_params: _,
                num_indices: _,
                all,
                ctors: _,
                is_rec: _,
                is_reflexive: _,
                num_nested: _,
            } => {
                let s = all_pool.len();
                all_pool.extend_from_slice(all);
                IndBlockMemberDesc {
                    kind: IndBlockMemberKind::Ind,
                    name: mn,
                    induct: mn,
                    all_start: s,
                    all_len: all.len(),
                    listed_in_parent_ctors: false,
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
                let s = all_pool.len();
                all_pool.extend_from_slice(all);
                IndBlockMemberDesc {
                    kind: IndBlockMemberKind::Rec,
                    name: mn,
                    induct: 0,
                    all_start: s,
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
                let listed = decls.get(induct).is_some_and(|pd| {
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
                        } if ctors.contains(&mn)
                    )
                });
                IndBlockMemberDesc {
                    kind: IndBlockMemberKind::Ctor,
                    name: mn,
                    induct: *induct,
                    all_start: 0,
                    all_len: 0,
                    listed_in_parent_ctors: listed,
                }
            }
            ExportDeclDetail::Axiom
            | ExportDeclDetail::Def { hints: _ }
            | ExportDeclDetail::Thm
            | ExportDeclDetail::Opaque
            | ExportDeclDetail::Quot { quot_kind: _ } => IndBlockMemberDesc {
                kind: IndBlockMemberKind::NonInductive,
                name: mn,
                induct: 0,
                all_start: 0,
                all_len: 0,
                listed_in_parent_ctors: false,
            },
        });
    }
    validate_ind_block_membership(block_types, &descs, &all_pool)
        .map_err(|e| format!("Verus ind block failed ({e:?})"))
}
#[derive(Clone, Copy)]
pub(crate) enum DeclDetailHashMode {
    OptB,
    Nld1Closure,
    MeaningClosure,
}
pub(crate) trait AstEnvView {
    fn get_level_view(&self, id: u64) -> Option<ExportLevel>;
    fn get_expr_view(&self, id: u64) -> Option<&ExportExpr>;
    fn get_decl_view(&self, name: u32) -> Option<&ExportDecl>;
    fn inductive_siblings_view(&self, name: u32) -> Option<&[u32]>;
    fn name_matches_dotted(&self, name: u32, expected: &str) -> bool;
    fn lookup_dotted_view(&self, dotted: &str) -> Option<u32>;
    fn display_name_view(&self, name: u32) -> String;
    fn hash_name_view(&self, name: u32, h: &mut blake3::Hasher);
    fn cmp_names_view(&self, a: u32, b: u32) -> Ordering;
    fn cached_expr_digest_view(&self, id: u64) -> Option<[u8; 32]>;
    fn level_matches_nat_view(&self, mut id: u64, mut rem: u64) -> bool {
        if rem > MAX_NOSTD_EXPR_DEPTH as u64 {
            return false;
        }
        while rem > 0 {
            let Some(ExportLevel::Succ(inner)) = self.get_level_view(id) else {
                return false;
            };
            rem -= 1;
            id = inner;
        }
        self.get_level_view(id) == Some(ExportLevel::Zero)
    }
}
impl AstEnvView for ExportDag {
    fn get_level_view(&self, id: u64) -> Option<ExportLevel> {
        self.get_level(id)
    }
    fn get_expr_view(&self, id: u64) -> Option<&ExportExpr> {
        self.get_expr(id)
    }
    fn get_decl_view(&self, n: u32) -> Option<&ExportDecl> {
        self.decls.get(&n)
    }
    fn inductive_siblings_view(&self, n: u32) -> Option<&[u32]> {
        self.inductive_siblings(n)
    }
    fn name_matches_dotted(&self, n: u32, e: &str) -> bool {
        self.names.matches_dotted_str(n, e)
    }
    fn lookup_dotted_view(&self, d: &str) -> Option<u32> {
        self.names.lookup_dotted(d)
    }
    fn display_name_view(&self, n: u32) -> String {
        self.names.display(n)
    }
    fn hash_name_view(&self, n: u32, h: &mut blake3::Hasher) {
        self.names.hash_into(n, h);
    }
    fn cmp_names_view(&self, a: u32, b: u32) -> Ordering {
        self.names.cmp_names(a, b)
    }
    fn cached_expr_digest_view(&self, id: u64) -> Option<[u8; 32]> {
        self.exprs.get(&id).map(|r| r.digest)
    }
    fn level_matches_nat_view(&self, id: u64, expected: u64) -> bool {
        self.level_nat_val(id) == Some(expected)
    }
}
pub(crate) fn hash_name_list_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    ids: &[u32],
    h: &mut blake3::Hasher,
) {
    hash_u64(h, ids.len() as u64);
    for &id in ids {
        env.hash_name_view(id, h);
    }
}
fn hash_level_with(
    lvl: ExportLevel,
    mut ldig: impl FnMut(u64) -> Result<[u8; 32], OptionBNoStdError>,
    hname: impl Fn(u32, &mut blake3::Hasher),
) -> Result<[u8; 32], OptionBNoStdError> {
    Ok(match lvl {
        ExportLevel::Zero => blake3_bytes(b"noble-pcc-optb-level/v1\0zero"),
        ExportLevel::Succ(a) => blake3_slices(&[b"noble-pcc-optb-level/v1\0succ:", &ldig(a)?]),
        ExportLevel::Max(a, b) | ExportLevel::IMax(a, b) => blake3_slices(&[
            if matches!(lvl, ExportLevel::Max(_, _)) {
                b"noble-pcc-optb-level/v1\0max:"
            } else {
                b"noble-pcc-optb-level/v1\0imax:"
            },
            &ldig(a)?,
            &ldig(b)?,
        ]),
        ExportLevel::Param(nm) => {
            let mut h = blake3::Hasher::new();
            h.update(b"noble-pcc-optb-level/v1\0param:");
            hname(nm, &mut h);
            *h.finalize().as_bytes()
        }
    })
}
fn hash_expr_with(
    expr: &ExportExpr,
    mut res: impl FnMut(bool, u64) -> Result<[u8; 32], OptionBNoStdError>,
    hname: impl Fn(u32, &mut blake3::Hasher),
) -> Result<[u8; 32], OptionBNoStdError> {
    Ok(match expr {
        ExportExpr::MData { inner } => res(false, *inner)?,
        ExportExpr::BVar(v) => blake3_slices(&[b"noble-pcc-optb-expr/v2\0bvar:", &v.to_le_bytes()]),
        ExportExpr::Sort(l) => blake3_slices(&[b"noble-pcc-optb-expr/v2\0sort:", &res(true, *l)?]),
        ExportExpr::Const { name, us } => {
            let mut h = blake3::Hasher::new();
            h.update(b"noble-pcc-optb-expr/v2\0const:");
            hname(*name, &mut h);
            hash_u64(&mut h, us.len() as u64);
            for &u in us {
                h.update(&res(true, u)?);
            }
            *h.finalize().as_bytes()
        }
        ExportExpr::App {
            fn_expr: a,
            arg_expr: b,
        }
        | ExportExpr::Lam {
            binder_name: _,
            binder_info: _,
            ty: a,
            body: b,
        }
        | ExportExpr::ForallE {
            binder_name: _,
            binder_info: _,
            ty: a,
            body: b,
        } => blake3_slices(&[
            match expr {
                ExportExpr::App {
                    fn_expr: _,
                    arg_expr: _,
                } => b"noble-pcc-optb-expr/v2\0app:",
                ExportExpr::Lam {
                    binder_name: _,
                    binder_info: _,
                    ty: _,
                    body: _,
                } => b"noble-pcc-optb-expr/v2\0lam:",
                _ => b"noble-pcc-optb-expr/v2\0forall:",
            },
            &res(false, *a)?,
            &res(false, *b)?,
        ]),
        ExportExpr::LetE {
            decl_name: _,
            ty,
            val,
            body,
            nondep: _,
        } => blake3_slices(&[
            b"noble-pcc-optb-expr/v2\0let:",
            &res(false, *ty)?,
            &res(false, *val)?,
            &res(false, *body)?,
        ]),
        ExportExpr::Proj {
            type_name,
            idx,
            struct_expr,
        } => {
            let sh = res(false, *struct_expr)?;
            let mut h = blake3::Hasher::new();
            h.update(b"noble-pcc-optb-expr/v2\0proj:");
            hname(*type_name, &mut h);
            hash_u64(&mut h, *idx);
            h.update(&sh);
            *h.finalize().as_bytes()
        }
        ExportExpr::Lit(ExportLit::NatVal(s)) | ExportExpr::Lit(ExportLit::StrVal(s)) => {
            blake3_slices(&[
                if matches!(expr, ExportExpr::Lit(ExportLit::NatVal(_))) {
                    b"noble-pcc-optb-expr/v2\0nat:"
                } else {
                    b"noble-pcc-optb-expr/v2\0str:"
                },
                &(s.len() as u64).to_le_bytes(),
                s.as_bytes(),
            ])
        }
    })
}
fn hash_expr_and_deps<E: AstEnvView + ?Sized>(
    env: &E,
    id: u64,
    h: &mut blake3::Hasher,
    lm: &mut BTreeMap<u64, [u8; 32]>,
    em: &mut BTreeMap<u64, [u8; 32]>,
    deps: &mut Option<&mut BTreeSet<u32>>,
) -> Result<(), OptionBNoStdError> {
    h.update(&compute_expr_merkle_in_env(env, id, lm, em, 0)?);
    if let Some(d) = deps.as_deref_mut() {
        collect_expr_deps_in_env(env, id, false, d)?;
    }
    Ok(())
}
pub(crate) fn compute_level_merkle_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    id: u64,
    lm: &mut BTreeMap<u64, [u8; 32]>,
    depth: usize,
) -> Result<[u8; 32], OptionBNoStdError> {
    req_optb!(
        depth <= MAX_NOSTD_EXPR_DEPTH,
        E_NOSTD_OPTB_PARSE_INVALID,
        "level digest depth"
    );
    if let Some(&d) = lm.get(&id) {
        return Ok(d);
    }
    let d = hash_level_with(
        env.get_level_view(id)
            .ok_or_else(|| perr(format!("dangling level 0x{id:x}")))?,
        |a| compute_level_merkle_in_env(env, a, lm, depth + 1),
        |n, h| env.hash_name_view(n, h),
    )?;
    lm.insert(id, d);
    Ok(d)
}
pub(crate) fn compute_expr_merkle_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    id: u64,
    lm: &mut BTreeMap<u64, [u8; 32]>,
    em: &mut BTreeMap<u64, [u8; 32]>,
    depth: usize,
) -> Result<[u8; 32], OptionBNoStdError> {
    req_optb!(
        depth <= MAX_NOSTD_EXPR_DEPTH,
        E_NOSTD_OPTB_PARSE_INVALID,
        "expr digest depth"
    );
    if let Some(d) = env
        .cached_expr_digest_view(id)
        .or_else(|| em.get(&id).copied())
    {
        return Ok(d);
    }
    let expr = env
        .get_expr_view(id)
        .ok_or_else(|| perr(format!("dangling expr 0x{id:x}")))?;
    let d = hash_expr_with(
        expr,
        |is_lvl, child| {
            if is_lvl {
                compute_level_merkle_in_env(env, child, lm, 0)
            } else {
                compute_expr_merkle_in_env(env, child, lm, em, depth + 1)
            }
        },
        |n, h| env.hash_name_view(n, h),
    )?;
    em.insert(id, d);
    Ok(d)
}
pub(crate) fn hash_decl_detail_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    detail: &ExportDeclDetail,
    mode: DeclDetailHashMode,
    h: &mut blake3::Hasher,
    lm: &mut BTreeMap<u64, [u8; 32]>,
    em: &mut BTreeMap<u64, [u8; 32]>,
    mut deps: Option<&mut BTreeSet<u32>>,
) -> Result<(), OptionBNoStdError> {
    let (mc, optb) = (
        matches!(mode, DeclDetailHashMode::MeaningClosure),
        matches!(mode, DeclDetailHashMode::OptB),
    );
    let tag = |o: &'static [u8], n: &'static [u8], m: &'static [u8]| {
        if optb {
            o
        } else if mc {
            m
        } else {
            n
        }
    };
    match detail {
        ExportDeclDetail::Axiom => {
            h.update(tag(b"detail:none\0", b"detail:axiom\0", b"axiom"));
        }
        ExportDeclDetail::Thm => {
            h.update(tag(b"detail:none\0", b"detail:thm\0", b"thm"));
        }
        ExportDeclDetail::Opaque => {
            h.update(tag(b"detail:none\0", b"detail:opaque\0", b"opaque"));
        }
        ExportDeclDetail::Def { hints } => {
            h.update(tag(b"detail:def\0", b"detail:def\0", b"def"));
            match *hints {
                ReducibilityHint::Opaque => {
                    h.update(if optb { b"opaque\0" } else { &[0] });
                }
                ReducibilityHint::Abbrev => {
                    h.update(if optb { b"abbrev\0" } else { &[1] });
                }
                ReducibilityHint::Regular(v) => {
                    h.update(if optb { b"regular\0" } else { &[2] });
                    hash_u32(h, v);
                }
            }
        }
        ExportDeclDetail::Quot { quot_kind } => {
            h.update(tag(b"detail:quot\0", b"detail:quot\0", b"quot"));
            if optb {
                h.update(match quot_kind {
                    QuotKind::Type => b"type\0",
                    QuotKind::Ctor => b"ctor\0",
                    QuotKind::Lift => b"lift\0",
                    QuotKind::Ind => b"ind\0",
                });
            } else {
                h.update(&[quot_kind.tag()]);
            }
        }
        ExportDeclDetail::Ind {
            num_params,
            num_indices,
            all,
            ctors,
            is_rec,
            is_reflexive,
            num_nested,
        } => {
            h.update(if mc { b"ind" } else { b"detail:ind\0" });
            hash_u64(h, *num_params);
            hash_u64(h, *num_indices);
            if mc {
                hash_name_list_in_env(env, all, h);
                hash_name_list_in_env(env, ctors, h);
            }
            h.update(&[u8::from(*is_rec), u8::from(*is_reflexive)]);
            hash_u64(h, *num_nested);
            if !mc {
                hash_name_list_in_env(env, all, h);
                hash_name_list_in_env(env, ctors, h);
            }
        }
        ExportDeclDetail::Ctor {
            induct,
            cidx,
            num_params,
            num_fields,
        } => {
            h.update(if mc { b"ctor" } else { b"detail:ctor\0" });
            env.hash_name_view(*induct, h);
            for v in [*cidx, *num_params, *num_fields] {
                hash_u64(h, v);
            }
        }
        ExportDeclDetail::Rec {
            all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
        } => {
            h.update(if mc { b"rec" } else { b"detail:rec\0" });
            if mc {
                hash_name_list_in_env(env, all, h);
            }
            for v in [*num_params, *num_indices, *num_motives, *num_minors] {
                hash_u64(h, v);
            }
            h.update(&[u8::from(*k)]);
            if !mc {
                hash_name_list_in_env(env, all, h);
            }
            hash_u64(h, rules.len() as u64);
            for &ExportRecRule { ctor, nfields, rhs } in rules {
                env.hash_name_view(ctor, h);
                hash_u64(h, nfields);
                hash_expr_and_deps(env, rhs, h, lm, em, &mut deps)?;
            }
        }
    }
    Ok(())
}
fn hash_decl_header_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    domain: &str,
    decl_id: u32,
    decl: &ExportDecl,
    h: &mut blake3::Hasher,
    lm: &mut BTreeMap<u64, [u8; 32]>,
    em: &mut BTreeMap<u64, [u8; 32]>,
    mut deps: Option<&mut BTreeSet<u32>>,
) -> Result<(), OptionBNoStdError> {
    let ExportDecl {
        name: _,
        kind,
        ref level_params,
        type_expr,
        value_expr,
        detail: _,
    } = *decl;
    hash_cstr(h, domain);
    hash_cstr(h, kind.as_str());
    env.hash_name_view(decl_id, h);
    hash_name_list_in_env(env, level_params, h);
    hash_expr_and_deps(env, type_expr, h, lm, em, &mut deps)?;
    match value_expr {
        Some(v) => {
            h.update(&[1]);
            hash_expr_and_deps(env, v, h, lm, em, &mut deps)?;
        }
        None => {
            h.update(&[0]);
        }
    }
    Ok(())
}
pub(crate) fn compute_transitive_decl_digest_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    name: u32,
    ctx: &mut ExportDeclDigestCtx,
    lm: &mut BTreeMap<u64, [u8; 32]>,
    em: &mut BTreeMap<u64, [u8; 32]>,
    depth: usize,
    include_detail: bool,
) -> Result<([u8; 32], bool), OptionBNoStdError> {
    req_optb!(
        depth <= MAX_NOSTD_EXPR_DEPTH,
        E_NOSTD_OPTB_PARSE_INVALID,
        "decl depth exceeded"
    );
    if ctx.visiting.contains(&name) {
        let mut cyc = blake3::Hasher::new();
        cyc.update(b"noble-pcc-optb-cycle/v1\0");
        env.hash_name_view(name, &mut cyc);
        return Ok((*cyc.finalize().as_bytes(), true));
    }
    if let Some(&cached) = ctx.decl_memo.get(&name) {
        ctx.authorized.insert(name);
        return Ok((cached, false));
    }
    let decl = env.get_decl_view(name).ok_or_else(|| {
        OptionBNoStdError::new(
            E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
            format!("decl `{}` absent", env.display_name_view(name)),
        )
    })?;
    ctx.visiting.insert(name);
    ctx.authorized.insert(name);
    let (mut h, mut deps) = (blake3::Hasher::new(), BTreeSet::new());
    hash_decl_header_in_env(
        env,
        OPTB_BASE_DECL_DIGEST_DOMAIN,
        name,
        decl,
        &mut h,
        lm,
        em,
        Some(&mut deps),
    )?;
    if include_detail {
        hash_decl_detail_in_env(
            env,
            &decl.detail,
            DeclDetailHashMode::OptB,
            &mut h,
            lm,
            em,
            Some(&mut deps),
        )?;
    }
    if let Some(siblings) = env.inductive_siblings_view(name) {
        for &sib in siblings {
            ctx.authorized.insert(sib);
            if sib == name {
                continue;
            }
            if let Some(ExportDecl {
                name: _,
                kind: sk,
                level_params: ref slps,
                type_expr: sty,
                value_expr: _,
                detail: ref sdet,
            }) = env.get_decl_view(sib)
            {
                h.update(b"ind-sib:");
                hash_cstr(&mut h, sk.as_str());
                env.hash_name_view(sib, &mut h);
                hash_name_list_in_env(env, slps, &mut h);
                hash_expr_and_deps(env, *sty, &mut h, lm, em, &mut Some(&mut deps))?;
                if include_detail {
                    hash_decl_detail_in_env(
                        env,
                        sdet,
                        DeclDetailHashMode::OptB,
                        &mut h,
                        lm,
                        em,
                        Some(&mut deps),
                    )?;
                }
            }
        }
        for &sib in siblings {
            deps.remove(&sib);
        }
    }
    if include_detail {
        deps.remove(&name);
    }
    let mut ord: Vec<u32> = deps.into_iter().collect();
    ord.sort_by(|&a, &b| env.cmp_names_view(a, b));
    let mut hit_cycle = false;
    hash_u64(&mut h, ord.len() as u64);
    for dep in ord {
        if env.get_decl_view(dep).is_some() {
            let (dd, dc) = compute_transitive_decl_digest_in_env(
                env,
                dep,
                ctx,
                lm,
                em,
                depth + 1,
                include_detail,
            )?;
            hit_cycle |= dc;
            h.update(b"dep:");
            env.hash_name_view(dep, &mut h);
            h.update(&dd);
        } else {
            h.update(b"ext:");
            env.hash_name_view(dep, &mut h);
        }
    }
    ctx.visiting.remove(&name);
    let d = *h.finalize().as_bytes();
    if !hit_cycle {
        ctx.decl_memo.insert(name, d);
    }
    Ok((d, hit_cycle))
}
fn resolve_lexical_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    mut id: u64,
    mut lenv: Option<Rc<ByteEvalEnv>>,
    expand_lets: bool,
) -> Result<ByteEvalTerm, OptionBNoStdError> {
    let aerr = |m: &str| OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, m);
    for _ in 0..=MAX_NOSTD_EXPR_DEPTH {
        id = strip_mdata_in_env(env, id);
        match env.get_expr_view(id) {
            Some(ExportExpr::BVar(idx)) => {
                let mut s = usize::try_from(*idx).map_err(|_| aerr("BVar overflow"))?;
                let mut c = lenv.as_ref();
                while s > 0 {
                    c = c.and_then(|n| n.parent.as_ref());
                    s -= 1;
                }
                let node = c.ok_or_else(|| aerr("unbound BVar"))?;
                id = node.val_id;
                lenv = node.val_env.clone();
            }
            Some(ExportExpr::LetE {
                decl_name: _,
                ty: _,
                val,
                body,
                nondep: _,
            }) if expand_lets => {
                lenv = Some(Rc::new(ByteEvalEnv {
                    val_id: *val,
                    val_env: lenv.clone(),
                    parent: lenv,
                }));
                id = *body;
            }
            _ => return Ok((id, lenv)),
        }
    }
    art_err("lexical depth exceeded")
}
fn collect_app_spine_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    mut id: u64,
    mut lenv: Option<Rc<ByteEvalEnv>>,
    expand_lets: bool,
) -> Result<(u64, Vec<ByteEvalTerm>), OptionBNoStdError> {
    let mut args = Vec::with_capacity(8);
    for _ in 0..=MAX_NOSTD_EXPR_DEPTH {
        (id, lenv) = resolve_lexical_in_env(env, id, lenv, expand_lets)?;
        if let Some(ExportExpr::App { fn_expr, arg_expr }) = env.get_expr_view(id) {
            args.push((*arg_expr, lenv.clone()));
            id = *fn_expr;
        } else {
            args.reverse();
            return Ok((id, args));
        }
    }
    art_err("App spine depth exceeded")
}
fn const_name_in_env<E: AstEnvView + ?Sized>(env: &E, id: u64) -> Option<u32> {
    match env.get_expr_view(id) {
        Some(ExportExpr::Const { name, us: _ }) => Some(*name),
        _ => None,
    }
}
fn expect_const_app<E: AstEnvView + ?Sized>(
    env: &E,
    term: &ByteEvalTerm,
    exp: &str,
    arity: usize,
    lvl0: bool,
    lets: bool,
    chk: &impl Fn(u32, &str) -> Result<(), OptionBNoStdError>,
) -> Result<Vec<ByteEvalTerm>, OptionBNoStdError> {
    let (head, args) = collect_app_spine_in_env(env, term.0, term.1.clone(), lets)?;
    let Some(ExportExpr::Const { name, us }) = env.get_expr_view(head) else {
        return art_err(format!("expected `{exp}`"));
    };
    req_optb!(
        env.name_matches_dotted(*name, exp)
            && args.len() == arity
            && (!lvl0
                || exp != "List"
                || matches!(us.as_slice(), [l] if env.get_level_view(*l) == Some(ExportLevel::Zero))),
        E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
        format!("expected `{exp}`/{arity}")
    );
    chk(*name, exp)?;
    Ok(args)
}
pub(crate) fn verify_elem_type_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    term: &ByteEvalTerm,
    layout: ByteListLayout,
    lvl0: bool,
    lets: bool,
    chk: &impl Fn(u32, &str) -> Result<(), OptionBNoStdError>,
) -> Result<(), OptionBNoStdError> {
    match layout {
        ByteListLayout::FlatU8 => {
            expect_const_app(env, term, "UInt8", 0, lvl0, lets, chk).map(|_| ())
        }
        ByteListLayout::ChunkedListU8 => {
            verify_list_type_in_env(env, term, ByteListLayout::FlatU8, lvl0, lets, chk)
        }
    }
}
pub(crate) fn verify_list_type_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    term: &ByteEvalTerm,
    layout: ByteListLayout,
    lvl0: bool,
    lets: bool,
    chk: &impl Fn(u32, &str) -> Result<(), OptionBNoStdError>,
) -> Result<(), OptionBNoStdError> {
    let args = expect_const_app(env, term, "List", 1, lvl0, lets, chk)?;
    verify_elem_type_in_env(env, &args[0], layout, lvl0, lets, chk)
}
fn decode_nat_lit<E: AstEnvView + ?Sized>(
    env: &E,
    term: &ByteEvalTerm,
    allow_zero: bool,
    chk: &impl Fn(u32, &str) -> Result<(), OptionBNoStdError>,
) -> Result<String, OptionBNoStdError> {
    let (nid, _) = resolve_lexical_in_env(env, term.0, term.1.clone(), allow_zero)?;
    match env.get_expr_view(nid) {
        Some(ExportExpr::Lit(ExportLit::NatVal(s))) if is_canonical_decimal_nat(s) => Ok(s.clone()),
        Some(ExportExpr::Const { name, us: _ })
            if allow_zero && env.name_matches_dotted(*name, "Nat.zero") =>
        {
            chk(*name, "Nat.zero")?;
            Ok("0".to_string())
        }
        _ => art_err("expected Nat literal"),
    }
}
pub(crate) fn decode_bytes_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    root_id: u64,
    layout: ByteListLayout,
    strict_nld1: bool,
    chk: &impl Fn(u32, &str) -> Result<(), OptionBNoStdError>,
) -> Result<Vec<u8>, OptionBNoStdError> {
    let (lets, mut out, mut stack, mut steps) = (
        !strict_nld1,
        Vec::new(),
        vec![(root_id, None::<Rc<ByteEvalEnv>>, layout)],
        0usize,
    );
    let mono_val = |nm: u32| {
        (!strict_nld1)
            .then(|| {
                env.get_decl_view(nm)
                    .filter(|d| d.kind == ExportDeclKind::Def && d.level_params.is_empty())
                    .and_then(|d| d.value_expr)
            })
            .flatten()
    };
    while let Some((raw_id, raw_env, cl)) = stack.pop() {
        steps += 1;
        req_optb!(
            steps <= 4_000_000,
            E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
            "byte list step limit"
        );
        let (id, lenv) = if strict_nld1 {
            let (id, lenv) = resolve_lexical_in_env(env, raw_id, raw_env, false)?;
            if let Some(ExportExpr::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            }) = env.get_expr_view(id)
            {
                verify_list_type_in_env(env, &(*ty, None), cl, true, false, chk)?;
                stack.push((
                    *body,
                    Some(Rc::new(ByteEvalEnv {
                        val_id: *val,
                        val_env: lenv.clone(),
                        parent: lenv,
                    })),
                    cl,
                ));
                continue;
            }
            (id, lenv)
        } else {
            (raw_id, raw_env)
        };
        let (head, args) = collect_app_spine_in_env(env, id, lenv, lets)?;
        let Some(nm) = const_name_in_env(env, head) else {
            return art_err("non-const head");
        };
        let disp = env.display_name_view(nm);
        match (disp.as_str(), args.len(), cl) {
            ("List.nil", 1, _) => {
                chk(nm, "List.nil")?;
                verify_elem_type_in_env(env, &args[0], cl, strict_nld1, lets, chk)?;
            }
            ("List.cons", 3, _) => {
                chk(nm, "List.cons")?;
                verify_elem_type_in_env(env, &args[0], cl, strict_nld1, lets, chk)?;
                stack.push((args[2].0, args[2].1.clone(), cl));
                match cl {
                    ByteListLayout::ChunkedListU8 => {
                        stack.push((args[1].0, args[1].1.clone(), ByteListLayout::FlatU8))
                    }
                    ByteListLayout::FlatU8 => {
                        req_optb!(
                            out.len() < MAX_NOSTD_DECODED_ARTIFACT_BYTES,
                            E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                            "1 MiB cap"
                        );
                        out.push(decode_u8_in_env(
                            env,
                            args[1].0,
                            args[1].1.clone(),
                            strict_nld1,
                            chk,
                            &mono_val,
                        )?);
                    }
                }
            }
            ("List.flatten", 2, ByteListLayout::FlatU8) if !strict_nld1 => {
                chk(nm, "List.flatten")?;
                verify_elem_type_in_env(env, &args[0], ByteListLayout::FlatU8, false, true, chk)?;
                stack.push((args[1].0, args[1].1.clone(), ByteListLayout::ChunkedListU8));
            }
            ("List.append", 3, _) if !strict_nld1 => {
                chk(nm, "List.append")?;
                verify_elem_type_in_env(env, &args[0], cl, false, true, chk)?;
                stack.extend([
                    (args[2].0, args[2].1.clone(), cl),
                    (args[1].0, args[1].1.clone(), cl),
                ]);
            }
            ("HAppend.hAppend", 6, _) if !strict_nld1 => {
                chk(nm, "HAppend.hAppend")?;
                for a in &args[0..3] {
                    verify_list_type_in_env(env, a, cl, false, true, chk)?;
                }
                let ia =
                    expect_const_app(env, &args[3], "instHAppendOfAppend", 2, false, true, chk)?;
                verify_list_type_in_env(env, &ia[0], cl, false, true, chk)?;
                let la = expect_const_app(env, &ia[1], "List.instAppend", 1, false, true, chk)?;
                verify_elem_type_in_env(env, &la[0], cl, false, true, chk)?;
                stack.extend([
                    (args[5].0, args[5].1.clone(), cl),
                    (args[4].0, args[4].1.clone(), cl),
                ]);
            }
            (_, 0, _) if !strict_nld1 => match mono_val(nm) {
                Some(v) => stack.push((v, None, cl)),
                None => return art_err(format!("bad ctor `{disp}`")),
            },
            _ => return art_err(format!("bad ctor `{disp}`")),
        }
    }
    Ok(out)
}
fn decode_u8_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    expr_id: u64,
    init_env: Option<Rc<ByteEvalEnv>>,
    strict_nld1: bool,
    chk: &impl Fn(u32, &str) -> Result<(), OptionBNoStdError>,
    mono_val: &impl Fn(u32) -> Option<u64>,
) -> Result<u8, OptionBNoStdError> {
    let (lets, mut cur) = (!strict_nld1, (expr_id, init_env));
    for step in 0..16 {
        cur = resolve_lexical_in_env(env, cur.0, cur.1, lets)?;
        if !strict_nld1 || step > 0 {
            if let Some(ExportExpr::Lit(ExportLit::NatVal(s))) = env.get_expr_view(cur.0) {
                return s.parse::<u8>().map_err(|_| {
                    OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "byte OOB")
                });
            }
        }
        let (head, args) = collect_app_spine_in_env(env, cur.0, cur.1, lets)?;
        let Some(nm) = const_name_in_env(env, head) else {
            break;
        };
        if env.name_matches_dotted(nm, "OfNat.ofNat") && args.len() == 3 {
            chk(nm, "OfNat.ofNat")?;
            let (th, targs) = collect_app_spine_in_env(env, args[0].0, args[0].1.clone(), lets)?;
            let Some(ty_nm) = targs
                .is_empty()
                .then(|| const_name_in_env(env, th))
                .flatten()
            else {
                return art_err("bad OfNat target");
            };
            let exp_inst = if env.name_matches_dotted(ty_nm, "UInt8") {
                "UInt8.instOfNat"
            } else if !strict_nld1 && env.name_matches_dotted(ty_nm, "Nat") {
                "instOfNatNat"
            } else {
                return art_err("bad OfNat target");
            };
            chk(ty_nm, "OfNat target")?;
            let ls = decode_nat_lit(env, &args[1], lets, chk)?;
            let ia = expect_const_app(env, &args[2], exp_inst, 1, false, lets, chk)?;
            req_optb!(
                decode_nat_lit(env, &ia[0], lets, chk)? == ls,
                E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                "OfNat literal mismatch"
            );
            if strict_nld1 {
                return ls.parse::<u8>().map_err(|_| {
                    OptionBNoStdError::new(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, "byte OOB")
                });
            }
            cur = args[1].clone();
            continue;
        }
        if strict_nld1 {
            break;
        }
        if args.len() == 1
            && ["UInt8.ofNat", "UInt8.mk", "UInt8.ofBitVec"]
                .iter()
                .any(|&c| env.name_matches_dotted(nm, c))
        {
            chk(nm, "UInt8 ctor")?;
            cur = args[0].clone();
            continue;
        }
        if env.name_matches_dotted(nm, "BitVec.ofNat") && args.len() == 2 {
            chk(nm, "BitVec.ofNat")?;
            let (wh, wa) = collect_app_spine_in_env(env, args[0].0, args[0].1.clone(), true)?;
            if wa.is_empty() {
                req_optb!(
                    matches!(env.get_expr_view(wh), Some(ExportExpr::Lit(ExportLit::NatVal(s))) if s == "8"),
                    E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                    "BitVec width != 8"
                );
            } else {
                let oa = expect_const_app(env, &args[0], "OfNat.ofNat", 3, false, true, chk)?;
                let _ = expect_const_app(env, &oa[0], "Nat", 0, false, true, chk)?;
                let ia = expect_const_app(env, &oa[2], "instOfNatNat", 1, false, true, chk)?;
                req_optb!(
                    decode_nat_lit(env, &oa[1], true, chk)? == "8"
                        && decode_nat_lit(env, &ia[0], true, chk)? == "8",
                    E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                    "BitVec width != 8"
                );
            }
            cur = args[1].clone();
            continue;
        }
        if env.name_matches_dotted(nm, "Nat.zero") && args.is_empty() {
            chk(nm, "Nat.zero")?;
            return Ok(0);
        }
        if args.is_empty() {
            if let Some(v) = mono_val(nm) {
                cur = (v, None);
                continue;
            }
        }
        break;
    }
    art_err("unable to decode UInt8")
}
impl_getters!(ExportDag {
    cref names: ExportNameArena,
    cref decls: BTreeMap<u32, ExportDecl>,
    ref decl_order: [u32],
    cref axioms: BTreeSet<u32>,
    copy top_level_decl_count: usize,
    copy raw_blake3: [u8; 32],
});
impl ExportDag {
    pub fn new_empty() -> Self {
        Self {
            names: ExportNameArena::new(),
            levels: BTreeMap::from([(
                0,
                LevelRecord {
                    level: ExportLevel::Zero,
                    digest: blake3_bytes(b"noble-pcc-optb-level/v1\0zero"),
                    nat_val: 0,
                },
            )]),
            exprs: ChunkedExprMap::new(),
            decls: BTreeMap::new(),
            decl_order: Vec::new(),
            inductive_siblings: BTreeMap::new(),
            axioms: BTreeSet::new(),
            format_version: None,
            top_level_decl_count: 0,
            raw_blake3: [0u8; 32],
        }
    }
    pub fn finish_raw_blake3(&mut self, raw_blake3: [u8; 32]) {
        self.raw_blake3 = raw_blake3;
    }
    pub fn parse_ndjson(raw_ndjson: &[u8], max_bytes: usize) -> Result<Self, OptionBNoStdError> {
        req_optb!(
            !raw_ndjson.is_empty() && raw_ndjson.len() <= max_bytes,
            E_NOSTD_OPTB_PARSE_INVALID,
            "NDJSON empty or exceeds byte limit"
        );
        let (mut dag, mut any) = (Self::new_empty(), false);
        for (idx, line) in raw_ndjson.split(|&b| b == b'\n').enumerate() {
            if dag.ingest_ndjson_line(line, idx + 1)? {
                any = true;
            }
        }
        req_optb!(any, E_NOSTD_OPTB_PARSE_INVALID, "NDJSON empty");
        dag.finish_raw_blake3(blake3_bytes(raw_ndjson));
        Ok(dag)
    }
    pub fn ingest_ndjson_line(
        &mut self,
        raw_line: &[u8],
        line: usize,
    ) -> Result<bool, OptionBNoStdError> {
        let s = raw_line.strip_suffix(b"\n").unwrap_or(raw_line);
        let s = s.strip_suffix(b"\r").unwrap_or(s);
        let frame = match verify_ndjson_line_frame(
            s,
            MAX_NOSTD_NDJSON_LINE_BYTES - (raw_line.len() - s.len()),
        ) {
            Ok(f) => f,
            Err(NdjsonCoreError::EmptyLine) => return Ok(false),
            Err(e) => return Err(perr(format!("NDJSON L{line}: {e:?} (byte limit / frame)"))),
        };
        let trimmed = core::str::from_utf8(&s[frame.object_start()..frame.object_end()])
            .map_err(|_| perr(format!("L{line} bad UTF-8")))?;
        let Self {
            names,
            levels,
            exprs,
            decls,
            decl_order,
            inductive_siblings,
            axioms,
            format_version,
            top_level_decl_count,
            raw_blake3: _,
        } = self;
        let (
            mut cur,
            mut has_meta,
            mut decl_matched,
            mut in_id,
            mut in_name,
            mut il_id,
            mut il_val,
            mut ie_id,
            mut ie_expr,
        ) = (
            NdjsonCursor::new(trimmed, line),
            false,
            false,
            None,
            None,
            None,
            None,
            None,
            None,
        );
        let top_keys = cur.parse_object(0, |c, key| match key {
            "meta" => {
                has_meta = true;
                let mut ver = None;
                c.parse_object(1, |mc, mk| {
                    if mk == "format" {
                        mc.parse_object(2, |fc, fk| {
                            if fk == "version" {
                                ver = Some(fc.parse_string_cow()?.into_owned());
                                Ok(())
                            } else {
                                fc.skip_value(3)
                            }
                        })
                        .map(|_| ())
                    } else {
                        mc.skip_value(2)
                    }
                })?;
                *format_version = Some(req_f(ver, "meta.format.version", line)?);
                Ok(())
            }
            "in" => {
                in_id = Some(c.parse_u64()?);
                Ok(())
            }
            "il" => {
                il_id = Some(c.parse_u64()?);
                Ok(())
            }
            "ie" => {
                ie_id = Some(c.parse_u64()?);
                Ok(())
            }
            "bvar" => {
                ie_expr = Some(ExportExpr::BVar(c.parse_u64()?));
                Ok(())
            }
            "sort" => {
                ie_expr = Some(ExportExpr::Sort(c.parse_u64()?));
                Ok(())
            }
            "str" => {
                let (mut pre, mut tail) = (None, None);
                c.parse_object(1, |sc, sk| match sk {
                    "pre" => {
                        pre = Some(sc.parse_u64()?);
                        Ok(())
                    }
                    "str" => {
                        tail = Some(sc.parse_string_cow()?.into_owned());
                        Ok(())
                    }
                    _ => sc.skip_value(2),
                })?;
                let (pid, ts) = (req_f(pre, "str.pre", line)?, req_f(tail, "str.str", line)?);
                let popt = names.get_by_export_id(pid);
                check_parent_ref_strictly_prior(in_id.unwrap_or(0), pid, popt.is_some())
                    .map_err(|_| perr(format!("bad pre {pid} L{line}")))?;
                req_optb!(
                    validate_export_str_segment(ts.as_bytes()).is_ok(),
                    E_NOSTD_OPTB_PARSE_INVALID,
                    format!("illegal seg `{ts}` L{line}")
                );
                in_name = Some(names.intern(
                    req_f(popt, "unknown pre", line)?,
                    SEG_STR,
                    ts.as_bytes(),
                    0,
                )?);
                Ok(())
            }
            "num" => {
                let [pre, ni] = parse_u64_fields(c, 1, ["pre", "i"])?;
                in_name = Some(names.intern(
                    res_name(names, req_f(pre, "num.pre", line)?, "num.pre", line)?,
                    SEG_NUM,
                    &[],
                    req_f(ni, "num.i", line)?,
                )?);
                Ok(())
            }
            "succ" | "max" | "imax" | "param" => {
                let nid = il_id.unwrap_or(0);
                let (level, nat_val) = match key {
                    "succ" => {
                        let a = c.parse_u64()?;
                        let nv = lookup_lvl(levels, nid, a, line)?.nat_val;
                        (
                            ExportLevel::Succ(a),
                            if nv < u32::MAX - 1 { nv + 1 } else { u32::MAX },
                        )
                    }
                    "max" | "imax" => {
                        let (a, b) = c.parse_u64_pair(1)?;
                        (
                            if key == "max" {
                                ExportLevel::Max(a, b)
                            } else {
                                ExportLevel::IMax(a, b)
                            },
                            u32::MAX,
                        )
                    }
                    _ => (
                        ExportLevel::Param(res_name(names, c.parse_u64()?, "param", line)?),
                        u32::MAX,
                    ),
                };
                il_val = Some(LevelRecord {
                    level,
                    digest: hash_level_with(
                        level,
                        |rid| Ok(lookup_lvl(levels, nid, rid, line)?.digest),
                        |n, h| names.hash_into(n, h),
                    )?,
                    nat_val,
                });
                Ok(())
            }
            "const" => {
                let (mut nopt, mut uopt) = (None, None);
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
                ie_expr = Some(ExportExpr::Const {
                    name: res_name(names, req_f(nopt, "const.name", line)?, "const", line)?,
                    us: req_f(uopt, "const.us", line)?,
                });
                Ok(())
            }
            "app" => {
                let [fid, aid] = parse_u64_fields(c, 1, ["fn", "arg"])?;
                ie_expr = Some(ExportExpr::App {
                    fn_expr: req_f(fid, "app.fn", line)?,
                    arg_expr: req_f(aid, "app.arg", line)?,
                });
                Ok(())
            }
            "mdata" => {
                let [inner] = parse_u64_fields(c, 1, ["expr"])?;
                ie_expr = Some(ExportExpr::MData {
                    inner: req_f(inner, "mdata.expr", line)?,
                });
                Ok(())
            }
            "lam" | "forallE" | "letE" => {
                let (mut bn, mut bi, mut ty, mut val, mut body, mut nondep) =
                    (None, BinderInfo::Default, None, None, None, false);
                c.parse_object(1, |xc, xk| match xk {
                    "name" => {
                        bn = Some(xc.parse_u64()?);
                        Ok(())
                    }
                    "binderInfo" => {
                        bi = match xc.parse_string_cow()?.as_ref() {
                            "default" => BinderInfo::Default,
                            "implicit" => BinderInfo::Implicit,
                            "strictImplicit" => BinderInfo::StrictImplicit,
                            "instImplicit" => BinderInfo::InstImplicit,
                            s => return Err(perr(format!("bad binderInfo `{s}`"))),
                        };
                        Ok(())
                    }
                    "type" => {
                        ty = Some(xc.parse_u64()?);
                        Ok(())
                    }
                    "value" => {
                        val = Some(xc.parse_u64()?);
                        Ok(())
                    }
                    "body" => {
                        body = Some(xc.parse_u64()?);
                        Ok(())
                    }
                    "nondep" => {
                        nondep = xc.parse_bool()?;
                        Ok(())
                    }
                    _ => xc.skip_value(2),
                })?;
                let (t, b, bname) = (
                    req_f(ty, key, line)?,
                    req_f(body, key, line)?,
                    match bn {
                        Some(n) => res_name(names, n, key, line)?,
                        None => 0,
                    },
                );
                ie_expr = Some(if key == "letE" {
                    ExportExpr::LetE {
                        decl_name: bname,
                        ty: t,
                        val: req_f(val, "letE.val", line)?,
                        body: b,
                        nondep,
                    }
                } else if key == "lam" {
                    ExportExpr::Lam {
                        binder_name: bname,
                        binder_info: bi,
                        ty: t,
                        body: b,
                    }
                } else {
                    ExportExpr::ForallE {
                        binder_name: bname,
                        binder_info: bi,
                        ty: t,
                        body: b,
                    }
                });
                Ok(())
            }
            "proj" => {
                let [tn, ix, se] = parse_u64_fields(c, 1, ["typeName", "idx", "struct"])?;
                ie_expr = Some(ExportExpr::Proj {
                    type_name: res_name(names, req_f(tn, "proj.typeName", line)?, "proj", line)?,
                    idx: req_f(ix, "proj.idx", line)?,
                    struct_expr: req_f(se, "proj.struct", line)?,
                });
                Ok(())
            }
            "natVal" | "strVal" => {
                let (s, is_nat) = (c.parse_string_cow()?.into_owned(), key == "natVal");
                if is_nat {
                    req_optb!(
                        is_canonical_decimal_nat(&s),
                        E_NOSTD_OPTB_INVALID_NAT_LIT,
                        format!("bad natVal `{s}`")
                    );
                }
                ie_expr = Some(ExportExpr::Lit(if is_nat {
                    ExportLit::NatVal(s)
                } else {
                    ExportLit::StrVal(s)
                }));
                Ok(())
            }
            "inductive" => {
                decl_matched = true;
                let (mut is_block, mut btypes, mut bmembers, mut f) =
                    (false, Vec::new(), Vec::new(), ParsedDeclFields::default());
                c.parse_object(1, |ic, ik| match ik {
                    "types" | "recs" => {
                        is_block = true;
                        let dk = if ik == "types" {
                            ExportDeclKind::Ind
                        } else {
                            ExportDeclKind::Rec
                        };
                        ic.parse_array(2, |ac, _| {
                            let (nm, d) = ParsedDeclFields::parse(ac, dk, names, false, 3)?;
                            insert_decl(decls, decl_order, names, nm, d)?;
                            if ik == "types" {
                                btypes.push(nm);
                            }
                            bmembers.push(nm);
                            Ok(())
                        })
                        .map(|_| ())
                    }
                    "ctors" => ic
                        .parse_array(2, |ac, _| {
                            ac.skip_ws();
                            if ac.peek() != Some(b'{') {
                                f.ctor_ids.push(ac.parse_u64()?);
                                return Ok(());
                            }
                            is_block = true;
                            let (nm, d) =
                                ParsedDeclFields::parse(ac, ExportDeclKind::Ctor, names, false, 3)?;
                            insert_decl(decls, decl_order, names, nm, d)?;
                            bmembers.push(nm);
                            Ok(())
                        })
                        .map(|_| ()),
                    _ => f.parse_field(ic, ik, names, 1, line),
                })?;
                if is_block {
                    check_export_dag_decl_kind_and_binding(
                        ExportDeclKind::Ind.tag(),
                        f.is_unsafe,
                        false,
                        false,
                        0,
                        false,
                    )
                    .map_err(|_| perr(format!("unsafe ind L{line}")))?;
                    validate_ind_block_decls(decls, &btypes, &bmembers)
                        .map_err(|m| perr(format!("{m} L{line}")))?;
                    for t in btypes {
                        inductive_siblings.insert(t, bmembers.clone());
                    }
                } else {
                    let (nm, d) = f.finish(ExportDeclKind::Ind, names, false, line)?;
                    insert_decl(decls, decl_order, names, nm, d)?;
                }
                *top_level_decl_count += 1;
                Ok(())
            }
            "axiom" | "thm" | "def" | "opaque" | "quot" | "ctor" | "rec" => {
                decl_matched = true;
                let (dk, hv) = match key {
                    "axiom" => (ExportDeclKind::Axiom, false),
                    "thm" => (ExportDeclKind::Thm, true),
                    "def" => (ExportDeclKind::Def, true),
                    "opaque" => (ExportDeclKind::Opaque, true),
                    "quot" => (ExportDeclKind::Quot, false),
                    "ctor" => (ExportDeclKind::Ctor, false),
                    _ => (ExportDeclKind::Rec, false),
                };
                let (nm, d) = ParsedDeclFields::parse(c, dk, names, hv, 1)?;
                if dk == ExportDeclKind::Axiom {
                    axioms.insert(nm);
                }
                insert_decl(decls, decl_order, names, nm, d)?;
                *top_level_decl_count += 1;
                Ok(())
            }
            _ => Err(perr(format!("unknown key `{key}` L{line}"))),
        })?;
        cur.expect_eof()?;
        match (has_meta || decl_matched, in_id, il_id, ie_id) {
            (true, None, None, None) => req_optb!(
                top_keys == 1,
                E_NOSTD_OPTB_PARSE_INVALID,
                format!("L{line} needs 1 key")
            ),
            (false, Some(idx), None, None) => {
                req_optb!(top_keys == 2, E_NOSTD_OPTB_PARSE_INVALID, "in needs 2 keys");
                names.bind_export_id(idx, req_f(in_name, "in", line)?, line)?;
            }
            (false, None, Some(idx), None) => req_optb!(
                top_keys == 2 && levels.insert(idx, req_f(il_val, "il", line)?).is_none(),
                E_NOSTD_OPTB_PARSE_INVALID,
                format!("bad/dup il {idx}")
            ),
            (false, None, None, Some(idx)) => {
                let expr = req_f(ie_expr, "ie", line)?;
                let digest = hash_expr_with(
                    &expr,
                    |is_lvl, id| {
                        if is_lvl {
                            Ok(lookup_lvl(levels, 0, id, line)?.digest)
                        } else {
                            lookup_edig(exprs, idx, id, line)
                        }
                    },
                    |n, h| names.hash_into(n, h),
                )?;
                req_optb!(
                    top_keys == 2 && exprs.insert(idx, ExprRecord { expr, digest }).is_none(),
                    E_NOSTD_OPTB_PARSE_INVALID,
                    format!("bad/dup ie {idx}")
                );
            }
            _ => return Err(perr(format!("bad NDJSON record L{line}"))),
        }
        Ok(true)
    }
    pub fn get_level(&self, id: u64) -> Option<ExportLevel> {
        self.levels.get(&id).map(|r| r.level)
    }
    pub fn level_nat_val(&self, id: u64) -> Option<u64> {
        self.levels
            .get(&id)
            .and_then(|l| (l.nat_val != u32::MAX).then_some(l.nat_val as u64))
    }
    pub fn get_expr(&self, id: u64) -> Option<&ExportExpr> {
        self.exprs.get(&id).map(|r| &r.expr)
    }
    pub fn strip_mdata_id(&self, id: u64) -> Result<u64, OptionBNoStdError> {
        Ok(strip_mdata_in_env(self, id))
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
    pub fn inductive_siblings(&self, ty_name: u32) -> Option<&[u32]> {
        self.inductive_siblings.get(&ty_name).map(Vec::as_slice)
    }
    pub fn format_version(&self) -> Option<&str> {
        self.format_version.as_deref()
    }
    pub fn expr_merkle_digest(&self, id: u64) -> Result<[u8; 32], OptionBNoStdError> {
        self.exprs
            .get(&id)
            .map(|r| r.digest)
            .ok_or_else(|| perr(format!("dangling expr {id}")))
    }
    pub fn expr_references_const(
        &self,
        root_id: u64,
        target_const: &str,
    ) -> Result<bool, OptionBNoStdError> {
        let mut deps = BTreeSet::new();
        collect_expr_deps_in_env(self, root_id, false, &mut deps)?;
        Ok(self
            .names
            .lookup_dotted(target_const)
            .is_some_and(|cid| deps.contains(&cid)))
    }
    pub fn decode_bytes_def_with_base(
        &self,
        def_name: &str,
        layout: ByteListLayout,
        auth: &BTreeSet<u32>,
    ) -> Result<Vec<u8>, OptionBNoStdError> {
        let (_, decl, val_id) =
            resolve_monomorphic_def(self, def_name, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH)?;
        let chk = |nm, r: &str| self.require_authorized_prelude_public(nm, auth, r);
        verify_list_type_in_env(self, &(decl.type_expr, None), layout, false, true, &chk)?;
        decode_bytes_in_env(self, val_id, layout, false, &chk)
    }
    pub fn collect_expr_deps_public(
        &self,
        root_expr_id: u64,
        out: &mut BTreeSet<u32>,
    ) -> Result<(), OptionBNoStdError> {
        collect_expr_deps_in_env(self, root_expr_id, false, out)
    }
    pub fn verify_exact_ast_public(
        &self,
        expr_id: u64,
        expected: &OptionBNoStdExprAst,
        err_code: &'static str,
    ) -> Result<(), OptionBNoStdError> {
        verify_exact_ast_in_env(self, expr_id, expected, err_code, 0)
    }
    pub fn decode_bytes_expr_public(
        &self,
        root_id: u64,
        layout: ByteListLayout,
        auth: &BTreeSet<u32>,
    ) -> Result<Vec<u8>, OptionBNoStdError> {
        decode_bytes_in_env(self, root_id, layout, false, &|nm, r| {
            self.require_authorized_prelude_public(nm, auth, r)
        })
    }
    pub fn require_authorized_prelude_public(
        &self,
        nm: u32,
        auth: &BTreeSet<u32>,
        ctx: &str,
    ) -> Result<(), OptionBNoStdError> {
        req_optb!(
            auth.contains(&nm),
            E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
            format!("unpinned `{}` in {ctx}", self.names.display(nm))
        );
        Ok(())
    }
    pub fn compute_transitive_decl_digest_with_detail(
        &self,
        name: u32,
        ctx: &mut ExportDeclDigestCtx,
        depth: usize,
    ) -> Result<([u8; 32], bool), OptionBNoStdError> {
        compute_transitive_decl_digest_in_env(
            self,
            name,
            ctx,
            &mut BTreeMap::new(),
            &mut BTreeMap::new(),
            depth,
            true,
        )
    }
    pub fn compute_transitive_decl_digest(
        &self,
        decl_name: &str,
    ) -> Result<[u8; 32], OptionBNoStdError> {
        let key = self.names.lookup_dotted(decl_name).ok_or_else(|| {
            OptionBNoStdError::new(
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                format!("decl `{decl_name}` absent"),
            )
        })?;
        Ok(compute_transitive_decl_digest_in_env(
            self,
            key,
            &mut ExportDeclDigestCtx::new(),
            &mut BTreeMap::new(),
            &mut BTreeMap::new(),
            0,
            false,
        )?
        .0)
    }
    pub(crate) fn compute_nested_detail_digest(
        &self,
        decl_id: u32,
    ) -> Result<[u8; 32], OptionBNoStdError> {
        let decl = self.decls.get(&decl_id).ok_or_else(|| {
            OptionBNoStdError::new(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, "decl absent")
        })?;
        req_optb!(
            matches!(
                decl.kind,
                ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec
            ),
            E_NOSTD_OPTB_PARSE_INVALID,
            "nested detail requires Ind/Ctor/Rec"
        );
        let (mut h, mut lm, mut em) = (blake3::Hasher::new(), BTreeMap::new(), BTreeMap::new());
        hash_decl_header_in_env(
            self,
            PINNED_NESTED_DETAIL_DOMAIN,
            decl_id,
            decl,
            &mut h,
            &mut lm,
            &mut em,
            None,
        )?;
        hash_decl_detail_in_env(
            self,
            &decl.detail,
            DeclDetailHashMode::OptB,
            &mut h,
            &mut lm,
            &mut em,
            None,
        )?;
        Ok(*h.finalize().as_bytes())
    }
    pub(crate) fn is_pinned_lean435_nested_decl(&self, decl_id: u32) -> bool {
        let Some(&(_, mh, dh)) = PINNED_LEAN435_NESTED_INDUCTIVE_DECLS
            .iter()
            .find(|&&(n, _, _)| self.names.matches_dotted_str(decl_id, n))
        else {
            return false;
        };
        let (Ok(em), Ok(ed)) = (decode_hex32_strict(mh), decode_hex32_strict(dh)) else {
            return false;
        };
        compute_transitive_decl_digest_in_env(
            self,
            decl_id,
            &mut ExportDeclDigestCtx::new(),
            &mut BTreeMap::new(),
            &mut BTreeMap::new(),
            0,
            false,
        )
        .is_ok_and(|(a, _)| a == em)
            && self
                .compute_nested_detail_digest(decl_id)
                .is_ok_and(|a| a == ed)
    }
}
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
        (0..n).fold(Self::Zero, |c, _| Self::Succ(Box::new(c)))
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBNoStdExprAst {
    BVar(u64),
    Sort(u64),
    Const(String),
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
        args.into_iter().fold(head, Self::app)
    }
    pub(crate) fn visit_consts<E>(
        &self,
        max_nodes: usize,
        on_lim: impl FnOnce() -> E,
        mut f: impl FnMut(&str, bool) -> Result<bool, E>,
    ) -> Result<bool, E> {
        let (mut stack, mut vis) = (vec![self], 0usize);
        while let Some(n) = stack.pop() {
            vis = vis.saturating_add(1);
            if vis > max_nodes {
                return Err(on_lim());
            }
            match n {
                Self::Const(s) | Self::ConstLevels(s, _) => {
                    if f(s, false)? {
                        return Ok(true);
                    }
                }
                Self::App(a, b)
                | Self::Lam { ty: a, body: b }
                | Self::ForallE { ty: a, body: b } => stack.extend([a.as_ref(), b.as_ref()]),
                Self::LetE { ty, val, body } => {
                    stack.extend([ty.as_ref(), val.as_ref(), body.as_ref()])
                }
                Self::Proj {
                    type_name,
                    idx: _,
                    struct_expr,
                } => {
                    if f(type_name, true)? {
                        return Ok(true);
                    }
                    stack.push(struct_expr);
                }
                Self::BVar(_) | Self::Sort(_) | Self::NatVal(_) | Self::StrVal(_) => {}
            }
        }
        Ok(false)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ByteListLayout {
    FlatU8,
    ChunkedListU8,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBNoStdExpectedDefValue {
    ExactDefValueAst(OptionBNoStdExprAst),
    ByteListMatchingBlake3 {
        layout: ByteListLayout,
        expected_blake3: [u8; 32],
        expected_len: usize,
    },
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
impl_getters!(OptionBNoStdAuditReport {
    copy export_blake3: [u8; 32],
    ref format_version: str,
    ref theorem_name: str,
    copy theorem_type_blake3: [u8; 32],
    copy decl_count: usize,
    copy top_level_decl_count: usize,
    ref axioms: [String],
    copy verified_base_decls: usize,
    copy value_bound_defs: usize,
});
mod axiom_witness {
    use super::{check_axiom_name_and_type_pin_sound, ExportDagParseCoreError};
    use alloc::string::String;
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct VerifiedPinnedAxiom {
        name: String,
        digest: [u8; 32],
    }
    impl VerifiedPinnedAxiom {
        pub fn verify(
            name: String,
            digest: [u8; 32],
            ok_name: bool,
            ok_pin: bool,
        ) -> Result<Self, ExportDagParseCoreError> {
            check_axiom_name_and_type_pin_sound(ok_name, ok_pin)?;
            Ok(Self { name, digest })
        }
        pub fn name(&self) -> &str {
            &self.name
        }
        pub const fn digest(&self) -> &[u8; 32] {
            &self.digest
        }
    }
}
pub use axiom_witness::VerifiedPinnedAxiom;
fn verify_axiom_witness(
    name: String,
    actual: [u8; 32],
    ok_name: bool,
    ok_pin: bool,
) -> Result<VerifiedPinnedAxiom, OptionBNoStdError> {
    VerifiedPinnedAxiom::verify(name.clone(), actual, ok_name, ok_pin).map_err(|e| {
        if matches!(e, ExportDagParseCoreError::InvalidRecordEnvelope) {
            OptionBNoStdError::new(
                E_NOSTD_OPTB_FORBIDDEN_AXIOM,
                format!("forbidden axiom `{name}`"),
            )
        } else {
            OptionBNoStdError::new(
                E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                format!(
                    "forged axiom `{name}` Merkle digest `{}`",
                    encode_hex(&actual)
                ),
            )
        }
    })
}
#[derive(Clone, Debug)]
pub struct AxiomPinnedExportDag {
    dag: ExportDag,
    verified_axioms: Vec<String>,
    verified_witnesses: Vec<VerifiedPinnedAxiom>,
}
impl AxiomPinnedExportDag {
    pub fn parse_and_pin_axioms(
        raw_ndjson: &[u8],
        max_bytes: usize,
    ) -> Result<Self, OptionBNoStdError> {
        let (dag, mut ctx, mut mask, mut witnesses) = (
            ExportDag::parse_ndjson(raw_ndjson, max_bytes)?,
            ExportDeclDigestCtx::new(),
            0u8,
            Vec::new(),
        );
        for &ax in &dag.axioms {
            let ax_name = dag.names.display(ax);
            let pin = NOSTD_PINNED_PERMITTED_AXIOM_PINS
                .iter()
                .find(|&&(a, _)| dag.names.matches_dotted_str(ax, a));
            let (actual, bit_opt) = match pin {
                Some(&(_, hex)) => {
                    let p = decode_hex32_strict(hex)?;
                    let (a, _) = compute_transitive_decl_digest_in_env(
                        &dag,
                        ax,
                        &mut ctx,
                        &mut BTreeMap::new(),
                        &mut BTreeMap::new(),
                        0,
                        false,
                    )?;
                    (
                        a,
                        check_export_dag_axiom_whitelist_complete(ax_name.as_bytes(), &a, &p).ok(),
                    )
                }
                None => ([0u8; 32], None),
            };
            let w = verify_axiom_witness(ax_name, actual, pin.is_some(), bit_opt.is_some())?;
            if let Some(bit) = bit_opt {
                mask |= bit;
            }
            witnesses.push(w);
        }
        Ok(Self {
            dag,
            verified_axioms: NOSTD_PERMITTED_AXIOMS
                .iter()
                .enumerate()
                .filter(|&(i, _)| (mask & (1u8 << i)) != 0)
                .map(|(_, a)| (*a).to_string())
                .collect(),
            verified_witnesses: witnesses,
        })
    }
    pub fn dag(&self) -> &ExportDag {
        &self.dag
    }
    pub fn into_dag(self) -> ExportDag {
        self.dag
    }
    pub fn verified_axioms(&self) -> &[String] {
        &self.verified_axioms
    }
    pub fn verified_axiom_witnesses(&self) -> &[VerifiedPinnedAxiom] {
        &self.verified_witnesses
    }
}
pub(crate) fn strip_mdata_in_env<E: AstEnvView + ?Sized>(env: &E, mut id: u64) -> u64 {
    for _ in 0..64 {
        let Some(ExportExpr::MData { inner }) = env.get_expr_view(id) else {
            break;
        };
        id = *inner;
    }
    id
}
pub(crate) fn collect_expr_deps_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    root_id: u64,
    include_lit_types: bool,
    deps: &mut BTreeSet<u32>,
) -> Result<(), OptionBNoStdError> {
    let (mut stack, mut visited) = (vec![root_id], BTreeSet::new());
    while let Some(raw_id) = stack.pop() {
        let id = strip_mdata_in_env(env, raw_id);
        if !visited.insert(id) {
            continue;
        }
        let expr = env
            .get_expr_view(id)
            .ok_or_else(|| perr(format!("dangling expr 0x{id:x}")))?;
        match expr {
            ExportExpr::Const { name: n, us: _ }
            | ExportExpr::Proj {
                type_name: n,
                idx: _,
                struct_expr: _,
            } => {
                deps.insert(*n);
            }
            ExportExpr::Lit(lit) if include_lit_types => {
                if let Some(nm) = env.lookup_dotted_view(match lit {
                    ExportLit::NatVal(_) => "Nat",
                    ExportLit::StrVal(_) => "String",
                }) {
                    deps.insert(nm);
                }
            }
            _ => {}
        }
        push_export_expr_children(expr, &mut stack);
    }
    Ok(())
}
fn level_matches_ast_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    id: u64,
    expected: &OptionBNoStdLevelAst,
    depth: usize,
) -> bool {
    if depth > MAX_NOSTD_EXPR_DEPTH {
        return false;
    }
    let nd = depth + 1;
    match (env.get_level_view(id), expected) {
        (Some(ExportLevel::Zero), OptionBNoStdLevelAst::Zero) => true,
        (Some(ExportLevel::Succ(a)), OptionBNoStdLevelAst::Succ(e)) => {
            level_matches_ast_in_env(env, a, e, nd)
        }
        (Some(ExportLevel::Max(a1, a2)), OptionBNoStdLevelAst::Max(e1, e2))
        | (Some(ExportLevel::IMax(a1, a2)), OptionBNoStdLevelAst::IMax(e1, e2)) => {
            level_matches_ast_in_env(env, a1, e1, nd) && level_matches_ast_in_env(env, a2, e2, nd)
        }
        (Some(ExportLevel::Param(nm)), OptionBNoStdLevelAst::Param(exp)) => {
            env.name_matches_dotted(nm, exp)
        }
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
    req_optb!(
        depth <= MAX_NOSTD_EXPR_DEPTH,
        err_code,
        "AST depth exceeded"
    );
    let expr_id = strip_mdata_in_env(env, expr_id);
    let (actual, nd, mut kids) = (
        env.get_expr_view(expr_id).ok_or_else(|| {
            OptionBNoStdError::new(err_code, format!("dangling expr 0x{expr_id:x}"))
        })?,
        depth + 1,
        [None::<(u64, &OptionBNoStdExprAst)>; 3],
    );
    match (actual, expected) {
        (ExportExpr::BVar(a), OptionBNoStdExprAst::BVar(e)) if a == e => {}
        (ExportExpr::Sort(lid), OptionBNoStdExprAst::Sort(el))
            if env.level_matches_nat_view(*lid, *el) => {}
        (ExportExpr::Lit(ExportLit::NatVal(a)), OptionBNoStdExprAst::NatVal(e)) if a == e => {}
        (ExportExpr::Lit(ExportLit::StrVal(a)), OptionBNoStdExprAst::StrVal(e)) if a == e => {}
        (ExportExpr::Const { name, us: _ }, OptionBNoStdExprAst::Const(en)) => req_optb!(
            env.name_matches_dotted(*name, en),
            err_code,
            "const mismatch"
        ),
        (ExportExpr::Const { name, us }, OptionBNoStdExprAst::ConstLevels(en, eus)) => req_optb!(
            env.name_matches_dotted(*name, en)
                && us.len() == eus.len()
                && us
                    .iter()
                    .zip(eus)
                    .all(|(&al, el)| level_matches_ast_in_env(env, al, el, 0)),
            err_code,
            "const/level mismatch"
        ),
        (
            ExportExpr::App {
                fn_expr: a1,
                arg_expr: a2,
            },
            OptionBNoStdExprAst::App(e1, e2),
        )
        | (
            ExportExpr::Lam {
                binder_name: _,
                binder_info: _,
                ty: a1,
                body: a2,
            },
            OptionBNoStdExprAst::Lam { ty: e1, body: e2 },
        )
        | (
            ExportExpr::ForallE {
                binder_name: _,
                binder_info: _,
                ty: a1,
                body: a2,
            },
            OptionBNoStdExprAst::ForallE { ty: e1, body: e2 },
        ) => {
            kids[0] = Some((*a1, e1));
            kids[1] = Some((*a2, e2));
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
                ty: et,
                val: ev,
                body: eb,
            },
        ) => {
            kids = [Some((*ty, et)), Some((*val, ev)), Some((*body, eb))];
        }
        (
            ExportExpr::Proj {
                type_name,
                idx,
                struct_expr,
            },
            OptionBNoStdExprAst::Proj {
                type_name: etn,
                idx: eidx,
                struct_expr: es,
            },
        ) => {
            req_optb!(
                env.name_matches_dotted(*type_name, etn) && idx == eidx,
                err_code,
                "proj mismatch"
            );
            kids[0] = Some((*struct_expr, es));
        }
        _ => return fail(err_code, format!("AST mismatch at depth {depth}")),
    }
    for (cid, cexp) in kids.into_iter().flatten() {
        verify_exact_ast_in_env(env, cid, cexp, err_code, nd)?;
    }
    Ok(())
}
fn resolve_monomorphic_def<'a>(
    dag: &'a ExportDag,
    name: &str,
    err_code: &'static str,
) -> Result<(u32, &'a ExportDecl, u64), OptionBNoStdError> {
    let key = dag
        .names
        .lookup_dotted(name)
        .ok_or_else(|| OptionBNoStdError::new(err_code, format!("missing def `{name}`")))?;
    let def = dag
        .decls
        .get(&key)
        .filter(|d| d.kind == ExportDeclKind::Def)
        .ok_or_else(|| OptionBNoStdError::new(err_code, format!("missing def `{name}`")))?;
    check_export_dag_decl_kind_and_binding(
        def.kind.tag(),
        false,
        true,
        def.value_expr.is_some(),
        def.level_params.len(),
        true,
    )
    .map_err(|_| OptionBNoStdError::new(err_code, "def must be monomorphic"))?;
    Ok((
        key,
        def,
        def.value_expr
            .ok_or_else(|| OptionBNoStdError::new(err_code, "def has no value"))?,
    ))
}
fn check_decl_structural_integrity(
    dag: &ExportDag,
    decl: &ExportDecl,
) -> Result<(), OptionBNoStdError> {
    let ExportDecl {
        name: dn,
        kind: _,
        ref level_params,
        type_expr: _,
        value_expr,
        ref detail,
    } = *decl;
    let lp_count =
        check_export_dag_level_param_count_and_unique(level_params, MAX_NOSTD_EXPR_DEPTH)
            .map_err(|_| perr("bad levelParams"))?;
    match detail {
        ExportDeclDetail::Quot { quot_kind } => check_quot_decl_header_and_arity(
            quot_kind.tag(),
            dag.names.matches_dotted_str(dn, quot_kind.expected_name()),
            lp_count,
            value_expr.is_some(),
        )
        .map_err(|_| perr("forged base carrier `Quot`")),
        ExportDeclDetail::Ind {
            num_params,
            num_indices: _,
            all,
            ctors,
            is_rec: _,
            is_reflexive: _,
            num_nested,
        } => {
            req_optb!(
                value_expr.is_none()
                    && (*num_nested == 0 || dag.is_pinned_lean435_nested_decl(dn))
                    && !all.is_empty()
                    && all.contains(&dn),
                E_NOSTD_OPTB_PARSE_INVALID,
                "invalid Ind"
            );
            for &sib in all {
                let sib_ok = matches!(
                    dag.decls.get(&sib),
                    Some(sd) if sd.level_params == *level_params
                        && matches!(
                            &sd.detail,
                            ExportDeclDetail::Ind {
                                num_params: snp,
                                num_indices: _,
                                all: sall,
                                ctors: _,
                                is_rec: _,
                                is_reflexive: _,
                                num_nested: sn,
                            } if snp == num_params
                                && sall == all
                                && sn == num_nested
                                && (*sn == 0 || dag.is_pinned_lean435_nested_decl(sib))
                        )
                );
                req_optb!(sib_ok, E_NOSTD_OPTB_PARSE_INVALID, "Ind sibling mismatch");
            }
            for (ci, &cn) in ctors.iter().enumerate() {
                let ctor_ok = matches!(
                    dag.decls.get(&cn),
                    Some(cd) if cd.level_params == *level_params
                        && matches!(
                            cd.detail,
                            ExportDeclDetail::Ctor {
                                induct,
                                cidx,
                                num_params: cnp,
                                num_fields: _,
                            } if induct == dn && cidx == ci as u64 && cnp == *num_params
                        )
                );
                req_optb!(ctor_ok, E_NOSTD_OPTB_PARSE_INVALID, "Ind ctor mismatch");
            }
            Ok(())
        }
        ExportDeclDetail::Ctor {
            induct,
            cidx,
            num_params,
            num_fields: _,
        } => {
            let ctor_ok = value_expr.is_none()
                && matches!(
                    dag.decls.get(induct),
                    Some(id) if *level_params == id.level_params
                        && matches!(
                            &id.detail,
                            ExportDeclDetail::Ind {
                                num_params: inp,
                                num_indices: _,
                                all: _,
                                ctors: ic,
                                is_rec: _,
                                is_reflexive: _,
                                num_nested: _,
                            } if *num_params == *inp
                                && usize::try_from(*cidx)
                                    .ok()
                                    .and_then(|i| ic.get(i))
                                    == Some(&dn)
                        )
                );
            req_optb!(ctor_ok, E_NOSTD_OPTB_PARSE_INVALID, "forged Ctor");
            Ok(())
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
            let Some(&first_id) = all.first() else {
                return Err(perr("rec empty all"));
            };
            let rec_ok = value_expr.is_none()
                && matches!(
                    dag.decls.get(&first_id),
                    Some(fi) if matches!(
                        &fi.detail,
                        ExportDeclDetail::Ind {
                            num_params: inp,
                            num_indices: _,
                            all: iall,
                            ctors: _,
                            is_rec: _,
                            is_reflexive: _,
                            num_nested: inest,
                        } if num_params == inp
                            && iall == all
                            && (*inest == 0
                                || (dag.is_pinned_lean435_nested_decl(dn)
                                    && dag.is_pinned_lean435_nested_decl(first_id)))
                    )
                );
            req_optb!(rec_ok, E_NOSTD_OPTB_PARSE_INVALID, "rec metadata mismatch");
            for &ExportRecRule {
                ctor,
                nfields,
                rhs: _,
            } in rules
            {
                let rule_ok = matches!(
                    dag.decls.get(&ctor),
                    Some(cd) if matches!(
                        cd.detail,
                        ExportDeclDetail::Ctor {
                            induct: _,
                            cidx: _,
                            num_params: _,
                            num_fields: cnf,
                        } if nfields == cnf
                    )
                );
                req_optb!(rule_ok, E_NOSTD_OPTB_PARSE_INVALID, "rec rule mismatch");
            }
            Ok(())
        }
        ExportDeclDetail::Axiom
        | ExportDeclDetail::Def { hints: _ }
        | ExportDeclDetail::Thm
        | ExportDeclDetail::Opaque => Ok(()),
    }
}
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
    let pinned_dag = AxiomPinnedExportDag::parse_and_pin_axioms(raw_ndjson, max_export_bytes)?;
    let (ordered_axioms, dag) = (pinned_dag.verified_axioms().to_vec(), pinned_dag.into_dag());
    let format_version = dag
        .format_version()
        .ok_or_else(|| perr("missing meta.format.version"))?
        .to_string();
    let (mut ctx, mut lm, mut em, mut verified_base_decls) = (
        ExportDeclDigestCtx::new(),
        BTreeMap::new(),
        BTreeMap::new(),
        0usize,
    );
    for &ax in &dag.axioms {
        let ax_name = dag.names.display(ax);
        if let Some(exp) = pinned_base_decls.get(&ax_name) {
            let (actual, _) = compute_transitive_decl_digest_in_env(
                &dag, ax, &mut ctx, &mut lm, &mut em, 0, false,
            )?;
            let _ = verify_axiom_witness(
                ax_name.clone(),
                actual,
                NOSTD_PERMITTED_AXIOMS.contains(&ax_name.as_str()),
                check_export_dag_axiom_whitelist_complete(ax_name.as_bytes(), &actual, exp).is_ok(),
            )?;
        }
    }
    for (decl_name, exp) in pinned_base_decls {
        let key = dag
            .names
            .lookup_dotted(decl_name)
            .filter(|k| dag.decls.contains_key(k))
            .ok_or_else(|| {
                OptionBNoStdError::new(
                    E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
                    format!("base `{decl_name}` missing"),
                )
            })?;
        req_optb!(
            compute_transitive_decl_digest_in_env(&dag, key, &mut ctx, &mut lm, &mut em, 0, false)?
                .0
                == *exp,
            E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
            format!("base `{decl_name}` mismatch")
        );
        verified_base_decls += 1;
    }
    let ExportDeclDigestCtx {
        visiting: _,
        decl_memo: _,
        authorized: authorized_base,
    } = ctx;
    for (&decl_id, decl) in &dag.decls {
        req_optb!(
            !(protected_namespaces
                .iter()
                .any(|p| dag.names.in_protected_namespace(decl_id, p))
                && !authorized_base.contains(&decl_id)),
            E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
            format!("unpinned protected decl `{}`", dag.names.display(decl_id))
        );
        check_decl_structural_integrity(&dag, decl)?;
    }
    let thm = dag
        .names
        .lookup_dotted(theorem_name)
        .and_then(|k| dag.decls.get(&k))
        .filter(|d| d.kind == ExportDeclKind::Thm)
        .ok_or_else(|| {
            OptionBNoStdError::new(
                E_NOSTD_OPTB_THEOREM_MISSING,
                format!("theorem `{theorem_name}` missing"),
            )
        })?;
    check_export_dag_decl_kind_and_binding(
        thm.kind.tag(),
        false,
        true,
        thm.value_expr.is_some(),
        thm.level_params.len(),
        true,
    )
    .map_err(|_| {
        OptionBNoStdError::new(E_NOSTD_OPTB_THEOREM_MISSING, "theorem must be monomorphic")
    })?;
    verify_exact_ast_in_env(
        &dag,
        thm.type_expr,
        expected_statement,
        E_NOSTD_OPTB_STMT_MISMATCH,
        0,
    )?;
    let (theorem_type_blake3, mut value_bound_consts, mut exact_def_val_ids) = (
        dag.expr_merkle_digest(thm.type_expr)?,
        BTreeSet::new(),
        Vec::with_capacity(expected_defs.len()),
    );
    for OptionBNoStdExpectedDef { name, expected } in expected_defs {
        match expected {
            OptionBNoStdExpectedDefValue::ExactDefValueAst(ast) => {
                let (key, _, val_id) =
                    resolve_monomorphic_def(&dag, name, E_NOSTD_OPTB_DEF_VALUE_MISMATCH)?;
                verify_exact_ast_in_env(&dag, val_id, ast, E_NOSTD_OPTB_DEF_VALUE_MISMATCH, 0)?;
                value_bound_consts.insert(key);
                exact_def_val_ids.push(val_id);
            }
            OptionBNoStdExpectedDefValue::ByteListMatchingBlake3 {
                layout,
                expected_blake3,
                expected_len,
            } => {
                let (key, def, val_id) =
                    resolve_monomorphic_def(&dag, name, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH)?;
                let chk =
                    |nm, r: &str| dag.require_authorized_prelude_public(nm, &authorized_base, r);
                verify_list_type_in_env(&dag, &(def.type_expr, None), *layout, false, false, &chk)?;
                let decoded = decode_bytes_in_env(&dag, val_id, *layout, false, &chk)?;
                req_optb!(
                    decoded.len() == *expected_len && blake3_bytes(&decoded) == *expected_blake3,
                    E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
                    format!("artifact `{name}` mismatch")
                );
                value_bound_consts.insert(key);
            }
        }
    }
    for eid in core::iter::once(thm.type_expr).chain(exact_def_val_ids) {
        let mut deps = BTreeSet::new();
        collect_expr_deps_in_env(&dag, eid, false, &mut deps)?;
        for dep in deps {
            req_optb!(
                authorized_base.contains(&dep) || value_bound_consts.contains(&dep),
                E_NOSTD_OPTB_UNBOUND_CONST,
                format!("unbound `{}`", dag.names.display(dep))
            );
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
