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
type OptErr = OptionBNoStdError;
type OptRes<T> = Result<T, OptErr>;
type DigestMap = BTreeMap<u64, [u8; 32]>;
type LvlAst = OptionBNoStdLevelAst;
type ExprAst = OptionBNoStdExprAst;
const LVL_DOM: &[u8] = b"noble-pcc-optb-level/v1\0";
const EXPR_DOM: &[u8] = b"noble-pcc-optb-expr/v2\0";
macro_rules! oerr {
    ($c:expr, $m:expr) => {
        OptErr::new($c, $m)
    };
}
#[inline]
fn fail<T>(code: &'static str, msg: impl Into<String>) -> OptRes<T> {
    Err(oerr!(code, msg))
}
#[inline]
fn perr(msg: impl Into<String>) -> OptErr {
    oerr!(E_NOSTD_OPTB_PARSE_INVALID, msg)
}
#[inline]
fn berr(msg: impl Into<String>) -> OptErr {
    oerr!(E_NOSTD_OPTB_BASE_DIGEST_MISMATCH, msg)
}
#[inline]
fn aerr(msg: impl Into<String>) -> OptErr {
    oerr!(E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, msg)
}
#[inline]
fn art_err<T>(msg: impl Into<String>) -> OptRes<T> {
    Err(aerr(msg))
}
macro_rules! req_optb {
    ($c:expr, $code:expr, $msg:expr) => {
        if !$c {
            return fail($code, $msg);
        }
    };
}
macro_rules! req_p {
    ($c:expr, $msg:expr) => {
        req_optb!($c, E_NOSTD_OPTB_PARSE_INVALID, $msg)
    };
}
macro_rules! req_a {
    ($c:expr, $msg:expr) => {
        req_optb!($c, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH, $msg)
    };
}
pub fn is_canonical_decimal_nat(s: &str) -> bool {
    is_canonical_nat_val_bytes(s.as_bytes())
}
pub fn decode_hex32_strict(hex: &str) -> OptRes<[u8; 32]> {
    decode_hex32_nostd(hex.as_bytes())
        .map_err(|_| perr(format!("invalid 64-char hex (len={})", hex.len())))
}
pub(crate) fn push_export_expr_children(expr: &ExportExpr, stack: &mut Vec<u64>) {
    use ExportExpr as E;
    match expr {
        E::App {
            fn_expr: a,
            arg_expr: b,
        }
        | E::Lam {
            binder_name: _,
            binder_info: _,
            ty: a,
            body: b,
        }
        | E::ForallE {
            binder_name: _,
            binder_info: _,
            ty: a,
            body: b,
        } => stack.extend([*a, *b]),
        E::LetE {
            decl_name: _,
            ty,
            val,
            body,
            nondep: _,
        } => stack.extend([*ty, *val, *body]),
        E::Proj {
            type_name: _,
            idx: _,
            struct_expr: inner,
        }
        | E::MData { inner } => stack.push(*inner),
        E::BVar(_) | E::Sort(_) | E::Const { name: _, us: _ } | E::Lit(_) => {}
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
    pub fn err(&self, msg: &str) -> OptErr {
        perr(format!("NDJSON L{}:{}: {msg}", self.line_no, self.pos))
    }
    #[inline]
    pub fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }
    pub fn skip_ws(&mut self) {
        self.pos = skip_json_ws(self.bytes, self.pos);
    }
    pub fn expect_byte(&mut self, exp: u8) -> OptRes<()> {
        self.skip_ws();
        ensure!(
            self.peek() == Some(exp),
            self.err(&format!("expected `{}`", exp as char))
        );
        self.pos += 1;
        Ok(())
    }
    pub fn expect_eof(&mut self) -> OptRes<()> {
        check_ndjson_record_eof(self.bytes, self.pos).map_err(|_| self.err("trailing tokens"))?;
        self.pos = self.bytes.len();
        Ok(())
    }
    fn skip_digits(&mut self, msg: &str) -> OptRes<()> {
        ensure!(
            self.peek().is_some_and(|b| b.is_ascii_digit()),
            self.err(msg)
        );
        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.pos += 1;
        }
        Ok(())
    }
    fn skip_uint(&mut self) -> OptRes<()> {
        match self.peek() {
            Some(b'0') => {
                self.pos += 1;
                ensure!(
                    !matches!(self.peek(), Some(b'0'..=b'9')),
                    self.err("leading zero")
                );
                Ok(())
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
    fn decode_escape(&self, rb: &[u8], i: &mut usize) -> OptRes<char> {
        const ESC: [(u8, char); 8] = [
            (b'"', '"'),
            (b'\\', '\\'),
            (b'/', '/'),
            (b'b', '\u{0008}'),
            (b'f', '\u{000C}'),
            (b'n', '\n'),
            (b'r', '\r'),
            (b't', '\t'),
        ];
        let b = rb[*i];
        *i += 1;
        if let Some(&(_, ch)) = ESC.iter().find(|&&(k, _)| k == b) {
            return Ok(ch);
        }
        ensure!(b == b'u', self.err("invalid escape"));
        let hex4 = |off| parse_hex4_at(rb, off).map_err(|_| self.err("invalid \\uXXXX"));
        let c = hex4(*i)?;
        *i += 4;
        let cp = if (0xD800..=0xDBFF).contains(&c) {
            req_p!(rb.get(*i..*i + 2) == Some(b"\\u"), "lone high surrogate");
            let lo = hex4(*i + 2)?;
            *i += 6;
            req_p!((0xDC00..=0xDFFF).contains(&lo), "bad low surrogate");
            0x10000 + (((c as u32 - 0xD800) << 10) | (lo as u32 - 0xDC00))
        } else {
            req_p!(!(0xDC00..=0xDFFF).contains(&c), "lone low surrogate");
            c as u32
        };
        char::from_u32(cp).ok_or_else(|| self.err("bad unicode scalar"))
    }
    pub fn parse_string_cow(&mut self) -> OptRes<Cow<'a, str>> {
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
                out.push(self.decode_escape(rb, &mut i)?);
                continue;
            }
            let ch = raw[i..]
                .chars()
                .next()
                .ok_or_else(|| self.err("bad UTF-8"))?;
            i += ch.len_utf8();
            out.push(ch);
        }
        Ok(Cow::Owned(out))
    }
    pub fn parse_u64(&mut self) -> OptRes<u64> {
        self.skip_ws();
        let s = self.pos;
        self.skip_uint()?;
        ensure!(
            !matches!(self.peek(), Some(b'.' | b'e' | b'E')),
            self.err("expected int")
        );
        self.src[s..self.pos]
            .parse::<u64>()
            .map_err(|_| self.err("u64 overflow"))
    }
    pub fn parse_bool(&mut self) -> OptRes<bool> {
        self.skip_ws();
        match self.peek() {
            Some(b't') if self.eat(b"true") => Ok(true),
            Some(b'f') if self.eat(b"false") => Ok(false),
            _ => Err(self.err("expected bool")),
        }
    }
    pub fn parse_null(&mut self) -> OptRes<()> {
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
    fn parse_delim<E, M: Fn(OptErr) -> E, F: FnMut(&mut Self, usize) -> Result<(), E>>(
        &mut self,
        d: usize,
        open: u8,
        close: u8,
        m: &M,
        mut f: F,
    ) -> Result<usize, E> {
        ensure!(
            !(check_export_json_depth(d).is_err() && d > MAX_NOSTD_JSON_DEPTH),
            m(self.err("JSON depth exceeded"))
        );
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
    pub fn parse_object_with<E, F: FnMut(&mut Self, &str) -> Result<(), E>, M: Fn(OptErr) -> E>(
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
    pub fn parse_object<F: FnMut(&mut Self, &str) -> OptRes<()>>(
        &mut self,
        d: usize,
        f: F,
    ) -> OptRes<usize> {
        self.parse_object_with(d, &|e| e, f)
    }
    pub fn parse_array_with<E, F: FnMut(&mut Self, usize) -> Result<(), E>, M: Fn(OptErr) -> E>(
        &mut self,
        d: usize,
        m: &M,
        f: F,
    ) -> Result<usize, E> {
        self.parse_delim(d, b'[', b']', m, f)
    }
    pub fn parse_array<F: FnMut(&mut Self, usize) -> OptRes<()>>(
        &mut self,
        d: usize,
        f: F,
    ) -> OptRes<usize> {
        self.parse_array_with(d, &|e| e, f)
    }
    pub fn parse_u64_pair(&mut self, d: usize) -> OptRes<(u64, u64)> {
        let mut p = [0u64; 2];
        let n = self.parse_array(d, |c, i| {
            ensure!(i < 2, c.err("expected pair"));
            p[i] = c.parse_u64()?;
            Ok(())
        })?;
        ensure!(n == 2, self.err("expected pair"));
        Ok((p[0], p[1]))
    }
    pub fn parse_u64_vec(&mut self, d: usize) -> OptRes<Vec<u64>> {
        let mut out = Vec::new();
        self.parse_array(d, |c, _| {
            out.push(c.parse_u64()?);
            Ok(())
        })?;
        Ok(out)
    }
    pub fn skip_value(&mut self, d: usize) -> OptRes<()> {
        ensure!(d <= MAX_NOSTD_JSON_DEPTH, self.err("JSON depth"));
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
            _ => Err(self.err("bad JSON token")),
        }
    }
}
const SEG_STR: u8 = 1;
const SEG_NUM: u8 = 2;
#[derive(Clone, Copy, Debug, Default)]
struct NameEntry {
    p: u32,
    k: u8,
    d: u16,
    off: u32,
    len: u32,
    num: u64,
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
            entries: vec![NameEntry::default()],
            str_slab: Vec::new(),
            intern_table: vec![u32::MAX; 1024],
            dense_ids: vec![0],
            sparse_ids: BTreeMap::new(),
        }
    }
    fn seg_str(&self, e: NameEntry) -> &str {
        core::str::from_utf8(&self.str_slab[e.off as usize..(e.off + e.len) as usize]).unwrap_or("")
    }
    fn rehash(&mut self) {
        let cap = self.intern_table.len().saturating_mul(2);
        let (mask, mut table) = (cap - 1, vec![u32::MAX; cap]);
        for (i, &e) in self.entries.iter().enumerate().skip(1) {
            let kb = if e.k == SEG_STR {
                self.seg_str(e).as_bytes()
            } else {
                &e.num.to_le_bytes()
            };
            let mut s = (fnv1a_name_key(e.p, e.k, kb) as usize) & mask;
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
            if e.p == p
                && e.k == k
                && ((k == SEG_STR && self.seg_str(e).as_bytes() == bytes)
                    || (k == SEG_NUM && e.num == nv))
            {
                return (s, Some(c));
            }
            s = (s + 1) & mask;
        }
    }
    fn intern(&mut self, p: u32, k: u8, sb: &[u8], num: u64) -> OptRes<u32> {
        let kb = if k == SEG_STR { sb } else { &num.to_le_bytes() };
        if let (_, Some(id)) = self.probe(p, k, kb, num) {
            return Ok(id);
        }
        if self.entries.len().saturating_mul(2) >= self.intern_table.len() {
            self.rehash();
        }
        let d = self.entries[p as usize]
            .d
            .checked_add(1)
            .ok_or_else(|| perr("name depth ovf"))?;
        let (off, len) = if k == SEG_STR {
            let (o, l) = (
                u32::try_from(self.str_slab.len()).map_err(|_| perr("slab ovf"))?,
                u32::try_from(sb.len()).map_err(|_| perr("seg ovf"))?,
            );
            self.str_slab.extend_from_slice(sb);
            (o, l)
        } else {
            (0, 0)
        };
        let id = u32::try_from(self.entries.len()).map_err(|_| perr("name count ovf"))?;
        self.entries.push(NameEntry {
            p,
            k,
            d,
            off,
            len,
            num,
        });
        let (s, _) = self.probe(p, k, kb, num);
        self.intern_table[s] = id;
        Ok(id)
    }
    pub fn get_by_export_id(&self, id: u64) -> Option<u32> {
        usize::try_from(id)
            .ok()
            .and_then(|i| self.dense_ids.get(i).copied())
            .or_else(|| self.sparse_ids.get(&id).copied())
    }
    fn bind_export_id(&mut self, id: u64, canon: u32, line: usize) -> OptRes<()> {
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
            if e.k != SEG_STR || self.seg_str(e) != seg {
                return false;
            }
            c = e.p;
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
            self.entries[canon as usize].d as usize,
        );
        if d < pl {
            return false;
        }
        let mut c = canon;
        for _ in 0..d - pl {
            c = self.entries[c as usize].p;
        }
        self.matches_dotted_str(c, t)
    }
    fn chain(&self, mut c: u32) -> Vec<u32> {
        let mut b = Vec::with_capacity(self.entries[c as usize].d as usize);
        while c != 0 {
            b.push(c);
            c = self.entries[c as usize].p;
        }
        b.reverse();
        b
    }
    pub fn cmp_names(&self, a: u32, b: u32) -> Ordering {
        if a == b {
            return Ordering::Equal;
        }
        let (ca, cb) = (self.chain(a), self.chain(b));
        for (&ia, &ib) in ca.iter().zip(&cb) {
            let (ea, eb) = (self.entries[ia as usize], self.entries[ib as usize]);
            let o = cmp_name_seg(
                ea.k,
                self.seg_str(ea),
                ea.num,
                eb.k,
                self.seg_str(eb),
                eb.num,
            );
            if o != Ordering::Equal {
                return o;
            }
        }
        ca.len().cmp(&cb.len())
    }
    pub fn hash_into(&self, canon: u32, h: &mut blake3::Hasher) {
        let ch = self.chain(canon);
        hash_u64(h, ch.len() as u64);
        for id in ch {
            let e = self.entries[id as usize];
            if e.k == SEG_STR {
                h.update(&[1]);
                hash_len_str(h, self.seg_str(e));
            } else {
                h.update(&[2]);
                hash_u64(h, e.num);
            }
        }
    }
    pub fn display(&self, canon: u32) -> String {
        let mut out = String::new();
        for (i, id) in self.chain(canon).into_iter().enumerate() {
            if i > 0 {
                out.push('.');
            }
            let e = self.entries[id as usize];
            if e.k == SEG_STR {
                out.push_str(self.seg_str(e));
            } else {
                out.push('#');
                out.push_str(&e.num.to_string());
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
impl BinderInfo {
    fn parse_opt(s: &str) -> Option<Self> {
        match s {
            "default" => Some(Self::Default),
            "implicit" => Some(Self::Implicit),
            "strictImplicit" => Some(Self::StrictImplicit),
            "instImplicit" => Some(Self::InstImplicit),
            _ => None,
        }
    }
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
#[derive(Clone, Debug, Default)]
struct ChunkedExprMap {
    dense: Vec<Arc<Vec<Option<ExprRecord>>>>,
    sparse: BTreeMap<u64, ExprRecord>,
}
impl ChunkedExprMap {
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
    pub(crate) const fn tag_str(self) -> &'static str {
        match self {
            Self::Type => "type",
            Self::Ctor => "ctor",
            Self::Lift => "lift",
            Self::Ind => "ind",
        }
    }
    fn parse_opt(s: &str) -> Option<Self> {
        match s {
            "type" => Some(Self::Type),
            "ctor" => Some(Self::Ctor),
            "lift" => Some(Self::Lift),
            "ind" => Some(Self::Ind),
            _ => None,
        }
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
impl ExportDeclDetail {
    pub(crate) fn as_ind(&self) -> Option<(u64, &[u32], &[u32], u64)> {
        match self {
            Self::Ind {
                num_params,
                num_indices: _,
                all,
                ctors,
                is_rec: _,
                is_reflexive: _,
                num_nested,
            } => Some((*num_params, all, ctors, *num_nested)),
            _ => None,
        }
    }
    pub(crate) fn as_ctor(&self) -> Option<(u32, u64, u64, u64)> {
        match self {
            Self::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => Some((*induct, *cidx, *num_params, *num_fields)),
            _ => None,
        }
    }
    pub(crate) fn as_rec(&self) -> Option<(&[u32], u64, &[ExportRecRule])> {
        match self {
            Self::Rec {
                all,
                num_params,
                num_indices: _,
                num_motives: _,
                num_minors: _,
                rules,
                k: _,
            } => Some((all, *num_params, rules)),
            _ => None,
        }
    }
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
fn req_f<T>(v: Option<T>, what: &str, line: usize) -> OptRes<T> {
    v.ok_or_else(|| perr(format!("{what} L{line}")))
}
fn res_name(names: &ExportNameArena, id: u64, ctx: &str, line: usize) -> OptRes<u32> {
    names
        .get_by_export_id(id)
        .ok_or_else(|| perr(format!("{ctx} unknown name {id} L{line}")))
}
fn res_names(names: &ExportNameArena, ids: &[u64], ctx: &str, line: usize) -> OptRes<Vec<u32>> {
    ids.iter()
        .map(|&id| res_name(names, id, ctx, line))
        .collect()
}
fn lookup_lvl(
    levels: &BTreeMap<u64, LevelRecord>,
    nid: u64,
    rid: u64,
    line: usize,
) -> OptRes<LevelRecord> {
    let r = levels.get(&rid).copied();
    check_export_dag_node_acyclic_ref(nid, rid, r.is_some())
        .map_err(|_| perr(format!("bad level {rid} L{line}")))?;
    req_f(r, "dangling level", line)
}
fn lookup_edig(exprs: &ChunkedExprMap, nid: u64, rid: u64, line: usize) -> OptRes<[u8; 32]> {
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
) -> OptRes<()> {
    req_p!(
        decls.insert(nm, d).is_none(),
        format!("duplicate declaration `{}`", names.display(nm))
    );
    order.push(nm);
    Ok(())
}
fn parse_u64_fields<const N: usize>(
    cur: &mut NdjsonCursor<'_>,
    d: usize,
    keys: [&str; N],
) -> OptRes<[Option<u64>; N]> {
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
fn parse_u64_and<T>(
    cur: &mut NdjsonCursor<'_>,
    d: usize,
    k1: &str,
    k2: &str,
    mut f: impl FnMut(&mut NdjsonCursor<'_>) -> OptRes<T>,
) -> OptRes<(Option<u64>, Option<T>)> {
    let (mut a, mut b) = (None, None);
    cur.parse_object(d, |fc, fk| {
        if fk == k1 {
            a = Some(fc.parse_u64()?);
            return Ok(());
        }
        if fk == k2 {
            b = Some(f(fc)?);
            return Ok(());
        }
        fc.skip_value(d + 1)
    })?;
    Ok((a, b))
}
fn parse_hints(c: &mut NdjsonCursor<'_>, d: usize) -> OptRes<ReducibilityHint> {
    c.skip_ws();
    match c.peek() {
        Some(b'"') => match c.parse_string_cow()?.as_ref() {
            "abbrev" => Ok(ReducibilityHint::Abbrev),
            "opaque" => Ok(ReducibilityHint::Opaque),
            s => Err(c.err(&format!("bad hints `{s}`"))),
        },
        Some(b'{') => {
            let [r] = parse_u64_fields(c, d, ["regular"])?;
            let v = r.ok_or_else(|| c.err("hints missing `regular`"))?;
            Ok(ReducibilityHint::Regular(
                u32::try_from(v).map_err(|_| c.err("hints.regular overflow"))?,
            ))
        }
        _ => Err(c.err("malformed `hints`")),
    }
}
#[derive(Default)]
struct ParsedDeclFields {
    // [isUnsafe, isRec, isReflexive, k]
    bools: [bool; 4],
    safety_ok: bool,
    // [name, type, value, induct]
    opts: [Option<u64>; 4],
    // [numParams, numIndices, numFields, numMotives, numMinors, numNested, cidx]
    nums: [u64; 7],
    lp_ids: Option<Vec<u64>>,
    hints: Option<ReducibilityHint>,
    quot_kind: Option<QuotKind>,
    all_ids: Vec<u64>,
    ctor_ids: Vec<u64>,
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
    ) -> OptRes<()> {
        const OK: [&str; 4] = ["name", "type", "value", "induct"];
        const NK: [&str; 7] = [
            "numParams",
            "numIndices",
            "numFields",
            "numMotives",
            "numMinors",
            "numNested",
            "cidx",
        ];
        const BK: [&str; 4] = ["isUnsafe", "isRec", "isReflexive", "k"];
        let d1 = d + 1;
        if let Some(i) = OK.iter().position(|&k| k == key) {
            self.opts[i] = Some(c.parse_u64()?);
            return Ok(());
        }
        if let Some(i) = NK.iter().position(|&k| k == key) {
            self.nums[i] = c.parse_u64()?;
            return Ok(());
        }
        if let Some(i) = BK.iter().position(|&k| k == key) {
            self.bools[i] = c.parse_bool()?;
            return Ok(());
        }
        match key {
            "safety" => self.safety_ok = c.parse_string_cow()?.as_ref() == "safe",
            "levelParams" => self.lp_ids = Some(c.parse_u64_vec(d1)?),
            "hints" => self.hints = Some(parse_hints(c, d1)?),
            "kind" => {
                let s = c.parse_string_cow()?;
                self.quot_kind = Some(QuotKind::parse_opt(&s).ok_or_else(|| c.err("bad quot"))?);
            }
            "all" => self.all_ids = c.parse_u64_vec(d1)?,
            "ctors" => self.ctor_ids = c.parse_u64_vec(d1)?,
            "rules" => {
                c.parse_array(d1, |rc, _| {
                    let [rc1, rnf, rhs] = parse_u64_fields(rc, d + 2, ["ctor", "nfields", "rhs"])?;
                    self.rules.push(ExportRecRule {
                        ctor: res_name(names, req_f(rc1, "rec.ctor", line)?, "rec.ctor", line)?,
                        nfields: req_f(rnf, "rec.nf", line)?,
                        rhs: req_f(rhs, "rec.rhs", line)?,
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
    ) -> OptRes<(u32, ExportDecl)> {
        use ExportDeclDetail as D;
        use ExportDeclKind as K;
        let (ks, lps, val) = (
            kind.as_str(),
            req_f(self.lp_ids, "levelParams", line)?,
            has_val.then_some(self.opts[2]).flatten(),
        );
        check_export_dag_decl_kind_and_binding(
            kind.tag(),
            self.bools[0],
            self.safety_ok,
            val.is_some(),
            lps.len(),
            false,
        )
        .map_err(|_| perr(format!("unsafe `{ks}` L{line}")))?;
        let rn = |v, ctx| res_name(names, v, ctx, line);
        let rns = |vs: &[u64], ctx| res_names(names, vs, ctx, line);
        let (nm, ty, level_params) = (
            rn(req_f(self.opts[0], "name", line)?, ks)?,
            req_f(self.opts[1], "type", line)?,
            rns(&lps, ks)?,
        );
        let [np, ni, nf, nmo, nmi, nn, cidx] = self.nums;
        let detail = match kind {
            K::Axiom => D::Axiom,
            K::Def => D::Def {
                hints: self.hints.unwrap_or(ReducibilityHint::Regular(0)),
            },
            K::Thm => D::Thm,
            K::Opaque => D::Opaque,
            K::Quot => D::Quot {
                quot_kind: req_f(self.quot_kind, "quot kind", line)?,
            },
            K::Ind => D::Ind {
                num_params: np,
                num_indices: ni,
                all: rns(&self.all_ids, "ind.all")?,
                ctors: rns(&self.ctor_ids, "ind.ctors")?,
                is_rec: self.bools[1],
                is_reflexive: self.bools[2],
                num_nested: nn,
            },
            K::Ctor => D::Ctor {
                induct: rn(req_f(self.opts[3], "ctor.ind", line)?, "ctor.ind")?,
                cidx,
                num_params: np,
                num_fields: nf,
            },
            K::Rec => D::Rec {
                all: rns(&self.all_ids, "rec.all")?,
                num_params: np,
                num_indices: ni,
                num_motives: nmo,
                num_minors: nmi,
                rules: self.rules,
                k: self.bools[3],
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
    ) -> OptRes<(u32, ExportDecl)> {
        let (line, mut f) = (cur.line_no, Self::default());
        cur.parse_object(d, |c, k| f.parse_field(c, k, names, d, line))?;
        f.finish(kind, names, has_val, line)
    }
}
#[derive(Default)]
pub struct ExportDeclDigestCtx {
    pub visiting: BTreeSet<u32>,
    pub decl_memo: BTreeMap<u32, [u8; 32]>,
    pub authorized: BTreeSet<u32>,
}
impl ExportDeclDigestCtx {
    pub fn new() -> Self {
        Self::default()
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
    btypes: &[u32],
    bmembers: &[u32],
) -> Result<(), String> {
    use IndBlockMemberKind as Mk;
    let (mut descs, mut pool) = (Vec::with_capacity(bmembers.len()), Vec::new());
    for &mn in bmembers {
        let md = decls
            .get(&mn)
            .ok_or_else(|| format!("ind 0x{mn:x} missing"))?;
        let (kind, induct, all, listed) = if let Some((_, all, _, _)) = md.detail.as_ind() {
            (Mk::Ind, mn, all, false)
        } else if let Some((all, _, _)) = md.detail.as_rec() {
            (Mk::Rec, 0, all, false)
        } else if let Some((ind, _, _, _)) = md.detail.as_ctor() {
            let ok = decls
                .get(&ind)
                .and_then(|pd| pd.detail.as_ind())
                .is_some_and(|(_, _, cs, _)| cs.contains(&mn));
            (Mk::Ctor, ind, &[][..], ok)
        } else {
            (Mk::NonInductive, 0, &[][..], false)
        };
        let all_start = if all.is_empty() { 0 } else { pool.len() };
        pool.extend_from_slice(all);
        descs.push(IndBlockMemberDesc {
            kind,
            name: mn,
            induct,
            all_start,
            all_len: all.len(),
            listed_in_parent_ctors: listed,
        });
    }
    validate_ind_block_membership(btypes, &descs, &pool)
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
fn hash_level_with(
    lvl: ExportLevel,
    mut ldig: impl FnMut(u64) -> OptRes<[u8; 32]>,
    hname: impl Fn(u32, &mut blake3::Hasher),
) -> OptRes<[u8; 32]> {
    use ExportLevel as L;
    Ok(match lvl {
        L::Zero => blake3_slices(&[LVL_DOM, b"zero"]),
        L::Succ(a) => blake3_slices(&[LVL_DOM, b"succ:", &ldig(a)?]),
        L::Max(a, b) => blake3_slices(&[LVL_DOM, b"max:", &ldig(a)?, &ldig(b)?]),
        L::IMax(a, b) => blake3_slices(&[LVL_DOM, b"imax:", &ldig(a)?, &ldig(b)?]),
        L::Param(nm) => {
            let mut h = blake3::Hasher::new();
            hash_slices(&mut h, &[LVL_DOM, b"param:"]);
            hname(nm, &mut h);
            *h.finalize().as_bytes()
        }
    })
}
fn hash_expr_with<C>(
    expr: &ExportExpr,
    ctx: &mut C,
    mut hlvl: impl FnMut(&mut C, u64) -> OptRes<[u8; 32]>,
    mut hexpr: impl FnMut(&mut C, u64) -> OptRes<[u8; 32]>,
    hname: impl Fn(u32, &mut blake3::Hasher),
) -> OptRes<[u8; 32]> {
    use ExportExpr as E;
    use ExportLit as Lit;
    Ok(match expr {
        E::MData { inner } => hexpr(ctx, *inner)?,
        E::BVar(v) => blake3_slices(&[EXPR_DOM, b"bvar:", &v.to_le_bytes()]),
        E::Sort(l) => blake3_slices(&[EXPR_DOM, b"sort:", &hlvl(ctx, *l)?]),
        E::Const { name, us } => {
            let mut h = blake3::Hasher::new();
            hash_slices(&mut h, &[EXPR_DOM, b"const:"]);
            hname(*name, &mut h);
            hash_u64(&mut h, us.len() as u64);
            for &u in us {
                h.update(&hlvl(ctx, u)?);
            }
            *h.finalize().as_bytes()
        }
        E::App {
            fn_expr: a,
            arg_expr: b,
        } => blake3_slices(&[EXPR_DOM, b"app:", &hexpr(ctx, *a)?, &hexpr(ctx, *b)?]),
        E::Lam {
            binder_name: _,
            binder_info: _,
            ty: a,
            body: b,
        } => blake3_slices(&[EXPR_DOM, b"lam:", &hexpr(ctx, *a)?, &hexpr(ctx, *b)?]),
        E::ForallE {
            binder_name: _,
            binder_info: _,
            ty: a,
            body: b,
        } => blake3_slices(&[EXPR_DOM, b"forall:", &hexpr(ctx, *a)?, &hexpr(ctx, *b)?]),
        E::LetE {
            decl_name: _,
            ty,
            val,
            body,
            nondep: _,
        } => blake3_slices(&[
            EXPR_DOM,
            b"let:",
            &hexpr(ctx, *ty)?,
            &hexpr(ctx, *val)?,
            &hexpr(ctx, *body)?,
        ]),
        E::Proj {
            type_name,
            idx,
            struct_expr,
        } => {
            let (sh, mut h) = (hexpr(ctx, *struct_expr)?, blake3::Hasher::new());
            hash_slices(&mut h, &[EXPR_DOM, b"proj:"]);
            hname(*type_name, &mut h);
            hash_u64(&mut h, *idx);
            h.update(&sh);
            *h.finalize().as_bytes()
        }
        E::Lit(lit) => {
            let (tag, s): (&[u8], &str) = match lit {
                Lit::NatVal(s) => (b"nat:", s),
                Lit::StrVal(s) => (b"str:", s),
            };
            blake3_slices(&[EXPR_DOM, tag, &(s.len() as u64).to_le_bytes(), s.as_bytes()])
        }
    })
}
pub(crate) struct DeclHasher<'a, E: AstEnvView + ?Sized> {
    pub(crate) env: &'a E,
    pub(crate) h: blake3::Hasher,
    lm: &'a mut DigestMap,
    em: &'a mut DigestMap,
}
impl<'a, E: AstEnvView + ?Sized> DeclHasher<'a, E> {
    pub(crate) fn new(
        env: &'a E,
        h: blake3::Hasher,
        lm: &'a mut DigestMap,
        em: &'a mut DigestMap,
    ) -> Self {
        Self { env, h, lm, em }
    }
    pub(crate) fn names(&mut self, ids: &[u32]) {
        hash_u64(&mut self.h, ids.len() as u64);
        for &id in ids {
            self.env.hash_name_view(id, &mut self.h);
        }
    }
    pub(crate) fn expr(&mut self, id: u64, deps: &mut Option<&mut BTreeSet<u32>>) -> OptRes<()> {
        let d = compute_expr_merkle_in_env(self.env, id, self.lm, self.em, 0)?;
        self.h.update(&d);
        if let Some(ds) = deps.as_deref_mut() {
            collect_expr_deps_in_env(self.env, id, false, ds)?;
        }
        Ok(())
    }
    pub(crate) fn header(
        &mut self,
        domain: &str,
        id: u32,
        decl: &ExportDecl,
        deps: &mut Option<&mut BTreeSet<u32>>,
    ) -> OptRes<()> {
        let ExportDecl {
            name: _,
            kind,
            ref level_params,
            type_expr,
            value_expr,
            detail: _,
        } = *decl;
        hash_cstr(&mut self.h, domain);
        hash_cstr(&mut self.h, kind.as_str());
        self.env.hash_name_view(id, &mut self.h);
        self.names(level_params);
        self.expr(type_expr, deps)?;
        match value_expr {
            Some(v) => {
                self.h.update(&[1]);
                self.expr(v, deps)?;
            }
            None => {
                self.h.update(&[0]);
            }
        }
        Ok(())
    }
    fn u64s(&mut self, vs: &[u64]) {
        for &v in vs {
            hash_u64(&mut self.h, v);
        }
    }
    pub(crate) fn detail(
        &mut self,
        detail: &ExportDeclDetail,
        mode: DeclDetailHashMode,
        deps: &mut Option<&mut BTreeSet<u32>>,
    ) -> OptRes<()> {
        use DeclDetailHashMode as M;
        use ExportDeclDetail as D;
        let (mc, optb) = (matches!(mode, M::MeaningClosure), matches!(mode, M::OptB));
        let tag = |o: &'static [u8], n: &'static [u8], m: &'static [u8]| match mode {
            M::OptB => o,
            M::MeaningClosure => m,
            M::Nld1Closure => n,
        };
        match detail {
            D::Axiom => {
                self.h
                    .update(tag(b"detail:none\0", b"detail:axiom\0", b"axiom"));
            }
            D::Thm => {
                self.h
                    .update(tag(b"detail:none\0", b"detail:thm\0", b"thm"));
            }
            D::Opaque => {
                self.h
                    .update(tag(b"detail:none\0", b"detail:opaque\0", b"opaque"));
            }
            D::Def { hints } => {
                self.h.update(tag(b"detail:def\0", b"detail:def\0", b"def"));
                let (o, b): (&[u8], u8) = match *hints {
                    ReducibilityHint::Opaque => (b"opaque\0", 0),
                    ReducibilityHint::Abbrev => (b"abbrev\0", 1),
                    ReducibilityHint::Regular(_) => (b"regular\0", 2),
                };
                let bb = [b];
                self.h.update(if optb { o } else { &bb });
                if let ReducibilityHint::Regular(v) = *hints {
                    hash_u32(&mut self.h, v);
                }
            }
            D::Quot { quot_kind } => {
                self.h
                    .update(tag(b"detail:quot\0", b"detail:quot\0", b"quot"));
                if optb {
                    hash_cstr(&mut self.h, quot_kind.tag_str());
                } else {
                    self.h.update(&[quot_kind.tag()]);
                }
            }
            D::Ind {
                num_params,
                num_indices,
                all,
                ctors,
                is_rec,
                is_reflexive,
                num_nested,
            } => {
                self.h.update(if mc { b"ind" } else { b"detail:ind\0" });
                self.u64s(&[*num_params, *num_indices]);
                if mc {
                    self.names(all);
                    self.names(ctors);
                }
                self.h.update(&[u8::from(*is_rec), u8::from(*is_reflexive)]);
                hash_u64(&mut self.h, *num_nested);
                if !mc {
                    self.names(all);
                    self.names(ctors);
                }
            }
            D::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => {
                self.h.update(if mc { b"ctor" } else { b"detail:ctor\0" });
                self.env.hash_name_view(*induct, &mut self.h);
                self.u64s(&[*cidx, *num_params, *num_fields]);
            }
            D::Rec {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
            } => {
                self.h.update(if mc { b"rec" } else { b"detail:rec\0" });
                if mc {
                    self.names(all);
                }
                self.u64s(&[*num_params, *num_indices, *num_motives, *num_minors]);
                self.h.update(&[u8::from(*k)]);
                if !mc {
                    self.names(all);
                }
                hash_u64(&mut self.h, rules.len() as u64);
                for &ExportRecRule { ctor, nfields, rhs } in rules {
                    self.env.hash_name_view(ctor, &mut self.h);
                    hash_u64(&mut self.h, nfields);
                    self.expr(rhs, deps)?;
                }
            }
        }
        Ok(())
    }
    pub(crate) fn full(
        &mut self,
        dom: &str,
        id: u32,
        d: &ExportDecl,
        mode: DeclDetailHashMode,
    ) -> OptRes<()> {
        self.header(dom, id, d, &mut None)?;
        self.detail(&d.detail, mode, &mut None)
    }
    pub(crate) fn finish(self) -> [u8; 32] {
        *self.h.finalize().as_bytes()
    }
}
fn compute_level_merkle_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    id: u64,
    lm: &mut DigestMap,
    depth: usize,
) -> OptRes<[u8; 32]> {
    req_p!(depth <= MAX_NOSTD_EXPR_DEPTH, "level digest depth");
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
fn compute_expr_merkle_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    id: u64,
    lm: &mut DigestMap,
    em: &mut DigestMap,
    depth: usize,
) -> OptRes<[u8; 32]> {
    req_p!(depth <= MAX_NOSTD_EXPR_DEPTH, "expr digest depth");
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
        &mut (&mut *lm, &mut *em),
        |(lm, _), c| compute_level_merkle_in_env(env, c, lm, 0),
        |(lm, em), c| compute_expr_merkle_in_env(env, c, lm, em, depth + 1),
        |n, h| env.hash_name_view(n, h),
    )?;
    em.insert(id, d);
    Ok(d)
}
pub(crate) fn compute_transitive_decl_digest_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    name: u32,
    ctx: &mut ExportDeclDigestCtx,
    lm: &mut DigestMap,
    em: &mut DigestMap,
    depth: usize,
    det: bool,
) -> OptRes<([u8; 32], bool)> {
    req_p!(depth <= MAX_NOSTD_EXPR_DEPTH, "decl depth");
    if ctx.visiting.contains(&name) {
        let mut cyc = hash_domain("noble-pcc-optb-cycle/v1");
        env.hash_name_view(name, &mut cyc);
        return Ok((*cyc.finalize().as_bytes(), true));
    }
    if let Some(&cached) = ctx.decl_memo.get(&name) {
        ctx.authorized.insert(name);
        return Ok((cached, false));
    }
    let decl = env
        .get_decl_view(name)
        .ok_or_else(|| berr(format!("decl `{}` absent", env.display_name_view(name))))?;
    ctx.visiting.insert(name);
    ctx.authorized.insert(name);
    let mut deps = BTreeSet::new();
    let mut h = {
        let mut dh = DeclHasher::new(env, blake3::Hasher::new(), lm, em);
        let mut od = Some(&mut deps);
        dh.header(OPTB_BASE_DECL_DIGEST_DOMAIN, name, decl, &mut od)?;
        if det {
            dh.detail(&decl.detail, DeclDetailHashMode::OptB, &mut od)?;
        }
        if let Some(sibs) = env.inductive_siblings_view(name) {
            for &sib in sibs {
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
                    dh.h.update(b"ind-sib:");
                    hash_cstr(&mut dh.h, sk.as_str());
                    env.hash_name_view(sib, &mut dh.h);
                    dh.names(slps);
                    dh.expr(*sty, &mut od)?;
                    if det {
                        dh.detail(sdet, DeclDetailHashMode::OptB, &mut od)?;
                    }
                }
            }
            for &sib in sibs {
                if let Some(ds) = od.as_deref_mut() {
                    ds.remove(&sib);
                }
            }
        }
        dh.h
    };
    if det {
        deps.remove(&name);
    }
    let mut ord: Vec<u32> = deps.into_iter().collect();
    ord.sort_by(|&a, &b| env.cmp_names_view(a, b));
    let mut cyc = false;
    hash_u64(&mut h, ord.len() as u64);
    for dep in ord {
        if env.get_decl_view(dep).is_some() {
            let (dd, dc) =
                compute_transitive_decl_digest_in_env(env, dep, ctx, lm, em, depth + 1, det)?;
            cyc |= dc;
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
    if !cyc {
        ctx.decl_memo.insert(name, d);
    }
    Ok((d, cyc))
}
pub(crate) struct ByteEval<'a, E: AstEnvView + ?Sized, F> {
    pub(crate) env: &'a E,
    pub(crate) strict: bool,
    pub(crate) chk: &'a F,
}
impl<'a, E: AstEnvView + ?Sized, F: Fn(u32, &str) -> OptRes<()>> ByteEval<'a, E, F> {
    fn chk(&self, nm: u32, r: &str) -> OptRes<()> {
        (self.chk)(nm, r)
    }
    fn is(&self, nm: u32, s: &str) -> bool {
        self.env.name_matches_dotted(nm, s)
    }
    fn expr(&self, id: u64) -> Option<&ExportExpr> {
        self.env.get_expr_view(id)
    }
    fn resolve(
        &self,
        mut id: u64,
        mut lenv: Option<Rc<ByteEvalEnv>>,
        lets: bool,
    ) -> OptRes<ByteEvalTerm> {
        for _ in 0..=MAX_NOSTD_EXPR_DEPTH {
            id = strip_mdata_in_env(self.env, id);
            let e = self.expr(id);
            if let Some(ExportExpr::BVar(idx)) = e {
                let mut s = usize::try_from(*idx).map_err(|_| aerr("BVar ovf"))?;
                let mut c = lenv.as_ref();
                while s > 0 {
                    c = c.and_then(|n| n.parent.as_ref());
                    s -= 1;
                }
                let node = c.ok_or_else(|| aerr("unbound BVar"))?;
                id = node.val_id;
                lenv = node.val_env.clone();
            } else if let Some(ExportExpr::LetE {
                decl_name: _,
                ty: _,
                val,
                body,
                nondep: _,
            }) = e.filter(|_| lets)
            {
                lenv = Some(Rc::new(ByteEvalEnv {
                    val_id: *val,
                    val_env: lenv.clone(),
                    parent: lenv,
                }));
                id = *body;
            } else {
                return Ok((id, lenv));
            }
        }
        art_err("lexical depth")
    }
    fn spine(&self, t: ByteEvalTerm, lets: bool) -> OptRes<(u64, Vec<ByteEvalTerm>)> {
        let (mut id, mut lenv, mut args) = (t.0, t.1, Vec::with_capacity(8));
        for _ in 0..=MAX_NOSTD_EXPR_DEPTH {
            (id, lenv) = self.resolve(id, lenv, lets)?;
            if let Some(ExportExpr::App { fn_expr, arg_expr }) = self.expr(id) {
                args.push((*arg_expr, lenv.clone()));
                id = *fn_expr;
            } else {
                args.reverse();
                return Ok((id, args));
            }
        }
        art_err("App spine depth")
    }
    fn cname(&self, id: u64) -> Option<u32> {
        match self.expr(id) {
            Some(ExportExpr::Const { name, us: _ }) => Some(*name),
            _ => None,
        }
    }
    fn expect(
        &self,
        t: &ByteEvalTerm,
        exp: &str,
        arity: usize,
        lets: bool,
    ) -> OptRes<Vec<ByteEvalTerm>> {
        let (head, args) = self.spine(t.clone(), lets)?;
        let Some(ExportExpr::Const { name, us }) = self.expr(head) else {
            return art_err(format!("expected `{exp}`"));
        };
        req_a!(
            self.is(*name, exp)
                && args.len() == arity
                && (!self.strict
                    || exp != "List"
                    || matches!(us.as_slice(), [l] if self.env.get_level_view(*l) == Some(ExportLevel::Zero))),
            format!("expected `{exp}`/{arity}")
        );
        self.chk(*name, exp)?;
        Ok(args)
    }
    fn exp(&self, t: &ByteEvalTerm, n: &str, a: usize) -> OptRes<Vec<ByteEvalTerm>> {
        self.expect(t, n, a, !self.strict)
    }
    fn velem(&self, t: &ByteEvalTerm, l: ByteListLayout, lets: bool) -> OptRes<()> {
        match l {
            ByteListLayout::FlatU8 => self.expect(t, "UInt8", 0, lets).map(|_| ()),
            ByteListLayout::ChunkedListU8 => self.vlist(t, ByteListLayout::FlatU8, lets),
        }
    }
    pub(crate) fn vlist(&self, t: &ByteEvalTerm, l: ByteListLayout, lets: bool) -> OptRes<()> {
        let a = self.expect(t, "List", 1, lets)?;
        self.velem(&a[0], l, lets)
    }
    fn nat(&self, t: &ByteEvalTerm) -> OptRes<String> {
        let allow_zero = !self.strict;
        let (nid, _) = self.resolve(t.0, t.1.clone(), allow_zero)?;
        match self.expr(nid) {
            Some(ExportExpr::Lit(ExportLit::NatVal(s))) if is_canonical_decimal_nat(s) => {
                Ok(s.clone())
            }
            Some(ExportExpr::Const { name, us: _ }) if allow_zero && self.is(*name, "Nat.zero") => {
                self.chk(*name, "Nat.zero")?;
                Ok("0".to_string())
            }
            _ => art_err("expected Nat"),
        }
    }
    fn mono_val(&self, nm: u32) -> Option<u64> {
        (!self.strict)
            .then(|| {
                self.env
                    .get_decl_view(nm)
                    .filter(|d| d.kind == ExportDeclKind::Def && d.level_params.is_empty())
                    .and_then(|d| d.value_expr)
            })
            .flatten()
    }
    pub(crate) fn decode(&self, root_id: u64, layout: ByteListLayout) -> OptRes<Vec<u8>> {
        use ByteListLayout as Bl;
        let (lets, mut out, mut stack, mut steps) = (
            !self.strict,
            Vec::new(),
            vec![((root_id, None::<Rc<ByteEvalEnv>>), layout)],
            0usize,
        );
        while let Some((raw, cl)) = stack.pop() {
            steps += 1;
            req_a!(steps <= 4_000_000, "byte list step limit");
            let term = if self.strict {
                let (id, lenv) = self.resolve(raw.0, raw.1, false)?;
                if let Some(ExportExpr::LetE {
                    decl_name: _,
                    ty,
                    val,
                    body,
                    nondep: _,
                }) = self.env.get_expr_view(id)
                {
                    self.vlist(&(*ty, None), cl, false)?;
                    let b = Some(Rc::new(ByteEvalEnv {
                        val_id: *val,
                        val_env: lenv.clone(),
                        parent: lenv,
                    }));
                    stack.push(((*body, b), cl));
                    continue;
                }
                (id, lenv)
            } else {
                raw
            };
            let (head, args) = self.spine(term, lets)?;
            let Some(nm) = self.cname(head) else {
                return art_err("non-const head");
            };
            let disp = self.env.display_name_view(nm);
            match (disp.as_str(), args.len(), cl) {
                ("List.nil", 1, _) => {
                    self.chk(nm, &disp)?;
                    self.velem(&args[0], cl, lets)?;
                }
                ("List.cons", 3, _) => {
                    self.chk(nm, &disp)?;
                    self.velem(&args[0], cl, lets)?;
                    stack.push((args[2].clone(), cl));
                    match cl {
                        Bl::ChunkedListU8 => stack.push((args[1].clone(), Bl::FlatU8)),
                        Bl::FlatU8 => {
                            req_a!(out.len() < MAX_NOSTD_DECODED_ARTIFACT_BYTES, "1 MiB cap");
                            out.push(self.decode_u8(args[1].clone())?);
                        }
                    }
                }
                ("List.flatten", 2, Bl::FlatU8) if lets => {
                    self.chk(nm, &disp)?;
                    self.velem(&args[0], Bl::FlatU8, true)?;
                    stack.push((args[1].clone(), Bl::ChunkedListU8));
                }
                ("List.append", 3, _) if lets => {
                    self.chk(nm, &disp)?;
                    self.velem(&args[0], cl, true)?;
                    stack.extend([(args[2].clone(), cl), (args[1].clone(), cl)]);
                }
                ("HAppend.hAppend", 6, _) if lets => {
                    self.chk(nm, &disp)?;
                    for a in &args[0..3] {
                        self.vlist(a, cl, true)?;
                    }
                    let ia = self.exp(&args[3], "instHAppendOfAppend", 2)?;
                    self.vlist(&ia[0], cl, true)?;
                    let la = self.exp(&ia[1], "List.instAppend", 1)?;
                    self.velem(&la[0], cl, true)?;
                    stack.extend([(args[5].clone(), cl), (args[4].clone(), cl)]);
                }
                (_, 0, _) if lets => match self.mono_val(nm) {
                    Some(v) => stack.push(((v, None), cl)),
                    None => return art_err(format!("bad ctor `{disp}`")),
                },
                _ => return art_err(format!("bad ctor `{disp}`")),
            }
        }
        Ok(out)
    }
    fn decode_u8(&self, mut cur: ByteEvalTerm) -> OptRes<u8> {
        let lets = !self.strict;
        for step in 0..16 {
            cur = self.resolve(cur.0, cur.1, lets)?;
            if lets || step > 0 {
                if let Some(ExportExpr::Lit(ExportLit::NatVal(s))) = self.expr(cur.0) {
                    return s.parse::<u8>().map_err(|_| aerr("byte OOB"));
                }
            }
            let (head, args) = self.spine(cur, lets)?;
            let Some(nm) = self.cname(head) else {
                break;
            };
            if self.is(nm, "OfNat.ofNat") && args.len() == 3 {
                self.chk(nm, "OfNat.ofNat")?;
                let (th, ta) = self.spine(args[0].clone(), lets)?;
                let Some(ty) = ta.is_empty().then(|| self.cname(th)).flatten() else {
                    return art_err("bad OfNat target");
                };
                let inst = if self.is(ty, "UInt8") {
                    "UInt8.instOfNat"
                } else if lets && self.is(ty, "Nat") {
                    "instOfNatNat"
                } else {
                    return art_err("bad OfNat target");
                };
                self.chk(ty, "OfNat target")?;
                let ls = self.nat(&args[1])?;
                let ia = self.exp(&args[2], inst, 1)?;
                req_a!(self.nat(&ia[0])? == ls, "OfNat mismatch");
                if self.strict {
                    return ls.parse::<u8>().map_err(|_| aerr("byte OOB"));
                }
                cur = args[1].clone();
                continue;
            }
            if self.strict {
                break;
            }
            if args.len() == 1
                && ["UInt8.ofNat", "UInt8.mk", "UInt8.ofBitVec"]
                    .iter()
                    .any(|&c| self.is(nm, c))
            {
                self.chk(nm, "UInt8 ctor")?;
                cur = args[0].clone();
                continue;
            }
            if self.is(nm, "BitVec.ofNat") && args.len() == 2 {
                self.chk(nm, "BitVec.ofNat")?;
                let (wh, wa) = self.spine(args[0].clone(), true)?;
                if wa.is_empty() {
                    req_a!(
                        matches!(self.expr(wh), Some(ExportExpr::Lit(ExportLit::NatVal(s))) if s == "8"),
                        "BitVec width != 8"
                    );
                } else {
                    let oa = self.exp(&args[0], "OfNat.ofNat", 3)?;
                    let _ = self.exp(&oa[0], "Nat", 0)?;
                    let ia = self.exp(&oa[2], "instOfNatNat", 1)?;
                    req_a!(
                        self.nat(&oa[1])? == "8" && self.nat(&ia[0])? == "8",
                        "BitVec width != 8"
                    );
                }
                cur = args[1].clone();
                continue;
            }
            if self.is(nm, "Nat.zero") && args.is_empty() {
                self.chk(nm, "Nat.zero")?;
                return Ok(0);
            }
            if args.is_empty() {
                if let Some(v) = self.mono_val(nm) {
                    cur = (v, None);
                    continue;
                }
            }
            break;
        }
        art_err("unable to decode UInt8")
    }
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
                    digest: blake3_slices(&[LVL_DOM, b"zero"]),
                    nat_val: 0,
                },
            )]),
            exprs: ChunkedExprMap::default(),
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
    pub fn parse_ndjson(raw_ndjson: &[u8], max_bytes: usize) -> OptRes<Self> {
        req_p!(
            !raw_ndjson.is_empty() && raw_ndjson.len() <= max_bytes,
            "NDJSON empty or exceeds byte limit"
        );
        let (mut dag, mut any) = (Self::new_empty(), false);
        for (idx, line) in raw_ndjson.split(|&b| b == b'\n').enumerate() {
            any |= dag.ingest_ndjson_line(line, idx + 1)?;
        }
        req_p!(any, "NDJSON empty");
        dag.finish_raw_blake3(blake3_bytes(raw_ndjson));
        Ok(dag)
    }
    pub fn ingest_ndjson_line(&mut self, raw_line: &[u8], line: usize) -> OptRes<bool> {
        use ExportDeclKind as K;
        use ExportExpr as E;
        use ExportLevel as L;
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
            decl_order: dord,
            inductive_siblings: isibs,
            axioms,
            format_version: fver,
            top_level_decl_count: top_n,
            raw_blake3: _,
        } = self;
        let (
            mut cur,
            mut hm,
            mut dm,
            mut in_id,
            mut in_nm,
            mut il_id,
            mut il_v,
            mut ie_id,
            mut ie_e,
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
        macro_rules! req {
            ($v:expr, $w:expr) => {
                req_f($v, $w, line)?
            };
        }
        const DECL_K: [(&str, K, bool); 7] = [
            ("axiom", K::Axiom, false),
            ("thm", K::Thm, true),
            ("def", K::Def, true),
            ("opaque", K::Opaque, true),
            ("quot", K::Quot, false),
            ("ctor", K::Ctor, false),
            ("rec", K::Rec, false),
        ];
        let top_keys = cur.parse_object(0, |c, key| {
            if let Some(&(_, dk, hv)) = DECL_K.iter().find(|&&(s, _, _)| s == key) {
                dm = true;
                let (nm, d) = ParsedDeclFields::parse(c, dk, names, hv, 1)?;
                if dk == K::Axiom {
                    axioms.insert(nm);
                }
                insert_decl(decls, dord, names, nm, d)?;
                *top_n += 1;
                return Ok(());
            }
            match key {
                "meta" => {
                    hm = true;
                    let mut ver = None;
                    c.parse_object(1, |mc, mk| {
                        if mk != "format" {
                            return mc.skip_value(2);
                        }
                        mc.parse_object(2, |fc, fk| {
                            if fk != "version" {
                                return fc.skip_value(3);
                            }
                            ver = Some(fc.parse_string_cow()?.into_owned());
                            Ok(())
                        })
                        .map(|_| ())
                    })?;
                    *fver = Some(req!(ver, "meta.format.version"));
                }
                "in" => in_id = Some(c.parse_u64()?),
                "il" => il_id = Some(c.parse_u64()?),
                "ie" => ie_id = Some(c.parse_u64()?),
                "bvar" => ie_e = Some(E::BVar(c.parse_u64()?)),
                "sort" => ie_e = Some(E::Sort(c.parse_u64()?)),
                "str" => {
                    let (pre, tail) = parse_u64_and(c, 1, "pre", "str", |x| {
                        Ok(x.parse_string_cow()?.into_owned())
                    })?;
                    let (pid, ts) = (req!(pre, "str.pre"), req!(tail, "str.str"));
                    let popt = names.get_by_export_id(pid);
                    check_parent_ref_strictly_prior(in_id.unwrap_or(0), pid, popt.is_some())
                        .map_err(|_| perr(format!("bad pre {pid} L{line}")))?;
                    req_p!(
                        validate_export_str_segment(ts.as_bytes()).is_ok(),
                        format!("illegal seg `{ts}` L{line}")
                    );
                    in_nm = Some(names.intern(req!(popt, "pre"), SEG_STR, ts.as_bytes(), 0)?);
                }
                "num" => {
                    let [pre, ni] = parse_u64_fields(c, 1, ["pre", "i"])?;
                    in_nm = Some(names.intern(
                        res_name(names, req!(pre, "num.pre"), "num.pre", line)?,
                        SEG_NUM,
                        &[],
                        req!(ni, "num.i"),
                    )?);
                }
                "succ" | "max" | "imax" | "param" => {
                    let nid = il_id.unwrap_or(0);
                    let (level, nat_val) = match key {
                        "succ" => {
                            let a = c.parse_u64()?;
                            let nv = lookup_lvl(levels, nid, a, line)?.nat_val;
                            (
                                L::Succ(a),
                                if nv < u32::MAX - 1 { nv + 1 } else { u32::MAX },
                            )
                        }
                        "max" | "imax" => {
                            let (a, b) = c.parse_u64_pair(1)?;
                            (
                                if key == "max" {
                                    L::Max(a, b)
                                } else {
                                    L::IMax(a, b)
                                },
                                u32::MAX,
                            )
                        }
                        _ => (
                            L::Param(res_name(names, c.parse_u64()?, "param", line)?),
                            u32::MAX,
                        ),
                    };
                    il_v = Some(LevelRecord {
                        level,
                        digest: hash_level_with(
                            level,
                            |rid| Ok(lookup_lvl(levels, nid, rid, line)?.digest),
                            |n, h| names.hash_into(n, h),
                        )?,
                        nat_val,
                    });
                }
                "const" => {
                    let (n, u) = parse_u64_and(c, 1, "name", "us", |x| x.parse_u64_vec(2))?;
                    ie_e = Some(E::Const {
                        name: res_name(names, req!(n, "const.name"), "const", line)?,
                        us: req!(u, "const.us"),
                    });
                }
                "app" => {
                    let [f, a] = parse_u64_fields(c, 1, ["fn", "arg"])?;
                    ie_e = Some(E::App {
                        fn_expr: req!(f, "app.fn"),
                        arg_expr: req!(a, "app.arg"),
                    });
                }
                "mdata" => {
                    let [inner] = parse_u64_fields(c, 1, ["expr"])?;
                    ie_e = Some(E::MData {
                        inner: req!(inner, "mdata.expr"),
                    });
                }
                "lam" | "forallE" | "letE" => {
                    let (mut u, mut bi, mut nondep) = ([None; 4], BinderInfo::Default, false);
                    c.parse_object(1, |xc, xk| match xk {
                        "name" | "type" | "value" | "body" => {
                            let p = ["name", "type", "value", "body"]
                                .iter()
                                .position(|&k| k == xk)
                                .unwrap_or(0);
                            u[p] = Some(xc.parse_u64()?);
                            Ok(())
                        }
                        "binderInfo" => {
                            let s = xc.parse_string_cow()?;
                            bi = BinderInfo::parse_opt(&s)
                                .ok_or_else(|| perr(format!("bad binderInfo `{s}`")))?;
                            Ok(())
                        }
                        "nondep" => {
                            nondep = xc.parse_bool()?;
                            Ok(())
                        }
                        _ => xc.skip_value(2),
                    })?;
                    let (ty, body, bn) = (
                        req!(u[1], key),
                        req!(u[3], key),
                        match u[0] {
                            Some(n) => res_name(names, n, key, line)?,
                            None => 0,
                        },
                    );
                    ie_e = Some(match key {
                        "letE" => E::LetE {
                            decl_name: bn,
                            ty,
                            val: req!(u[2], "letE.val"),
                            body,
                            nondep,
                        },
                        "lam" => E::Lam {
                            binder_name: bn,
                            binder_info: bi,
                            ty,
                            body,
                        },
                        _ => E::ForallE {
                            binder_name: bn,
                            binder_info: bi,
                            ty,
                            body,
                        },
                    });
                }
                "proj" => {
                    let [tn, ix, se] = parse_u64_fields(c, 1, ["typeName", "idx", "struct"])?;
                    ie_e = Some(E::Proj {
                        type_name: res_name(names, req!(tn, "proj.typeName"), "proj", line)?,
                        idx: req!(ix, "proj.idx"),
                        struct_expr: req!(se, "proj.struct"),
                    });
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
                    ie_e = Some(E::Lit(if is_nat {
                        ExportLit::NatVal(s)
                    } else {
                        ExportLit::StrVal(s)
                    }));
                }
                "inductive" => {
                    dm = true;
                    let (mut blk, mut bt, mut bm, mut f) =
                        (false, Vec::new(), Vec::new(), ParsedDeclFields::default());
                    c.parse_object(1, |ic, ik| match ik {
                        "types" | "recs" | "ctors" => ic
                            .parse_array(2, |ac, _| {
                                if ik == "ctors" {
                                    ac.skip_ws();
                                    if ac.peek() != Some(b'{') {
                                        f.ctor_ids.push(ac.parse_u64()?);
                                        return Ok(());
                                    }
                                }
                                blk = true;
                                let dk = match ik {
                                    "types" => K::Ind,
                                    "recs" => K::Rec,
                                    _ => K::Ctor,
                                };
                                let (nm, d) = ParsedDeclFields::parse(ac, dk, names, false, 3)?;
                                insert_decl(decls, dord, names, nm, d)?;
                                if ik == "types" {
                                    bt.push(nm);
                                }
                                bm.push(nm);
                                Ok(())
                            })
                            .map(|_| ()),
                        _ => f.parse_field(ic, ik, names, 1, line),
                    })?;
                    if blk {
                        check_export_dag_decl_kind_and_binding(
                            K::Ind.tag(),
                            f.bools[0],
                            false,
                            false,
                            0,
                            false,
                        )
                        .map_err(|_| perr(format!("unsafe ind L{line}")))?;
                        validate_ind_block_decls(decls, &bt, &bm)
                            .map_err(|m| perr(format!("{m} L{line}")))?;
                        for t in bt {
                            isibs.insert(t, bm.clone());
                        }
                    } else {
                        let (nm, d) = f.finish(K::Ind, names, false, line)?;
                        insert_decl(decls, dord, names, nm, d)?;
                    }
                    *top_n += 1;
                }
                _ => return Err(perr(format!("unknown key `{key}` L{line}"))),
            }
            Ok(())
        })?;
        cur.expect_eof()?;
        match (hm || dm, in_id, il_id, ie_id) {
            (true, None, None, None) => req_p!(top_keys == 1, format!("L{line} needs 1 key")),
            (false, Some(idx), None, None) => {
                req_p!(top_keys == 2, "in needs 2 keys");
                names.bind_export_id(idx, req!(in_nm, "in"), line)?;
            }
            (false, None, Some(idx), None) => req_p!(
                top_keys == 2 && levels.insert(idx, req!(il_v, "il")).is_none(),
                format!("bad/dup il {idx}")
            ),
            (false, None, None, Some(idx)) => {
                let expr = req!(ie_e, "ie");
                let digest = hash_expr_with(
                    &expr,
                    &mut (),
                    |_, id| Ok(lookup_lvl(levels, 0, id, line)?.digest),
                    |_, id| lookup_edig(exprs, idx, id, line),
                    |n, h| names.hash_into(n, h),
                )?;
                req_p!(
                    top_keys == 2 && exprs.insert(idx, ExprRecord { expr, digest }).is_none(),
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
    pub fn strip_mdata_id(&self, id: u64) -> OptRes<u64> {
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
    pub fn expr_merkle_digest(&self, id: u64) -> OptRes<[u8; 32]> {
        self.exprs
            .get(&id)
            .map(|r| r.digest)
            .ok_or_else(|| perr(format!("dangling expr {id}")))
    }
    pub fn expr_references_const(&self, root_id: u64, target_const: &str) -> OptRes<bool> {
        let mut deps = BTreeSet::new();
        collect_expr_deps_in_env(self, root_id, false, &mut deps)?;
        Ok(self
            .names
            .lookup_dotted(target_const)
            .is_some_and(|cid| deps.contains(&cid)))
    }
    fn decode_bytes_checked(
        &self,
        ty: Option<(u64, bool)>,
        val_id: u64,
        layout: ByteListLayout,
        auth: &BTreeSet<u32>,
    ) -> OptRes<Vec<u8>> {
        let chk = |nm, r: &str| self.require_authorized_prelude_public(nm, auth, r);
        let ev = ByteEval {
            env: self,
            strict: false,
            chk: &chk,
        };
        if let Some((tid, lets)) = ty {
            ev.vlist(&(tid, None), layout, lets)?;
        }
        ev.decode(val_id, layout)
    }
    pub fn decode_bytes_def_with_base(
        &self,
        def_name: &str,
        layout: ByteListLayout,
        auth: &BTreeSet<u32>,
    ) -> OptRes<Vec<u8>> {
        let (_, decl, val_id) = resolve_monomorphic_decl(
            self,
            def_name,
            ExportDeclKind::Def,
            E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH,
        )?;
        self.decode_bytes_checked(Some((decl.type_expr, true)), val_id, layout, auth)
    }
    pub fn collect_expr_deps_public(
        &self,
        root_expr_id: u64,
        out: &mut BTreeSet<u32>,
    ) -> OptRes<()> {
        collect_expr_deps_in_env(self, root_expr_id, false, out)
    }
    pub fn verify_exact_ast_public(
        &self,
        expr_id: u64,
        expected: &OptionBNoStdExprAst,
        err_code: &'static str,
    ) -> OptRes<()> {
        verify_exact_ast_in_env(self, expr_id, expected, err_code, 0)
    }
    pub fn decode_bytes_expr_public(
        &self,
        root_id: u64,
        layout: ByteListLayout,
        auth: &BTreeSet<u32>,
    ) -> OptRes<Vec<u8>> {
        self.decode_bytes_checked(None, root_id, layout, auth)
    }
    pub fn require_authorized_prelude_public(
        &self,
        nm: u32,
        auth: &BTreeSet<u32>,
        ctx: &str,
    ) -> OptRes<()> {
        req_optb!(
            auth.contains(&nm),
            E_NOSTD_OPTB_BASE_DIGEST_MISMATCH,
            format!("unpinned `{}` in {ctx}", self.names.display(nm))
        );
        Ok(())
    }
    fn fresh_decl_digest(&self, id: u32) -> OptRes<[u8; 32]> {
        Ok(compute_transitive_decl_digest_in_env(
            self,
            id,
            &mut ExportDeclDigestCtx::new(),
            &mut BTreeMap::new(),
            &mut BTreeMap::new(),
            0,
            false,
        )?
        .0)
    }
    pub fn compute_transitive_decl_digest_with_detail(
        &self,
        name: u32,
        ctx: &mut ExportDeclDigestCtx,
        depth: usize,
    ) -> OptRes<([u8; 32], bool)> {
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
    pub fn compute_transitive_decl_digest(&self, decl_name: &str) -> OptRes<[u8; 32]> {
        self.fresh_decl_digest(
            self.names
                .lookup_dotted(decl_name)
                .ok_or_else(|| berr(format!("decl `{decl_name}` absent")))?,
        )
    }
    pub(crate) fn compute_nested_detail_digest(&self, did: u32) -> OptRes<[u8; 32]> {
        let decl = self.decls.get(&did).ok_or_else(|| berr("decl absent"))?;
        req_p!(
            matches!(
                decl.kind,
                ExportDeclKind::Ind | ExportDeclKind::Ctor | ExportDeclKind::Rec
            ),
            "nested requires Ind/Ctor/Rec"
        );
        let (mut lm, mut em) = (BTreeMap::new(), BTreeMap::new());
        let mut dh = DeclHasher::new(self, blake3::Hasher::new(), &mut lm, &mut em);
        dh.full(
            PINNED_NESTED_DETAIL_DOMAIN,
            did,
            decl,
            DeclDetailHashMode::OptB,
        )?;
        Ok(dh.finish())
    }
    pub(crate) fn is_pinned_lean435_nested_decl(&self, did: u32) -> bool {
        let Some(&(_, mh, dh)) = PINNED_LEAN435_NESTED_INDUCTIVE_DECLS
            .iter()
            .find(|&&(n, _, _)| self.names.matches_dotted_str(did, n))
        else {
            return false;
        };
        let (Ok(em), Ok(ed)) = (decode_hex32_strict(mh), decode_hex32_strict(dh)) else {
            return false;
        };
        self.fresh_decl_digest(did).is_ok_and(|a| a == em)
            && self
                .compute_nested_detail_digest(did)
                .is_ok_and(|a| a == ed)
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBNoStdLevelAst {
    Zero,
    Succ(Box<Self>),
    Max(Box<Self>, Box<Self>),
    IMax(Box<Self>, Box<Self>),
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
    App(Box<Self>, Box<Self>),
    Lam {
        ty: Box<Self>,
        body: Box<Self>,
    },
    ForallE {
        ty: Box<Self>,
        body: Box<Self>,
    },
    LetE {
        ty: Box<Self>,
        val: Box<Self>,
        body: Box<Self>,
    },
    Proj {
        type_name: String,
        idx: u64,
        struct_expr: Box<Self>,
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
            ensure!(vis <= max_nodes, on_lim());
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
                    for x in [ty, val, body] {
                        stack.push(x);
                    }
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
) -> OptRes<VerifiedPinnedAxiom> {
    match VerifiedPinnedAxiom::verify(name.clone(), actual, ok_name, ok_pin) {
        Ok(w) => Ok(w),
        Err(ExportDagParseCoreError::InvalidRecordEnvelope) => fail(
            E_NOSTD_OPTB_FORBIDDEN_AXIOM,
            format!("forbidden axiom `{name}`"),
        ),
        Err(_) => Err(berr(format!(
            "forged axiom `{name}` Merkle digest `{}`",
            encode_hex(&actual)
        ))),
    }
}
#[derive(Clone, Debug)]
pub struct AxiomPinnedExportDag {
    dag: ExportDag,
    verified_axioms: Vec<String>,
    verified_axiom_witnesses: Vec<VerifiedPinnedAxiom>,
}
impl_getters!(AxiomPinnedExportDag {
    cref dag: ExportDag,
    ref verified_axioms: [String],
    ref verified_axiom_witnesses: [VerifiedPinnedAxiom],
});
impl AxiomPinnedExportDag {
    pub fn parse_and_pin_axioms(raw_ndjson: &[u8], max_bytes: usize) -> OptRes<Self> {
        let (dag, mut ctx, mut mask, mut wits) = (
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
            wits.push(w);
        }
        Ok(Self {
            dag,
            verified_axioms: NOSTD_PERMITTED_AXIOMS
                .iter()
                .enumerate()
                .filter(|&(i, _)| (mask & (1u8 << i)) != 0)
                .map(|(_, a)| (*a).to_string())
                .collect(),
            verified_axiom_witnesses: wits,
        })
    }
    pub fn into_dag(self) -> ExportDag {
        self.dag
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
) -> OptRes<()> {
    use ExportExpr as E;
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
            E::Const { name: n, us: _ }
            | E::Proj {
                type_name: n,
                idx: _,
                struct_expr: _,
            } => {
                deps.insert(*n);
            }
            E::Lit(lit) if include_lit_types => {
                deps.extend(env.lookup_dotted_view(match lit {
                    ExportLit::NatVal(_) => "Nat",
                    ExportLit::StrVal(_) => "String",
                }));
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
    expected: &LvlAst,
    depth: usize,
) -> bool {
    use ExportLevel as L;
    if depth > MAX_NOSTD_EXPR_DEPTH {
        return false;
    }
    let nd = depth + 1;
    match (env.get_level_view(id), expected) {
        (Some(L::Zero), LvlAst::Zero) => true,
        (Some(L::Succ(a)), LvlAst::Succ(e)) => level_matches_ast_in_env(env, a, e, nd),
        (Some(L::Max(a1, a2)), LvlAst::Max(e1, e2))
        | (Some(L::IMax(a1, a2)), LvlAst::IMax(e1, e2)) => {
            level_matches_ast_in_env(env, a1, e1, nd) && level_matches_ast_in_env(env, a2, e2, nd)
        }
        (Some(L::Param(nm)), LvlAst::Param(exp)) => env.name_matches_dotted(nm, exp),
        _ => false,
    }
}
pub(crate) fn verify_exact_ast_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    expr_id: u64,
    expected: &ExprAst,
    err_code: &'static str,
    depth: usize,
) -> OptRes<()> {
    use ExportExpr as E;
    use ExportLit as Lit;
    use ExprAst as A;
    macro_rules! req_e {
        ($c:expr, $m:expr) => {
            req_optb!($c, err_code, $m)
        };
    }
    req_e!(depth <= MAX_NOSTD_EXPR_DEPTH, "AST depth exceeded");
    let expr_id = strip_mdata_in_env(env, expr_id);
    let (actual, nd, mut kids) = (
        env.get_expr_view(expr_id)
            .ok_or_else(|| oerr!(err_code, format!("dangling expr 0x{expr_id:x}")))?,
        depth + 1,
        [None::<(u64, &A)>; 3],
    );
    match (actual, expected) {
        (E::BVar(a), A::BVar(e)) if a == e => {}
        (E::Sort(lid), A::Sort(el)) if env.level_matches_nat_view(*lid, *el) => {}
        (E::Lit(Lit::NatVal(a)), A::NatVal(e)) if a == e => {}
        (E::Lit(Lit::StrVal(a)), A::StrVal(e)) if a == e => {}
        (E::Const { name, us: _ }, A::Const(en)) => {
            req_e!(env.name_matches_dotted(*name, en), "const mismatch")
        }
        (E::Const { name, us }, A::ConstLevels(en, eus)) => req_e!(
            env.name_matches_dotted(*name, en)
                && us.len() == eus.len()
                && us
                    .iter()
                    .zip(eus)
                    .all(|(&al, el)| level_matches_ast_in_env(env, al, el, 0)),
            "const/level mismatch"
        ),
        (
            E::App {
                fn_expr: a1,
                arg_expr: a2,
            },
            A::App(e1, e2),
        )
        | (
            E::Lam {
                binder_name: _,
                binder_info: _,
                ty: a1,
                body: a2,
            },
            A::Lam { ty: e1, body: e2 },
        )
        | (
            E::ForallE {
                binder_name: _,
                binder_info: _,
                ty: a1,
                body: a2,
            },
            A::ForallE { ty: e1, body: e2 },
        ) => {
            kids[0] = Some((*a1, e1));
            kids[1] = Some((*a2, e2));
        }
        (
            E::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            },
            A::LetE {
                ty: et,
                val: ev,
                body: eb,
            },
        ) => {
            kids = [Some((*ty, et)), Some((*val, ev)), Some((*body, eb))];
        }
        (
            E::Proj {
                type_name,
                idx,
                struct_expr,
            },
            A::Proj {
                type_name: etn,
                idx: eidx,
                struct_expr: es,
            },
        ) => {
            req_e!(
                env.name_matches_dotted(*type_name, etn) && idx == eidx,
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
fn resolve_monomorphic_decl<'a>(
    dag: &'a ExportDag,
    name: &str,
    kind: ExportDeclKind,
    ec: &'static str,
) -> OptRes<(u32, &'a ExportDecl, u64)> {
    let ks = kind.as_str();
    let miss = || oerr!(ec, format!("missing {ks} `{name}`"));
    let key = dag.names.lookup_dotted(name).ok_or_else(miss)?;
    let decl = dag
        .decls
        .get(&key)
        .filter(|d| d.kind == kind)
        .ok_or_else(miss)?;
    check_export_dag_decl_kind_and_binding(
        decl.kind.tag(),
        false,
        true,
        decl.value_expr.is_some(),
        decl.level_params.len(),
        true,
    )
    .map_err(|_| oerr!(ec, format!("{ks} not monomorphic")))?;
    Ok((
        key,
        decl,
        decl.value_expr
            .ok_or_else(|| oerr!(ec, format!("{ks} no value")))?,
    ))
}
fn check_decl_structural_integrity(dag: &ExportDag, decl: &ExportDecl) -> OptRes<()> {
    use ExportDeclDetail as D;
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
    let (get, pin) = (
        |id| dag.decls.get(&id),
        |id| dag.is_pinned_lean435_nested_decl(id),
    );
    match detail {
        D::Quot { quot_kind } => check_quot_decl_header_and_arity(
            quot_kind.tag(),
            dag.names.matches_dotted_str(dn, quot_kind.expected_name()),
            lp_count,
            value_expr.is_some(),
        )
        .map_err(|_| perr("forged base carrier `Quot`")),
        D::Ind {
            num_params,
            num_indices: _,
            all,
            ctors,
            is_rec: _,
            is_reflexive: _,
            num_nested,
        } => {
            req_p!(
                value_expr.is_none()
                    && (*num_nested == 0 || pin(dn))
                    && !all.is_empty()
                    && all.contains(&dn),
                "invalid Ind"
            );
            for &sib in all {
                req_p!(
                    get(sib).is_some_and(|sd| {
                        sd.level_params == *level_params
                            && sd.detail.as_ind().is_some_and(|(snp, sall, _, sn)| {
                                snp == *num_params
                                    && sall == all.as_slice()
                                    && sn == *num_nested
                                    && (sn == 0 || pin(sib))
                            })
                    }),
                    "Ind sibling mismatch"
                );
            }
            for (ci, &cn) in ctors.iter().enumerate() {
                req_p!(
                    get(cn).is_some_and(|cd| {
                        cd.level_params == *level_params
                            && cd.detail.as_ctor().is_some_and(|(i, cidx, np, _)| {
                                i == dn && cidx == ci as u64 && np == *num_params
                            })
                    }),
                    "Ind ctor mismatch"
                );
            }
            Ok(())
        }
        D::Ctor {
            induct,
            cidx,
            num_params,
            num_fields: _,
        } => {
            req_p!(
                value_expr.is_none()
                    && get(*induct).is_some_and(|id| {
                        *level_params == id.level_params
                            && id.detail.as_ind().is_some_and(|(inp, _, ic, _)| {
                                *num_params == inp
                                    && usize::try_from(*cidx).ok().and_then(|i| ic.get(i))
                                        == Some(&dn)
                            })
                    }),
                "forged Ctor"
            );
            Ok(())
        }
        D::Rec {
            all,
            num_params,
            num_indices: _,
            num_motives: _,
            num_minors: _,
            rules,
            k: _,
        } => {
            let &first = all.first().ok_or_else(|| perr("rec empty all"))?;
            req_p!(
                value_expr.is_none()
                    && get(first).and_then(|fi| fi.detail.as_ind()).is_some_and(
                        |(inp, iall, _, n)| {
                            *num_params == inp
                                && iall == all.as_slice()
                                && (n == 0 || (pin(dn) && pin(first)))
                        }
                    ),
                "rec metadata mismatch"
            );
            for &ExportRecRule {
                ctor,
                nfields,
                rhs: _,
            } in rules
            {
                req_p!(
                    get(ctor)
                        .and_then(|cd| cd.detail.as_ctor())
                        .is_some_and(|(_, _, _, nf)| nfields == nf),
                    "rec rule mismatch"
                );
            }
            Ok(())
        }
        D::Axiom | D::Def { hints: _ } | D::Thm | D::Opaque => Ok(()),
    }
}
pub fn audit_option_b_export_nostd(
    raw_ndjson: &[u8],
    binding: &NoStdOptionBBinding,
) -> OptRes<(ExportDag, OptionBNoStdAuditReport)> {
    use ExportDeclKind as K;
    use OptionBNoStdExpectedDefValue as Dv;
    let NoStdOptionBBinding {
        ref theorem_name,
        ref expected_statement,
        ref expected_defs,
        ref pinned_base_decls,
        ref protected_namespaces,
        max_export_bytes,
    } = *binding;
    let pinned = AxiomPinnedExportDag::parse_and_pin_axioms(raw_ndjson, max_export_bytes)?;
    let (axioms, dag) = (pinned.verified_axioms().to_vec(), pinned.into_dag());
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
    let mut tdig = |id| {
        compute_transitive_decl_digest_in_env(&dag, id, &mut ctx, &mut lm, &mut em, 0, false)
            .map(|r| r.0)
    };
    for &ax in &dag.axioms {
        let ax_name = dag.names.display(ax);
        if let Some(exp) = pinned_base_decls.get(&ax_name) {
            let actual = tdig(ax)?;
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
            .ok_or_else(|| berr(format!("base `{decl_name}` missing")))?;
        ensure!(
            tdig(key)? == *exp,
            berr(format!("base `{decl_name}` mismatch"))
        );
        verified_base_decls += 1;
    }
    let ExportDeclDigestCtx {
        visiting: _,
        decl_memo: _,
        authorized: auth,
    } = ctx;
    for (&did, decl) in &dag.decls {
        ensure!(
            !(protected_namespaces
                .iter()
                .any(|p| dag.names.in_protected_namespace(did, p))
                && !auth.contains(&did)),
            berr(format!(
                "unpinned protected decl `{}`",
                dag.names.display(did)
            ))
        );
        check_decl_structural_integrity(&dag, decl)?;
    }
    let res = |n: &str, k, c| resolve_monomorphic_decl(&dag, n, k, c);
    let (_, thm, _) = res(theorem_name, K::Thm, E_NOSTD_OPTB_THEOREM_MISSING)?;
    verify_exact_ast_in_env(
        &dag,
        thm.type_expr,
        expected_statement,
        E_NOSTD_OPTB_STMT_MISMATCH,
        0,
    )?;
    let (theorem_type_blake3, mut vb, mut exact_vals) = (
        dag.expr_merkle_digest(thm.type_expr)?,
        BTreeSet::new(),
        Vec::with_capacity(expected_defs.len()),
    );
    for OptionBNoStdExpectedDef { name, expected } in expected_defs {
        let key = match expected {
            Dv::ExactDefValueAst(ast) => {
                let (key, _, vid) = res(name, K::Def, E_NOSTD_OPTB_DEF_VALUE_MISMATCH)?;
                verify_exact_ast_in_env(&dag, vid, ast, E_NOSTD_OPTB_DEF_VALUE_MISMATCH, 0)?;
                exact_vals.push(vid);
                key
            }
            Dv::ByteListMatchingBlake3 {
                layout,
                expected_blake3,
                expected_len,
            } => {
                let (key, def, vid) = res(name, K::Def, E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH)?;
                let decoded =
                    dag.decode_bytes_checked(Some((def.type_expr, false)), vid, *layout, &auth)?;
                req_a!(
                    decoded.len() == *expected_len && blake3_bytes(&decoded) == *expected_blake3,
                    format!("artifact `{name}` mismatch")
                );
                key
            }
        };
        vb.insert(key);
    }
    for eid in core::iter::once(thm.type_expr).chain(exact_vals) {
        let mut deps = BTreeSet::new();
        collect_expr_deps_in_env(&dag, eid, false, &mut deps)?;
        for dep in deps {
            req_optb!(
                auth.contains(&dep) || vb.contains(&dep),
                E_NOSTD_OPTB_UNBOUND_CONST,
                format!("unbound `{}`", dag.names.display(dep))
            );
        }
    }
    let (export_blake3, decl_count, top_level_decl_count) =
        (dag.raw_blake3, dag.decls.len(), dag.top_level_decl_count);
    Ok((
        dag,
        OptionBNoStdAuditReport {
            export_blake3,
            format_version,
            theorem_name: theorem_name.clone(),
            theorem_type_blake3,
            decl_count,
            top_level_decl_count,
            axioms,
            verified_base_decls,
            value_bound_defs: vb.len(),
        },
    ))
}
