#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Option B C1 AST/DAG parser and verifier.
use crate::{pqc_lms::encode_hex, recipe::*};
use alloc::{
    borrow::Cow,
    boxed::Box,
    collections::{BTreeMap as BMap, BTreeSet as BSet},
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
pub_strs!(
    OPTB_BASE_DECL_DIGEST_DOMAIN = "noble-pcc-optb-base-decl/v1",
    PINNED_NESTED_DETAIL_DOMAIN = "noble-lean435-nested-detail/v1",
);
pub const NOSTD_PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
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
define_coded_error!(OptionBNoStdError, fn oerr);
type OptErr = OptionBNoStdError;
type R<T> = Result<T, OptErr>;
type B3 = [u8; 32];
type DMap = BMap<u64, B3>;
type Lvl = OptionBNoStdLevelAst;
type Ast = OptionBNoStdExprAst;
type Ex = ExportExpr;
type Ed = ExportDecl;
type Ek = ExportDeclKind;
type Edd = ExportDeclDetail;
type El = ExportLevel;
type Rh = ReducibilityHint;
type Qk = QuotKind;
type Na = ExportNameArena;
type Bi = BinderInfo;
type Bl = ByteListLayout;
type Cur<'a> = NdjsonCursor<'a>;
type Ctx = ExportDeclDigestCtx;
const LVL_DOM: &[u8] = b"noble-pcc-optb-level/v1\0";
const EXPR_DOM: &[u8] = b"noble-pcc-optb-expr/v2\0";
const E_P: &str = E_NOSTD_OPTB_PARSE_INVALID;
const E_B: &str = E_NOSTD_OPTB_BASE_DIGEST_MISMATCH;
const E_A: &str = E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH;
const E_D: &str = E_NOSTD_OPTB_DEF_VALUE_MISMATCH;
const D_MAX: usize = MAX_NOSTD_EXPR_DEPTH;
const J_MAX: usize = MAX_NOSTD_JSON_DEPTH;
const L_MAX: usize = MAX_NOSTD_NDJSON_LINE_BYTES;
macro_rules! perr {
    ($m:expr) => {
        oerr(E_P, $m)
    };
}
macro_rules! berr {
    ($m:expr) => {
        oerr(E_B, $m)
    };
}
macro_rules! aerr {
    ($m:expr) => {
        oerr(E_A, $m)
    };
}
macro_rules! req_o {
    ($c:expr, $k:expr, $m:expr) => {
        ensure!($c, oerr($k, $m))
    };
}
macro_rules! req_p {
    ($c:expr, $m:expr) => {
        req_o!($c, E_P, $m)
    };
}
macro_rules! req_a {
    ($c:expr, $m:expr) => {
        req_o!($c, E_A, $m)
    };
}
fn po<T>(v: Option<T>, m: &str) -> R<T> {
    v.ok_or_else(|| perr!(m))
}
fn pm<T, E>(r: Result<T, E>, m: &str) -> R<T> {
    r.map_err(|_| perr!(m))
}
pub fn is_canonical_decimal_nat(s: &str) -> bool {
    is_canonical_nat_val_bytes(s.as_bytes())
}
pub fn decode_hex32_strict(hex: &str) -> R<B3> {
    decode_hex32_nostd(hex.as_bytes())
        .map_err(|_| perr!(format!("invalid 64-char hex (len={})", hex.len())))
}
pub(crate) fn push_export_expr_children(expr: &Ex, st: &mut Vec<u64>) {
    match expr {
        Ex::App {
            fn_expr: a,
            arg_expr: b,
        }
        | Ex::Lam {
            binder_name: _,
            binder_info: _,
            ty: a,
            body: b,
        }
        | Ex::ForallE {
            binder_name: _,
            binder_info: _,
            ty: a,
            body: b,
        } => st.extend([*a, *b]),
        Ex::LetE {
            decl_name: _,
            ty,
            val,
            body,
            nondep: _,
        } => st.extend([*ty, *val, *body]),
        Ex::Proj {
            type_name: _,
            idx: _,
            struct_expr: i,
        }
        | Ex::MData { inner: i } => st.push(*i),
        Ex::BVar(_) | Ex::Sort(_) | Ex::Const { name: _, us: _ } | Ex::Lit(_) => {}
    }
}
pub struct NdjsonCursor<'a> {
    s: &'a str,
    b: &'a [u8],
    p: usize,
    ln: usize,
}
impl<'a> Cur<'a> {
    pub fn new(src: &'a str, line_no: usize) -> Self {
        Self {
            s: src,
            b: src.as_bytes(),
            p: 0,
            ln: line_no,
        }
    }
    pub fn line_no(&self) -> usize {
        self.ln
    }
    pub fn err(&self, msg: &str) -> OptErr {
        perr!(format!("NDJSON L{}:{}: {msg}", self.ln, self.p))
    }
    #[inline]
    pub fn peek(&self) -> Option<u8> {
        self.b.get(self.p).copied()
    }
    pub fn skip_ws(&mut self) {
        self.p = skip_json_ws(self.b, self.p);
    }
    pub fn expect_byte(&mut self, exp: u8) -> R<()> {
        self.skip_ws();
        ensure!(
            self.peek() == Some(exp),
            self.err(&format!("expected `{}`", exp as char))
        );
        self.p += 1;
        Ok(())
    }
    pub fn expect_eof(&mut self) -> R<()> {
        check_ndjson_record_eof(self.b, self.p).map_err(|_| self.err("trailing tokens"))?;
        self.p = self.b.len();
        Ok(())
    }
    fn skip_digits(&mut self, m: &str) -> R<()> {
        ensure!(self.peek().is_some_and(|b| b.is_ascii_digit()), self.err(m));
        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.p += 1;
        }
        Ok(())
    }
    fn skip_uint(&mut self) -> R<()> {
        match self.peek() {
            Some(b'0') => {
                self.p += 1;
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
        let ok = self.b.get(self.p..self.p.saturating_add(lit.len())) == Some(lit);
        if ok {
            self.p += lit.len();
        }
        ok
    }
    fn decode_escape(&self, rb: &[u8], i: &mut usize) -> R<char> {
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
        let h4 = |o| parse_hex4_at(rb, o).map_err(|_| self.err("invalid \\uXXXX"));
        let c = h4(*i)?;
        *i += 4;
        let cp = if (0xD800..=0xDBFF).contains(&c) {
            req_p!(rb.get(*i..*i + 2) == Some(b"\\u"), "lone high surrogate");
            let lo = h4(*i + 2)?;
            *i += 6;
            req_p!((0xDC00..=0xDFFF).contains(&lo), "bad low surrogate");
            0x10000 + (((c as u32 - 0xD800) << 10) | (lo as u32 - 0xDC00))
        } else {
            req_p!(!(0xDC00..=0xDFFF).contains(&c), "lone low surrogate");
            c as u32
        };
        char::from_u32(cp).ok_or_else(|| self.err("bad unicode scalar"))
    }
    pub fn parse_string_cow(&mut self) -> R<Cow<'a, str>> {
        self.skip_ws();
        let nx = scan_json_string_literal_bounded(self.b, self.p, L_MAX)
            .map_err(|e| self.err(&format!("string literal: {e:?}")))?;
        let raw = &self.s[self.p + 1..nx - 1];
        self.p = nx;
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
    pub fn parse_u64(&mut self) -> R<u64> {
        self.skip_ws();
        let s = self.p;
        self.skip_uint()?;
        ensure!(
            !matches!(self.peek(), Some(b'.' | b'e' | b'E')),
            self.err("expected int")
        );
        self.s[s..self.p]
            .parse()
            .map_err(|_| self.err("u64 overflow"))
    }
    pub fn parse_bool(&mut self) -> R<bool> {
        self.skip_ws();
        match self.peek() {
            Some(b't') if self.eat(b"true") => Ok(true),
            Some(b'f') if self.eat(b"false") => Ok(false),
            _ => Err(self.err("expected bool")),
        }
    }
    pub fn parse_null(&mut self) -> R<()> {
        self.skip_ws();
        self.eat(b"null")
            .then_some(())
            .ok_or_else(|| self.err("expected null"))
    }
    pub fn parse_int_raw_token(&mut self) -> Result<&'a str, StrictJsonCoreError> {
        self.skip_ws();
        let s = self.p;
        let (e, _) = scan_json_int_token(self.b, s)?;
        self.p = e;
        Ok(&self.s[s..e])
    }
    fn delim<E, M: Fn(OptErr) -> E, F: FnMut(&mut Self, usize) -> Result<(), E>>(
        &mut self,
        d: usize,
        op: u8,
        cl: u8,
        m: &M,
        mut f: F,
    ) -> Result<usize, E> {
        ensure!(
            !(check_export_json_depth(d).is_err() && d > J_MAX),
            m(self.err("JSON depth"))
        );
        self.skip_ws();
        self.expect_byte(op).map_err(m)?;
        self.skip_ws();
        if self.peek() == Some(cl) {
            self.p += 1;
            return Ok(0);
        }
        let mut i = 0;
        loop {
            f(self, i)?;
            i += 1;
            self.skip_ws();
            match self.peek() {
                Some(b',') => {
                    self.p += 1;
                    self.skip_ws();
                }
                Some(b) if b == cl => {
                    self.p += 1;
                    return Ok(i);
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
        let mut seen: Vec<B3> = Vec::with_capacity(6);
        self.delim(d, b'{', b'}', m, |c, _| {
            let k = c.parse_string_cow().map_err(m)?;
            let kh = blake3_bytes(k.as_bytes());
            check_unique_key_not_present(&seen, &kh)
                .map_err(|_| m(c.err(&format!("DuplicateKey: duplicate JSON key `{k}`"))))?;
            seen.push(kh);
            c.expect_byte(b':').map_err(m)?;
            f(c, k.as_ref())
        })
    }
    pub fn parse_object<F: FnMut(&mut Self, &str) -> R<()>>(&mut self, d: usize, f: F) -> R<usize> {
        self.parse_object_with(d, &|e| e, f)
    }
    pub fn parse_array_with<E, F: FnMut(&mut Self, usize) -> Result<(), E>, M: Fn(OptErr) -> E>(
        &mut self,
        d: usize,
        m: &M,
        f: F,
    ) -> Result<usize, E> {
        self.delim(d, b'[', b']', m, f)
    }
    pub fn parse_array<F: FnMut(&mut Self, usize) -> R<()>>(&mut self, d: usize, f: F) -> R<usize> {
        self.parse_array_with(d, &|e| e, f)
    }
    pub fn parse_u64_pair(&mut self, d: usize) -> R<(u64, u64)> {
        let mut p = [0u64; 2];
        let n = self.parse_array(d, |c, i| {
            ensure!(i < 2, c.err("expected pair"));
            p[i] = c.parse_u64()?;
            Ok(())
        })?;
        ensure!(n == 2, self.err("expected pair"));
        Ok((p[0], p[1]))
    }
    pub fn parse_u64_vec(&mut self, d: usize) -> R<Vec<u64>> {
        let mut out = Vec::new();
        self.parse_array(d, |c, _| {
            out.push(c.parse_u64()?);
            Ok(())
        })?;
        Ok(out)
    }
    pub fn skip_value(&mut self, d: usize) -> R<()> {
        ensure!(d <= J_MAX, self.err("JSON depth"));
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
                if self.eat(b"e") || self.eat(b"E") {
                    let _ = self.eat(b"+") || self.eat(b"-");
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
    o: u32,
    l: u32,
    n: u64,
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
    es: Vec<NameEntry>,
    sb: Vec<u8>,
    it: Vec<u32>,
    ds: Vec<u32>,
    sp: BMap<u64, u32>,
}
impl Na {
    fn new() -> Self {
        Self {
            es: vec![NameEntry::default()],
            sb: Vec::new(),
            it: vec![u32::MAX; 1024],
            ds: vec![0],
            sp: BMap::new(),
        }
    }
    fn ent(&self, id: u32) -> NameEntry {
        self.es[id as usize]
    }
    fn seg(&self, e: NameEntry) -> &str {
        core::str::from_utf8(&self.sb[e.o as usize..(e.o + e.l) as usize]).unwrap_or("")
    }
    fn rehash(&mut self) {
        let cap = self.it.len().saturating_mul(2);
        let (mask, mut t) = (cap - 1, vec![u32::MAX; cap]);
        for (i, &e) in self.es.iter().enumerate().skip(1) {
            let kb = if e.k == SEG_STR {
                self.seg(e).as_bytes()
            } else {
                &e.n.to_le_bytes()
            };
            let mut s = (fnv1a_name_key(e.p, e.k, kb) as usize) & mask;
            while t[s] != u32::MAX {
                s = (s + 1) & mask;
            }
            if let Ok(u) = u32::try_from(i) {
                t[s] = u;
            }
        }
        self.it = t;
    }
    fn probe(&self, p: u32, k: u8, b: &[u8], nv: u64) -> (usize, Option<u32>) {
        let mask = self.it.len() - 1;
        let mut s = (fnv1a_name_key(p, k, b) as usize) & mask;
        loop {
            let c = self.it[s];
            if c == u32::MAX {
                return (s, None);
            }
            let e = self.ent(c);
            if e.p == p
                && e.k == k
                && ((k == SEG_STR && self.seg(e).as_bytes() == b) || (k == SEG_NUM && e.n == nv))
            {
                return (s, Some(c));
            }
            s = (s + 1) & mask;
        }
    }
    fn intern(&mut self, p: u32, k: u8, sb: &[u8], n: u64) -> R<u32> {
        let kb = if k == SEG_STR { sb } else { &n.to_le_bytes() };
        if let (_, Some(id)) = self.probe(p, k, kb, n) {
            return Ok(id);
        }
        if self.es.len().saturating_mul(2) >= self.it.len() {
            self.rehash();
        }
        let d = po(self.ent(p).d.checked_add(1), "name depth ovf")?;
        let (o, l) = if k == SEG_STR {
            let (o, l) = (
                pm(u32::try_from(self.sb.len()), "slab ovf")?,
                pm(u32::try_from(sb.len()), "seg ovf")?,
            );
            self.sb.extend_from_slice(sb);
            (o, l)
        } else {
            (0, 0)
        };
        let id = pm(u32::try_from(self.es.len()), "name count ovf")?;
        self.es.push(NameEntry { p, k, d, o, l, n });
        let (s, _) = self.probe(p, k, kb, n);
        self.it[s] = id;
        Ok(id)
    }
    pub fn get_by_export_id(&self, id: u64) -> Option<u32> {
        usize::try_from(id)
            .ok()
            .and_then(|i| self.ds.get(i).copied())
            .or_else(|| self.sp.get(&id).copied())
    }
    fn bind_id(&mut self, id: u64, canon: u32, ln: usize) -> R<()> {
        if check_export_id_insert(
            id,
            self.ds.len(),
            !self.sp.is_empty(),
            self.get_by_export_id(id).is_some(),
        )
        .map_err(|_| perr!(format!("dup `in` {id} L{ln}")))?
        {
            self.ds.push(canon);
        } else {
            self.sp.insert(id, canon);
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
            let e = self.ent(c);
            if e.k != SEG_STR || self.seg(e) != seg {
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
            self.ent(canon).d as usize,
        );
        if d < pl {
            return false;
        }
        let mut c = canon;
        for _ in 0..d - pl {
            c = self.ent(c).p;
        }
        self.matches_dotted_str(c, t)
    }
    fn chain(&self, mut c: u32) -> Vec<u32> {
        let mut b = Vec::with_capacity(self.ent(c).d as usize);
        while c != 0 {
            b.push(c);
            c = self.ent(c).p;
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
            let (ea, eb) = (self.ent(ia), self.ent(ib));
            let o = cmp_name_seg(ea.k, self.seg(ea), ea.n, eb.k, self.seg(eb), eb.n);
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
            let e = self.ent(id);
            if e.k == SEG_STR {
                h.update(&[1]);
                hash_len_str(h, self.seg(e));
            } else {
                h.update(&[2]);
                hash_u64(h, e.n);
            }
        }
    }
    pub fn display(&self, canon: u32) -> String {
        let mut out = String::new();
        for (i, id) in self.chain(canon).into_iter().enumerate() {
            if i > 0 {
                out.push('.');
            }
            let e = self.ent(id);
            if e.k == SEG_STR {
                out.push_str(self.seg(e));
            } else {
                out.push('#');
                out.push_str(&e.n.to_string());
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
struct LevelRec {
    l: El,
    d: B3,
    n: u32,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}
impl Bi {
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
        binder_info: Bi,
        ty: u64,
        body: u64,
    },
    ForallE {
        binder_name: u32,
        binder_info: Bi,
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
struct ExprRec {
    e: Ex,
    d: B3,
}
const CH_SH: usize = 16;
const CH_SZ: usize = 1 << CH_SH;
const MAX_DENSE_E: u64 = 16_777_216;
#[derive(Clone, Debug, Default)]
struct ChunkedExprMap {
    dn: Vec<Arc<Vec<Option<ExprRec>>>>,
    sp: BMap<u64, ExprRec>,
}
impl ChunkedExprMap {
    fn get(&self, id: &u64) -> Option<&ExprRec> {
        if *id < MAX_DENSE_E {
            if let Some(r) = self
                .dn
                .get((*id as usize) >> CH_SH)
                .and_then(|c| c.get((*id as usize) & (CH_SZ - 1)))
                .and_then(Option::as_ref)
            {
                return Some(r);
            }
        }
        self.sp.get(id)
    }
    fn insert(&mut self, id: u64, rec: ExprRec) -> Option<ExprRec> {
        let (ci, si) = ((id as usize) >> CH_SH, (id as usize) & (CH_SZ - 1));
        if id >= MAX_DENSE_E || ci > self.dn.len() {
            return self.sp.insert(id, rec);
        }
        if ci == self.dn.len() {
            self.dn.push(Arc::new(vec![None; CH_SZ]));
        }
        Arc::make_mut(&mut self.dn[ci])[si].replace(rec)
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
impl Ek {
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
impl_str_enum!(QuotKind, tag_str, parse_opt parse_opt {
    Type => "type",
    Ctor => "ctor",
    Lift => "lift",
    Ind => "ind",
});
impl Qk {
    pub(crate) const fn tag(self) -> u8 {
        self as u8
    }
}
pub_structs! {
    #[derive(Copy)]
    pub struct ExportRecRule {
        ctor: u32,
        nfields: u64,
        rhs: u64,
    }
    pub struct ExportDecl {
        name: u32,
        kind: Ek,
        level_params: Vec<u32>,
        type_expr: u64,
        value_expr: Option<u64>,
        detail: Edd,
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportDeclDetail {
    Axiom,
    Def {
        hints: Rh,
    },
    Thm,
    Opaque,
    Quot {
        quot_kind: Qk,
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
impl Edd {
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
    names: Na,
    lv: BMap<u64, LevelRec>,
    ex: ChunkedExprMap,
    decls: BMap<u32, Ed>,
    decl_order: Vec<u32>,
    sibs: BMap<u32, Vec<u32>>,
    axioms: BSet<u32>,
    fver: Option<String>,
    top_level_decl_count: usize,
    raw_blake3: B3,
}
fn req_f<T>(v: Option<T>, w: &str, ln: usize) -> R<T> {
    v.ok_or_else(|| perr!(format!("{w} L{ln}")))
}
fn res_n(ns: &Na, id: u64, ctx: &str, ln: usize) -> R<u32> {
    ns.get_by_export_id(id)
        .ok_or_else(|| perr!(format!("{ctx} unknown name {id} L{ln}")))
}
fn res_ns(ns: &Na, ids: &[u64], ctx: &str, ln: usize) -> R<Vec<u32>> {
    ids.iter().map(|&id| res_n(ns, id, ctx, ln)).collect()
}
fn lk_lvl(lv: &BMap<u64, LevelRec>, nid: u64, rid: u64, ln: usize) -> R<LevelRec> {
    let r = lv.get(&rid).copied();
    check_export_dag_node_acyclic_ref(nid, rid, r.is_some())
        .map_err(|_| perr!(format!("bad level {rid} L{ln}")))?;
    req_f(r, "dangling level", ln)
}
fn lk_edig(ex: &ChunkedExprMap, nid: u64, rid: u64, ln: usize) -> R<B3> {
    let r = ex.get(&rid);
    check_export_dag_node_acyclic_ref(nid, rid, r.is_some())
        .map_err(|_| perr!(format!("bad expr {rid} L{ln}")))?;
    req_f(r.map(|x| x.d), "dangling expr", ln)
}
fn ins_decl(ds: &mut BMap<u32, Ed>, ord: &mut Vec<u32>, ns: &Na, nm: u32, d: Ed) -> R<()> {
    req_p!(
        ds.insert(nm, d).is_none(),
        format!("duplicate declaration `{}`", ns.display(nm))
    );
    ord.push(nm);
    Ok(())
}
fn parse_u64s<const N: usize>(cur: &mut Cur<'_>, d: usize, keys: [&str; N]) -> R<[Option<u64>; N]> {
    let mut vs = [None; N];
    cur.parse_object(d, |fc, fk| match keys.iter().position(|&k| k == fk) {
        Some(p) => {
            vs[p] = Some(fc.parse_u64()?);
            Ok(())
        }
        None => fc.skip_value(d + 1),
    })?;
    Ok(vs)
}
fn parse_u64_and<T>(
    cur: &mut Cur<'_>,
    d: usize,
    k1: &str,
    k2: &str,
    mut f: impl FnMut(&mut Cur<'_>) -> R<T>,
) -> R<(Option<u64>, Option<T>)> {
    let (mut a, mut b) = (None, None);
    cur.parse_object(d, |fc, fk| match fk {
        k if k == k1 => {
            a = Some(fc.parse_u64()?);
            Ok(())
        }
        k if k == k2 => {
            b = Some(f(fc)?);
            Ok(())
        }
        _ => fc.skip_value(d + 1),
    })?;
    Ok((a, b))
}
fn parse_hints(c: &mut Cur<'_>, d: usize) -> R<Rh> {
    c.skip_ws();
    match c.peek() {
        Some(b'"') => match c.parse_string_cow()?.as_ref() {
            "abbrev" => Ok(Rh::Abbrev),
            "opaque" => Ok(Rh::Opaque),
            s => Err(c.err(&format!("bad hints `{s}`"))),
        },
        Some(b'{') => {
            let [r] = parse_u64s(c, d, ["regular"])?;
            let v = r.ok_or_else(|| c.err("hints missing `regular`"))?;
            Ok(Rh::Regular(
                u32::try_from(v).map_err(|_| c.err("hints.regular ovf"))?,
            ))
        }
        _ => Err(c.err("malformed `hints`")),
    }
}
#[derive(Default)]
struct DeclF {
    // [isUnsafe, isRec, isReflexive, k]
    b: [bool; 4],
    ok: bool,
    // [name, type, value, induct]
    o: [Option<u64>; 4],
    // [numParams, numIndices, numFields, numMotives, numMinors, numNested, cidx]
    n: [u64; 7],
    lp: Option<Vec<u64>>,
    h: Option<Rh>,
    q: Option<Qk>,
    all: Vec<u64>,
    cs: Vec<u64>,
    rs: Vec<ExportRecRule>,
}
impl DeclF {
    fn field(&mut self, c: &mut Cur<'_>, k: &str, ns: &Na, d: usize, ln: usize) -> R<()> {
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
        if let Some(i) = OK.iter().position(|&x| x == k) {
            self.o[i] = Some(c.parse_u64()?);
            return Ok(());
        }
        if let Some(i) = NK.iter().position(|&x| x == k) {
            self.n[i] = c.parse_u64()?;
            return Ok(());
        }
        if let Some(i) = BK.iter().position(|&x| x == k) {
            self.b[i] = c.parse_bool()?;
            return Ok(());
        }
        match k {
            "safety" => self.ok = c.parse_string_cow()?.as_ref() == "safe",
            "levelParams" => self.lp = Some(c.parse_u64_vec(d1)?),
            "hints" => self.h = Some(parse_hints(c, d1)?),
            "kind" => {
                let s = c.parse_string_cow()?;
                self.q = Some(Qk::parse_opt(&s).ok_or_else(|| c.err("bad quot"))?);
            }
            "all" => self.all = c.parse_u64_vec(d1)?,
            "ctors" => self.cs = c.parse_u64_vec(d1)?,
            "rules" => {
                c.parse_array(d1, |rc, _| {
                    let [r1, nf, rhs] = parse_u64s(rc, d + 2, ["ctor", "nfields", "rhs"])?;
                    self.rs.push(ExportRecRule {
                        ctor: res_n(ns, req_f(r1, "rec.ctor", ln)?, "rec.ctor", ln)?,
                        nfields: req_f(nf, "rec.nf", ln)?,
                        rhs: req_f(rhs, "rec.rhs", ln)?,
                    });
                    Ok(())
                })?;
            }
            _ => c.skip_value(d1)?,
        }
        Ok(())
    }
    fn finish(self, kind: Ek, ns: &Na, hv: bool, ln: usize) -> R<(u32, Ed)> {
        let (ks, lps, val) = (
            kind.as_str(),
            req_f(self.lp, "levelParams", ln)?,
            hv.then_some(self.o[2]).flatten(),
        );
        check_export_dag_decl_kind_and_binding(
            kind.tag(),
            self.b[0],
            self.ok,
            val.is_some(),
            lps.len(),
            false,
        )
        .map_err(|_| perr!(format!("unsafe `{ks}` L{ln}")))?;
        let rn = |v, ctx| res_n(ns, v, ctx, ln);
        let rns = |vs: &[u64], ctx| res_ns(ns, vs, ctx, ln);
        let (nm, type_expr, level_params) = (
            rn(req_f(self.o[0], "name", ln)?, ks)?,
            req_f(self.o[1], "type", ln)?,
            rns(&lps, ks)?,
        );
        let [num_params, num_indices, num_fields, num_motives, num_minors, num_nested, cidx] =
            self.n;
        let detail = match kind {
            Ek::Axiom => Edd::Axiom,
            Ek::Def => Edd::Def {
                hints: self.h.unwrap_or(Rh::Regular(0)),
            },
            Ek::Thm => Edd::Thm,
            Ek::Opaque => Edd::Opaque,
            Ek::Quot => Edd::Quot {
                quot_kind: req_f(self.q, "quot kind", ln)?,
            },
            Ek::Ind => Edd::Ind {
                num_params,
                num_indices,
                all: rns(&self.all, "ind.all")?,
                ctors: rns(&self.cs, "ind.ctors")?,
                is_rec: self.b[1],
                is_reflexive: self.b[2],
                num_nested,
            },
            Ek::Ctor => Edd::Ctor {
                induct: rn(req_f(self.o[3], "ctor.ind", ln)?, "ctor.ind")?,
                cidx,
                num_params,
                num_fields,
            },
            Ek::Rec => Edd::Rec {
                all: rns(&self.all, "rec.all")?,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules: self.rs,
                k: self.b[3],
            },
        };
        Ok((
            nm,
            Ed {
                name: nm,
                kind,
                level_params,
                type_expr,
                value_expr: val,
                detail,
            },
        ))
    }
    fn parse(cur: &mut Cur<'_>, kind: Ek, ns: &Na, hv: bool, d: usize) -> R<(u32, Ed)> {
        let (ln, mut f) = (cur.ln, Self::default());
        cur.parse_object(d, |c, k| f.field(c, k, ns, d, ln))?;
        f.finish(kind, ns, hv, ln)
    }
}
#[derive(Default)]
pub struct ExportDeclDigestCtx {
    pub visiting: BSet<u32>,
    pub decl_memo: BMap<u32, B3>,
    pub authorized: BSet<u32>,
}
impl Ctx {
    pub fn new() -> Self {
        Self::default()
    }
}
#[derive(Clone)]
pub(crate) struct ByteEvalEnv {
    vi: u64,
    ve: Option<Rc<ByteEvalEnv>>,
    p: Option<Rc<ByteEvalEnv>>,
}
pub(crate) type ByteEvalTerm = (u64, Option<Rc<ByteEvalEnv>>);
pub(crate) fn validate_ind_block_decls(
    ds: &BMap<u32, Ed>,
    bt: &[u32],
    bm: &[u32],
) -> Result<(), String> {
    use IndBlockMemberKind as Mk;
    let (mut descs, mut pool) = (Vec::with_capacity(bm.len()), Vec::new());
    for &mn in bm {
        let md = ds.get(&mn).ok_or_else(|| format!("ind 0x{mn:x} missing"))?;
        let (kind, induct, all, listed) = if let Some((_, all, _, _)) = md.detail.as_ind() {
            (Mk::Ind, mn, all, false)
        } else if let Some((all, _, _)) = md.detail.as_rec() {
            (Mk::Rec, 0, all, false)
        } else if let Some((ind, _, _, _)) = md.detail.as_ctor() {
            let ok = ds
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
    validate_ind_block_membership(bt, &descs, &pool)
        .map_err(|e| format!("Verus ind block failed ({e:?})"))
}
#[derive(Clone, Copy)]
pub(crate) enum DeclDetailHashMode {
    OptB,
    Nld1Closure,
    MeaningClosure,
}
pub(crate) trait AstEnvView {
    fn get_level_view(&self, id: u64) -> Option<El>;
    fn get_expr_view(&self, id: u64) -> Option<&Ex>;
    fn get_decl_view(&self, name: u32) -> Option<&Ed>;
    fn inductive_siblings_view(&self, name: u32) -> Option<&[u32]>;
    fn name_matches_dotted(&self, name: u32, expected: &str) -> bool;
    fn lookup_dotted_view(&self, dotted: &str) -> Option<u32>;
    fn display_name_view(&self, name: u32) -> String;
    fn hash_name_view(&self, name: u32, h: &mut blake3::Hasher);
    fn cmp_names_view(&self, a: u32, b: u32) -> Ordering;
    fn cached_expr_digest_view(&self, id: u64) -> Option<B3>;
    fn level_matches_nat_view(&self, mut id: u64, mut rem: u64) -> bool {
        if rem > D_MAX as u64 {
            return false;
        }
        while rem > 0 {
            let Some(El::Succ(inner)) = self.get_level_view(id) else {
                return false;
            };
            rem -= 1;
            id = inner;
        }
        self.get_level_view(id) == Some(El::Zero)
    }
}
impl AstEnvView for ExportDag {
    fn get_level_view(&self, id: u64) -> Option<El> {
        self.get_level(id)
    }
    fn get_expr_view(&self, id: u64) -> Option<&Ex> {
        self.get_expr(id)
    }
    fn get_decl_view(&self, n: u32) -> Option<&Ed> {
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
    fn cached_expr_digest_view(&self, id: u64) -> Option<B3> {
        self.ex.get(&id).map(|r| r.d)
    }
    fn level_matches_nat_view(&self, id: u64, exp: u64) -> bool {
        self.level_nat_val(id) == Some(exp)
    }
}
fn hash_lvl(
    lvl: El,
    mut ld: impl FnMut(u64) -> R<B3>,
    hn: impl Fn(u32, &mut blake3::Hasher),
) -> R<B3> {
    Ok(match lvl {
        El::Zero => blake3_slices(&[LVL_DOM, b"zero"]),
        El::Succ(a) => blake3_slices(&[LVL_DOM, b"succ:", &ld(a)?]),
        El::Max(a, b) => blake3_slices(&[LVL_DOM, b"max:", &ld(a)?, &ld(b)?]),
        El::IMax(a, b) => blake3_slices(&[LVL_DOM, b"imax:", &ld(a)?, &ld(b)?]),
        El::Param(nm) => {
            let mut h = blake3::Hasher::new();
            hash_slices(&mut h, &[LVL_DOM, b"param:"]);
            hn(nm, &mut h);
            *h.finalize().as_bytes()
        }
    })
}
fn hash_expr<C>(
    expr: &Ex,
    ctx: &mut C,
    mut hl: impl FnMut(&mut C, u64) -> R<B3>,
    mut he: impl FnMut(&mut C, u64) -> R<B3>,
    hn: impl Fn(u32, &mut blake3::Hasher),
) -> R<B3> {
    macro_rules! b2 {
        ($t:expr, $a:expr, $b:expr) => {
            blake3_slices(&[EXPR_DOM, $t, &he(ctx, *$a)?, &he(ctx, *$b)?])
        };
    }
    Ok(match expr {
        Ex::MData { inner } => he(ctx, *inner)?,
        Ex::BVar(v) => blake3_slices(&[EXPR_DOM, b"bvar:", &v.to_le_bytes()]),
        Ex::Sort(l) => blake3_slices(&[EXPR_DOM, b"sort:", &hl(ctx, *l)?]),
        Ex::Const { name, us } => {
            let mut h = blake3::Hasher::new();
            hash_slices(&mut h, &[EXPR_DOM, b"const:"]);
            hn(*name, &mut h);
            hash_u64(&mut h, us.len() as u64);
            for &u in us {
                h.update(&hl(ctx, u)?);
            }
            *h.finalize().as_bytes()
        }
        Ex::App {
            fn_expr: a,
            arg_expr: b,
        } => b2!(b"app:", a, b),
        Ex::Lam {
            binder_name: _,
            binder_info: _,
            ty: a,
            body: b,
        } => b2!(b"lam:", a, b),
        Ex::ForallE {
            binder_name: _,
            binder_info: _,
            ty: a,
            body: b,
        } => b2!(b"forall:", a, b),
        Ex::LetE {
            decl_name: _,
            ty,
            val,
            body,
            nondep: _,
        } => blake3_slices(&[
            EXPR_DOM,
            b"let:",
            &he(ctx, *ty)?,
            &he(ctx, *val)?,
            &he(ctx, *body)?,
        ]),
        Ex::Proj {
            type_name,
            idx,
            struct_expr,
        } => {
            let (sh, mut h) = (he(ctx, *struct_expr)?, blake3::Hasher::new());
            hash_slices(&mut h, &[EXPR_DOM, b"proj:"]);
            hn(*type_name, &mut h);
            hash_u64(&mut h, *idx);
            h.update(&sh);
            *h.finalize().as_bytes()
        }
        Ex::Lit(lit) => {
            let (t, s): (&[u8], &str) = match lit {
                ExportLit::NatVal(s) => (b"nat:", s),
                ExportLit::StrVal(s) => (b"str:", s),
            };
            blake3_slices(&[EXPR_DOM, t, &(s.len() as u64).to_le_bytes(), s.as_bytes()])
        }
    })
}
pub(crate) struct DeclHasher<'a, E: AstEnvView + ?Sized> {
    pub(crate) env: &'a E,
    pub(crate) h: blake3::Hasher,
    lm: &'a mut DMap,
    em: &'a mut DMap,
}
impl<'a, E: AstEnvView + ?Sized> DeclHasher<'a, E> {
    pub(crate) fn new(env: &'a E, h: blake3::Hasher, lm: &'a mut DMap, em: &'a mut DMap) -> Self {
        Self { env, h, lm, em }
    }
    fn u(&mut self, b: &[u8]) {
        self.h.update(b);
    }
    fn u64(&mut self, v: u64) {
        hash_u64(&mut self.h, v);
    }
    fn nm(&mut self, id: u32) {
        self.env.hash_name_view(id, &mut self.h);
    }
    pub(crate) fn names(&mut self, ids: &[u32]) {
        self.u64(ids.len() as u64);
        for &id in ids {
            self.nm(id);
        }
    }
    pub(crate) fn expr(&mut self, id: u64, deps: &mut Option<&mut BSet<u32>>) -> R<()> {
        let d = expr_merkle(self.env, id, self.lm, self.em, 0)?;
        self.u(&d);
        if let Some(ds) = deps.as_deref_mut() {
            collect_expr_deps_in_env(self.env, id, false, ds)?;
        }
        Ok(())
    }
    pub(crate) fn header(
        &mut self,
        dom: &str,
        id: u32,
        d: &Ed,
        deps: &mut Option<&mut BSet<u32>>,
    ) -> R<()> {
        let Ed {
            name: _,
            kind,
            ref level_params,
            type_expr,
            value_expr,
            detail: _,
        } = *d;
        hash_cstr(&mut self.h, dom);
        hash_cstr(&mut self.h, kind.as_str());
        self.nm(id);
        self.names(level_params);
        self.expr(type_expr, deps)?;
        match value_expr {
            Some(v) => {
                self.u(&[1]);
                self.expr(v, deps)?;
            }
            None => self.u(&[0]),
        }
        Ok(())
    }
    fn u64s(&mut self, vs: &[u64]) {
        for &v in vs {
            self.u64(v);
        }
    }
    pub(crate) fn detail(
        &mut self,
        det: &Edd,
        mode: DeclDetailHashMode,
        deps: &mut Option<&mut BSet<u32>>,
    ) -> R<()> {
        use DeclDetailHashMode as M;
        let (mc, optb) = (matches!(mode, M::MeaningClosure), matches!(mode, M::OptB));
        let tag = |o: &'static [u8], n: &'static [u8], m: &'static [u8]| match mode {
            M::OptB => o,
            M::MeaningClosure => m,
            M::Nld1Closure => n,
        };
        match det {
            Edd::Axiom => self.u(tag(b"detail:none\0", b"detail:axiom\0", b"axiom")),
            Edd::Thm => self.u(tag(b"detail:none\0", b"detail:thm\0", b"thm")),
            Edd::Opaque => self.u(tag(b"detail:none\0", b"detail:opaque\0", b"opaque")),
            Edd::Def { hints } => {
                self.u(tag(b"detail:def\0", b"detail:def\0", b"def"));
                let (o, b): (&[u8], u8) = match *hints {
                    Rh::Opaque => (b"opaque\0", 0),
                    Rh::Abbrev => (b"abbrev\0", 1),
                    Rh::Regular(_) => (b"regular\0", 2),
                };
                if optb {
                    self.u(o);
                } else {
                    self.u(&[b]);
                }
                if let Rh::Regular(v) = *hints {
                    hash_u32(&mut self.h, v);
                }
            }
            Edd::Quot { quot_kind } => {
                self.u(tag(b"detail:quot\0", b"detail:quot\0", b"quot"));
                if optb {
                    hash_cstr(&mut self.h, quot_kind.tag_str());
                } else {
                    self.u(&[quot_kind.tag()]);
                }
            }
            Edd::Ind {
                num_params,
                num_indices,
                all,
                ctors,
                is_rec,
                is_reflexive,
                num_nested,
            } => {
                self.u(if mc { b"ind" } else { b"detail:ind\0" });
                self.u64s(&[*num_params, *num_indices]);
                if mc {
                    self.names(all);
                    self.names(ctors);
                }
                self.u(&[u8::from(*is_rec), u8::from(*is_reflexive)]);
                self.u64(*num_nested);
                if !mc {
                    self.names(all);
                    self.names(ctors);
                }
            }
            Edd::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => {
                self.u(if mc { b"ctor" } else { b"detail:ctor\0" });
                self.nm(*induct);
                self.u64s(&[*cidx, *num_params, *num_fields]);
            }
            Edd::Rec {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
            } => {
                self.u(if mc { b"rec" } else { b"detail:rec\0" });
                if mc {
                    self.names(all);
                }
                self.u64s(&[*num_params, *num_indices, *num_motives, *num_minors]);
                self.u(&[u8::from(*k)]);
                if !mc {
                    self.names(all);
                }
                self.u64(rules.len() as u64);
                for &ExportRecRule { ctor, nfields, rhs } in rules {
                    self.nm(ctor);
                    self.u64(nfields);
                    self.expr(rhs, deps)?;
                }
            }
        }
        Ok(())
    }
    pub(crate) fn full(&mut self, dom: &str, id: u32, d: &Ed, mode: DeclDetailHashMode) -> R<()> {
        self.header(dom, id, d, &mut None)?;
        self.detail(&d.detail, mode, &mut None)
    }
    pub(crate) fn finish(self) -> B3 {
        *self.h.finalize().as_bytes()
    }
}
fn lvl_merkle<E: AstEnvView + ?Sized>(env: &E, id: u64, lm: &mut DMap, depth: usize) -> R<B3> {
    req_p!(depth <= D_MAX, "level digest depth");
    if let Some(&d) = lm.get(&id) {
        return Ok(d);
    }
    let l = env
        .get_level_view(id)
        .ok_or_else(|| perr!(format!("dangling level 0x{id:x}")))?;
    let d = hash_lvl(
        l,
        |a| lvl_merkle(env, a, lm, depth + 1),
        |n, h| env.hash_name_view(n, h),
    )?;
    lm.insert(id, d);
    Ok(d)
}
fn expr_merkle<E: AstEnvView + ?Sized>(
    env: &E,
    id: u64,
    lm: &mut DMap,
    em: &mut DMap,
    depth: usize,
) -> R<B3> {
    req_p!(depth <= D_MAX, "expr digest depth");
    if let Some(d) = env
        .cached_expr_digest_view(id)
        .or_else(|| em.get(&id).copied())
    {
        return Ok(d);
    }
    let e = env
        .get_expr_view(id)
        .ok_or_else(|| perr!(format!("dangling expr 0x{id:x}")))?;
    let d = hash_expr(
        e,
        &mut (&mut *lm, &mut *em),
        |(lm, _), c| lvl_merkle(env, c, lm, 0),
        |(lm, em), c| expr_merkle(env, c, lm, em, depth + 1),
        |n, h| env.hash_name_view(n, h),
    )?;
    em.insert(id, d);
    Ok(d)
}
pub(crate) fn compute_transitive_decl_digest_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    nm: u32,
    ctx: &mut Ctx,
    lm: &mut DMap,
    em: &mut DMap,
    depth: usize,
    det: bool,
) -> R<(B3, bool)> {
    req_p!(depth <= D_MAX, "decl depth");
    if ctx.visiting.contains(&nm) {
        let mut cyc = hash_domain("noble-pcc-optb-cycle/v1");
        env.hash_name_view(nm, &mut cyc);
        return Ok((*cyc.finalize().as_bytes(), true));
    }
    if let Some(&c) = ctx.decl_memo.get(&nm) {
        ctx.authorized.insert(nm);
        return Ok((c, false));
    }
    let decl = env
        .get_decl_view(nm)
        .ok_or_else(|| berr!(format!("decl `{}` absent", env.display_name_view(nm))))?;
    ctx.visiting.insert(nm);
    ctx.authorized.insert(nm);
    let mut deps = BSet::new();
    let mut h = {
        let mut dh = DeclHasher::new(env, blake3::Hasher::new(), lm, em);
        let mut od = Some(&mut deps);
        dh.header(OPTB_BASE_DECL_DIGEST_DOMAIN, nm, decl, &mut od)?;
        if det {
            dh.detail(&decl.detail, DeclDetailHashMode::OptB, &mut od)?;
        }
        if let Some(sibs) = env.inductive_siblings_view(nm) {
            for &sib in sibs {
                ctx.authorized.insert(sib);
                if sib == nm {
                    continue;
                }
                if let Some(Ed {
                    name: _,
                    kind: sk,
                    level_params: ref slps,
                    type_expr: sty,
                    value_expr: _,
                    detail: ref sdet,
                }) = env.get_decl_view(sib)
                {
                    dh.u(b"ind-sib:");
                    hash_cstr(&mut dh.h, sk.as_str());
                    dh.nm(sib);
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
        deps.remove(&nm);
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
    ctx.visiting.remove(&nm);
    let d = *h.finalize().as_bytes();
    if !cyc {
        ctx.decl_memo.insert(nm, d);
    }
    Ok((d, cyc))
}
pub(crate) struct ByteEval<'a, E: AstEnvView + ?Sized, F> {
    pub(crate) env: &'a E,
    pub(crate) strict: bool,
    pub(crate) chk: &'a F,
}
impl<'a, E: AstEnvView + ?Sized, F: Fn(u32, &str) -> R<()>> ByteEval<'a, E, F> {
    fn chk(&self, nm: u32, r: &str) -> R<()> {
        (self.chk)(nm, r)
    }
    fn is(&self, nm: u32, s: &str) -> bool {
        self.env.name_matches_dotted(nm, s)
    }
    fn expr(&self, id: u64) -> Option<&Ex> {
        self.env.get_expr_view(id)
    }
    fn res(&self, mut id: u64, mut le: Option<Rc<ByteEvalEnv>>, lets: bool) -> R<ByteEvalTerm> {
        for _ in 0..=D_MAX {
            id = strip_mdata_in_env(self.env, id);
            let e = self.expr(id);
            if let Some(Ex::BVar(idx)) = e {
                let mut s = usize::try_from(*idx).map_err(|_| aerr!("BVar ovf"))?;
                let mut c = le.as_ref();
                while s > 0 {
                    c = c.and_then(|n| n.p.as_ref());
                    s -= 1;
                }
                let node = c.ok_or_else(|| aerr!("unbound BVar"))?;
                (id, le) = (node.vi, node.ve.clone());
            } else if let Some(Ex::LetE {
                decl_name: _,
                ty: _,
                val,
                body,
                nondep: _,
            }) = e.filter(|_| lets)
            {
                le = Some(Rc::new(ByteEvalEnv {
                    vi: *val,
                    ve: le.clone(),
                    p: le,
                }));
                id = *body;
            } else {
                return Ok((id, le));
            }
        }
        Err(aerr!("lexical depth"))
    }
    fn spine(&self, t: ByteEvalTerm, lets: bool) -> R<(u64, Vec<ByteEvalTerm>)> {
        let (mut id, mut le, mut a) = (t.0, t.1, Vec::with_capacity(8));
        for _ in 0..=D_MAX {
            (id, le) = self.res(id, le, lets)?;
            if let Some(Ex::App { fn_expr, arg_expr }) = self.expr(id) {
                a.push((*arg_expr, le.clone()));
                id = *fn_expr;
            } else {
                a.reverse();
                return Ok((id, a));
            }
        }
        Err(aerr!("App spine depth"))
    }
    fn cname(&self, id: u64) -> Option<u32> {
        match self.expr(id) {
            Some(Ex::Const { name, us: _ }) => Some(*name),
            _ => None,
        }
    }
    fn expect(&self, t: &ByteEvalTerm, exp: &str, ar: usize, lets: bool) -> R<Vec<ByteEvalTerm>> {
        let (hd, a) = self.spine(t.clone(), lets)?;
        let Some(Ex::Const { name, us }) = self.expr(hd) else {
            return Err(aerr!(format!("expected `{exp}`")));
        };
        req_a!(
            self.is(*name, exp)
                && a.len() == ar
                && (!self.strict
                    || exp != "List"
                    || matches!(us.as_slice(), [l] if self.env.get_level_view(*l) == Some(El::Zero))),
            format!("expected `{exp}`/{ar}")
        );
        self.chk(*name, exp)?;
        Ok(a)
    }
    fn exp(&self, t: &ByteEvalTerm, n: &str, a: usize) -> R<Vec<ByteEvalTerm>> {
        self.expect(t, n, a, !self.strict)
    }
    fn velem(&self, t: &ByteEvalTerm, l: Bl, lets: bool) -> R<()> {
        match l {
            Bl::FlatU8 => self.expect(t, "UInt8", 0, lets).map(|_| ()),
            Bl::ChunkedListU8 => self.vlist(t, Bl::FlatU8, lets),
        }
    }
    pub(crate) fn vlist(&self, t: &ByteEvalTerm, l: Bl, lets: bool) -> R<()> {
        let a = self.expect(t, "List", 1, lets)?;
        self.velem(&a[0], l, lets)
    }
    fn nat(&self, t: &ByteEvalTerm) -> R<String> {
        let az = !self.strict;
        let (nid, _) = self.res(t.0, t.1.clone(), az)?;
        match self.expr(nid) {
            Some(Ex::Lit(ExportLit::NatVal(s))) if is_canonical_decimal_nat(s) => Ok(s.clone()),
            Some(Ex::Const { name, us: _ }) if az && self.is(*name, "Nat.zero") => {
                self.chk(*name, "Nat.zero")?;
                Ok("0".to_string())
            }
            _ => Err(aerr!("expected Nat")),
        }
    }
    fn mono(&self, nm: u32) -> Option<u64> {
        (!self.strict)
            .then(|| {
                self.env
                    .get_decl_view(nm)
                    .filter(|d| d.kind == Ek::Def && d.level_params.is_empty())
                    .and_then(|d| d.value_expr)
            })
            .flatten()
    }
    pub(crate) fn decode(&self, root: u64, layout: Bl) -> R<Vec<u8>> {
        let (lets, mut out, mut st, mut n) = (
            !self.strict,
            Vec::new(),
            vec![((root, None::<Rc<ByteEvalEnv>>), layout)],
            0usize,
        );
        while let Some((raw, cl)) = st.pop() {
            n += 1;
            req_a!(n <= 4_000_000, "byte list step limit");
            let term = if self.strict {
                let (id, le) = self.res(raw.0, raw.1, false)?;
                if let Some(Ex::LetE {
                    decl_name: _,
                    ty,
                    val,
                    body,
                    nondep: _,
                }) = self.expr(id)
                {
                    self.vlist(&(*ty, None), cl, false)?;
                    let b = Some(Rc::new(ByteEvalEnv {
                        vi: *val,
                        ve: le.clone(),
                        p: le,
                    }));
                    st.push(((*body, b), cl));
                    continue;
                }
                (id, le)
            } else {
                raw
            };
            let (hd, a) = self.spine(term, lets)?;
            let Some(nm) = self.cname(hd) else {
                return Err(aerr!("non-const head"));
            };
            let d = self.env.display_name_view(nm);
            match (d.as_str(), a.len(), cl) {
                ("List.nil", 1, _) => {
                    self.chk(nm, &d)?;
                    self.velem(&a[0], cl, lets)?;
                }
                ("List.cons", 3, _) => {
                    self.chk(nm, &d)?;
                    self.velem(&a[0], cl, lets)?;
                    st.push((a[2].clone(), cl));
                    match cl {
                        Bl::ChunkedListU8 => st.push((a[1].clone(), Bl::FlatU8)),
                        Bl::FlatU8 => {
                            req_a!(out.len() < MAX_NOSTD_DECODED_ARTIFACT_BYTES, "1 MiB cap");
                            out.push(self.dec_u8(a[1].clone())?);
                        }
                    }
                }
                ("List.flatten", 2, Bl::FlatU8) if lets => {
                    self.chk(nm, &d)?;
                    self.velem(&a[0], Bl::FlatU8, true)?;
                    st.push((a[1].clone(), Bl::ChunkedListU8));
                }
                ("List.append", 3, _) if lets => {
                    self.chk(nm, &d)?;
                    self.velem(&a[0], cl, true)?;
                    st.extend([(a[2].clone(), cl), (a[1].clone(), cl)]);
                }
                ("HAppend.hAppend", 6, _) if lets => {
                    self.chk(nm, &d)?;
                    for x in &a[0..3] {
                        self.vlist(x, cl, true)?;
                    }
                    let ia = self.exp(&a[3], "instHAppendOfAppend", 2)?;
                    self.vlist(&ia[0], cl, true)?;
                    let la = self.exp(&ia[1], "List.instAppend", 1)?;
                    self.velem(&la[0], cl, true)?;
                    st.extend([(a[5].clone(), cl), (a[4].clone(), cl)]);
                }
                (_, 0, _) if lets => match self.mono(nm) {
                    Some(v) => st.push(((v, None), cl)),
                    None => return Err(aerr!(format!("bad ctor `{d}`"))),
                },
                _ => return Err(aerr!(format!("bad ctor `{d}`"))),
            }
        }
        Ok(out)
    }
    fn dec_u8(&self, mut c: ByteEvalTerm) -> R<u8> {
        let lets = !self.strict;
        for step in 0..16 {
            c = self.res(c.0, c.1, lets)?;
            if lets || step > 0 {
                if let Some(Ex::Lit(ExportLit::NatVal(s))) = self.expr(c.0) {
                    return s.parse().map_err(|_| aerr!("byte OOB"));
                }
            }
            let (hd, a) = self.spine(c, lets)?;
            let Some(nm) = self.cname(hd) else {
                break;
            };
            if self.is(nm, "OfNat.ofNat") && a.len() == 3 {
                self.chk(nm, "OfNat.ofNat")?;
                let (th, ta) = self.spine(a[0].clone(), lets)?;
                let Some(ty) = ta.is_empty().then(|| self.cname(th)).flatten() else {
                    return Err(aerr!("bad OfNat target"));
                };
                let inst = if self.is(ty, "UInt8") {
                    "UInt8.instOfNat"
                } else if lets && self.is(ty, "Nat") {
                    "instOfNatNat"
                } else {
                    return Err(aerr!("bad OfNat target"));
                };
                self.chk(ty, "OfNat target")?;
                let ls = self.nat(&a[1])?;
                let ia = self.exp(&a[2], inst, 1)?;
                req_a!(self.nat(&ia[0])? == ls, "OfNat mismatch");
                if self.strict {
                    return ls.parse().map_err(|_| aerr!("byte OOB"));
                }
                c = a[1].clone();
                continue;
            }
            if self.strict {
                break;
            }
            if a.len() == 1
                && ["UInt8.ofNat", "UInt8.mk", "UInt8.ofBitVec"]
                    .iter()
                    .any(|&x| self.is(nm, x))
            {
                self.chk(nm, "UInt8 ctor")?;
                c = a[0].clone();
                continue;
            }
            if self.is(nm, "BitVec.ofNat") && a.len() == 2 {
                self.chk(nm, "BitVec.ofNat")?;
                let (wh, wa) = self.spine(a[0].clone(), true)?;
                if wa.is_empty() {
                    req_a!(
                        matches!(self.expr(wh), Some(Ex::Lit(ExportLit::NatVal(s))) if s == "8"),
                        "BitVec width != 8"
                    );
                } else {
                    let oa = self.exp(&a[0], "OfNat.ofNat", 3)?;
                    let _ = self.exp(&oa[0], "Nat", 0)?;
                    let ia = self.exp(&oa[2], "instOfNatNat", 1)?;
                    req_a!(
                        self.nat(&oa[1])? == "8" && self.nat(&ia[0])? == "8",
                        "BitVec width != 8"
                    );
                }
                c = a[1].clone();
                continue;
            }
            if self.is(nm, "Nat.zero") && a.is_empty() {
                self.chk(nm, "Nat.zero")?;
                return Ok(0);
            }
            if a.is_empty() {
                if let Some(v) = self.mono(nm) {
                    c = (v, None);
                    continue;
                }
            }
            break;
        }
        Err(aerr!("unable to decode UInt8"))
    }
}
impl_getters!(ExportDag {
    cref names: Na,
    cref decls: BMap<u32, Ed>,
    ref decl_order: [u32],
    cref axioms: BSet<u32>,
    copy top_level_decl_count: usize,
    copy raw_blake3: B3,
});
impl ExportDag {
    pub fn new_empty() -> Self {
        Self {
            names: Na::new(),
            lv: BMap::from([(
                0,
                LevelRec {
                    l: El::Zero,
                    d: blake3_slices(&[LVL_DOM, b"zero"]),
                    n: 0,
                },
            )]),
            ex: ChunkedExprMap::default(),
            decls: BMap::new(),
            decl_order: Vec::new(),
            sibs: BMap::new(),
            axioms: BSet::new(),
            fver: None,
            top_level_decl_count: 0,
            raw_blake3: [0u8; 32],
        }
    }
    pub fn finish_raw_blake3(&mut self, b3: B3) {
        self.raw_blake3 = b3;
    }
    pub fn parse_ndjson(raw: &[u8], max_bytes: usize) -> R<Self> {
        req_p!(
            !raw.is_empty() && raw.len() <= max_bytes,
            "NDJSON empty or > limit"
        );
        let (mut dag, mut any) = (Self::new_empty(), false);
        for (i, line) in raw.split(|&b| b == b'\n').enumerate() {
            any |= dag.ingest_ndjson_line(line, i + 1)?;
        }
        req_p!(any, "NDJSON empty");
        dag.finish_raw_blake3(blake3_bytes(raw));
        Ok(dag)
    }
    pub fn ingest_ndjson_line(&mut self, raw: &[u8], ln: usize) -> R<bool> {
        let s = raw.strip_suffix(b"\n").unwrap_or(raw);
        let s = s.strip_suffix(b"\r").unwrap_or(s);
        let fr = match verify_ndjson_line_frame(s, L_MAX - (raw.len() - s.len())) {
            Ok(f) => f,
            Err(NdjsonCoreError::EmptyLine) => return Ok(false),
            Err(e) => return Err(perr!(format!("NDJSON L{ln}: {e:?} (byte limit / frame)"))),
        };
        let tr = core::str::from_utf8(&s[fr.object_start()..fr.object_end()])
            .map_err(|_| perr!(format!("L{ln} bad UTF-8")))?;
        let Self {
            names: ns,
            lv,
            ex,
            decls: ds,
            decl_order: ord,
            sibs,
            axioms: ax,
            fver,
            top_level_decl_count: top,
            raw_blake3: _,
        } = self;
        let (mut cur, mut hm, mut dm, mut nid, mut nnm, mut lid, mut lrec, mut eid, mut ee) = (
            Cur::new(tr, ln),
            false,
            false,
            None,
            None,
            None,
            None,
            None,
            None,
        );
        macro_rules! rq {
            ($v:expr, $w:expr) => {
                req_f($v, $w, ln)?
            };
        }
        const DK: [(&str, Ek, bool); 7] = [
            ("axiom", Ek::Axiom, false),
            ("thm", Ek::Thm, true),
            ("def", Ek::Def, true),
            ("opaque", Ek::Opaque, true),
            ("quot", Ek::Quot, false),
            ("ctor", Ek::Ctor, false),
            ("rec", Ek::Rec, false),
        ];
        let tk = cur.parse_object(0, |c, k| {
            if let Some(&(_, dk, hv)) = DK.iter().find(|&&(s, _, _)| s == k) {
                dm = true;
                let (nm, d) = DeclF::parse(c, dk, ns, hv, 1)?;
                if dk == Ek::Axiom {
                    ax.insert(nm);
                }
                ins_decl(ds, ord, ns, nm, d)?;
                *top += 1;
                return Ok(());
            }
            match k {
                "meta" => {
                    hm = true;
                    let mut v = None;
                    c.parse_object(1, |mc, mk| {
                        if mk != "format" {
                            return mc.skip_value(2);
                        }
                        mc.parse_object(2, |fc, fk| {
                            if fk != "version" {
                                return fc.skip_value(3);
                            }
                            v = Some(fc.parse_string_cow()?.into_owned());
                            Ok(())
                        })
                        .map(|_| ())
                    })?;
                    *fver = Some(rq!(v, "meta.format.version"));
                }
                "in" => nid = Some(c.parse_u64()?),
                "il" => lid = Some(c.parse_u64()?),
                "ie" => eid = Some(c.parse_u64()?),
                "bvar" => ee = Some(Ex::BVar(c.parse_u64()?)),
                "sort" => ee = Some(Ex::Sort(c.parse_u64()?)),
                "str" => {
                    let (pre, tail) = parse_u64_and(c, 1, "pre", "str", |x| {
                        Ok(x.parse_string_cow()?.into_owned())
                    })?;
                    let (pid, ts) = (rq!(pre, "str.pre"), rq!(tail, "str.str"));
                    let popt = ns.get_by_export_id(pid);
                    check_parent_ref_strictly_prior(nid.unwrap_or(0), pid, popt.is_some())
                        .map_err(|_| perr!(format!("bad pre {pid} L{ln}")))?;
                    req_p!(
                        validate_export_str_segment(ts.as_bytes()).is_ok(),
                        format!("illegal seg `{ts}` L{ln}")
                    );
                    nnm = Some(ns.intern(rq!(popt, "pre"), SEG_STR, ts.as_bytes(), 0)?);
                }
                "num" => {
                    let [pre, ni] = parse_u64s(c, 1, ["pre", "i"])?;
                    nnm = Some(ns.intern(
                        res_n(ns, rq!(pre, "num.pre"), "num.pre", ln)?,
                        SEG_NUM,
                        &[],
                        rq!(ni, "num.i"),
                    )?);
                }
                "succ" | "max" | "imax" | "param" => {
                    let cur_id = lid.unwrap_or(0);
                    let (l, n) = match k {
                        "succ" => {
                            let a = c.parse_u64()?;
                            let nv = lk_lvl(lv, cur_id, a, ln)?.n;
                            (
                                El::Succ(a),
                                if nv < u32::MAX - 1 { nv + 1 } else { u32::MAX },
                            )
                        }
                        "max" | "imax" => {
                            let (a, b) = c.parse_u64_pair(1)?;
                            (
                                if k == "max" {
                                    El::Max(a, b)
                                } else {
                                    El::IMax(a, b)
                                },
                                u32::MAX,
                            )
                        }
                        _ => (El::Param(res_n(ns, c.parse_u64()?, "param", ln)?), u32::MAX),
                    };
                    lrec = Some(LevelRec {
                        l,
                        d: hash_lvl(
                            l,
                            |r| Ok(lk_lvl(lv, cur_id, r, ln)?.d),
                            |x, h| ns.hash_into(x, h),
                        )?,
                        n,
                    });
                }
                "const" => {
                    let (n, u) = parse_u64_and(c, 1, "name", "us", |x| x.parse_u64_vec(2))?;
                    ee = Some(Ex::Const {
                        name: res_n(ns, rq!(n, "const.name"), "const", ln)?,
                        us: rq!(u, "const.us"),
                    });
                }
                "app" => {
                    let [f, a] = parse_u64s(c, 1, ["fn", "arg"])?;
                    ee = Some(Ex::App {
                        fn_expr: rq!(f, "app.fn"),
                        arg_expr: rq!(a, "app.arg"),
                    });
                }
                "mdata" => {
                    let [i] = parse_u64s(c, 1, ["expr"])?;
                    ee = Some(Ex::MData {
                        inner: rq!(i, "mdata.expr"),
                    });
                }
                "lam" | "forallE" | "letE" => {
                    let (mut u, mut bi, mut nd) = ([None; 4], Bi::Default, false);
                    c.parse_object(1, |xc, xk| match xk {
                        "name" | "type" | "value" | "body" => {
                            let p = ["name", "type", "value", "body"]
                                .iter()
                                .position(|&x| x == xk)
                                .unwrap_or(0);
                            u[p] = Some(xc.parse_u64()?);
                            Ok(())
                        }
                        "binderInfo" => {
                            let s = xc.parse_string_cow()?;
                            bi = Bi::parse_opt(&s)
                                .ok_or_else(|| perr!(format!("bad binderInfo `{s}`")))?;
                            Ok(())
                        }
                        "nondep" => {
                            nd = xc.parse_bool()?;
                            Ok(())
                        }
                        _ => xc.skip_value(2),
                    })?;
                    let (ty, body, bn) = (
                        rq!(u[1], k),
                        rq!(u[3], k),
                        match u[0] {
                            Some(n) => res_n(ns, n, k, ln)?,
                            None => 0,
                        },
                    );
                    ee = Some(match k {
                        "letE" => Ex::LetE {
                            decl_name: bn,
                            ty,
                            val: rq!(u[2], "letE.val"),
                            body,
                            nondep: nd,
                        },
                        "lam" => Ex::Lam {
                            binder_name: bn,
                            binder_info: bi,
                            ty,
                            body,
                        },
                        _ => Ex::ForallE {
                            binder_name: bn,
                            binder_info: bi,
                            ty,
                            body,
                        },
                    });
                }
                "proj" => {
                    let [tn, ix, se] = parse_u64s(c, 1, ["typeName", "idx", "struct"])?;
                    ee = Some(Ex::Proj {
                        type_name: res_n(ns, rq!(tn, "proj.typeName"), "proj", ln)?,
                        idx: rq!(ix, "proj.idx"),
                        struct_expr: rq!(se, "proj.struct"),
                    });
                }
                "natVal" | "strVal" => {
                    let (s, is_n) = (c.parse_string_cow()?.into_owned(), k == "natVal");
                    if is_n {
                        req_o!(
                            is_canonical_decimal_nat(&s),
                            E_NOSTD_OPTB_INVALID_NAT_LIT,
                            format!("bad natVal `{s}`")
                        );
                    }
                    ee = Some(Ex::Lit(if is_n {
                        ExportLit::NatVal(s)
                    } else {
                        ExportLit::StrVal(s)
                    }));
                }
                "inductive" => {
                    dm = true;
                    let (mut blk, mut bt, mut bm, mut f) =
                        (false, Vec::new(), Vec::new(), DeclF::default());
                    c.parse_object(1, |ic, ik| match ik {
                        "types" | "recs" | "ctors" => ic
                            .parse_array(2, |ac, _| {
                                if ik == "ctors" {
                                    ac.skip_ws();
                                    if ac.peek() != Some(b'{') {
                                        f.cs.push(ac.parse_u64()?);
                                        return Ok(());
                                    }
                                }
                                blk = true;
                                let dk = match ik {
                                    "types" => Ek::Ind,
                                    "recs" => Ek::Rec,
                                    _ => Ek::Ctor,
                                };
                                let (nm, d) = DeclF::parse(ac, dk, ns, false, 3)?;
                                ins_decl(ds, ord, ns, nm, d)?;
                                if ik == "types" {
                                    bt.push(nm);
                                }
                                bm.push(nm);
                                Ok(())
                            })
                            .map(|_| ()),
                        _ => f.field(ic, ik, ns, 1, ln),
                    })?;
                    if blk {
                        check_export_dag_decl_kind_and_binding(
                            Ek::Ind.tag(),
                            f.b[0],
                            false,
                            false,
                            0,
                            false,
                        )
                        .map_err(|_| perr!(format!("unsafe ind L{ln}")))?;
                        validate_ind_block_decls(ds, &bt, &bm)
                            .map_err(|m| perr!(format!("{m} L{ln}")))?;
                        for t in bt {
                            sibs.insert(t, bm.clone());
                        }
                    } else {
                        let (nm, d) = f.finish(Ek::Ind, ns, false, ln)?;
                        ins_decl(ds, ord, ns, nm, d)?;
                    }
                    *top += 1;
                }
                _ => return Err(perr!(format!("unknown key `{k}` L{ln}"))),
            }
            Ok(())
        })?;
        cur.expect_eof()?;
        match (hm || dm, nid, lid, eid) {
            (true, None, None, None) => req_p!(tk == 1, format!("L{ln} needs 1 key")),
            (false, Some(i), None, None) => {
                req_p!(tk == 2, "in needs 2 keys");
                ns.bind_id(i, rq!(nnm, "in"), ln)?;
            }
            (false, None, Some(i), None) => req_p!(
                tk == 2 && lv.insert(i, rq!(lrec, "il")).is_none(),
                format!("bad/dup il {i}")
            ),
            (false, None, None, Some(i)) => {
                let e = rq!(ee, "ie");
                let d = hash_expr(
                    &e,
                    &mut (),
                    |_, r| Ok(lk_lvl(lv, 0, r, ln)?.d),
                    |_, r| lk_edig(ex, i, r, ln),
                    |n, h| ns.hash_into(n, h),
                )?;
                req_p!(
                    tk == 2 && ex.insert(i, ExprRec { e, d }).is_none(),
                    format!("bad/dup ie {i}")
                );
            }
            _ => return Err(perr!(format!("bad NDJSON record L{ln}"))),
        }
        Ok(true)
    }
    pub fn get_level(&self, id: u64) -> Option<El> {
        self.lv.get(&id).map(|r| r.l)
    }
    pub fn level_nat_val(&self, id: u64) -> Option<u64> {
        self.lv
            .get(&id)
            .and_then(|l| (l.n != u32::MAX).then_some(l.n as u64))
    }
    pub fn get_expr(&self, id: u64) -> Option<&Ex> {
        self.ex.get(&id).map(|r| &r.e)
    }
    pub fn strip_mdata_id(&self, id: u64) -> R<u64> {
        Ok(strip_mdata_in_env(self, id))
    }
    pub fn get_decl(&self, name: u32) -> Option<&Ed> {
        self.decls.get(&name)
    }
    pub fn get_decl_by_str(&self, name: &str) -> Option<&Ed> {
        self.names
            .lookup_dotted(name)
            .and_then(|k| self.decls.get(&k))
    }
    pub fn decl_count(&self) -> usize {
        self.decls.len()
    }
    pub fn inductive_siblings(&self, ty: u32) -> Option<&[u32]> {
        self.sibs.get(&ty).map(Vec::as_slice)
    }
    pub fn format_version(&self) -> Option<&str> {
        self.fver.as_deref()
    }
    pub fn expr_merkle_digest(&self, id: u64) -> R<B3> {
        self.ex
            .get(&id)
            .map(|r| r.d)
            .ok_or_else(|| perr!(format!("dangling expr {id}")))
    }
    pub fn expr_references_const(&self, root: u64, target: &str) -> R<bool> {
        let mut deps = BSet::new();
        collect_expr_deps_in_env(self, root, false, &mut deps)?;
        Ok(self
            .names
            .lookup_dotted(target)
            .is_some_and(|c| deps.contains(&c)))
    }
    fn dec_bytes(&self, ty: Option<(u64, bool)>, vid: u64, l: Bl, auth: &BSet<u32>) -> R<Vec<u8>> {
        let chk = |nm, r: &str| self.require_authorized_prelude_public(nm, auth, r);
        let ev = ByteEval {
            env: self,
            strict: false,
            chk: &chk,
        };
        if let Some((tid, lets)) = ty {
            ev.vlist(&(tid, None), l, lets)?;
        }
        ev.decode(vid, l)
    }
    pub fn decode_bytes_def_with_base(&self, def: &str, l: Bl, auth: &BSet<u32>) -> R<Vec<u8>> {
        let (_, d, vid) = res_mono(self, def, Ek::Def, E_A)?;
        self.dec_bytes(Some((d.type_expr, true)), vid, l, auth)
    }
    pub fn collect_expr_deps_public(&self, root: u64, out: &mut BSet<u32>) -> R<()> {
        collect_expr_deps_in_env(self, root, false, out)
    }
    pub fn verify_exact_ast_public(&self, id: u64, exp: &Ast, ec: &'static str) -> R<()> {
        verify_exact_ast_in_env(self, id, exp, ec, 0)
    }
    pub fn decode_bytes_expr_public(&self, root: u64, l: Bl, auth: &BSet<u32>) -> R<Vec<u8>> {
        self.dec_bytes(None, root, l, auth)
    }
    pub fn require_authorized_prelude_public(&self, nm: u32, auth: &BSet<u32>, ctx: &str) -> R<()> {
        req_o!(
            auth.contains(&nm),
            E_B,
            format!("unpinned `{}` in {ctx}", self.names.display(nm))
        );
        Ok(())
    }
    fn fresh_dig(&self, id: u32) -> R<B3> {
        Ok(compute_transitive_decl_digest_in_env(
            self,
            id,
            &mut Ctx::new(),
            &mut BMap::new(),
            &mut BMap::new(),
            0,
            false,
        )?
        .0)
    }
    pub fn compute_transitive_decl_digest_with_detail(
        &self,
        name: u32,
        ctx: &mut Ctx,
        depth: usize,
    ) -> R<(B3, bool)> {
        compute_transitive_decl_digest_in_env(
            self,
            name,
            ctx,
            &mut BMap::new(),
            &mut BMap::new(),
            depth,
            true,
        )
    }
    pub fn compute_transitive_decl_digest(&self, name: &str) -> R<B3> {
        self.fresh_dig(
            self.names
                .lookup_dotted(name)
                .ok_or_else(|| berr!(format!("decl `{name}` absent")))?,
        )
    }
    pub(crate) fn compute_nested_detail_digest(&self, did: u32) -> R<B3> {
        let d = self.decls.get(&did).ok_or_else(|| berr!("decl absent"))?;
        req_p!(
            matches!(d.kind, Ek::Ind | Ek::Ctor | Ek::Rec),
            "nested requires Ind/Ctor/Rec"
        );
        let (mut lm, mut em) = (BMap::new(), BMap::new());
        let mut dh = DeclHasher::new(self, blake3::Hasher::new(), &mut lm, &mut em);
        dh.full(
            PINNED_NESTED_DETAIL_DOMAIN,
            did,
            d,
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
        self.fresh_dig(did).is_ok_and(|a| a == em)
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
impl Lvl {
    pub fn from_nat(n: u64) -> Self {
        (0..n).fold(Self::Zero, |c, _| Self::Succ(Box::new(c)))
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionBNoStdExprAst {
    BVar(u64),
    Sort(u64),
    Const(String),
    ConstLevels(String, Vec<Lvl>),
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
impl Ast {
    pub fn const_levels(name: impl Into<String>, levels: Vec<Lvl>) -> Self {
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
        max_n: usize,
        on_lim: impl FnOnce() -> E,
        mut f: impl FnMut(&str, bool) -> Result<bool, E>,
    ) -> Result<bool, E> {
        let (mut st, mut vis) = (vec![self], 0usize);
        while let Some(n) = st.pop() {
            vis = vis.saturating_add(1);
            ensure!(vis <= max_n, on_lim());
            match n {
                Self::Const(s) | Self::ConstLevels(s, _) => {
                    if f(s, false)? {
                        return Ok(true);
                    }
                }
                Self::App(a, b)
                | Self::Lam { ty: a, body: b }
                | Self::ForallE { ty: a, body: b } => {
                    st.extend([a.as_ref(), b.as_ref()]);
                }
                Self::LetE { ty, val, body } => {
                    st.extend([ty.as_ref(), val.as_ref(), body.as_ref()])
                }
                Self::Proj {
                    type_name,
                    idx: _,
                    struct_expr,
                } => {
                    if f(type_name, true)? {
                        return Ok(true);
                    }
                    st.push(struct_expr);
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
    ExactDefValueAst(Ast),
    ByteListMatchingBlake3 {
        layout: Bl,
        expected_blake3: B3,
        expected_len: usize,
    },
}
pub_structs! {
    pub struct OptionBNoStdExpectedDef {
        name: String,
        expected: OptionBNoStdExpectedDefValue,
    }
    pub struct NoStdOptionBBinding {
        theorem_name: String,
        expected_statement: Ast,
        expected_defs: Vec<OptionBNoStdExpectedDef>,
        pinned_base_decls: BMap<String, B3>,
        protected_namespaces: Vec<String>,
        max_export_bytes: usize,
    }
}
sealed_record! {
    pub struct OptionBNoStdAuditReport {
        copy export_blake3: B3,
        ref format_version: String => str,
        ref theorem_name: String => str,
        copy theorem_type_blake3: B3,
        copy decl_count: usize,
        copy top_level_decl_count: usize,
        ref axioms: Vec<String> => [String],
        copy verified_base_decls: usize,
        copy value_bound_defs: usize,
    }
}
mod axiom_witness {
    use super::{check_axiom_name_and_type_pin_sound, ExportDagParseCoreError};
    use crate::recipe::sealed_record;
    use alloc::string::String;
    sealed_record! {
        pub struct VerifiedPinnedAxiom {
            ref name: String => str,
            cref digest: [u8; 32],
        }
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
    }
}
pub use axiom_witness::VerifiedPinnedAxiom;
fn chk_ax(nm: String, act: B3, ok_n: bool, ok_p: bool) -> R<VerifiedPinnedAxiom> {
    match VerifiedPinnedAxiom::verify(nm.clone(), act, ok_n, ok_p) {
        Ok(w) => Ok(w),
        Err(ExportDagParseCoreError::InvalidRecordEnvelope) => Err(oerr(
            E_NOSTD_OPTB_FORBIDDEN_AXIOM,
            format!("forbidden axiom `{nm}`"),
        )),
        Err(_) => Err(berr!(format!(
            "forged axiom `{nm}` Merkle digest `{}`",
            encode_hex(&act)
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
    pub fn parse_and_pin_axioms(raw: &[u8], max_bytes: usize) -> R<Self> {
        let (dag, mut ctx, mut mask, mut wits) = (
            ExportDag::parse_ndjson(raw, max_bytes)?,
            Ctx::new(),
            0u8,
            Vec::new(),
        );
        for &ax in &dag.axioms {
            let nm = dag.names.display(ax);
            let pin = NOSTD_PINNED_PERMITTED_AXIOM_PINS
                .iter()
                .find(|&&(a, _)| dag.names.matches_dotted_str(ax, a));
            let (act, bit) = match pin {
                Some(&(_, hex)) => {
                    let p = decode_hex32_strict(hex)?;
                    let (a, _) = compute_transitive_decl_digest_in_env(
                        &dag,
                        ax,
                        &mut ctx,
                        &mut BMap::new(),
                        &mut BMap::new(),
                        0,
                        false,
                    )?;
                    (
                        a,
                        check_export_dag_axiom_whitelist_complete(nm.as_bytes(), &a, &p).ok(),
                    )
                }
                None => ([0u8; 32], None),
            };
            let w = chk_ax(nm, act, pin.is_some(), bit.is_some())?;
            if let Some(b) = bit {
                mask |= b;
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
        let Some(Ex::MData { inner }) = env.get_expr_view(id) else {
            break;
        };
        id = *inner;
    }
    id
}
pub(crate) fn collect_expr_deps_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    root: u64,
    lit_t: bool,
    deps: &mut BSet<u32>,
) -> R<()> {
    let (mut st, mut vis) = (vec![root], BSet::new());
    while let Some(raw) = st.pop() {
        let id = strip_mdata_in_env(env, raw);
        if !vis.insert(id) {
            continue;
        }
        let e = env
            .get_expr_view(id)
            .ok_or_else(|| perr!(format!("dangling expr 0x{id:x}")))?;
        match e {
            Ex::Const { name: n, us: _ }
            | Ex::Proj {
                type_name: n,
                idx: _,
                struct_expr: _,
            } => {
                deps.insert(*n);
            }
            Ex::Lit(lit) if lit_t => {
                deps.extend(env.lookup_dotted_view(match lit {
                    ExportLit::NatVal(_) => "Nat",
                    ExportLit::StrVal(_) => "String",
                }));
            }
            _ => {}
        }
        push_export_expr_children(e, &mut st);
    }
    Ok(())
}
fn lvl_match<E: AstEnvView + ?Sized>(env: &E, id: u64, exp: &Lvl, depth: usize) -> bool {
    if depth > D_MAX {
        return false;
    }
    let nd = depth + 1;
    match (env.get_level_view(id), exp) {
        (Some(El::Zero), Lvl::Zero) => true,
        (Some(El::Succ(a)), Lvl::Succ(e)) => lvl_match(env, a, e, nd),
        (Some(El::Max(a1, a2)), Lvl::Max(e1, e2)) | (Some(El::IMax(a1, a2)), Lvl::IMax(e1, e2)) => {
            lvl_match(env, a1, e1, nd) && lvl_match(env, a2, e2, nd)
        }
        (Some(El::Param(nm)), Lvl::Param(e)) => env.name_matches_dotted(nm, e),
        _ => false,
    }
}
pub(crate) fn verify_exact_ast_in_env<E: AstEnvView + ?Sized>(
    env: &E,
    id: u64,
    exp: &Ast,
    ec: &'static str,
    depth: usize,
) -> R<()> {
    macro_rules! re {
        ($c:expr, $m:expr) => {
            req_o!($c, ec, $m)
        };
    }
    re!(depth <= D_MAX, "AST depth exceeded");
    let id = strip_mdata_in_env(env, id);
    let (act, nd, mut kids) = (
        env.get_expr_view(id)
            .ok_or_else(|| oerr(ec, format!("dangling expr 0x{id:x}")))?,
        depth + 1,
        [None::<(u64, &Ast)>; 3],
    );
    match (act, exp) {
        (Ex::BVar(a), Ast::BVar(e)) if a == e => {}
        (Ex::Sort(l), Ast::Sort(e)) if env.level_matches_nat_view(*l, *e) => {}
        (Ex::Lit(ExportLit::NatVal(a)), Ast::NatVal(e)) if a == e => {}
        (Ex::Lit(ExportLit::StrVal(a)), Ast::StrVal(e)) if a == e => {}
        (Ex::Const { name, us: _ }, Ast::Const(e)) => {
            re!(env.name_matches_dotted(*name, e), "const")
        }
        (Ex::Const { name, us }, Ast::ConstLevels(en, eu)) => re!(
            env.name_matches_dotted(*name, en)
                && us.len() == eu.len()
                && us.iter().zip(eu).all(|(&al, el)| lvl_match(env, al, el, 0)),
            "const/level"
        ),
        (
            Ex::App {
                fn_expr: a1,
                arg_expr: a2,
            },
            Ast::App(e1, e2),
        )
        | (
            Ex::Lam {
                binder_name: _,
                binder_info: _,
                ty: a1,
                body: a2,
            },
            Ast::Lam { ty: e1, body: e2 },
        )
        | (
            Ex::ForallE {
                binder_name: _,
                binder_info: _,
                ty: a1,
                body: a2,
            },
            Ast::ForallE { ty: e1, body: e2 },
        ) => {
            kids[0] = Some((*a1, e1));
            kids[1] = Some((*a2, e2));
        }
        (
            Ex::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            },
            Ast::LetE {
                ty: et,
                val: ev,
                body: eb,
            },
        ) => {
            kids = [Some((*ty, et)), Some((*val, ev)), Some((*body, eb))];
        }
        (
            Ex::Proj {
                type_name,
                idx,
                struct_expr,
            },
            Ast::Proj {
                type_name: tn,
                idx: ei,
                struct_expr: es,
            },
        ) => {
            re!(env.name_matches_dotted(*type_name, tn) && idx == ei, "proj");
            kids[0] = Some((*struct_expr, es));
        }
        _ => return Err(oerr(ec, format!("AST mismatch at depth {depth}"))),
    }
    for (cid, ce) in kids.into_iter().flatten() {
        verify_exact_ast_in_env(env, cid, ce, ec, nd)?;
    }
    Ok(())
}
fn res_mono<'a>(dag: &'a ExportDag, nm: &str, k: Ek, ec: &'static str) -> R<(u32, &'a Ed, u64)> {
    let ks = k.as_str();
    let miss = || oerr(ec, format!("missing {ks} `{nm}`"));
    let key = dag.names.lookup_dotted(nm).ok_or_else(miss)?;
    let d = dag
        .decls
        .get(&key)
        .filter(|d| d.kind == k)
        .ok_or_else(miss)?;
    check_export_dag_decl_kind_and_binding(
        d.kind.tag(),
        false,
        true,
        d.value_expr.is_some(),
        d.level_params.len(),
        true,
    )
    .map_err(|_| oerr(ec, format!("{ks} not monomorphic")))?;
    Ok((
        key,
        d,
        d.value_expr
            .ok_or_else(|| oerr(ec, format!("{ks} no value")))?,
    ))
}
fn chk_decl(dag: &ExportDag, decl: &Ed) -> R<()> {
    let Ed {
        name: dn,
        kind: _,
        ref level_params,
        type_expr: _,
        value_expr: ve,
        ref detail,
    } = *decl;
    let lpc = pm(
        check_export_dag_level_param_count_and_unique(level_params, D_MAX),
        "bad levelParams",
    )?;
    let (get, pin) = (
        |id| dag.decls.get(&id),
        |id| dag.is_pinned_lean435_nested_decl(id),
    );
    match detail {
        Edd::Quot { quot_kind } => pm(
            check_quot_decl_header_and_arity(
                quot_kind.tag(),
                dag.names.matches_dotted_str(dn, quot_kind.expected_name()),
                lpc,
                ve.is_some(),
            ),
            "forged base carrier `Quot`",
        ),
        Edd::Ind {
            num_params: np,
            num_indices: _,
            all,
            ctors,
            is_rec: _,
            is_reflexive: _,
            num_nested: nn,
        } => {
            req_p!(
                ve.is_none() && (*nn == 0 || pin(dn)) && !all.is_empty() && all.contains(&dn),
                "invalid Ind"
            );
            for &sib in all {
                req_p!(
                    get(sib).is_some_and(|sd| {
                        sd.level_params == *level_params
                            && sd.detail.as_ind().is_some_and(|(snp, sall, _, sn)| {
                                snp == *np
                                    && sall == all.as_slice()
                                    && sn == *nn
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
                            && cd.detail.as_ctor().is_some_and(|(i, cidx, cnp, _)| {
                                i == dn && cidx == ci as u64 && cnp == *np
                            })
                    }),
                    "Ind ctor mismatch"
                );
            }
            Ok(())
        }
        Edd::Ctor {
            induct,
            cidx,
            num_params: np,
            num_fields: _,
        } => {
            req_p!(
                ve.is_none()
                    && get(*induct).is_some_and(|id| {
                        *level_params == id.level_params
                            && id.detail.as_ind().is_some_and(|(inp, _, ic, _)| {
                                *np == inp
                                    && usize::try_from(*cidx).ok().and_then(|i| ic.get(i))
                                        == Some(&dn)
                            })
                    }),
                "forged Ctor"
            );
            Ok(())
        }
        Edd::Rec {
            all,
            num_params: np,
            num_indices: _,
            num_motives: _,
            num_minors: _,
            rules,
            k: _,
        } => {
            let &first = po(all.first(), "rec empty all")?;
            req_p!(
                ve.is_none()
                    && get(first).and_then(|fi| fi.detail.as_ind()).is_some_and(
                        |(inp, iall, _, n)| {
                            *np == inp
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
        Edd::Axiom | Edd::Def { hints: _ } | Edd::Thm | Edd::Opaque => Ok(()),
    }
}
pub fn audit_option_b_export_nostd(
    raw: &[u8],
    binding: &NoStdOptionBBinding,
) -> R<(ExportDag, OptionBNoStdAuditReport)> {
    use OptionBNoStdExpectedDefValue as Dv;
    let NoStdOptionBBinding {
        ref theorem_name,
        ref expected_statement,
        ref expected_defs,
        ref pinned_base_decls,
        ref protected_namespaces,
        max_export_bytes,
    } = *binding;
    let pinned = AxiomPinnedExportDag::parse_and_pin_axioms(raw, max_export_bytes)?;
    let (axioms, dag) = (pinned.verified_axioms().to_vec(), pinned.into_dag());
    let format_version = po(dag.format_version(), "missing meta.format.version")?.to_string();
    let (mut ctx, mut lm, mut em, mut verified_base_decls) =
        (Ctx::new(), BMap::new(), BMap::new(), 0usize);
    let mut tdig = |id| {
        compute_transitive_decl_digest_in_env(&dag, id, &mut ctx, &mut lm, &mut em, 0, false)
            .map(|r| r.0)
    };
    for &ax in &dag.axioms {
        let nm = dag.names.display(ax);
        if let Some(exp) = pinned_base_decls.get(&nm) {
            let act = tdig(ax)?;
            let _ = chk_ax(
                nm.clone(),
                act,
                NOSTD_PERMITTED_AXIOMS.contains(&nm.as_str()),
                check_export_dag_axiom_whitelist_complete(nm.as_bytes(), &act, exp).is_ok(),
            )?;
        }
    }
    for (dn, exp) in pinned_base_decls {
        let key = dag
            .names
            .lookup_dotted(dn)
            .filter(|k| dag.decls.contains_key(k))
            .ok_or_else(|| berr!(format!("base `{dn}` missing")))?;
        ensure!(tdig(key)? == *exp, berr!(format!("base `{dn}` mismatch")));
        verified_base_decls += 1;
    }
    let Ctx {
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
            berr!(format!(
                "unpinned protected decl `{}`",
                dag.names.display(did)
            ))
        );
        chk_decl(&dag, decl)?;
    }
    let res = |n: &str, k, c| res_mono(&dag, n, k, c);
    let (_, thm, _) = res(theorem_name, Ek::Thm, E_NOSTD_OPTB_THEOREM_MISSING)?;
    verify_exact_ast_in_env(
        &dag,
        thm.type_expr,
        expected_statement,
        E_NOSTD_OPTB_STMT_MISMATCH,
        0,
    )?;
    let (theorem_type_blake3, mut vb, mut evs) = (
        dag.expr_merkle_digest(thm.type_expr)?,
        BSet::new(),
        Vec::with_capacity(expected_defs.len()),
    );
    for OptionBNoStdExpectedDef { name, expected } in expected_defs {
        let key = match expected {
            Dv::ExactDefValueAst(ast) => {
                let (k, _, v) = res(name, Ek::Def, E_D)?;
                verify_exact_ast_in_env(&dag, v, ast, E_D, 0)?;
                evs.push(v);
                k
            }
            Dv::ByteListMatchingBlake3 {
                layout,
                expected_blake3,
                expected_len,
            } => {
                let (k, d, v) = res(name, Ek::Def, E_A)?;
                let dec = dag.dec_bytes(Some((d.type_expr, false)), v, *layout, &auth)?;
                req_a!(
                    dec.len() == *expected_len && blake3_bytes(&dec) == *expected_blake3,
                    format!("artifact `{name}` mismatch")
                );
                k
            }
        };
        vb.insert(key);
    }
    for eid in core::iter::once(thm.type_expr).chain(evs) {
        let mut deps = BSet::new();
        collect_expr_deps_in_env(&dag, eid, false, &mut deps)?;
        for dep in deps {
            req_o!(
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
