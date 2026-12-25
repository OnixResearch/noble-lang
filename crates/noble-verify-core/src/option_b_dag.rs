#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Option B C1 AST/DAG parser and verifier.
use crate::{
    pqc_lms::encode_hex,
    recipe::{blake3_slices as b3s, *},
};
use alloc::{
    borrow::Cow,
    boxed::Box,
    collections::{BTreeMap as M, BTreeSet as S},
    format,
    rc::Rc,
    string::{String, ToString},
    sync::Arc,
    vec,
    vec::Vec,
};
use core::cmp::Ordering as Ord;
use noble_pcc_elf_core::{
    dag_scc_core::*,
    lean_kernel_ind_core::{
        check_quot_decl_header_and_arity, verify_pinned_nested_decl_digests as v_pnest,
        PinnedNestedDeclKind as Pnk,
    },
    option_b_ndjson_core::{
        check_unique_key_not_present, scan_json_string_literal_bounded, verify_ndjson_line_frame,
        NdjsonCoreError, MAX_NDJSON_LINE_BYTES,
    },
    tcb_parsers::{
        export_dag_parse_core::{
            check_export_dag_axiom_whitelist_complete as chk_axw,
            check_export_dag_decl_kind_and_binding as chk_dkb, ExportDagParseCoreError as Pce, *,
        },
        strict_json_core::*,
    },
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
type OE = OptionBNoStdError;
type R<T> = Result<T, OE>;
type B3 = [u8; 32];
type DMap = M<u64, B3>;
type Lvl = OptionBNoStdLevelAst;
type Ast = OptionBNoStdExprAst;
type Ex = ExportExpr;
type Elit = ExportLit;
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
type Dag = ExportDag;
type Edv = OptionBNoStdExpectedDefValue;
type Edf = OptionBNoStdExpectedDef;
type Vpa = VerifiedPinnedAxiom;
type Apd = AxiomPinnedExportDag;
type Rr = ExportRecRule;
type Ar = OptionBNoStdAuditReport;
type Bd = NoStdOptionBBinding;
type Bh = blake3::Hasher;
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
fn pos(ks: &[&str], k: &str) -> Option<usize> {
    ks.iter().position(|&x| x == k)
}
pub fn is_canonical_decimal_nat(s: &str) -> bool {
    is_canonical_nat_val_bytes(s.as_bytes())
}
pub fn decode_hex32_strict(hex: &str) -> R<B3> {
    decode_hex32_nostd(hex.as_bytes()).map_err(|_| perr!(format!("bad hex len={}", hex.len())))
}
pub(crate) fn push_ekids(expr: &Ex, st: &mut Vec<u64>) {
    if let Some((_, a, b)) = expr.bin() {
        st.extend([a, b]);
    } else if let Some((t, v, b)) = expr.as_let() {
        st.extend([t, v, b]);
    } else if let Ex::Proj {
        type_name: _,
        idx: _,
        struct_expr: i,
    }
    | Ex::MData { inner: i } = expr
    {
        st.push(*i);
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
    pub fn err(&self, msg: &str) -> OE {
        perr!(format!("L{}:{}: {msg}", self.ln, self.p))
    }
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
            self.err(&format!("need `{}`", exp as char))
        );
        self.p += 1;
        Ok(())
    }
    pub fn expect_eof(&mut self) -> R<()> {
        check_ndjson_record_eof(self.b, self.p).map_err(|_| self.err("trailing"))?;
        self.p = self.b.len();
        Ok(())
    }
    fn u(&mut self) -> R<u64> {
        self.parse_u64()
    }
    fn sc(&mut self) -> R<Cow<'a, str>> {
        self.parse_string_cow()
    }
    fn obj<F: FnMut(&mut Self, &str) -> R<()>>(&mut self, d: usize, f: F) -> R<usize> {
        self.parse_object(d, f)
    }
    fn arr<F: FnMut(&mut Self, usize) -> R<()>>(&mut self, d: usize, f: F) -> R<usize> {
        self.parse_array(d, f)
    }
    fn uv(&mut self, d: usize) -> R<Vec<u64>> {
        self.parse_u64_vec(d)
    }
    fn skip_digits(&mut self, m: &str) -> R<()> {
        let s = self.p;
        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.p += 1;
        }
        ensure!(self.p > s, self.err(m));
        Ok(())
    }
    fn skip_uint(&mut self) -> R<()> {
        match self.peek() {
            Some(b'0') => {
                self.p += 1;
                ensure!(
                    !matches!(self.peek(), Some(b'0'..=b'9')),
                    self.err("lead 0")
                );
                Ok(())
            }
            Some(b'1'..=b'9') => self.skip_digits("int"),
            _ => Err(self.err("uint")),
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
        let b = rb[*i];
        *i += 1;
        if let Some(j) = b"\"\\/bfnrt".iter().position(|&k| k == b) {
            return Ok(b"\"\\/\x08\x0c\n\r\t"[j] as char);
        }
        ensure!(b == b'u', self.err("esc"));
        let h4 = |o| parse_hex4_at(rb, o).map_err(|_| self.err("\\uXXXX"));
        let c = h4(*i)?;
        *i += 4;
        let cp = if (0xD800..=0xDBFF).contains(&c) {
            req_p!(rb.get(*i..*i + 2) == Some(b"\\u"), "hi surr");
            let lo = h4(*i + 2)?;
            *i += 6;
            req_p!((0xDC00..=0xDFFF).contains(&lo), "lo surr");
            0x10000 + (((c as u32 - 0xD800) << 10) | (lo as u32 - 0xDC00))
        } else {
            req_p!(!(0xDC00..=0xDFFF).contains(&c), "lo surr");
            c as u32
        };
        char::from_u32(cp).ok_or_else(|| self.err("unicode"))
    }
    pub fn parse_string_cow(&mut self) -> R<Cow<'a, str>> {
        self.skip_ws();
        let nx = scan_json_string_literal_bounded(self.b, self.p, L_MAX)
            .map_err(|e| self.err(&format!("str:{e:?}")))?;
        let raw = &self.s[self.p + 1..nx - 1];
        self.p = nx;
        if !raw.as_bytes().contains(&b'\\') {
            return Ok(Cow::Borrowed(raw));
        }
        let (rb, mut i, mut out) = (raw.as_bytes(), 0usize, String::with_capacity(raw.len()));
        while i < rb.len() {
            let ch = if rb[i] == b'\\' {
                i += 1;
                self.decode_escape(rb, &mut i)?
            } else {
                let c = raw[i..].chars().next().ok_or_else(|| self.err("UTF-8"))?;
                i += c.len_utf8();
                c
            };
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
            self.err("int")
        );
        self.s[s..self.p].parse().map_err(|_| self.err("u64 ovf"))
    }
    pub fn parse_bool(&mut self) -> R<bool> {
        self.skip_ws();
        match self.peek() {
            Some(b't') if self.eat(b"true") => Ok(true),
            Some(b'f') if self.eat(b"false") => Ok(false),
            _ => Err(self.err("bool")),
        }
    }
    pub fn parse_null(&mut self) -> R<()> {
        self.skip_ws();
        self.eat(b"null")
            .then_some(())
            .ok_or_else(|| self.err("null"))
    }
    pub fn parse_int_raw_token(&mut self) -> Result<&'a str, StrictJsonCoreError> {
        self.skip_ws();
        let s = self.p;
        let (e, _) = scan_json_int_token(self.b, s)?;
        self.p = e;
        Ok(&self.s[s..e])
    }
    fn delim<E, M: Fn(OE) -> E, F: FnMut(&mut Self, usize) -> Result<(), E>>(
        &mut self,
        d: usize,
        op: u8,
        cl: u8,
        m: &M,
        mut f: F,
    ) -> Result<usize, E> {
        ensure!(
            !(check_export_json_depth(d).is_err() && d > J_MAX),
            m(self.err("depth"))
        );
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
                _ => return Err(m(self.err("delim"))),
            }
        }
    }
    pub fn parse_object_with<E, F: FnMut(&mut Self, &str) -> Result<(), E>, M: Fn(OE) -> E>(
        &mut self,
        d: usize,
        m: &M,
        mut f: F,
    ) -> Result<usize, E> {
        let mut seen: Vec<B3> = Vec::with_capacity(6);
        self.delim(d, b'{', b'}', m, |c, _| {
            let k = c.sc().map_err(m)?;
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
    pub fn parse_array_with<E, F: FnMut(&mut Self, usize) -> Result<(), E>, M: Fn(OE) -> E>(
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
        let n = self.arr(d, |c, i| {
            ensure!(i < 2, c.err("pair"));
            p[i] = c.u()?;
            Ok(())
        })?;
        ensure!(n == 2, self.err("pair"));
        Ok((p[0], p[1]))
    }
    pub fn parse_u64_vec(&mut self, d: usize) -> R<Vec<u64>> {
        let mut out = vec![];
        self.arr(d, |c, _| {
            out.push(c.u()?);
            Ok(())
        })?;
        Ok(out)
    }
    pub fn skip_value(&mut self, d: usize) -> R<()> {
        ensure!(d <= J_MAX, self.err("depth"));
        self.skip_ws();
        let nd = d + 1;
        match self.peek() {
            Some(b'{') => self.obj(nd, |c, _| c.skip_value(nd)).map(|_| ()),
            Some(b'[') => self.arr(nd, |c, _| c.skip_value(nd)).map(|_| ()),
            Some(b'"') => self.sc().map(|_| ()),
            Some(b't' | b'f') => self.parse_bool().map(|_| ()),
            Some(b'n') => self.parse_null(),
            Some(b'-' | b'0'..=b'9') => {
                let _ = self.eat(b"-");
                self.skip_uint()?;
                if self.eat(b".") {
                    self.skip_digits("frac")?;
                }
                if self.eat(b"e") || self.eat(b"E") {
                    let _ = self.eat(b"+") || self.eat(b"-");
                    self.skip_digits("exp")?;
                }
                Ok(())
            }
            _ => Err(self.err("JSON")),
        }
    }
}
const SEG_STR: u8 = 1;
const SEG_NUM: u8 = 2;
#[derive(Clone, Copy, Debug, Default)]
struct Ne {
    p: u32,
    k: u8,
    d: u16,
    o: u32,
    l: u32,
    n: u64,
}
fn fnv_key(p: u32, k: u8, bs: &[u8]) -> u64 {
    p.to_le_bytes()
        .into_iter()
        .chain([k])
        .chain(bs.iter().copied())
        .fold(0xcbf2_9ce4_8422_2325u64, |h, b| {
            (h ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3)
        })
}
pub(crate) fn cmp_seg(ka: u8, sa: &str, na: u64, kb: u8, sb: &str, nb: u64) -> Ord {
    match (ka, kb) {
        (SEG_STR, SEG_STR) => sa.cmp(sb),
        (SEG_NUM, SEG_NUM) => na.cmp(&nb),
        (SEG_STR, SEG_NUM) => Ord::Less,
        (SEG_NUM, SEG_STR) => Ord::Greater,
        _ => Ord::Equal,
    }
}
#[derive(Clone, Debug)]
pub struct ExportNameArena {
    es: Vec<Ne>,
    sb: Vec<u8>,
    it: Vec<u32>,
    ds: Vec<u32>,
    sp: M<u64, u32>,
}
impl Na {
    fn new() -> Self {
        Self {
            es: vec![Ne::default()],
            sb: vec![],
            it: vec![u32::MAX; 1024],
            ds: vec![0],
            sp: M::new(),
        }
    }
    fn ent(&self, id: u32) -> Ne {
        self.es[id as usize]
    }
    fn seg(&self, e: Ne) -> &str {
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
            let mut s = (fnv_key(e.p, e.k, kb) as usize) & mask;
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
        let mut s = (fnv_key(p, k, b) as usize) & mask;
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
        let d = po(self.ent(p).d.checked_add(1), "name depth")?;
        let (o, l) = if k == SEG_STR {
            let r = (
                pm(u32::try_from(self.sb.len()), "slab")?,
                pm(u32::try_from(sb.len()), "seg")?,
            );
            self.sb.extend_from_slice(sb);
            r
        } else {
            (0, 0)
        };
        let id = pm(u32::try_from(self.es.len()), "name cap")?;
        self.es.push(Ne { p, k, d, o, l, n });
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
        .map_err(|_| perr!(format!("dup in {id} L{ln}")))?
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
    pub fn in_protected_namespace(&self, mut c: u32, prefix: &str) -> bool {
        let t = prefix.trim_end_matches('.');
        let (pl, d) = (
            t.bytes().filter(|&b| b == b'.').count() + 1,
            self.ent(c).d as usize,
        );
        if t.is_empty() || d < pl {
            return false;
        }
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
    pub fn cmp_names(&self, a: u32, b: u32) -> Ord {
        if a == b {
            return Ord::Equal;
        }
        let (ca, cb) = (self.chain(a), self.chain(b));
        for (&ia, &ib) in ca.iter().zip(&cb) {
            let (ea, eb) = (self.ent(ia), self.ent(ib));
            let o = cmp_seg(ea.k, self.seg(ea), ea.n, eb.k, self.seg(eb), eb.n);
            if o != Ord::Equal {
                return o;
            }
        }
        ca.len().cmp(&cb.len())
    }
    pub fn hash_into(&self, canon: u32, h: &mut Bh) {
        let ch = self.chain(canon);
        hash_u64(h, ch.len() as u64);
        for id in ch {
            let e = self.ent(id);
            h.update(&[e.k]);
            if e.k == SEG_STR {
                hash_len_str(h, self.seg(e));
            } else {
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
struct Lr {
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
    Lit(Elit),
    Proj {
        type_name: u32,
        idx: u64,
        struct_expr: u64,
    },
    MData {
        inner: u64,
    },
}
impl Ex {
    pub(crate) fn bin(&self) -> Option<(u8, u64, u64)> {
        match self {
            Self::App {
                fn_expr: a,
                arg_expr: b,
            } => Some((0, *a, *b)),
            Self::Lam {
                binder_name: _,
                binder_info: _,
                ty: a,
                body: b,
            } => Some((1, *a, *b)),
            Self::ForallE {
                binder_name: _,
                binder_info: _,
                ty: a,
                body: b,
            } => Some((2, *a, *b)),
            _ => None,
        }
    }
    pub(crate) fn as_let(&self) -> Option<(u64, u64, u64)> {
        match self {
            Self::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            } => Some((*ty, *val, *body)),
            _ => None,
        }
    }
}
#[derive(Clone, Debug)]
struct Er {
    e: Ex,
    d: B3,
}
const CH_SH: usize = 16;
const CH_SZ: usize = 1 << CH_SH;
const MAX_DENSE_E: u64 = 16_777_216;
#[derive(Clone, Debug, Default)]
struct Cem {
    dn: Vec<Arc<Vec<Option<Er>>>>,
    sp: M<u64, Er>,
}
impl Cem {
    fn get(&self, id: &u64) -> Option<&Er> {
        if *id < MAX_DENSE_E {
            if let Some(r) = self
                .dn
                .get((*id as usize) >> CH_SH)
                .and_then(|c| c[(*id as usize) & (CH_SZ - 1)].as_ref())
            {
                return Some(r);
            }
        }
        self.sp.get(id)
    }
    fn insert(&mut self, id: u64, rec: Er) -> Option<Er> {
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
    Axiom => "axiom", Def => "def", Thm => "thm", Opaque => "opaque",
    Quot => "quot", Ind => "ind", Ctor => "ctor", Rec => "rec",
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
    Type => "Quot", Ctor => "Quot.mk", Lift => "Quot.lift", Ind => "Quot.ind",
});
impl_str_enum!(QuotKind, tag_str, parse_opt parse_opt {
    Type => "type", Ctor => "ctor", Lift => "lift", Ind => "ind",
});
impl Qk {
    pub(crate) const fn tag(self) -> u8 {
        self as u8
    }
}
pub_structs! {
    #[derive(Copy)]
    pub struct ExportRecRule { ctor: u32, nfields: u64, rhs: u64 }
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
        rules: Vec<Rr>,
        k: bool,
    },
}
impl Edd {
    pub(crate) fn as_ind(&self) -> Option<(u64, &[u32], &[u32], u64)> {
        match self {
            Self::Ind {
                num_params: p,
                num_indices: _,
                all,
                ctors,
                is_rec: _,
                is_reflexive: _,
                num_nested: n,
            } => Some((*p, all, ctors, *n)),
            _ => None,
        }
    }
    pub(crate) fn as_ctor(&self) -> Option<(u32, u64, u64, u64)> {
        match self {
            Self::Ctor {
                induct: i,
                cidx: c,
                num_params: p,
                num_fields: f,
            } => Some((*i, *c, *p, *f)),
            _ => None,
        }
    }
    pub(crate) fn as_rec(&self) -> Option<(&[u32], u64, &[Rr])> {
        match self {
            Self::Rec {
                all,
                num_params: p,
                num_indices: _,
                num_motives: _,
                num_minors: _,
                rules,
                k: _,
            } => Some((all, *p, rules)),
            _ => None,
        }
    }
}
#[derive(Clone, Debug)]
pub struct ExportDag {
    names: Na,
    lv: M<u64, Lr>,
    ex: Cem,
    decls: M<u32, Ed>,
    decl_order: Vec<u32>,
    sibs: M<u32, Vec<u32>>,
    axioms: S<u32>,
    fver: Option<String>,
    top_level_decl_count: usize,
    raw_blake3: B3,
}
fn req_f<T>(v: Option<T>, w: &str, ln: usize) -> R<T> {
    v.ok_or_else(|| perr!(format!("{w} L{ln}")))
}
fn res_n(ns: &Na, id: u64, ctx: &str, ln: usize) -> R<u32> {
    ns.get_by_export_id(id)
        .ok_or_else(|| perr!(format!("{ctx} name {id} L{ln}")))
}
fn res_ns(ns: &Na, ids: &[u64], ctx: &str, ln: usize) -> R<Vec<u32>> {
    ids.iter().map(|&id| res_n(ns, id, ctx, ln)).collect()
}
fn lk_lvl(lv: &M<u64, Lr>, nid: u64, rid: u64, ln: usize) -> R<Lr> {
    let r = lv.get(&rid).copied();
    check_export_dag_node_acyclic_ref(nid, rid, r.is_some())
        .map_err(|_| perr!(format!("lvl {rid} L{ln}")))?;
    req_f(r, "lvl", ln)
}
fn lk_edig(ex: &Cem, nid: u64, rid: u64, ln: usize) -> R<B3> {
    let r = ex.get(&rid);
    check_export_dag_node_acyclic_ref(nid, rid, r.is_some())
        .map_err(|_| perr!(format!("expr {rid} L{ln}")))?;
    req_f(r.map(|x| x.d), "expr", ln)
}
fn ins_decl(ds: &mut M<u32, Ed>, ord: &mut Vec<u32>, ns: &Na, nm: u32, d: Ed) -> R<()> {
    req_p!(
        ds.insert(nm, d).is_none(),
        format!("dup `{}`", ns.display(nm))
    );
    ord.push(nm);
    Ok(())
}
fn parse_u64s<const N: usize>(cur: &mut Cur<'_>, d: usize, ks: [&str; N]) -> R<[Option<u64>; N]> {
    let mut vs = [None; N];
    cur.obj(d, |fc, fk| match pos(&ks, fk) {
        Some(p) => {
            vs[p] = Some(fc.u()?);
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
    cur.obj(d, |fc, fk| match fk {
        k if k == k1 => {
            a = Some(fc.u()?);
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
        Some(b'"') => match c.sc()?.as_ref() {
            "abbrev" => Ok(Rh::Abbrev),
            "opaque" => Ok(Rh::Opaque),
            s => Err(c.err(&format!("hints `{s}`"))),
        },
        Some(b'{') => {
            let [r] = parse_u64s(c, d, ["regular"])?;
            let v = r.ok_or_else(|| c.err("hints"))?;
            Ok(Rh::Regular(
                u32::try_from(v).map_err(|_| c.err("hints ovf"))?,
            ))
        }
        _ => Err(c.err("hints")),
    }
}
#[derive(Default)]
struct DeclF {
    b: [bool; 4],
    ok: bool,
    o: [Option<u64>; 4],
    n: [u64; 7],
    v: [Option<Vec<u64>>; 3],
    h: Option<Rh>,
    q: Option<Qk>,
    rs: Vec<Rr>,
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
        const VK: [&str; 3] = ["levelParams", "all", "ctors"];
        let d1 = d + 1;
        if let Some(i) = pos(&OK, k) {
            self.o[i] = Some(c.u()?);
        } else if let Some(i) = pos(&NK, k) {
            self.n[i] = c.u()?;
        } else if let Some(i) = pos(&BK, k) {
            self.b[i] = c.parse_bool()?;
        } else if let Some(i) = pos(&VK, k) {
            self.v[i] = Some(c.uv(d1)?);
        } else {
            match k {
                "safety" => self.ok = c.sc()?.as_ref() == "safe",
                "hints" => self.h = Some(parse_hints(c, d1)?),
                "kind" => {
                    let s = c.sc()?;
                    self.q = Some(Qk::parse_opt(&s).ok_or_else(|| c.err("quot"))?);
                }
                "rules" => {
                    c.arr(d1, |rc, _| {
                        let [r1, nf, rhs] = parse_u64s(rc, d + 2, ["ctor", "nfields", "rhs"])?;
                        self.rs.push(Rr {
                            ctor: res_n(ns, req_f(r1, "rc", ln)?, "rc", ln)?,
                            nfields: req_f(nf, "rnf", ln)?,
                            rhs: req_f(rhs, "rrhs", ln)?,
                        });
                        Ok(())
                    })?;
                }
                _ => c.skip_value(d1)?,
            }
        }
        Ok(())
    }
    fn finish(self, kind: Ek, ns: &Na, hv: bool, ln: usize) -> R<(u32, Ed)> {
        let [lp, all, cs] = self.v;
        let (ks, lps, value_expr) = (
            kind.as_str(),
            req_f(lp, "lps", ln)?,
            hv.then_some(self.o[2]).flatten(),
        );
        chk_dkb(
            kind.tag(),
            self.b[0],
            self.ok,
            value_expr.is_some(),
            lps.len(),
            false,
        )
        .map_err(|_| perr!(format!("unsafe `{ks}` L{ln}")))?;
        let rn = |v, ctx| res_n(ns, v, ctx, ln);
        let rns = |vs: &[u64], ctx| res_ns(ns, vs, ctx, ln);
        let (name, type_expr, level_params) = (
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
                quot_kind: req_f(self.q, "quot", ln)?,
            },
            Ek::Ind => Edd::Ind {
                num_params,
                num_indices,
                all: rns(all.as_deref().unwrap_or(&[]), "ia")?,
                ctors: rns(cs.as_deref().unwrap_or(&[]), "ic")?,
                is_rec: self.b[1],
                is_reflexive: self.b[2],
                num_nested,
            },
            Ek::Ctor => Edd::Ctor {
                induct: rn(req_f(self.o[3], "ci", ln)?, "ci")?,
                cidx,
                num_params,
                num_fields,
            },
            Ek::Rec => Edd::Rec {
                all: rns(all.as_deref().unwrap_or(&[]), "ra")?,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules: self.rs,
                k: self.b[3],
            },
        };
        Ok((
            name,
            Ed {
                name,
                kind,
                level_params,
                type_expr,
                value_expr,
                detail,
            },
        ))
    }
    fn parse(cur: &mut Cur<'_>, kind: Ek, ns: &Na, hv: bool, d: usize) -> R<(u32, Ed)> {
        let (ln, mut f) = (cur.ln, Self::default());
        cur.obj(d, |c, k| f.field(c, k, ns, d, ln))?;
        f.finish(kind, ns, hv, ln)
    }
}
#[derive(Default)]
pub struct ExportDeclDigestCtx {
    pub visiting: S<u32>,
    pub decl_memo: M<u32, B3>,
    pub authorized: S<u32>,
}
impl Ctx {
    pub fn new() -> Self {
        Self::default()
    }
}
#[derive(Clone)]
pub(crate) struct Bee {
    vi: u64,
    ve: Option<Rc<Bee>>,
    p: Option<Rc<Bee>>,
}
pub(crate) type Bet = (u64, Option<Rc<Bee>>);
pub(crate) fn val_ind_blk(ds: &M<u32, Ed>, bt: &[u32], bm: &[u32]) -> Result<(), String> {
    use IndBlockMemberKind as Mk;
    let (mut descs, mut pool) = (Vec::with_capacity(bm.len()), vec![]);
    for &name in bm {
        let md = ds
            .get(&name)
            .ok_or_else(|| format!("ind 0x{name:x} missing"))?;
        let (kind, induct, all, listed_in_parent_ctors) =
            if let Some((_, a, _, _)) = md.detail.as_ind() {
                (Mk::Ind, name, a, false)
            } else if let Some((a, _, _)) = md.detail.as_rec() {
                (Mk::Rec, 0, a, false)
            } else if let Some((ind, _, _, _)) = md.detail.as_ctor() {
                let ok = ds
                    .get(&ind)
                    .and_then(|pd| pd.detail.as_ind())
                    .is_some_and(|(_, _, cs, _)| cs.contains(&name));
                (Mk::Ctor, ind, &[][..], ok)
            } else {
                (Mk::NonInductive, 0, &[][..], false)
            };
        let all_start = if all.is_empty() { 0 } else { pool.len() };
        pool.extend_from_slice(all);
        descs.push(IndBlockMemberDesc {
            kind,
            name,
            induct,
            all_start,
            all_len: all.len(),
            listed_in_parent_ctors,
        });
    }
    validate_ind_block_membership(bt, &descs, &pool).map_err(|e| format!("ind blk({e:?})"))
}
#[derive(Clone, Copy)]
pub(crate) enum Dhm {
    OptB,
    Nld1Closure,
    MeaningClosure,
}
pub(crate) trait EV {
    fn lv(&self, id: u64) -> Option<El>;
    fn ex(&self, id: u64) -> Option<&Ex>;
    fn dc(&self, name: u32) -> Option<&Ed>;
    fn sb(&self, name: u32) -> Option<&[u32]>;
    fn nm(&self, name: u32, expected: &str) -> bool;
    fn lk(&self, dotted: &str) -> Option<u32>;
    fn dp(&self, name: u32) -> String;
    fn hn(&self, name: u32, h: &mut Bh);
    fn cn(&self, a: u32, b: u32) -> Ord;
    fn ed(&self, id: u64) -> Option<B3>;
    fn ln(&self, mut id: u64, mut rem: u64) -> bool {
        if rem > D_MAX as u64 {
            return false;
        }
        while rem > 0 {
            let Some(El::Succ(inner)) = self.lv(id) else {
                return false;
            };
            rem -= 1;
            id = inner;
        }
        self.lv(id) == Some(El::Zero)
    }
}
impl EV for Dag {
    fn lv(&self, id: u64) -> Option<El> {
        self.get_level(id)
    }
    fn ex(&self, id: u64) -> Option<&Ex> {
        self.get_expr(id)
    }
    fn dc(&self, n: u32) -> Option<&Ed> {
        self.decls.get(&n)
    }
    fn sb(&self, n: u32) -> Option<&[u32]> {
        self.inductive_siblings(n)
    }
    fn nm(&self, n: u32, e: &str) -> bool {
        self.names.matches_dotted_str(n, e)
    }
    fn lk(&self, d: &str) -> Option<u32> {
        self.names.lookup_dotted(d)
    }
    fn dp(&self, n: u32) -> String {
        self.names.display(n)
    }
    fn hn(&self, n: u32, h: &mut Bh) {
        self.names.hash_into(n, h);
    }
    fn cn(&self, a: u32, b: u32) -> Ord {
        self.names.cmp_names(a, b)
    }
    fn ed(&self, id: u64) -> Option<B3> {
        self.ex.get(&id).map(|r| r.d)
    }
    fn ln(&self, id: u64, exp: u64) -> bool {
        self.level_nat_val(id) == Some(exp)
    }
}
fn hash_lvl(lvl: El, mut ld: impl FnMut(u64) -> R<B3>, hn: impl Fn(u32, &mut Bh)) -> R<B3> {
    Ok(match lvl {
        El::Zero => b3s(&[LVL_DOM, b"zero"]),
        El::Succ(a) => b3s(&[LVL_DOM, b"succ:", &ld(a)?]),
        El::Max(a, b) => b3s(&[LVL_DOM, b"max:", &ld(a)?, &ld(b)?]),
        El::IMax(a, b) => b3s(&[LVL_DOM, b"imax:", &ld(a)?, &ld(b)?]),
        El::Param(nm) => {
            let mut h = Bh::new();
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
    hn: impl Fn(u32, &mut Bh),
) -> R<B3> {
    const BT: [&[u8]; 3] = [b"app:", b"lam:", b"forall:"];
    if let Some((k, a, b)) = expr.bin() {
        return Ok(b3s(&[EXPR_DOM, BT[k as usize], &he(ctx, a)?, &he(ctx, b)?]));
    }
    if let Some((ty, val, body)) = expr.as_let() {
        return Ok(b3s(&[
            EXPR_DOM,
            b"let:",
            &he(ctx, ty)?,
            &he(ctx, val)?,
            &he(ctx, body)?,
        ]));
    }
    Ok(match expr {
        Ex::MData { inner } => he(ctx, *inner)?,
        Ex::BVar(v) => b3s(&[EXPR_DOM, b"bvar:", &v.to_le_bytes()]),
        Ex::Sort(l) => b3s(&[EXPR_DOM, b"sort:", &hl(ctx, *l)?]),
        Ex::Const { name, us } => {
            let mut h = Bh::new();
            hash_slices(&mut h, &[EXPR_DOM, b"const:"]);
            hn(*name, &mut h);
            hash_u64(&mut h, us.len() as u64);
            for &u in us {
                h.update(&hl(ctx, u)?);
            }
            *h.finalize().as_bytes()
        }
        Ex::Proj {
            type_name: tn,
            idx,
            struct_expr: se,
        } => {
            let (sh, mut h) = (he(ctx, *se)?, Bh::new());
            hash_slices(&mut h, &[EXPR_DOM, b"proj:"]);
            hn(*tn, &mut h);
            hash_u64(&mut h, *idx);
            h.update(&sh);
            *h.finalize().as_bytes()
        }
        Ex::Lit(lit) => {
            let (t, s): (&[u8], &str) = match lit {
                Elit::NatVal(s) => (b"nat:", s),
                Elit::StrVal(s) => (b"str:", s),
            };
            b3s(&[EXPR_DOM, t, &(s.len() as u64).to_le_bytes(), s.as_bytes()])
        }
        _ => unreachable!(),
    })
}
pub(crate) struct DH<'a, E: EV + ?Sized> {
    pub(crate) env: &'a E,
    pub(crate) h: Bh,
    lm: &'a mut DMap,
    em: &'a mut DMap,
}
impl<'a, E: EV + ?Sized> DH<'a, E> {
    pub(crate) fn new(env: &'a E, h: Bh, lm: &'a mut DMap, em: &'a mut DMap) -> Self {
        Self { env, h, lm, em }
    }
    fn u(&mut self, b: &[u8]) {
        self.h.update(b);
    }
    fn u64(&mut self, v: u64) {
        hash_u64(&mut self.h, v);
    }
    fn nm(&mut self, id: u32) {
        self.env.hn(id, &mut self.h);
    }
    pub(crate) fn names(&mut self, ids: &[u32]) {
        self.u64(ids.len() as u64);
        for &id in ids {
            self.nm(id);
        }
    }
    pub(crate) fn expr(&mut self, id: u64, deps: &mut Option<&mut S<u32>>) -> R<()> {
        let d = expr_merkle(self.env, id, self.lm, self.em, 0)?;
        self.u(&d);
        if let Some(ds) = deps.as_deref_mut() {
            cdeps(self.env, id, false, ds)?;
        }
        Ok(())
    }
    pub(crate) fn opt_expr(&mut self, v: Option<u64>, deps: &mut Option<&mut S<u32>>) -> R<()> {
        self.u(&[u8::from(v.is_some())]);
        if let Some(id) = v {
            self.expr(id, deps)?;
        }
        Ok(())
    }
    pub(crate) fn header(
        &mut self,
        dom: &str,
        id: u32,
        d: &Ed,
        deps: &mut Option<&mut S<u32>>,
    ) -> R<()> {
        hash_cstr(&mut self.h, dom);
        hash_cstr(&mut self.h, d.kind.as_str());
        self.nm(id);
        self.names(&d.level_params);
        self.expr(d.type_expr, deps)?;
        self.opt_expr(d.value_expr, deps)
    }
    fn u64s(&mut self, vs: &[u64]) {
        for &v in vs {
            self.u64(v);
        }
    }
    fn dtag(&mut self, mode: Dhm, s: &str) {
        if matches!(mode, Dhm::MeaningClosure) {
            self.u(s.as_bytes());
        } else {
            self.u(b"detail:");
            hash_cstr(&mut self.h, s);
        }
    }
    pub(crate) fn detail(&mut self, det: &Edd, mode: Dhm, deps: &mut Option<&mut S<u32>>) -> R<()> {
        let (mc, optb) = (
            matches!(mode, Dhm::MeaningClosure),
            matches!(mode, Dhm::OptB),
        );
        match det {
            Edd::Axiom | Edd::Thm | Edd::Opaque => {
                let s = if optb {
                    "none"
                } else if matches!(det, Edd::Axiom) {
                    "axiom"
                } else if matches!(det, Edd::Thm) {
                    "thm"
                } else {
                    "opaque"
                };
                self.dtag(mode, s);
            }
            Edd::Def { hints } => {
                self.dtag(mode, "def");
                let (o, b): (&[u8], u8) = match *hints {
                    Rh::Opaque => (b"opaque\0", 0),
                    Rh::Abbrev => (b"abbrev\0", 1),
                    Rh::Regular(_) => (b"regular\0", 2),
                };
                self.u(if optb { o } else { core::slice::from_ref(&b) });
                if let Rh::Regular(v) = *hints {
                    hash_u32(&mut self.h, v);
                }
            }
            Edd::Quot { quot_kind: q } => {
                self.dtag(mode, "quot");
                if optb {
                    hash_cstr(&mut self.h, q.tag_str());
                } else {
                    self.u(&[q.tag()]);
                }
            }
            Edd::Ind {
                num_params: np,
                num_indices: ni,
                all,
                ctors: cs,
                is_rec: ir,
                is_reflexive: iref,
                num_nested: nn,
            } => {
                self.dtag(mode, "ind");
                self.u64s(&[*np, *ni]);
                if mc {
                    self.names(all);
                    self.names(cs);
                }
                self.u(&[u8::from(*ir), u8::from(*iref)]);
                self.u64(*nn);
                if !mc {
                    self.names(all);
                    self.names(cs);
                }
            }
            Edd::Ctor {
                induct: i,
                cidx: c,
                num_params: p,
                num_fields: f,
            } => {
                self.dtag(mode, "ctor");
                self.nm(*i);
                self.u64s(&[*c, *p, *f]);
            }
            Edd::Rec {
                all,
                num_params: np,
                num_indices: ni,
                num_motives: nmo,
                num_minors: nmi,
                rules: rs,
                k,
            } => {
                self.dtag(mode, "rec");
                if mc {
                    self.names(all);
                }
                self.u64s(&[*np, *ni, *nmo, *nmi]);
                self.u(&[u8::from(*k)]);
                if !mc {
                    self.names(all);
                }
                self.u64(rs.len() as u64);
                for &Rr { ctor, nfields, rhs } in rs {
                    self.nm(ctor);
                    self.u64(nfields);
                    self.expr(rhs, deps)?;
                }
            }
        }
        Ok(())
    }
    pub(crate) fn full(&mut self, dom: &str, id: u32, d: &Ed, mode: Dhm) -> R<()> {
        self.header(dom, id, d, &mut None)?;
        self.detail(&d.detail, mode, &mut None)
    }
    pub(crate) fn finish(self) -> B3 {
        *self.h.finalize().as_bytes()
    }
}
fn lvl_merkle<E: EV + ?Sized>(env: &E, id: u64, lm: &mut DMap, depth: usize) -> R<B3> {
    req_p!(depth <= D_MAX, "lvl depth");
    if let Some(&d) = lm.get(&id) {
        return Ok(d);
    }
    let l = env.lv(id).ok_or_else(|| perr!(format!("lvl 0x{id:x}")))?;
    let d = hash_lvl(
        l,
        |a| lvl_merkle(env, a, lm, depth + 1),
        |n, h| env.hn(n, h),
    )?;
    lm.insert(id, d);
    Ok(d)
}
fn expr_merkle<E: EV + ?Sized>(
    env: &E,
    id: u64,
    lm: &mut DMap,
    em: &mut DMap,
    depth: usize,
) -> R<B3> {
    req_p!(depth <= D_MAX, "expr depth");
    if let Some(d) = env.ed(id).or_else(|| em.get(&id).copied()) {
        return Ok(d);
    }
    let e = env.ex(id).ok_or_else(|| perr!(format!("expr 0x{id:x}")))?;
    let d = hash_expr(
        e,
        &mut (&mut *lm, &mut *em),
        |(lm, _), c| lvl_merkle(env, c, lm, 0),
        |(lm, em), c| expr_merkle(env, c, lm, em, depth + 1),
        |n, h| env.hn(n, h),
    )?;
    em.insert(id, d);
    Ok(d)
}
pub(crate) fn tdig_env<E: EV + ?Sized>(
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
        env.hn(nm, &mut cyc);
        return Ok((*cyc.finalize().as_bytes(), true));
    }
    if let Some(&c) = ctx.decl_memo.get(&nm) {
        ctx.authorized.insert(nm);
        return Ok((c, false));
    }
    let decl = env
        .dc(nm)
        .ok_or_else(|| berr!(format!("decl `{}` absent", env.dp(nm))))?;
    ctx.visiting.insert(nm);
    ctx.authorized.insert(nm);
    let mut deps = S::new();
    let mut h = {
        let (mut dh, mut od) = (DH::new(env, Bh::new(), lm, em), Some(&mut deps));
        dh.header(OPTB_BASE_DECL_DIGEST_DOMAIN, nm, decl, &mut od)?;
        if det {
            dh.detail(&decl.detail, Dhm::OptB, &mut od)?;
        }
        if let Some(sibs) = env.sb(nm) {
            for &sib in sibs {
                ctx.authorized.insert(sib);
                if let Some(sd) = (sib != nm).then(|| env.dc(sib)).flatten() {
                    dh.u(b"ind-sib:");
                    hash_cstr(&mut dh.h, sd.kind.as_str());
                    dh.nm(sib);
                    dh.names(&sd.level_params);
                    dh.expr(sd.type_expr, &mut od)?;
                    let _ = det
                        .then(|| dh.detail(&sd.detail, Dhm::OptB, &mut od))
                        .transpose()?;
                }
            }
            if let Some(ds) = od.as_deref_mut() {
                for &sib in sibs {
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
    ord.sort_by(|&a, &b| env.cn(a, b));
    let mut cyc = false;
    hash_u64(&mut h, ord.len() as u64);
    for dep in ord {
        if env.dc(dep).is_some() {
            let (dd, dc) = tdig_env(env, dep, ctx, lm, em, depth + 1, det)?;
            cyc |= dc;
            h.update(b"dep:");
            env.hn(dep, &mut h);
            h.update(&dd);
        } else {
            h.update(b"ext:");
            env.hn(dep, &mut h);
        }
    }
    ctx.visiting.remove(&nm);
    let d = *h.finalize().as_bytes();
    if !cyc {
        ctx.decl_memo.insert(nm, d);
    }
    Ok((d, cyc))
}
fn tdig_fresh<E: EV + ?Sized>(e: &E, id: u32, ctx: &mut Ctx, d: usize, det: bool) -> R<(B3, bool)> {
    tdig_env(e, id, ctx, &mut M::new(), &mut M::new(), d, det)
}
fn push_let(vi: u64, le: Option<Rc<Bee>>) -> Option<Rc<Bee>> {
    Some(Rc::new(Bee {
        vi,
        ve: le.clone(),
        p: le,
    }))
}
pub(crate) struct BE<'a, E: EV + ?Sized, F> {
    pub(crate) env: &'a E,
    pub(crate) strict: bool,
    pub(crate) chk: &'a F,
}
impl<'a, E: EV + ?Sized, F: Fn(u32, &str) -> R<()>> BE<'a, E, F> {
    fn chk(&self, nm: u32, r: &str) -> R<()> {
        (self.chk)(nm, r)
    }
    fn is(&self, nm: u32, s: &str) -> bool {
        self.env.nm(nm, s)
    }
    fn expr(&self, id: u64) -> Option<&Ex> {
        self.env.ex(id)
    }
    fn res(&self, mut id: u64, mut le: Option<Rc<Bee>>, lets: bool) -> R<Bet> {
        for _ in 0..=D_MAX {
            id = smdata(self.env, id);
            match self.expr(id) {
                Some(Ex::BVar(idx)) => {
                    let mut s = usize::try_from(*idx).map_err(|_| aerr!("BVar"))?;
                    let mut c = le.as_ref();
                    while s > 0 {
                        c = c.and_then(|n| n.p.as_ref());
                        s -= 1;
                    }
                    let node = c.ok_or_else(|| aerr!("BVar"))?;
                    (id, le) = (node.vi, node.ve.clone());
                }
                Some(e) if lets => match e.as_let() {
                    Some((_, val, body)) => {
                        le = push_let(val, le);
                        id = body;
                    }
                    None => return Ok((id, le)),
                },
                _ => return Ok((id, le)),
            }
        }
        Err(aerr!("lex depth"))
    }
    fn spine(&self, t: Bet, lets: bool) -> R<(u64, Vec<Bet>)> {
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
        Err(aerr!("App depth"))
    }
    fn cname(&self, id: u64) -> Option<u32> {
        match self.expr(id) {
            Some(Ex::Const { name, us: _ }) => Some(*name),
            _ => None,
        }
    }
    fn expect(&self, t: &Bet, exp: &str, ar: usize, lets: bool) -> R<Vec<Bet>> {
        let (hd, a) = self.spine(t.clone(), lets)?;
        let Some(Ex::Const { name, us }) = self.expr(hd) else {
            return Err(aerr!(format!("need `{exp}`")));
        };
        req_a!(
            self.is(*name, exp)
                && a.len() == ar
                && (!self.strict
                    || exp != "List"
                    || matches!(us.as_slice(), [l] if self.env.lv(*l) == Some(El::Zero))),
            format!("need `{exp}`/{ar}")
        );
        self.chk(*name, exp)?;
        Ok(a)
    }
    fn exp(&self, t: &Bet, n: &str, a: usize) -> R<Vec<Bet>> {
        self.expect(t, n, a, !self.strict)
    }
    fn velem(&self, t: &Bet, l: Bl, lets: bool) -> R<()> {
        match l {
            Bl::FlatU8 => self.expect(t, "UInt8", 0, lets).map(|_| ()),
            Bl::ChunkedListU8 => self.vlist(t, Bl::FlatU8, lets),
        }
    }
    pub(crate) fn vlist(&self, t: &Bet, l: Bl, lets: bool) -> R<()> {
        let a = self.expect(t, "List", 1, lets)?;
        self.velem(&a[0], l, lets)
    }
    fn nat(&self, t: &Bet) -> R<String> {
        let az = !self.strict;
        let (nid, _) = self.res(t.0, t.1.clone(), az)?;
        match self.expr(nid) {
            Some(Ex::Lit(Elit::NatVal(s))) if is_canonical_decimal_nat(s) => Ok(s.clone()),
            Some(Ex::Const { name, us: _ }) if az && self.is(*name, "Nat.zero") => {
                self.chk(*name, "Nat.zero")?;
                Ok("0".to_string())
            }
            _ => Err(aerr!("Nat")),
        }
    }
    fn mono(&self, nm: u32) -> Option<u64> {
        (!self.strict)
            .then(|| {
                self.env
                    .dc(nm)
                    .filter(|d| d.kind == Ek::Def && d.level_params.is_empty())
                    .and_then(|d| d.value_expr)
            })
            .flatten()
    }
    pub(crate) fn decode(&self, root: u64, layout: Bl) -> R<Vec<u8>> {
        let (lets, mut out, mut st, mut n) =
            (!self.strict, vec![], vec![((root, None), layout)], 0usize);
        while let Some((raw, cl)) = st.pop() {
            n += 1;
            req_a!(n <= 4_000_000, "steps");
            let term = if self.strict {
                let (id, le) = self.res(raw.0, raw.1, false)?;
                if let Some((ty, val, body)) = self.expr(id).and_then(Ex::as_let) {
                    self.vlist(&(ty, None), cl, false)?;
                    st.push(((body, push_let(val, le)), cl));
                    continue;
                }
                (id, le)
            } else {
                raw
            };
            let (hd, a) = self.spine(term, lets)?;
            let nm = self.cname(hd).ok_or_else(|| aerr!("non-const"))?;
            let d = self.env.dp(nm);
            let ok = || {
                self.chk(nm, &d)?;
                self.velem(&a[0], cl, lets)
            };
            match (d.as_str(), a.len(), cl) {
                ("List.nil", 1, _) => ok()?,
                ("List.cons", 3, _) => {
                    ok()?;
                    st.push((a[2].clone(), cl));
                    match cl {
                        Bl::ChunkedListU8 => st.push((a[1].clone(), Bl::FlatU8)),
                        Bl::FlatU8 => {
                            req_a!(out.len() < MAX_NOSTD_DECODED_ARTIFACT_BYTES, "1MiB");
                            out.push(self.dec_u8(a[1].clone())?);
                        }
                    }
                }
                ("List.flatten", 2, Bl::FlatU8) if lets => {
                    ok()?;
                    st.push((a[1].clone(), Bl::ChunkedListU8));
                }
                ("List.append", 3, _) if lets => {
                    ok()?;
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
                (_, 0, _) if lets => {
                    let v = self.mono(nm).ok_or_else(|| aerr!(format!("ctor `{d}`")))?;
                    st.push(((v, None), cl));
                }
                _ => return Err(aerr!(format!("ctor `{d}`"))),
            }
        }
        Ok(out)
    }
    fn dec_u8(&self, mut c: Bet) -> R<u8> {
        let lets = !self.strict;
        for step in 0..16 {
            c = self.res(c.0, c.1, lets)?;
            if lets || step > 0 {
                if let Some(Ex::Lit(Elit::NatVal(s))) = self.expr(c.0) {
                    return s.parse().map_err(|_| aerr!("u8"));
                }
            }
            let (hd, a) = self.spine(c, lets)?;
            let Some(nm) = self.cname(hd) else {
                break;
            };
            let dn = self.env.dp(nm);
            match (dn.as_str(), a.len()) {
                ("OfNat.ofNat", 3) => {
                    self.chk(nm, &dn)?;
                    let (th, ta) = self.spine(a[0].clone(), lets)?;
                    let ty = ta
                        .is_empty()
                        .then(|| self.cname(th))
                        .flatten()
                        .ok_or_else(|| aerr!("OfNat"))?;
                    let inst = if self.is(ty, "UInt8") {
                        "UInt8.instOfNat"
                    } else if lets && self.is(ty, "Nat") {
                        "instOfNatNat"
                    } else {
                        return Err(aerr!("OfNat"));
                    };
                    self.chk(ty, "OfNat")?;
                    let (ls, ia) = (self.nat(&a[1])?, self.exp(&a[2], inst, 1)?);
                    req_a!(self.nat(&ia[0])? == ls, "OfNat");
                    if self.strict {
                        return ls.parse().map_err(|_| aerr!("u8"));
                    }
                    c = a[1].clone();
                }
                ("UInt8.ofNat" | "UInt8.mk" | "UInt8.ofBitVec", 1) if lets => {
                    self.chk(nm, &dn)?;
                    c = a[0].clone();
                }
                ("BitVec.ofNat", 2) if lets => {
                    self.chk(nm, &dn)?;
                    let (wh, wa) = self.spine(a[0].clone(), true)?;
                    if wa.is_empty() {
                        req_a!(
                            matches!(self.expr(wh), Some(Ex::Lit(Elit::NatVal(s))) if s == "8"),
                            "bv8"
                        );
                    } else {
                        let oa = self.exp(&a[0], "OfNat.ofNat", 3)?;
                        let _ = self.exp(&oa[0], "Nat", 0)?;
                        let ia = self.exp(&oa[2], "instOfNatNat", 1)?;
                        req_a!(self.nat(&oa[1])? == "8" && self.nat(&ia[0])? == "8", "bv8");
                    }
                    c = a[1].clone();
                }
                ("Nat.zero", 0) if lets => {
                    self.chk(nm, &dn)?;
                    return Ok(0);
                }
                (_, 0) if lets => {
                    let Some(v) = self.mono(nm) else {
                        break;
                    };
                    c = (v, None);
                }
                _ => break,
            }
        }
        Err(aerr!("u8"))
    }
}
impl_getters!(ExportDag {
    cref names: Na,
    cref decls: M<u32, Ed>,
    ref decl_order: [u32],
    cref axioms: S<u32>,
    copy top_level_decl_count: usize,
    copy raw_blake3: B3,
});
impl Dag {
    pub fn new_empty() -> Self {
        Self {
            names: Na::new(),
            lv: M::from([(
                0,
                Lr {
                    l: El::Zero,
                    d: b3s(&[LVL_DOM, b"zero"]),
                    n: 0,
                },
            )]),
            ex: Cem::default(),
            decls: M::new(),
            decl_order: vec![],
            sibs: M::new(),
            axioms: S::new(),
            fver: None,
            top_level_decl_count: 0,
            raw_blake3: [0u8; 32],
        }
    }
    pub fn finish_raw_blake3(&mut self, b3: B3) {
        self.raw_blake3 = b3;
    }
    pub fn parse_ndjson(raw: &[u8], max_bytes: usize) -> R<Self> {
        req_p!(!raw.is_empty() && raw.len() <= max_bytes, "NDJSON len");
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
            .map_err(|_| perr!(format!("L{ln} UTF-8")))?;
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
        let (mut cur, mut hd, mut nid, mut nnm, mut lid, mut lrec, mut eid, mut ee) =
            (Cur::new(tr, ln), false, None, None, None, None, None, None);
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
        let tk = cur.obj(0, |c, k| {
            if let Some(&(_, dk, hv)) = DK.iter().find(|&&(s, _, _)| s == k) {
                hd = true;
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
                    hd = true;
                    let mut v = None;
                    c.obj(1, |mc, mk| {
                        if mk != "format" {
                            return mc.skip_value(2);
                        }
                        mc.obj(2, |fc, fk| {
                            if fk == "version" {
                                v = Some(fc.sc()?.into_owned());
                                Ok(())
                            } else {
                                fc.skip_value(3)
                            }
                        })
                        .map(|_| ())
                    })?;
                    *fver = Some(rq!(v, "meta.ver"));
                }
                "in" => nid = Some(c.u()?),
                "il" => lid = Some(c.u()?),
                "ie" => eid = Some(c.u()?),
                "bvar" => ee = Some(Ex::BVar(c.u()?)),
                "sort" => ee = Some(Ex::Sort(c.u()?)),
                "str" => {
                    let (pre, tail) =
                        parse_u64_and(c, 1, "pre", "str", |x| Ok(x.sc()?.into_owned()))?;
                    let (pid, ts) = (rq!(pre, "sp"), rq!(tail, "ss"));
                    let popt = ns.get_by_export_id(pid);
                    check_parent_ref_strictly_prior(nid.unwrap_or(0), pid, popt.is_some())
                        .map_err(|_| perr!(format!("pre {pid} L{ln}")))?;
                    req_p!(
                        validate_export_str_segment(ts.as_bytes()).is_ok(),
                        format!("seg `{ts}` L{ln}")
                    );
                    nnm = Some(ns.intern(rq!(popt, "pre"), SEG_STR, ts.as_bytes(), 0)?);
                }
                "num" => {
                    let [pre, ni] = parse_u64s(c, 1, ["pre", "i"])?;
                    nnm = Some(ns.intern(
                        res_n(ns, rq!(pre, "np"), "np", ln)?,
                        SEG_NUM,
                        &[],
                        rq!(ni, "ni"),
                    )?);
                }
                "succ" | "max" | "imax" | "param" => {
                    let cid = lid.unwrap_or(0);
                    let (l, n) = match k {
                        "succ" => {
                            let a = c.u()?;
                            let nv = lk_lvl(lv, cid, a, ln)?.n;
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
                        _ => (El::Param(res_n(ns, c.u()?, "p", ln)?), u32::MAX),
                    };
                    lrec = Some(Lr {
                        l,
                        d: hash_lvl(
                            l,
                            |r| Ok(lk_lvl(lv, cid, r, ln)?.d),
                            |x, h| ns.hash_into(x, h),
                        )?,
                        n,
                    });
                }
                "const" => {
                    let (n, u) = parse_u64_and(c, 1, "name", "us", |x| x.uv(2))?;
                    ee = Some(Ex::Const {
                        name: res_n(ns, rq!(n, "cn"), "c", ln)?,
                        us: rq!(u, "cu"),
                    });
                }
                "app" => {
                    let [f, a] = parse_u64s(c, 1, ["fn", "arg"])?;
                    ee = Some(Ex::App {
                        fn_expr: rq!(f, "af"),
                        arg_expr: rq!(a, "aa"),
                    });
                }
                "mdata" => {
                    let [i] = parse_u64s(c, 1, ["expr"])?;
                    ee = Some(Ex::MData {
                        inner: rq!(i, "md"),
                    });
                }
                "lam" | "forallE" | "letE" => {
                    let (mut u, mut bi, mut nondep) = ([None; 4], Bi::Default, false);
                    c.obj(1, |xc, xk| {
                        match pos(&["name", "type", "value", "body"], xk) {
                            Some(p) => {
                                u[p] = Some(xc.u()?);
                                Ok(())
                            }
                            None => match xk {
                                "binderInfo" => {
                                    let s = xc.sc()?;
                                    bi = Bi::parse_opt(&s)
                                        .ok_or_else(|| perr!(format!("bi `{s}`")))?;
                                    Ok(())
                                }
                                "nondep" => {
                                    nondep = xc.parse_bool()?;
                                    Ok(())
                                }
                                _ => xc.skip_value(2),
                            },
                        }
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
                            val: rq!(u[2], "lv"),
                            body,
                            nondep,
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
                        type_name: res_n(ns, rq!(tn, "pt"), "p", ln)?,
                        idx: rq!(ix, "pi"),
                        struct_expr: rq!(se, "ps"),
                    });
                }
                "natVal" | "strVal" => {
                    let (s, is_n) = (c.sc()?.into_owned(), k == "natVal");
                    if is_n {
                        req_o!(
                            is_canonical_decimal_nat(&s),
                            E_NOSTD_OPTB_INVALID_NAT_LIT,
                            format!("bad natVal `{s}`")
                        );
                    }
                    ee = Some(Ex::Lit(if is_n {
                        Elit::NatVal(s)
                    } else {
                        Elit::StrVal(s)
                    }));
                }
                "inductive" => {
                    hd = true;
                    let (mut blk, mut bt, mut bm, mut f) =
                        (false, vec![], vec![], DeclF::default());
                    c.obj(1, |ic, ik| match ik {
                        "types" | "recs" | "ctors" => ic
                            .arr(2, |ac, _| {
                                if ik == "ctors" {
                                    ac.skip_ws();
                                    if ac.peek() != Some(b'{') {
                                        f.v[2].get_or_insert_default().push(ac.u()?);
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
                                if dk == Ek::Ind {
                                    bt.push(nm);
                                }
                                bm.push(nm);
                                Ok(())
                            })
                            .map(|_| ()),
                        _ => f.field(ic, ik, ns, 1, ln),
                    })?;
                    if blk {
                        chk_dkb(Ek::Ind.tag(), f.b[0], false, false, 0, false)
                            .map_err(|_| perr!(format!("unsafe ind L{ln}")))?;
                        val_ind_blk(ds, &bt, &bm).map_err(|m| perr!(format!("{m} L{ln}")))?;
                        for t in bt {
                            sibs.insert(t, bm.clone());
                        }
                    } else {
                        let (nm, d) = f.finish(Ek::Ind, ns, false, ln)?;
                        ins_decl(ds, ord, ns, nm, d)?;
                    }
                    *top += 1;
                }
                _ => return Err(perr!(format!("key `{k}` L{ln}"))),
            }
            Ok(())
        })?;
        cur.expect_eof()?;
        match (hd, nid, lid, eid) {
            (true, None, None, None) => req_p!(tk == 1, format!("L{ln} 1 key")),
            (false, Some(i), None, None) => {
                req_p!(tk == 2, "in");
                ns.bind_id(i, rq!(nnm, "in"), ln)?;
            }
            (false, None, Some(i), None) => {
                req_p!(tk == 2 && lv.insert(i, rq!(lrec, "il")).is_none(), "il")
            }
            (false, None, None, Some(i)) => {
                let e = rq!(ee, "ie");
                let d = hash_expr(
                    &e,
                    &mut (),
                    |_, r| Ok(lk_lvl(lv, 0, r, ln)?.d),
                    |_, r| lk_edig(ex, i, r, ln),
                    |n, h| ns.hash_into(n, h),
                )?;
                req_p!(tk == 2 && ex.insert(i, Er { e, d }).is_none(), "ie");
            }
            _ => return Err(perr!(format!("rec L{ln}"))),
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
        Ok(smdata(self, id))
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
            .ok_or_else(|| perr!(format!("expr {id}")))
    }
    pub fn expr_references_const(&self, root: u64, target: &str) -> R<bool> {
        let mut deps = S::new();
        cdeps(self, root, false, &mut deps)?;
        Ok(self
            .names
            .lookup_dotted(target)
            .is_some_and(|c| deps.contains(&c)))
    }
    fn dec_bytes(&self, ty: Option<(u64, bool)>, vid: u64, l: Bl, auth: &S<u32>) -> R<Vec<u8>> {
        let chk = |nm, r: &str| self.require_authorized_prelude_public(nm, auth, r);
        let ev = BE {
            env: self,
            strict: false,
            chk: &chk,
        };
        if let Some((tid, lets)) = ty {
            ev.vlist(&(tid, None), l, lets)?;
        }
        ev.decode(vid, l)
    }
    pub fn decode_bytes_def_with_base(&self, def: &str, l: Bl, auth: &S<u32>) -> R<Vec<u8>> {
        let (_, d, vid) = res_mono(self, def, Ek::Def, E_A)?;
        self.dec_bytes(Some((d.type_expr, true)), vid, l, auth)
    }
    pub fn collect_expr_deps_public(&self, root: u64, out: &mut S<u32>) -> R<()> {
        cdeps(self, root, false, out)
    }
    pub fn verify_exact_ast_public(&self, id: u64, exp: &Ast, ec: &'static str) -> R<()> {
        vast(self, id, exp, ec, 0)
    }
    pub fn decode_bytes_expr_public(&self, root: u64, l: Bl, auth: &S<u32>) -> R<Vec<u8>> {
        self.dec_bytes(None, root, l, auth)
    }
    pub fn require_authorized_prelude_public(&self, nm: u32, auth: &S<u32>, ctx: &str) -> R<()> {
        req_o!(
            auth.contains(&nm),
            E_B,
            format!("unpinned `{}` in {ctx}", self.dp(nm))
        );
        Ok(())
    }
    fn fresh_dig(&self, id: u32) -> R<B3> {
        Ok(tdig_fresh(self, id, &mut Ctx::new(), 0, false)?.0)
    }
    pub fn compute_transitive_decl_digest_with_detail(
        &self,
        name: u32,
        ctx: &mut Ctx,
        depth: usize,
    ) -> R<(B3, bool)> {
        tdig_fresh(self, name, ctx, depth, true)
    }
    pub fn compute_transitive_decl_digest(&self, name: &str) -> R<B3> {
        self.fresh_dig(
            self.names
                .lookup_dotted(name)
                .ok_or_else(|| berr!(format!("absent `{name}`")))?,
        )
    }
    pub(crate) fn compute_nested_detail_digest(&self, did: u32) -> R<B3> {
        let d = self.decls.get(&did).ok_or_else(|| berr!("absent"))?;
        req_p!(matches!(d.kind, Ek::Ind | Ek::Ctor | Ek::Rec), "nested");
        let (mut lm, mut em) = (M::new(), M::new());
        let mut dh = DH::new(self, Bh::new(), &mut lm, &mut em);
        dh.full(PINNED_NESTED_DETAIL_DOMAIN, did, d, Dhm::OptB)?;
        Ok(dh.finish())
    }
    pub(crate) fn is_pinned_lean435_nested_decl(&self, did: u32) -> bool {
        const PS: [(&str, Pnk); 8] = [
            ("Lean.Syntax", Pnk::LeanSyntax),
            ("Lean.Syntax.missing", Pnk::LeanSyntaxMissing),
            ("Lean.Syntax.node", Pnk::LeanSyntaxNode),
            ("Lean.Syntax.atom", Pnk::LeanSyntaxAtom),
            ("Lean.Syntax.ident", Pnk::LeanSyntaxIdent),
            ("Lean.Syntax.rec", Pnk::LeanSyntaxRec),
            ("Lean.Syntax.rec_1", Pnk::LeanSyntaxRec1),
            ("Lean.Syntax.rec_2", Pnk::LeanSyntaxRec2),
        ];
        PS.iter()
            .find(|&&(n, _)| self.nm(did, n))
            .is_some_and(|&(_, k)| {
                self.fresh_dig(did)
                    .ok()
                    .zip(self.compute_nested_detail_digest(did).ok())
                    .is_some_and(|(m, d)| v_pnest(k, &m, &d))
            })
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
                    type_name: tn,
                    idx: _,
                    struct_expr: se,
                } => {
                    if f(tn, true)? {
                        return Ok(true);
                    }
                    st.push(se);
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
    pub struct OptionBNoStdExpectedDef { name: String, expected: Edv }
    pub struct NoStdOptionBBinding {
        theorem_name: String,
        expected_statement: Ast,
        expected_defs: Vec<Edf>,
        pinned_base_decls: M<String, B3>,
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
    use super::{check_axiom_name_and_type_pin_sound, Pce};
    use crate::recipe::sealed_record;
    use alloc::string::String;
    sealed_record! {
        pub struct VerifiedPinnedAxiom {
            ref name: String => str,
            cref digest: [u8; 32],
        }
    }
    impl VerifiedPinnedAxiom {
        pub fn verify(name: String, digest: [u8; 32], ok_n: bool, ok_p: bool) -> Result<Self, Pce> {
            check_axiom_name_and_type_pin_sound(ok_n, ok_p)?;
            Ok(Self { name, digest })
        }
    }
}
pub use axiom_witness::VerifiedPinnedAxiom;
fn chk_ax(nm: String, act: B3, ok_n: bool, ok_p: bool) -> R<Vpa> {
    match Vpa::verify(nm.clone(), act, ok_n, ok_p) {
        Ok(w) => Ok(w),
        Err(Pce::InvalidRecordEnvelope) => Err(oerr(
            E_NOSTD_OPTB_FORBIDDEN_AXIOM,
            format!("forbidden `{nm}`"),
        )),
        Err(_) => Err(berr!(format!(
            "forged axiom `{nm}` Merkle digest `{}`",
            encode_hex(&act)
        ))),
    }
}
#[derive(Clone, Debug)]
pub struct AxiomPinnedExportDag {
    dag: Dag,
    verified_axioms: Vec<String>,
    verified_axiom_witnesses: Vec<Vpa>,
}
impl_getters!(AxiomPinnedExportDag {
    cref dag: Dag,
    ref verified_axioms: [String],
    ref verified_axiom_witnesses: [Vpa],
});
impl Apd {
    pub fn parse_and_pin_axioms(raw: &[u8], max_bytes: usize) -> R<Self> {
        let (dag, mut ctx, mut mask, mut wits) =
            (Dag::parse_ndjson(raw, max_bytes)?, Ctx::new(), 0u8, vec![]);
        for &ax in &dag.axioms {
            let nm = dag.dp(ax);
            let pin = NOSTD_PINNED_PERMITTED_AXIOM_PINS
                .iter()
                .find(|&&(a, _)| dag.nm(ax, a));
            let (act, bit) = match pin {
                Some(&(_, hex)) => {
                    let (p, (a, _)) = (
                        decode_hex32_strict(hex)?,
                        tdig_fresh(&dag, ax, &mut ctx, 0, false)?,
                    );
                    (a, chk_axw(nm.as_bytes(), &a, &p).ok())
                }
                None => ([0u8; 32], None),
            };
            wits.push(chk_ax(nm, act, pin.is_some(), bit.is_some())?);
            if let Some(b) = bit {
                mask |= b;
            }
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
    pub fn into_dag(self) -> Dag {
        self.dag
    }
}
pub(crate) fn smdata<E: EV + ?Sized>(env: &E, mut id: u64) -> u64 {
    for _ in 0..64 {
        let Some(Ex::MData { inner }) = env.ex(id) else {
            break;
        };
        id = *inner;
    }
    id
}
pub(crate) fn cdeps<E: EV + ?Sized>(env: &E, root: u64, lit_t: bool, deps: &mut S<u32>) -> R<()> {
    let (mut st, mut vis) = (vec![root], S::new());
    while let Some(raw) = st.pop() {
        let id = smdata(env, raw);
        if !vis.insert(id) {
            continue;
        }
        let e = env.ex(id).ok_or_else(|| perr!(format!("expr 0x{id:x}")))?;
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
                deps.extend(env.lk(match lit {
                    Elit::NatVal(_) => "Nat",
                    Elit::StrVal(_) => "String",
                }));
            }
            _ => {}
        }
        push_ekids(e, &mut st);
    }
    Ok(())
}
fn lvl_match<E: EV + ?Sized>(env: &E, id: u64, exp: &Lvl, d: usize) -> bool {
    if d > D_MAX {
        return false;
    }
    let nd = d + 1;
    match (env.lv(id), exp) {
        (Some(El::Zero), Lvl::Zero) => true,
        (Some(El::Succ(a)), Lvl::Succ(e)) => lvl_match(env, a, e, nd),
        (Some(El::Max(a1, a2)), Lvl::Max(e1, e2)) | (Some(El::IMax(a1, a2)), Lvl::IMax(e1, e2)) => {
            lvl_match(env, a1, e1, nd) && lvl_match(env, a2, e2, nd)
        }
        (Some(El::Param(nm)), Lvl::Param(e)) => env.nm(nm, e),
        _ => false,
    }
}
pub(crate) fn vast<E: EV + ?Sized>(
    env: &E,
    id: u64,
    exp: &Ast,
    ec: &'static str,
    depth: usize,
) -> R<()> {
    req_o!(depth <= D_MAX, ec, "AST depth");
    let id = smdata(env, id);
    let act = env
        .ex(id)
        .ok_or_else(|| oerr(ec, format!("expr 0x{id:x}")))?;
    let mut kids = [None::<(u64, &Ast)>; 3];
    if let Some((k, a1, a2)) = act.bin() {
        let Some((e1, e2)) = (match (k, exp) {
            (0, Ast::App(a, b)) => Some((a.as_ref(), b.as_ref())),
            (1, Ast::Lam { ty, body }) | (2, Ast::ForallE { ty, body }) => {
                Some((ty.as_ref(), body.as_ref()))
            }
            _ => None,
        }) else {
            return Err(oerr(ec, format!("AST @{depth}")));
        };
        kids = [Some((a1, e1)), Some((a2, e2)), None];
    } else if let (Some((t, v, b)), Ast::LetE { ty, val, body }) = (act.as_let(), exp) {
        kids = [Some((t, ty)), Some((v, val)), Some((b, body))];
    } else {
        match (act, exp) {
            (Ex::BVar(a), Ast::BVar(e)) if a == e => {}
            (Ex::Sort(l), Ast::Sort(e)) if env.ln(*l, *e) => {}
            (Ex::Lit(Elit::NatVal(a)), Ast::NatVal(e)) if a == e => {}
            (Ex::Lit(Elit::StrVal(a)), Ast::StrVal(e)) if a == e => {}
            (Ex::Const { name, us: _ }, Ast::Const(e)) if env.nm(*name, e) => {}
            (Ex::Const { name, us }, Ast::ConstLevels(en, eu))
                if env.nm(*name, en)
                    && us.len() == eu.len()
                    && us.iter().zip(eu).all(|(&al, el)| lvl_match(env, al, el, 0)) => {}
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
            ) if env.nm(*type_name, tn) && idx == ei => {
                kids[0] = Some((*struct_expr, es));
            }
            _ => return Err(oerr(ec, format!("AST @{depth}"))),
        }
    }
    for (cid, ce) in kids.into_iter().flatten() {
        vast(env, cid, ce, ec, depth + 1)?;
    }
    Ok(())
}
fn res_mono<'a>(dag: &'a Dag, nm: &str, k: Ek, ec: &'static str) -> R<(u32, &'a Ed, u64)> {
    let ks = k.as_str();
    let miss = || oerr(ec, format!("missing {ks} `{nm}`"));
    let key = dag.lk(nm).ok_or_else(miss)?;
    let d = dag
        .decls
        .get(&key)
        .filter(|d| d.kind == k)
        .ok_or_else(miss)?;
    chk_dkb(
        d.kind.tag(),
        false,
        true,
        d.value_expr.is_some(),
        d.level_params.len(),
        true,
    )
    .map_err(|_| oerr(ec, format!("{ks} mono")))?;
    Ok((key, d, d.value_expr.ok_or_else(|| oerr(ec, "no val"))?))
}
fn chk_decl(dag: &Dag, d: &Ed) -> R<()> {
    let (dn, lps, ve) = (d.name, &d.level_params, d.value_expr);
    let lpc = pm(
        check_export_dag_level_param_count_and_unique(lps, D_MAX),
        "lps",
    )?;
    let (get, pin) = (
        |id| dag.decls.get(&id),
        |id| dag.is_pinned_lean435_nested_decl(id),
    );
    if let Edd::Quot { quot_kind: q } = &d.detail {
        return pm(
            check_quot_decl_header_and_arity(
                q.tag(),
                dag.nm(dn, q.expected_name()),
                lpc,
                ve.is_some(),
            ),
            "forged base carrier `Quot`",
        );
    }
    if let Some((np, all, ctors, nn)) = d.detail.as_ind() {
        req_p!(
            ve.is_none() && (nn == 0 || pin(dn)) && all.contains(&dn),
            "Ind"
        );
        for &sib in all {
            req_p!(
                get(sib).is_some_and(|sd| {
                    sd.level_params == *lps
                        && sd.detail.as_ind().is_some_and(|(snp, sall, _, sn)| {
                            (snp, sall, sn) == (np, all, nn) && (sn == 0 || pin(sib))
                        })
                }),
                "Ind sib"
            );
        }
        for (ci, &cn) in ctors.iter().enumerate() {
            req_p!(
                get(cn).is_some_and(|cd| {
                    cd.level_params == *lps
                        && cd
                            .detail
                            .as_ctor()
                            .is_some_and(|(i, cidx, cnp, _)| (i, cidx, cnp) == (dn, ci as u64, np))
                }),
                "Ind ctor"
            );
        }
    } else if let Some((induct, cidx, np, _)) = d.detail.as_ctor() {
        req_p!(
            ve.is_none()
                && get(induct).is_some_and(|id| {
                    *lps == id.level_params
                        && id.detail.as_ind().is_some_and(|(inp, _, ic, _)| {
                            np == inp
                                && usize::try_from(cidx).ok().and_then(|i| ic.get(i)) == Some(&dn)
                        })
                }),
            "Ctor"
        );
    } else if let Some((all, np, rules)) = d.detail.as_rec() {
        let &first = po(all.first(), "rec all")?;
        req_p!(
            ve.is_none()
                && get(first)
                    .and_then(|fi| fi.detail.as_ind())
                    .is_some_and(|(inp, iall, _, n)| {
                        (np, iall) == (inp, all) && (n == 0 || (pin(dn) && pin(first)))
                    }),
            "rec meta"
        );
        for r in rules {
            req_p!(
                get(r.ctor)
                    .and_then(|cd| cd.detail.as_ctor())
                    .is_some_and(|(_, _, _, nf)| r.nfields == nf),
                "rec rule"
            );
        }
    }
    Ok(())
}
pub fn audit_option_b_export_nostd(raw: &[u8], b: &Bd) -> R<(Dag, Ar)> {
    let pinned = Apd::parse_and_pin_axioms(raw, b.max_export_bytes)?;
    let (axioms, dag) = (pinned.verified_axioms().to_vec(), pinned.into_dag());
    let format_version = po(dag.format_version(), "meta.ver")?.to_string();
    let (mut ctx, mut lm, mut em, mut verified_base_decls) =
        (Ctx::new(), M::new(), M::new(), 0usize);
    let mut tdig = |id| tdig_env(&dag, id, &mut ctx, &mut lm, &mut em, 0, false).map(|r| r.0);
    for &ax in &dag.axioms {
        let nm = dag.dp(ax);
        if let Some(exp) = b.pinned_base_decls.get(&nm) {
            let act = tdig(ax)?;
            let _ = chk_ax(
                nm.clone(),
                act,
                NOSTD_PERMITTED_AXIOMS.contains(&nm.as_str()),
                chk_axw(nm.as_bytes(), &act, exp).is_ok(),
            )?;
        }
    }
    for (dn, exp) in &b.pinned_base_decls {
        let key = dag
            .names
            .lookup_dotted(dn)
            .filter(|k| dag.decls.contains_key(k))
            .ok_or_else(|| berr!(format!("base `{dn}` absent")))?;
        ensure!(tdig(key)? == *exp, berr!(format!("base `{dn}` mismatch")));
        verified_base_decls += 1;
    }
    let auth = ctx.authorized;
    for (&did, decl) in &dag.decls {
        ensure!(
            !(b.protected_namespaces
                .iter()
                .any(|p| dag.names.in_protected_namespace(did, p))
                && !auth.contains(&did)),
            berr!(format!("unpinned `{}`", dag.dp(did)))
        );
        chk_decl(&dag, decl)?;
    }
    let res = |n: &str, k, c| res_mono(&dag, n, k, c);
    let (_, thm, _) = res(&b.theorem_name, Ek::Thm, E_NOSTD_OPTB_THEOREM_MISSING)?;
    vast(
        &dag,
        thm.type_expr,
        &b.expected_statement,
        E_NOSTD_OPTB_STMT_MISMATCH,
        0,
    )?;
    let (theorem_type_blake3, mut vb, mut evs) = (
        dag.expr_merkle_digest(thm.type_expr)?,
        S::new(),
        Vec::with_capacity(b.expected_defs.len()),
    );
    for Edf { name, expected } in &b.expected_defs {
        let key = match expected {
            Edv::ExactDefValueAst(ast) => {
                let (k, _, v) = res(name, Ek::Def, E_D)?;
                vast(&dag, v, ast, E_D, 0)?;
                evs.push(v);
                k
            }
            Edv::ByteListMatchingBlake3 {
                layout,
                expected_blake3: eb,
                expected_len: el,
            } => {
                let (k, d, v) = res(name, Ek::Def, E_A)?;
                let dec = dag.dec_bytes(Some((d.type_expr, false)), v, *layout, &auth)?;
                req_a!(
                    dec.len() == *el && blake3_bytes(&dec) == *eb,
                    format!("artifact `{name}`")
                );
                k
            }
        };
        vb.insert(key);
    }
    for eid in core::iter::once(thm.type_expr).chain(evs) {
        let mut deps = S::new();
        cdeps(&dag, eid, false, &mut deps)?;
        for dep in deps {
            req_o!(
                auth.contains(&dep) || vb.contains(&dep),
                E_NOSTD_OPTB_UNBOUND_CONST,
                format!("unbound `{}`", dag.dp(dep))
            );
        }
    }
    let (export_blake3, decl_count, top_level_decl_count) =
        (dag.raw_blake3, dag.decls.len(), dag.top_level_decl_count);
    Ok((
        dag,
        Ar {
            export_blake3,
            format_version,
            theorem_name: b.theorem_name.clone(),
            theorem_type_blake3,
            decl_count,
            top_level_decl_count,
            axioms,
            verified_base_decls,
            value_bound_defs: vb.len(),
        },
    ))
}
