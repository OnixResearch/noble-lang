#![forbid(unsafe_code)]
use crate::{
    pqc_lms::encode_hex,
    recipe::{blake3_slices as b3s, *},
};
use alloc::{borrow::Cow, boxed::Box, format, rc::Rc};
pub(crate) mod t {
    pub(crate) use super::{der_c, der_eq, im, pub_codes};
    pub use super::{
        ExportDag as Dag, ExportDecl as Ed, ExportDeclDetail as DD, ExportDeclKind as Ek,
        ExportExpr as Ex, ExportLevel as El, ExportLit as Elit, ExportRecRule as Rr,
        QuotKind as Qk, ReducibilityHint as Rh,
    };
    pub use alloc::{
        collections::{BTreeMap as M, BTreeSet as S},
        string::{String, ToString},
        vec,
        vec::Vec,
    };
    pub type O<T> = Option<T>;
    pub type V<T> = Vec<T>;
    pub type U = usize;
    pub type B = bool;
    pub type S3 = S<u32>;
    pub type V3 = V<u32>;
    pub type B3 = [u8; 32];
}
use core::cmp::Ordering as Ord;
use noble_pcc_elf_core::{
    dag_scc_core::*,
    lean_kernel_ind_core::{
        check_quot_decl_header_and_arity, verify_pinned_nested_decl_digests as v_pnest,
        PinnedNestedDeclKind as Pnk,
    },
    option_b_ndjson_core::*,
    tcb_parsers::{
        export_dag_parse_core::{
            check_export_dag_axiom_whitelist_complete as chk_axw,
            check_export_dag_decl_kind_and_binding as chk_dkb, ExportDagParseCoreError as Pce, *,
        },
        strict_json_core::*,
    },
};
use t::*;
pub_strs!(
    OPTB_BASE_DECL_DIGEST_DOMAIN = "noble-pcc-optb-base-decl/v1",
    PINNED_NESTED_DETAIL_DOMAIN = "noble-lean435-nested-detail/v1",
);
pub const NOSTD_PERMITTED_AXIOMS: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];
crate::npkg_core::pub_consts! {
    U:
        MAX_NOSTD_JSON_DEPTH = 64,
        MAX_NOSTD_EXPR_DEPTH = 2048,
        MAX_NOSTD_NDJSON_LINE_BYTES = 16 * 1024 * 1024,
        MAX_NOSTD_DECODED_ARTIFACT_BYTES = 1024 * 1024;
}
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
macro_rules! pub_codes {
    ($($c:ident $(=> $a:ident)?),* $(,)?) => {
        $(pub const $c: &str = stringify!($c); $(const $a: &str = $c;)?)*
    };
}
macro_rules! der_eq {
    ($($i:item)*) => { $(#[derive(Clone, Debug, PartialEq, Eq)] $i)* };
}
macro_rules! der_c {
    ($($i:item)*) => { $(#[derive(Clone, Copy, Debug, PartialEq, Eq)] $i)* };
}
macro_rules! im {
    ($s:ident; $($p:vis $f:ident ($($a:ident : $t:ty),*) $(-> $r:ty)? => $b:expr);+ $(;)?) => {
        $($p fn $f(&self $(, $a: $t)*) $(-> $r)? { let $s = self; $b })+
    };
    (mut $s:ident; $($p:vis $f:ident ($($a:ident : $t:ty),*) $(-> $r:ty)? => $b:expr);+ $(;)?) => {
        $($p fn $f(&mut self $(, $a: $t)*) $(-> $r)? { let $s = self; $b })+
    };
    (val $s:ident; $($p:vis $f:ident ($($a:ident : $t:ty),*) $(-> $r:ty)? => $b:expr);+ $(;)?) => {
        $($p fn $f(self $(, $a: $t)*) $(-> $r)? { let $s = self; $b })+
    };
}
macro_rules! decl_types {
    ($rr:ident, $d:ident, $det:ident, $e:ty) => {
        pub_structs! {
            #[derive(Copy)]
            pub struct $rr { ctor: u32, nfields: u64, rhs: $e }
            pub struct $d {
                name: u32,
                kind: Ek,
                level_params: V3,
                type_expr: $e,
                value_expr: O<$e>,
                detail: $det,
            }
        }
        der_eq! {
            pub enum $det {
                Axiom,
                Def { hints: Rh },
                Thm,
                Opaque,
                Quot { quot_kind: Qk },
                Ind {
                    num_params: u64,
                    num_indices: u64,
                    all: V3,
                    ctors: V3,
                    is_rec: B,
                    is_reflexive: B,
                    num_nested: u64,
                },
                Ctor { induct: u32, cidx: u64, num_params: u64, num_fields: u64 },
                Rec {
                    all: V3,
                    num_params: u64,
                    num_indices: u64,
                    num_motives: u64,
                    num_minors: u64,
                    rules: V<$rr>,
                    k: B,
                },
            }
        }
    };
}
pub(crate) use {decl_types, der_c, der_eq, im, pub_codes};
pub_codes!(
    E_NOSTD_OPTB_PARSE_INVALID => E_P,
    E_NOSTD_OPTB_INVALID_NAT_LIT => E_N,
    E_NOSTD_OPTB_FORBIDDEN_AXIOM => E_F,
    E_NOSTD_OPTB_THEOREM_MISSING => E_T,
    E_NOSTD_OPTB_STMT_MISMATCH => E_S,
    E_NOSTD_OPTB_UNBOUND_CONST => E_U,
    E_NOSTD_OPTB_BASE_DIGEST_MISMATCH => E_B,
    E_NOSTD_OPTB_DEF_VALUE_MISMATCH => E_D,
    E_NOSTD_OPTB_ARTIFACT_HASH_MISMATCH => E_A,
);
define_coded_error!(OptionBNoStdError, fn oerr);
use {
    blake3::Hasher as Bh, AxiomPinnedExportDag as Apd, BinderInfo as Bi, ByteListLayout as Bl,
    ExportDeclDigestCtx as Ctx, ExportNameArena as Na, NdjsonCursor as Cur,
    OptionBNoStdAuditReport as Ar, OptionBNoStdError as OE, OptionBNoStdExpectedDef as Edf,
    OptionBNoStdExpectedDefValue as Edv, OptionBNoStdExprAst as Ast, OptionBNoStdLevelAst as Lvl,
    VerifiedPinnedAxiom as Vpa,
};
type R<T = ()> = Result<T, OE>;
type V6 = V<u64>;
type DMap = M<u64, B3>;
type Rb = O<Rc<Bee>>;
type Seg<'a> = (u8, &'a str, u64);
const LVL_DOM: &[u8] = b"noble-pcc-optb-level/v1\0";
const EXPR_DOM: &[u8] = b"noble-pcc-optb-expr/v2\0";
const D_MAX: U = MAX_NOSTD_EXPR_DEPTH;
const J_MAX: U = MAX_NOSTD_JSON_DEPTH;
const L_MAX: U = MAX_NOSTD_NDJSON_LINE_BYTES;
fn pe(m: impl Into<String>) -> OE {
    oerr(E_P, m)
}
fn ea<T>() -> R<T> {
    Err(OE::ke(E_A))
}
fn fin(h: Bh) -> B3 {
    *h.finalize().as_bytes()
}
pub(crate) fn ax_mask(m: u8) -> V<String> {
    NOSTD_PERMITTED_AXIOMS
        .iter()
        .enumerate()
        .filter(|&(i, _)| (m & (1u8 << i)) != 0)
        .map(|(_, &a)| a.into())
        .collect()
}
macro_rules! co {
    ($c:expr, $d:expr, $f:expr) => {
        $c.parse_object($d, $f)
    };
}
macro_rules! ca {
    ($c:expr, $d:expr, $f:expr) => {
        $c.parse_array($d, $f)
    };
}
fn p<T, I: ToEk<T>>(v: I) -> R<T> {
    v.ek(E_P)
}
fn pos(ks: &[&str], k: &str) -> O<U> {
    ks.iter().position(|&x| x == k)
}
pub fn is_canonical_decimal_nat(s: &str) -> B {
    is_canonical_nat_val_bytes(s.as_bytes())
}
pub fn decode_hex32_strict(hex: &str) -> R<B3> {
    p(decode_hex32_nostd(hex.as_bytes()))
}
pub(crate) fn push_ekids(expr: &Ex, st: &mut V6) {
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
pub struct NdjsonCursor<'a>(&'a str, &'a [u8], U, U);
macro_rules! cur_plain {
    ($($m:ident ($v:ty) => $w:ident),+) => {
        $(pub fn $m<F: FnMut(&mut Self, $v) -> R>(&mut self, d: U, f: F) -> R<U> {
            self.$w(d, &|e| e, f)
        })+
    };
}
impl<'a> Cur<'a> {
    pub fn new(src: &'a str, ln: U) -> Self {
        Self(src, src.as_bytes(), 0, ln)
    }
    im! {
        c;
        pub line_no() -> U => c.3;
        pub err(m: &str) -> OE => pe(format!("L{}:{}: {m}", c.3, c.2));
        e() -> OE => c.err("");
        pub peek() -> O<u8> => c.1.get(c.2).copied();
    }
    fn r<T, X>(&self, v: Result<T, X>) -> R<T> {
        v.map_err(|_| self.e())
    }
    im! {
        mut c;
        u() -> R<u64> => c.parse_u64();
        sc() -> R<Cow<'a, str>> => c.parse_string_cow();
        pub skip_ws() => { c.2 = skip_json_ws(c.1, c.2); };
        pub expect_eof() -> R => { c.r(check_ndjson_record_eof(c.1, c.2))?; c.2 = c.1.len(); Ok(()) };
        pub expect_byte(exp: u8) -> R => { c.skip_ws(); ensure!(c.peek() == Some(exp), c.e()); c.2 += 1; Ok(()) };
        skip_d() -> R => { let s = c.2; while c.peek().is_some_and(|b| b.is_ascii_digit()) { c.2 += 1; } ensure!(c.2 > s, c.e()); Ok(()) };
        eat(lit: &[u8]) -> B => { let ok = c.1.get(c.2..c.2.saturating_add(lit.len())) == Some(lit); if ok { c.2 += lit.len(); } ok };
        pub parse_bool() -> R<B> => {
            c.skip_ws();
            if c.eat(b"true") { Ok(true) } else if c.eat(b"false") { Ok(false) } else { Err(c.e()) }
        };
        pub parse_null() -> R => { c.skip_ws(); ensure!(c.eat(b"null"), c.e()); Ok(()) };
        pub parse_u64() -> R<u64> => {
            let tok = c.parse_int_raw_token();
            let tok = c.r(tok)?;
            ensure!(!matches!(c.peek(), Some(b'.' | b'e' | b'E')), c.e());
            c.r(parse_strict_u64_decimal(tok.as_bytes()))
        };
        pub parse_int_raw_token() -> Result<&'a str, StrictJsonCoreError> => {
            c.skip_ws();
            let s = c.2;
            let (e, _) = scan_json_int_token(c.1, s)?;
            c.2 = e;
            Ok(&c.0[s..e])
        };
        pub parse_u64_pair(d: U) -> R<(u64, u64)> => {
            let mut p = [0u64; 2];
            ensure!(ca!(c, d, |c, i| { ensure!(i < 2, c.e()); p[i] = c.u()?; Ok(()) })? == 2, c.e());
            Ok((p[0], p[1]))
        };
        pub parse_u64_vec(d: U) -> R<V6> => { let mut o = vec![]; ca!(c, d, |c, _| { o.push(c.u()?); Ok(()) })?; Ok(o) };
        pub skip_value(d: U) -> R => {
            ensure!(d <= J_MAX, c.e());
            c.skip_ws();
            match c.peek() {
                Some(b'{') => co!(c, d + 1, |x, _| x.skip_value(d + 1)).map(|_| ()),
                Some(b'[') => ca!(c, d + 1, |x, _| x.skip_value(d + 1)).map(|_| ()),
                Some(b'"') => c.sc().map(|_| ()),
                Some(b't' | b'f') => c.parse_bool().map(|_| ()),
                Some(b'n') => c.parse_null(),
                Some(b'-' | b'0'..=b'9') => {
                    let r = c.parse_int_raw_token();
                    c.r(r)?;
                    if c.eat(b".") { c.skip_d()?; }
                    if c.eat(b"e") || c.eat(b"E") { let _ = c.eat(b"+") || c.eat(b"-"); c.skip_d()?; }
                    Ok(())
                }
                _ => Err(c.e()),
            }
        };
    }
    pub fn parse_string_cow(&mut self) -> R<Cow<'a, str>> {
        let c = self;
        c.skip_ws();
        let nx = c.r(scan_json_string_literal_bounded(c.1, c.2, L_MAX))?;
        let raw = &c.0[c.2 + 1..nx - 1];
        c.2 = nx;
        if !raw.as_bytes().contains(&b'\\') {
            return Ok(Cow::Borrowed(raw));
        }
        let (rb, mut i, mut out) = (raw.as_bytes(), 0, String::with_capacity(raw.len()));
        while i < rb.len() {
            let ch = if rb[i] == b'\\' {
                let b = rb[i + 1];
                i += 2;
                if let Some(j) = b"\"\\/bfnrt".iter().position(|&k| k == b) {
                    b"\"\\/\x08\x0c\n\r\t"[j] as char
                } else {
                    ensure!(b == b'u', c.e());
                    let u = p(parse_hex4_at(rb, i))?;
                    i += 4;
                    let cp = if (0xD800..=0xDBFF).contains(&u) {
                        ck!(rb.get(i..i + 2) == Some(b"\\u"), E_P);
                        let lo = p(parse_hex4_at(rb, i + 2))?;
                        i += 6;
                        ck!((0xDC00..=0xDFFF).contains(&lo), E_P);
                        0x10000 + (((u as u32 - 0xD800) << 10) | (lo as u32 - 0xDC00))
                    } else {
                        ck!(!(0xDC00..=0xDFFF).contains(&u), E_P);
                        u as u32
                    };
                    p(char::from_u32(cp))?
                }
            } else {
                let ch = p(raw[i..].chars().next())?;
                i += ch.len_utf8();
                ch
            };
            out.push(ch);
        }
        Ok(Cow::Owned(out))
    }
    fn delim<E, F: FnMut(&mut Self, U) -> Result<(), E>>(
        &mut self,
        d: U,
        op: u8,
        cl: u8,
        m: &impl Fn(OE) -> E,
        mut f: F,
    ) -> Result<U, E> {
        let c = self;
        ensure!(
            !(check_export_json_depth(d).is_err() && d > J_MAX),
            m(c.e())
        );
        c.expect_byte(op).map_err(m)?;
        c.skip_ws();
        if c.peek() == Some(cl) {
            c.2 += 1;
            return Ok(0);
        }
        for i in 0.. {
            f(c, i)?;
            c.skip_ws();
            match c.peek() {
                Some(b',') => {
                    c.2 += 1;
                    c.skip_ws();
                }
                Some(b) if b == cl => {
                    c.2 += 1;
                    return Ok(i + 1);
                }
                _ => return Err(m(c.e())),
            }
        }
        unreachable!()
    }
    pub fn parse_object_with<E, F: FnMut(&mut Self, &str) -> Result<(), E>, M: Fn(OE) -> E>(
        &mut self,
        d: U,
        m: &M,
        mut f: F,
    ) -> Result<U, E> {
        let mut seen: V<B3> = vec![];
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
    pub fn parse_array_with<E, F: FnMut(&mut Self, U) -> Result<(), E>, M: Fn(OE) -> E>(
        &mut self,
        d: U,
        m: &M,
        f: F,
    ) -> Result<U, E> {
        self.delim(d, b'[', b']', m, f)
    }
    cur_plain!(parse_object(&str) => parse_object_with, parse_array(U) => parse_array_with);
}
const SS: u8 = 1;
const SN: u8 = 2;
pub(crate) fn seg_cmp(a: &[Seg<'_>], b: &[Seg<'_>]) -> Ord {
    a.iter()
        .zip(b)
        .find_map(|(&(ka, sa, na), &(kb, sb, nb))| {
            let o = ka
                .cmp(&kb)
                .then_with(|| if ka == SS { sa.cmp(sb) } else { na.cmp(&nb) });
            (o != Ord::Equal).then_some(o)
        })
        .unwrap_or_else(|| a.len().cmp(&b.len()))
}
pub(crate) fn seg_hash(segs: &[Seg<'_>], h: &mut Bh) {
    hash_u64(h, segs.len() as u64);
    for &(k, s, v) in segs {
        h.update(&[k]);
        if k == SS {
            hash_len_str(h, s);
        } else {
            hash_u64(h, v);
        }
    }
}
pub(crate) fn seg_fmt<'a>(segs: impl IntoIterator<Item = Seg<'a>>) -> String {
    let mut out = String::new();
    for (i, (k, s, v)) in segs.into_iter().enumerate() {
        if i > 0 {
            out.push('.');
        }
        if k == SS {
            out.push_str(s);
        } else {
            out.push('#');
            out.push_str(&v.to_string());
        }
    }
    out
}
#[derive(Clone, Debug)]
pub struct ExportNameArena {
    es: V<(u32, O<String>, u64)>,
    mp: M<(u32, O<String>, u64), u32>,
    ds: V3,
    sp: M<u64, u32>,
}
impl Na {
    im! {
        a;
        pub get_by_export_id(id: u64) -> O<u32> => U::try_from(id).ok().and_then(|i| a.ds.get(i).copied()).or_else(|| a.sp.get(&id).copied());
        pub lookup_dotted(d: &str) -> O<u32> => if d.is_empty() {
            Some(0)
        } else {
            d.split('.').try_fold(0, |c, seg| a.mp.get(&(c, Some(seg.into()), 0)).copied())
        };
        pub matches_dotted_str(c: u32, exp: &str) -> B => if exp.is_empty() {
            c == 0
        } else {
            exp.rsplit('.').try_fold(c, |c, seg| {
                (c != 0).then(|| &a.es[c as U]).filter(|e| e.1.as_deref() == Some(seg)).map(|e| e.0)
            }) == Some(0)
        };
        pub in_protected_namespace(c: u32, pre: &str) -> B => {
            let t = pre.trim_end_matches('.');
            let (ch, mut ps) = (a.chain(c), t.split('.'));
            !t.is_empty() && ch.iter().zip(&mut ps).all(|(&id, s)| a.es[id as U].1.as_deref() == Some(s)) && ps.next().is_none()
        };
        chain(c: u32) -> V3 => {
            let (mut c, mut b) = (c, vec![]);
            while c != 0 { b.push(c); c = a.es[c as U].0; }
            b.reverse();
            b
        };
        segs(c: u32) -> V<Seg<'_>> => a.chain(c).into_iter().map(|id| match &a.es[id as U] {
            (_, Some(s), _) => (SS, s.as_str(), 0),
            (_, None, n) => (SN, "", *n),
        }).collect();
        pub cmp_names(x: u32, y: u32) -> Ord => if x == y { Ord::Equal } else { seg_cmp(&a.segs(x), &a.segs(y)) };
        pub hash_into(c: u32, h: &mut Bh) => seg_hash(&a.segs(c), h);
        pub display(c: u32) -> String => seg_fmt(a.segs(c));
    }
    fn intern(&mut self, k: (u32, O<String>, u64)) -> R<u32> {
        if let Some(&id) = self.mp.get(&k) {
            return Ok(id);
        }
        let id = p(u32::try_from(self.es.len()))?;
        self.es.push(k.clone());
        self.mp.insert(k, id);
        Ok(id)
    }
}
#[derive(Clone, Copy, Debug)]
struct Lr(El, B3, u32);
der_c! {
    pub enum ExportLevel { Zero, Succ(u64), Max(u64, u64), IMax(u64, u64), Param(u32) }
    pub enum BinderInfo { Default, Implicit, StrictImplicit, InstImplicit }
    #[repr(u8)]
    pub enum ExportDeclKind { Axiom, Def, Thm, Opaque, Quot, Ind, Ctor, Rec }
    pub enum ReducibilityHint { Opaque, Abbrev, Regular(u32) }
    #[repr(u8)]
    pub enum QuotKind { Type, Ctor, Lift, Ind }
    pub enum ByteListLayout { FlatU8, ChunkedListU8 }
}
decl_types!(ExportRecRule, ExportDecl, ExportDeclDetail, u64);
der_eq! {
    pub enum ExportLit { NatVal(String), StrVal(String) }
    pub enum ExportExpr {
        BVar(u64),
        Sort(u64),
        Const { name: u32, us: V6 },
        App { fn_expr: u64, arg_expr: u64 },
        Lam { binder_name: u32, binder_info: Bi, ty: u64, body: u64 },
        ForallE { binder_name: u32, binder_info: Bi, ty: u64, body: u64 },
        LetE { decl_name: u32, ty: u64, val: u64, body: u64, nondep: B },
        Lit(Elit),
        Proj { type_name: u32, idx: u64, struct_expr: u64 },
        MData { inner: u64 },
    }
    pub enum OptionBNoStdLevelAst {
        Zero,
        Succ(Box<Self>),
        Max(Box<Self>, Box<Self>),
        IMax(Box<Self>, Box<Self>),
        Param(String),
    }
    pub enum OptionBNoStdExprAst {
        BVar(u64),
        Sort(u64),
        Const(String),
        ConstLevels(String, V<Lvl>),
        App(Box<Self>, Box<Self>),
        Lam { ty: Box<Self>, body: Box<Self> },
        ForallE { ty: Box<Self>, body: Box<Self> },
        LetE { ty: Box<Self>, val: Box<Self>, body: Box<Self> },
        Proj { type_name: String, idx: u64, struct_expr: Box<Self> },
        NatVal(String),
        StrVal(String),
    }
    pub enum OptionBNoStdExpectedDefValue {
        ExactDefValueAst(Ast),
        ByteListMatchingBlake3 { layout: Bl, expected_blake3: B3, expected_len: U },
    }
}
impl Bi {
    fn parse_opt(s: &str) -> O<Self> {
        match s {
            "default" => Some(Self::Default),
            "implicit" => Some(Self::Implicit),
            "strictImplicit" => Some(Self::StrictImplicit),
            "instImplicit" => Some(Self::InstImplicit),
            _ => None,
        }
    }
}
impl Ex {
    im! {
        e;
        pub(crate) bin() -> O<(u8, u64, u64)> => match *e {
            Self::App { fn_expr: a, arg_expr: b } => Some((0, a, b)),
            Self::Lam { binder_name: _, binder_info: _, ty: a, body: b } => Some((1, a, b)),
            Self::ForallE { binder_name: _, binder_info: _, ty: a, body: b } => Some((2, a, b)),
            _ => None,
        };
        pub(crate) as_let() -> O<(u64, u64, u64)> => match *e {
            Self::LetE { decl_name: _, ty, val, body, nondep: _ } => Some((ty, val, body)),
            _ => None,
        };
    }
}
#[derive(Clone, Debug)]
struct Er(Ex, B3);
impl_str_enum!(ExportDeclKind, as_str {
    Axiom => "axiom", Def => "def", Thm => "thm", Opaque => "opaque",
    Quot => "quot", Ind => "ind", Ctor => "ctor", Rec => "rec",
});
impl Ek {
    cim!(val s; pub(crate) tag() -> u8 => s as u8);
}
impl_str_enum!(QuotKind, expected_name {
    Type => "Quot", Ctor => "Quot.mk", Lift => "Quot.lift", Ind => "Quot.ind",
});
impl_str_enum!(QuotKind, tag_str, parse_opt parse_opt {
    Type => "type", Ctor => "ctor", Lift => "lift", Ind => "ind",
});
impl Qk {
    cim!(val s; pub(crate) tag() -> u8 => s as u8);
}
impl DD {
    im! {
        d;
        pub(crate) as_ind() -> O<(u64, &[u32], &[u32], u64)> => match d {
            Self::Ind { num_params: p, num_indices: _, all, ctors, is_rec: _, is_reflexive: _, num_nested: n } => Some((*p, all, ctors, *n)),
            _ => None,
        };
        pub(crate) as_ctor() -> O<(u32, u64, u64, u64)> => match *d {
            Self::Ctor { induct: i, cidx: c, num_params: p, num_fields: f } => Some((i, c, p, f)),
            _ => None,
        };
        pub(crate) as_rec() -> O<(&[u32], u64, &[Rr])> => match d {
            Self::Rec { all, num_params: p, num_indices: _, num_motives: _, num_minors: _, rules, k: _ } => Some((all, *p, rules)),
            _ => None,
        };
    }
}
#[derive(Clone, Debug)]
pub struct ExportDag {
    names: Na,
    lv: M<u64, Lr>,
    ex: M<u64, Er>,
    decls: M<u32, Ed>,
    ord: V3,
    sibs: M<u32, V3>,
    axioms: S3,
    fver: O<String>,
    top: U,
    rb: B3,
}
fn res_n(ns: &Na, id: u64) -> R<u32> {
    p(ns.get_by_export_id(id))
}
fn rn(ns: &Na, v: O<u64>) -> R<u32> {
    res_n(ns, p(v)?)
}
fn lk_lvl(lv: &M<u64, Lr>, nid: u64, rid: u64) -> R<Lr> {
    let x = lv.get(&rid).copied();
    p(check_export_dag_node_acyclic_ref(nid, rid, x.is_some()))?;
    p(x)
}
fn ins_decl(ds: &mut M<u32, Ed>, ord: &mut V3, ns: &Na, nm: u32, d: Ed) -> R {
    ensure!(
        ds.insert(nm, d).is_none(),
        pe(format!("duplicate declaration `{}`", ns.display(nm)))
    );
    ord.push(nm);
    Ok(())
}
fn req_u64s<const N: U>(cur: &mut Cur<'_>, d: U, ks: [&str; N]) -> R<[u64; N]> {
    let mut vs = [None; N];
    co!(cur, d, |c, k| match pos(&ks, k) {
        Some(i) => {
            vs[i] = Some(c.u()?);
            Ok(())
        }
        None => c.skip_value(d + 1),
    })?;
    let mut o = [0; N];
    for i in 0..N {
        o[i] = p(vs[i])?;
    }
    Ok(o)
}
fn req_u64_and<T>(
    cur: &mut Cur<'_>,
    d: U,
    k1: &str,
    k2: &str,
    mut f: impl FnMut(&mut Cur<'_>) -> R<T>,
) -> R<(u64, T)> {
    let (mut a, mut b) = (None, None);
    co!(cur, d, |c, k| {
        if k == k1 {
            a = Some(c.u()?);
        } else if k == k2 {
            b = Some(f(c)?);
        } else {
            return c.skip_value(d + 1);
        }
        Ok(())
    })?;
    Ok((p(a)?, p(b)?))
}
#[derive(Default)]
struct DeclF {
    b: [B; 4],
    ok: B,
    o: [O<u64>; 4],
    n: [u64; 7],
    v: [O<V6>; 3],
    h: O<Rh>,
    q: O<Qk>,
    rs: V<Rr>,
}
impl DeclF {
    fn field(&mut self, c: &mut Cur<'_>, k: &str, ns: &Na, d: U) -> R {
        if let Some(i) = pos(&["name", "type", "value", "induct"], k) {
            self.o[i] = Some(c.u()?);
        } else if let Some(i) = pos(
            &[
                "numParams",
                "numIndices",
                "numFields",
                "numMotives",
                "numMinors",
                "numNested",
                "cidx",
            ],
            k,
        ) {
            self.n[i] = c.u()?;
        } else if let Some(i) = pos(&["isUnsafe", "isRec", "isReflexive", "k"], k) {
            self.b[i] = c.parse_bool()?;
        } else if let Some(i) = pos(&["levelParams", "all", "ctors"], k) {
            self.v[i] = Some(c.parse_u64_vec(d + 1)?);
        } else {
            match k {
                "safety" => self.ok = c.sc()?.as_ref() == "safe",
                "hints" => {
                    c.skip_ws();
                    self.h = Some(match c.peek() {
                        Some(b'"') => match c.sc()?.as_ref() {
                            "abbrev" => Rh::Abbrev,
                            "opaque" => Rh::Opaque,
                            _ => return Err(c.e()),
                        },
                        Some(b'{') => {
                            Rh::Regular(p(u32::try_from(req_u64s(c, d + 1, ["regular"])?[0]))?)
                        }
                        _ => return Err(c.e()),
                    });
                }
                "kind" => self.q = Some(p(Qk::parse_opt(&c.sc()?))?),
                "rules" => {
                    c.parse_array(d + 1, |c, _| {
                        let [r1, nfields, rhs] = req_u64s(c, d + 2, ["ctor", "nfields", "rhs"])?;
                        self.rs.push(Rr {
                            ctor: res_n(ns, r1)?,
                            nfields,
                            rhs,
                        });
                        Ok(())
                    })?;
                }
                _ => c.skip_value(d + 1)?,
            }
        }
        Ok(())
    }
    fn finish(self, kind: Ek, ns: &Na, hv: B) -> R<(u32, Ed)> {
        use {Ek::*, DD as D};
        let Self {
            b,
            ok,
            o,
            n: [num_params, num_indices, num_fields, num_motives, num_minors, num_nested, cidx],
            v: [lp, all, cs],
            h,
            q,
            rs,
        } = self;
        let (lps, value_expr) = (p(lp)?, hv.then_some(o[2]).flatten());
        chk_dkb(kind.tag(), b[0], ok, value_expr.is_some(), lps.len(), false)
            .map_err(|_| pe("unsafe safety"))?;
        let rns = |vs: O<V6>| {
            vs.unwrap_or_default()
                .iter()
                .map(|&id| res_n(ns, id))
                .collect::<R<V3>>()
        };
        let (name, type_expr, level_params) = (rn(ns, o[0])?, p(o[1])?, rns(Some(lps))?);
        let detail = match kind {
            Axiom => D::Axiom,
            Def => D::Def {
                hints: h.unwrap_or(Rh::Regular(0)),
            },
            Thm => D::Thm,
            Opaque => D::Opaque,
            Quot => D::Quot { quot_kind: p(q)? },
            Ind => D::Ind {
                num_params,
                num_indices,
                all: rns(all)?,
                ctors: rns(cs)?,
                is_rec: b[1],
                is_reflexive: b[2],
                num_nested,
            },
            Ctor => D::Ctor {
                induct: rn(ns, o[3])?,
                cidx,
                num_params,
                num_fields,
            },
            Rec => D::Rec {
                all: rns(all)?,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules: rs,
                k: b[3],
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
    fn parse(cur: &mut Cur<'_>, kind: Ek, ns: &Na, hv: B, d: U) -> R<(u32, Ed)> {
        let mut f = Self::default();
        co!(cur, d, |c, k| f.field(c, k, ns, d))?;
        f.finish(kind, ns, hv)
    }
}
#[derive(Default)]
pub struct ExportDeclDigestCtx {
    pub visiting: S3,
    pub decl_memo: M<u32, B3>,
    pub authorized: S3,
}
impl Ctx {
    pub fn new() -> Self {
        Self::default()
    }
}
#[derive(Clone)]
pub(crate) struct Bee(u64, Rb, Rb);
pub(crate) type Bet = (u64, Rb);
pub(crate) fn val_ind_blk(ds: &M<u32, Ed>, bt: &[u32], bm: &[u32]) -> Result<(), String> {
    use IndBlockMemberKind::*;
    let (mut descs, mut pool) = (V::with_capacity(bm.len()), vec![]);
    for &name in bm {
        let md = ds.get(&name).ok_or("ind")?;
        let (kind, induct, all, listed_in_parent_ctors) =
            if let Some((_, a, _, _)) = md.detail.as_ind() {
                (Ind, name, a, false)
            } else if let Some((a, _, _)) = md.detail.as_rec() {
                (Rec, 0, a, false)
            } else if let Some((ind, _, _, _)) = md.detail.as_ctor() {
                let ok = ds
                    .get(&ind)
                    .and_then(|pd| pd.detail.as_ind())
                    .is_some_and(|(_, _, cs, _)| cs.contains(&name));
                (Ctor, ind, &[][..], ok)
            } else {
                (NonInductive, 0, &[][..], false)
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
    validate_ind_block_membership(bt, &descs, &pool).map_err(|e| format!("{e:?}"))
}
#[derive(Clone, Copy)]
pub(crate) enum Dhm {
    OptB,
    Nld1Closure,
    MeaningClosure,
}
pub(crate) trait EV {
    fn lv(&self, id: u64) -> O<El>;
    fn ex(&self, id: u64) -> O<&Ex>;
    fn dc(&self, name: u32) -> O<&Ed>;
    fn sb(&self, name: u32) -> O<&[u32]>;
    fn nm(&self, name: u32, expected: &str) -> B;
    fn lk(&self, dotted: &str) -> O<u32>;
    fn dp(&self, name: u32) -> String;
    fn hn(&self, name: u32, h: &mut Bh);
    fn cn(&self, a: u32, b: u32) -> Ord;
    fn ed(&self, id: u64) -> O<B3>;
    fn ln(&self, mut id: u64, mut rem: u64) -> B {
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
    im! {
        s;
        lv(id: u64) -> O<El> => s.get_level(id);
        ex(id: u64) -> O<&Ex> => s.get_expr(id);
        dc(n: u32) -> O<&Ed> => s.decls.get(&n);
        sb(n: u32) -> O<&[u32]> => s.inductive_siblings(n);
        nm(n: u32, e: &str) -> B => s.names.matches_dotted_str(n, e);
        lk(d: &str) -> O<u32> => s.names.lookup_dotted(d);
        dp(n: u32) -> String => s.names.display(n);
        hn(n: u32, h: &mut Bh) => s.names.hash_into(n, h);
        cn(a: u32, b: u32) -> Ord => s.names.cmp_names(a, b);
        ed(id: u64) -> O<B3> => s.ex.get(&id).map(|r| r.1);
        ln(id: u64, e: u64) -> B => s.level_nat_val(id) == Some(e);
    }
}
fn hash_lvl(lvl: El, mut ld: impl FnMut(u64) -> R<B3>, hn: impl Fn(u32, &mut Bh)) -> R<B3> {
    use El::*;
    Ok(match lvl {
        Zero => b3s(&[LVL_DOM, b"zero"]),
        Succ(a) => b3s(&[LVL_DOM, b"succ:", &ld(a)?]),
        Max(a, b) => b3s(&[LVL_DOM, b"max:", &ld(a)?, &ld(b)?]),
        IMax(a, b) => b3s(&[LVL_DOM, b"imax:", &ld(a)?, &ld(b)?]),
        Param(nm) => {
            let mut h = Bh::new();
            hash_slices(&mut h, &[LVL_DOM, b"param:"]);
            hn(nm, &mut h);
            fin(h)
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
    use Ex::*;
    const BT: [&[u8]; 3] = [b"app:", b"lam:", b"forall:"];
    if let Some((k, a, b)) = expr.bin() {
        return Ok(b3s(&[EXPR_DOM, BT[k as U], &he(ctx, a)?, &he(ctx, b)?]));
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
    let hn_h = |t: &[u8], n: u32, v: u64| {
        let mut h = Bh::new();
        hash_slices(&mut h, &[EXPR_DOM, t]);
        hn(n, &mut h);
        hash_u64(&mut h, v);
        h
    };
    Ok(match expr {
        MData { inner } => he(ctx, *inner)?,
        BVar(v) => b3s(&[EXPR_DOM, b"bvar:", &v.to_le_bytes()]),
        Sort(l) => b3s(&[EXPR_DOM, b"sort:", &hl(ctx, *l)?]),
        Const { name, us } => {
            let mut h = hn_h(b"const:", *name, us.len() as u64);
            for &u in us {
                h.update(&hl(ctx, u)?);
            }
            fin(h)
        }
        Proj {
            type_name,
            idx,
            struct_expr,
        } => {
            let (sh, mut h) = (he(ctx, *struct_expr)?, hn_h(b"proj:", *type_name, *idx));
            h.update(&sh);
            fin(h)
        }
        Lit(lit) => {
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
    im! {
        mut s;
        u(b: &[u8]) => { s.h.update(b); };
        u64(v: u64) => hash_u64(&mut s.h, v);
        nm(id: u32) => s.env.hn(id, &mut s.h);
        pub(crate) names(ids: &[u32]) => { s.u64(ids.len() as u64); for &id in ids { s.nm(id); } };
        pub(crate) expr(id: u64, deps: &mut O<&mut S3>) -> R => {
            let d = expr_merkle(s.env, id, s.lm, s.em, 0)?;
            s.u(&d);
            if let Some(ds) = deps.as_deref_mut() { cdeps(s.env, id, false, ds)?; }
            Ok(())
        };
        pub(crate) opt_expr(v: O<u64>, deps: &mut O<&mut S3>) -> R => {
            s.u(&[u8::from(v.is_some())]);
            if let Some(id) = v { s.expr(id, deps)?; }
            Ok(())
        };
        head_core(id: u32, d: &Ed, deps: &mut O<&mut S3>) -> R => {
            hash_cstr(&mut s.h, d.kind.as_str());
            s.nm(id);
            s.names(&d.level_params);
            s.expr(d.type_expr, deps)
        };
        pub(crate) header(dom: &str, id: u32, d: &Ed, deps: &mut O<&mut S3>) -> R => {
            hash_cstr(&mut s.h, dom);
            s.head_core(id, d, deps)?;
            s.opt_expr(d.value_expr, deps)
        };
        u64s(vs: &[u64]) => for &v in vs { s.u64(v); };
        dtag(mode: Dhm, t: &str) => if matches!(mode, Dhm::MeaningClosure) {
            s.u(t.as_bytes());
        } else {
            s.u(b"detail:");
            hash_cstr(&mut s.h, t);
        };
        pub(crate) mdet(det: B, d: &DD, deps: &mut O<&mut S3>) -> R => {
            if det { s.detail(d, Dhm::OptB, deps)?; }
            Ok(())
        };
        pub(crate) full(dom: &str, id: u32, d: &Ed, mode: Dhm) -> R => {
            s.header(dom, id, d, &mut None)?;
            s.detail(&d.detail, mode, &mut None)
        };
    }
    pub(crate) fn detail(&mut self, det: &DD, mode: Dhm, deps: &mut O<&mut S3>) -> R {
        use DD::*;
        let (s, mc, optb) = (
            self,
            matches!(mode, Dhm::MeaningClosure),
            matches!(mode, Dhm::OptB),
        );
        match det {
            Axiom | Thm | Opaque => s.dtag(
                mode,
                if optb {
                    "none"
                } else {
                    match det {
                        Axiom => "axiom",
                        Thm => "thm",
                        _ => "opaque",
                    }
                },
            ),
            Def { hints } => {
                s.dtag(mode, "def");
                let (o, b): (&[u8], u8) = match *hints {
                    Rh::Opaque => (b"opaque\0", 0),
                    Rh::Abbrev => (b"abbrev\0", 1),
                    Rh::Regular(_) => (b"regular\0", 2),
                };
                s.u(if optb { o } else { core::slice::from_ref(&b) });
                if let Rh::Regular(v) = *hints {
                    hash_u32(&mut s.h, v);
                }
            }
            Quot { quot_kind } => {
                s.dtag(mode, "quot");
                if optb {
                    hash_cstr(&mut s.h, quot_kind.tag_str());
                } else {
                    s.u(&[quot_kind.tag()]);
                }
            }
            Ind {
                num_params,
                num_indices,
                all,
                ctors,
                is_rec,
                is_reflexive,
                num_nested,
            } => {
                s.dtag(mode, "ind");
                s.u64s(&[*num_params, *num_indices]);
                if mc {
                    s.names(all);
                    s.names(ctors);
                }
                s.u(&[u8::from(*is_rec), u8::from(*is_reflexive)]);
                s.u64(*num_nested);
                if !mc {
                    s.names(all);
                    s.names(ctors);
                }
            }
            Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => {
                s.dtag(mode, "ctor");
                s.nm(*induct);
                s.u64s(&[*cidx, *num_params, *num_fields]);
            }
            Rec {
                all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                rules,
                k,
            } => {
                s.dtag(mode, "rec");
                if mc {
                    s.names(all);
                }
                s.u64s(&[*num_params, *num_indices, *num_motives, *num_minors]);
                s.u(&[u8::from(*k)]);
                if !mc {
                    s.names(all);
                }
                s.u64(rules.len() as u64);
                for &Rr { ctor, nfields, rhs } in rules {
                    s.nm(ctor);
                    s.u64(nfields);
                    s.expr(rhs, deps)?;
                }
            }
        }
        Ok(())
    }
    pub(crate) fn finish(self) -> B3 {
        fin(self.h)
    }
}
fn lvl_merkle<E: EV + ?Sized>(env: &E, id: u64, lm: &mut DMap, d: U) -> R<B3> {
    ck!(d <= D_MAX, E_P);
    if let Some(&x) = lm.get(&id) {
        return Ok(x);
    }
    let x = hash_lvl(
        p(env.lv(id))?,
        |a| lvl_merkle(env, a, lm, d + 1),
        |n, h| env.hn(n, h),
    )?;
    lm.insert(id, x);
    Ok(x)
}
fn expr_merkle<E: EV + ?Sized>(env: &E, id: u64, lm: &mut DMap, em: &mut DMap, d: U) -> R<B3> {
    ck!(d <= D_MAX, E_P);
    if let Some(x) = env.ed(id).or_else(|| em.get(&id).copied()) {
        return Ok(x);
    }
    let x = hash_expr(
        p(env.ex(id))?,
        &mut (&mut *lm, &mut *em),
        |(lm, _), c| lvl_merkle(env, c, lm, 0),
        |(lm, em), c| expr_merkle(env, c, lm, em, d + 1),
        |n, h| env.hn(n, h),
    )?;
    em.insert(id, x);
    Ok(x)
}
pub(crate) fn tdig_env<E: EV + ?Sized>(
    env: &E,
    nm: u32,
    ctx: &mut Ctx,
    lm: &mut DMap,
    em: &mut DMap,
    depth: U,
    det: B,
) -> R<(B3, B)> {
    ck!(depth <= D_MAX, E_P);
    if ctx.visiting.contains(&nm) {
        let mut cyc = hash_domain("noble-pcc-optb-cycle/v1");
        env.hn(nm, &mut cyc);
        return Ok((fin(cyc), true));
    }
    if let Some(&c) = ctx.decl_memo.get(&nm) {
        ctx.authorized.insert(nm);
        return Ok((c, false));
    }
    let decl = env.dc(nm).ek(E_B)?;
    ctx.visiting.insert(nm);
    ctx.authorized.insert(nm);
    let mut deps = S::new();
    let mut h = {
        let (mut dh, mut od) = (DH::new(env, Bh::new(), lm, em), Some(&mut deps));
        dh.header(OPTB_BASE_DECL_DIGEST_DOMAIN, nm, decl, &mut od)?;
        dh.mdet(det, &decl.detail, &mut od)?;
        if let Some(sibs) = env.sb(nm) {
            for &sib in sibs {
                ctx.authorized.insert(sib);
                if let Some(sd) = (sib != nm).then(|| env.dc(sib)).flatten() {
                    dh.u(b"ind-sib:");
                    dh.head_core(sib, sd, &mut od)?;
                    dh.mdet(det, &sd.detail, &mut od)?;
                }
            }
            for &sib in sibs {
                deps.remove(&sib);
            }
        }
        dh.h
    };
    if det {
        deps.remove(&nm);
    }
    let mut ord: V3 = deps.into_iter().collect();
    ord.sort_by(|&a, &b| env.cn(a, b));
    let mut cyc = false;
    hash_u64(&mut h, ord.len() as u64);
    for dep in ord {
        let d = env
            .dc(dep)
            .is_some()
            .then(|| tdig_env(env, dep, ctx, lm, em, depth + 1, det))
            .transpose()?;
        h.update(if d.is_some() { b"dep:" } else { b"ext:" });
        env.hn(dep, &mut h);
        if let Some((dd, dc)) = d {
            cyc |= dc;
            h.update(&dd);
        }
    }
    ctx.visiting.remove(&nm);
    let d = fin(h);
    if !cyc {
        ctx.decl_memo.insert(nm, d);
    }
    Ok((d, cyc))
}
fn tdig_fresh<E: EV + ?Sized>(e: &E, id: u32, ctx: &mut Ctx, d: U, det: B) -> R<(B3, B)> {
    tdig_env(e, id, ctx, &mut M::new(), &mut M::new(), d, det)
}
fn push_let(vi: u64, le: Rb) -> Rb {
    Some(Rc::new(Bee(vi, le.clone(), le)))
}
pub(crate) struct BE<'a, E: EV + ?Sized, F> {
    pub(crate) env: &'a E,
    pub(crate) strict: B,
    pub(crate) chk: &'a F,
}
impl<'a, E: EV + ?Sized, F: Fn(u32, &str) -> R> BE<'a, E, F> {
    im! {
        s;
        res(id: u64, le: Rb, lets: B) -> R<Bet> => {
            let (e, mut id, mut le) = (s.env, id, le);
            for _ in 0..=D_MAX {
                id = smdata(e, id);
                match e.ex(id) {
                    Some(Ex::BVar(idx)) => {
                        let k = U::try_from(*idx).ek(E_A)?;
                        let n = (0..k).fold(le.as_ref(), |c, _| c.and_then(|n| n.2.as_ref())).ek(E_A)?;
                        (id, le) = (n.0, n.1.clone());
                    }
                    Some(x) if lets => match x.as_let() {
                        Some((_, val, body)) => { le = push_let(val, le); id = body; }
                        None => return Ok((id, le)),
                    },
                    _ => return Ok((id, le)),
                }
            }
            ea()
        };
        spine(t: Bet, lets: B) -> R<(u64, V<Bet>)> => {
            let (mut id, mut le, mut a) = (t.0, t.1, vec![]);
            for _ in 0..=D_MAX {
                (id, le) = s.res(id, le, lets)?;
                if let Some(Ex::App { fn_expr, arg_expr }) = s.env.ex(id) {
                    a.push((*arg_expr, le.clone()));
                    id = *fn_expr;
                } else {
                    a.reverse();
                    return Ok((id, a));
                }
            }
            ea()
        };
        cn(id: u64) -> O<u32> => match s.env.ex(id) { Some(Ex::Const { name, us: _ }) => Some(*name), _ => None };
        exp(t: &Bet, n: &str, a: U) -> R<V<Bet>> => s.expect(t, n, a, !s.strict);
        velem(t: &Bet, l: Bl, lets: B) -> R => match l {
            Bl::FlatU8 => s.expect(t, "UInt8", 0, lets).map(|_| ()),
            Bl::ChunkedListU8 => s.vlist(t, Bl::FlatU8, lets),
        };
        pub(crate) vlist(t: &Bet, l: Bl, lets: B) -> R => { let a = s.expect(t, "List", 1, lets)?; s.velem(&a[0], l, lets) };
        mono(nm: u32) -> O<u64> => (!s.strict)
            .then(|| s.env.dc(nm).filter(|d| d.kind == Ek::Def && d.level_params.is_empty()).and_then(|d| d.value_expr))
            .flatten();
        expect(t: &Bet, exp: &str, ar: U, lets: B) -> R<V<Bet>> => {
            let (e, (hd, a)) = (s.env, s.spine(t.clone(), lets)?);
            let Some(Ex::Const { name, us }) = e.ex(hd) else { return ea() };
            ck!(e.nm(*name, exp)
                && a.len() == ar
                && (!s.strict || exp != "List" || matches!(us.as_slice(), [l] if e.lv(*l) == Some(El::Zero))), E_A);
            (s.chk)(*name, exp)?;
            Ok(a)
        };
        nat(t: &Bet) -> R<String> => {
            let az = !s.strict;
            let (nid, _) = s.res(t.0, t.1.clone(), az)?;
            match s.env.ex(nid) {
                Some(Ex::Lit(Elit::NatVal(v))) if is_canonical_decimal_nat(v) => Ok(v.clone()),
                Some(Ex::Const { name, us: _ }) if az && s.env.nm(*name, "Nat.zero") => { (s.chk)(*name, "Nat.zero")?; Ok("0".into()) }
                _ => ea(),
            }
        };
        pub(crate) decode(root: u64, layout: Bl) -> R<V<u8>> => {
            use Bl::*;
            let (lets, mut out, mut st, mut n) = (!s.strict, vec![], vec![((root, None), layout)], 0usize);
            while let Some((raw, cl)) = st.pop() {
                n += 1;
                ck!(n <= 4_000_000, E_A);
                let term = if s.strict {
                    let (id, le) = s.res(raw.0, raw.1, false)?;
                    if let Some((ty, val, body)) = s.env.ex(id).and_then(Ex::as_let) {
                        s.vlist(&(ty, None), cl, false)?;
                        st.push(((body, push_let(val, le)), cl));
                        continue;
                    }
                    (id, le)
                } else {
                    raw
                };
                let (hd, ar) = s.spine(term, lets)?;
                let nm = s.cn(hd).ek(E_A)?;
                let (d, g) = (s.env.dp(nm), |i: U| ar[i].clone());
                let ok = || { (s.chk)(nm, &d)?; s.velem(&ar[0], cl, lets) };
                match (d.as_str(), ar.len(), cl) {
                    ("List.nil", 1, _) => ok()?,
                    ("List.cons", 3, _) => {
                        ok()?;
                        st.push((g(2), cl));
                        if cl == ChunkedListU8 {
                            st.push((g(1), FlatU8));
                        } else {
                            ck!(out.len() < MAX_NOSTD_DECODED_ARTIFACT_BYTES, E_A);
                            out.push(s.dec_u8(g(1))?);
                        }
                    }
                    ("List.flatten", 2, FlatU8) if lets => { ok()?; st.push((g(1), ChunkedListU8)); }
                    ("List.append", 3, _) if lets => { ok()?; st.extend([(g(2), cl), (g(1), cl)]); }
                    ("HAppend.hAppend", 6, _) if lets => {
                        (s.chk)(nm, &d)?;
                        for x in &ar[0..3] { s.vlist(x, cl, true)?; }
                        let ia = s.exp(&ar[3], "instHAppendOfAppend", 2)?;
                        s.vlist(&ia[0], cl, true)?;
                        let la = s.exp(&ia[1], "List.instAppend", 1)?;
                        s.velem(&la[0], cl, true)?;
                        st.extend([(g(5), cl), (g(4), cl)]);
                    }
                    (_, 0, _) if lets => st.push(((s.mono(nm).ek(E_A)?, None), cl)),
                    _ => return ea(),
                }
            }
            Ok(out)
        };
        ofnat(ar: &[Bet], u8_ok: B, lets: B) -> R<String> => {
            let (th, ta) = s.spine(ar[0].clone(), lets)?;
            let ty = ta.is_empty().then(|| s.cn(th)).flatten().ek(E_A)?;
            let inst = if u8_ok && s.env.nm(ty, "UInt8") {
                "UInt8.instOfNat"
            } else if lets && s.env.nm(ty, "Nat") {
                "instOfNatNat"
            } else { return ea() };
            (s.chk)(ty, "")?;
            let (ls, ia) = (s.nat(&ar[1])?, s.exp(&ar[2], inst, 1)?);
            ck!(s.nat(&ia[0])? == ls, E_A);
            Ok(ls)
        };
        dec_u8(c: Bet) -> R<u8> => {
            let (lets, mut c) = (!s.strict, c);
            for step in 0..16 {
                c = s.res(c.0, c.1, lets)?;
                if lets || step > 0 {
                    if let Some(Ex::Lit(Elit::NatVal(v))) = s.env.ex(c.0) { return v.parse().ek(E_A); }
                }
                let (hd, ar) = s.spine(c, lets)?;
                let Some(nm) = s.cn(hd) else { break };
                let dn = s.env.dp(nm);
                let (ckf, g) = (|| (s.chk)(nm, &dn), |i: U| ar[i].clone());
                match (dn.as_str(), ar.len()) {
                    ("OfNat.ofNat", 3) => {
                        ckf()?;
                        let ls = s.ofnat(&ar, true, lets)?;
                        if s.strict { return ls.parse().ek(E_A); }
                        c = g(1);
                    }
                    ("UInt8.ofNat" | "UInt8.mk" | "UInt8.ofBitVec", 1) if lets => { ckf()?; c = g(0); }
                    ("BitVec.ofNat", 2) if lets => {
                        ckf()?;
                        let n = match s.env.ex(s.res(ar[0].0, ar[0].1.clone(), true)?.0) {
                            Some(Ex::Lit(Elit::NatVal(v))) => v.clone(),
                            _ => { let oa = s.exp(&ar[0], "OfNat.ofNat", 3)?; s.ofnat(&oa, false, true)? }
                        };
                        ck!(n == "8", E_A);
                        c = g(1);
                    }
                    ("Nat.zero", 0) if lets => { ckf()?; return Ok(0); }
                    (_, 0) if lets => { let Some(v) = s.mono(nm) else { break }; c = (v, None); }
                    _ => break,
                }
            }
            ea()
        };
    }
}
impl_getters!(ExportDag {
    cref names: Na,
    cref decls: M<u32, Ed>,
    ref decl_order at ord: [u32],
    cref axioms: S3,
    copy top_level_decl_count at top: U,
    copy raw_blake3 at rb: B3,
});
impl Dag {
    pub fn new_empty() -> Self {
        Self {
            names: Na {
                es: vec![(0, None, 0)],
                mp: M::new(),
                ds: vec![0],
                sp: M::new(),
            },
            lv: M::from([(0, Lr(El::Zero, b3s(&[LVL_DOM, b"zero"]), 0))]),
            ex: M::new(),
            decls: M::new(),
            ord: vec![],
            sibs: M::new(),
            axioms: S::new(),
            fver: None,
            top: 0,
            rb: [0; 32],
        }
    }
    im!(mut s; pub finish_raw_blake3(b3: B3) => s.rb = b3);
    pub fn parse_ndjson(raw: &[u8], max_bytes: U) -> R<Self> {
        ck!(!raw.is_empty() && raw.len() <= max_bytes, E_P);
        let (mut dag, mut any) = (Self::new_empty(), false);
        for (i, line) in raw.split(|&b| b == b'\n').enumerate() {
            any |= dag.ingest_ndjson_line(line, i + 1)?;
        }
        ck!(any, E_P);
        dag.finish_raw_blake3(blake3_bytes(raw));
        Ok(dag)
    }
    pub fn ingest_ndjson_line(&mut self, raw: &[u8], ln: U) -> R<B> {
        use {Ek::*, Ex::*};
        let s = raw.strip_suffix(b"\n").unwrap_or(raw);
        let s = s.strip_suffix(b"\r").unwrap_or(s);
        let fr = match verify_ndjson_line_frame(s, L_MAX - (raw.len() - s.len())) {
            Ok(f) => f,
            Err(NdjsonCoreError::EmptyLine) => return Ok(false),
            Err(e) => return Err(pe(format!("L{ln}: {e:?} (byte limit)"))),
        };
        let tr = p(core::str::from_utf8(&s[fr.object_start()..fr.object_end()]))?;
        let Self {
            names: ns,
            lv,
            ex,
            decls: ds,
            ord,
            sibs,
            axioms: ax,
            fver,
            top,
            rb: _,
        } = self;
        let (mut cur, mut hd, mut ids, mut nnm, mut lrec, mut ee) =
            (Cur::new(tr, ln), false, [None; 3], None, None, None);
        const DK: [(&str, Ek, B); 7] = [
            ("axiom", Axiom, false),
            ("thm", Thm, true),
            ("def", Def, true),
            ("opaque", Opaque, true),
            ("quot", Quot, false),
            ("ctor", Ctor, false),
            ("rec", Rec, false),
        ];
        let tk = co!(cur, 0, |c, k| {
            if let Some(&(_, dk, hv)) = DK.iter().find(|&&(s, _, _)| s == k) {
                hd = true;
                let (nm, d) = DeclF::parse(c, dk, ns, hv, 1)?;
                if dk == Axiom {
                    ax.insert(nm);
                }
                ins_decl(ds, ord, ns, nm, d)?;
                *top += 1;
                return Ok(());
            }
            if let Some(i) = pos(&["in", "il", "ie"], k) {
                ids[i] = Some(c.u()?);
                return Ok(());
            }
            match k {
                "meta" => {
                    hd = true;
                    let mut v = None;
                    co!(c, 1, |c, k| if k != "format" {
                        c.skip_value(2)
                    } else {
                        co!(c, 2, |c, k| if k == "version" {
                            v = Some(c.sc()?.into_owned());
                            Ok(())
                        } else {
                            c.skip_value(3)
                        })
                        .map(|_| ())
                    })?;
                    *fver = Some(p(v)?);
                }
                "bvar" => ee = Some(BVar(c.u()?)),
                "sort" => ee = Some(Sort(c.u()?)),
                "str" => {
                    let (pid, ts) = req_u64_and(c, 1, "pre", "str", |x| Ok(x.sc()?.into_owned()))?;
                    let popt = ns.get_by_export_id(pid);
                    p(check_parent_ref_strictly_prior(
                        ids[0].unwrap_or(0),
                        pid,
                        popt.is_some(),
                    ))?;
                    p(validate_export_str_segment(ts.as_bytes()))?;
                    nnm = Some(ns.intern((p(popt)?, Some(ts), 0))?);
                }
                "num" => {
                    let [pre, ni] = req_u64s(c, 1, ["pre", "i"])?;
                    nnm = Some(ns.intern((res_n(ns, pre)?, None, ni))?);
                }
                "succ" | "max" | "imax" | "param" => {
                    use El::*;
                    let cid = ids[1].unwrap_or(0);
                    let (l, n) = match k {
                        "succ" => {
                            let a = c.u()?;
                            (Succ(a), lk_lvl(lv, cid, a)?.2.saturating_add(1))
                        }
                        "max" | "imax" => {
                            let (a, b) = c.parse_u64_pair(1)?;
                            (if k == "max" { Max(a, b) } else { IMax(a, b) }, u32::MAX)
                        }
                        _ => (Param(res_n(ns, c.u()?)?), u32::MAX),
                    };
                    lrec = Some(Lr(
                        l,
                        hash_lvl(l, |q| Ok(lk_lvl(lv, cid, q)?.1), |x, h| ns.hash_into(x, h))?,
                        n,
                    ));
                }
                "const" => {
                    let (n, us) = req_u64_and(c, 1, "name", "us", |x| x.parse_u64_vec(2))?;
                    ee = Some(Const {
                        name: res_n(ns, n)?,
                        us,
                    });
                }
                "app" => {
                    let [fn_expr, arg_expr] = req_u64s(c, 1, ["fn", "arg"])?;
                    ee = Some(App { fn_expr, arg_expr });
                }
                "mdata" => {
                    ee = Some(MData {
                        inner: req_u64s(c, 1, ["expr"])?[0],
                    })
                }
                "lam" | "forallE" | "letE" => {
                    let (mut u, mut binder_info, mut nondep) = ([None; 4], Bi::Default, false);
                    co!(c, 1, |c, k| {
                        if let Some(i) = pos(&["name", "type", "value", "body"], k) {
                            u[i] = Some(c.u()?);
                        } else if k == "binderInfo" {
                            binder_info = p(Bi::parse_opt(&c.sc()?))?;
                        } else if k == "nondep" {
                            nondep = c.parse_bool()?;
                        } else {
                            c.skip_value(2)?;
                        }
                        Ok(())
                    })?;
                    let (ty, body, binder_name) =
                        (p(u[1])?, p(u[3])?, u[0].map_or(Ok(0), |n| res_n(ns, n))?);
                    ee = Some(match k {
                        "letE" => LetE {
                            decl_name: binder_name,
                            ty,
                            val: p(u[2])?,
                            body,
                            nondep,
                        },
                        "lam" => Lam {
                            binder_name,
                            binder_info,
                            ty,
                            body,
                        },
                        _ => ForallE {
                            binder_name,
                            binder_info,
                            ty,
                            body,
                        },
                    });
                }
                "proj" => {
                    let [tn, idx, struct_expr] = req_u64s(c, 1, ["typeName", "idx", "struct"])?;
                    ee = Some(Proj {
                        type_name: res_n(ns, tn)?,
                        idx,
                        struct_expr,
                    });
                }
                "natVal" | "strVal" => {
                    let s = c.sc()?.into_owned();
                    ee = Some(Lit(if k == "natVal" {
                        ck!(is_canonical_decimal_nat(&s), E_N);
                        Elit::NatVal(s)
                    } else {
                        Elit::StrVal(s)
                    }));
                }
                "inductive" => {
                    hd = true;
                    let (mut blk, mut bt, mut bm, mut f) =
                        (false, vec![], vec![], DeclF::default());
                    co!(c, 1, |c, k| {
                        if let Some(i) = pos(&["types", "recs", "ctors"], k) {
                            ca!(c, 2, |c, _| {
                                if i == 2 && {
                                    c.skip_ws();
                                    c.peek() != Some(b'{')
                                } {
                                    f.v[2].get_or_insert_default().push(c.u()?);
                                    return Ok(());
                                }
                                blk = true;
                                let (nm, d) = DeclF::parse(c, [Ind, Rec, Ctor][i], ns, false, 3)?;
                                ins_decl(ds, ord, ns, nm, d)?;
                                if i == 0 {
                                    bt.push(nm);
                                }
                                bm.push(nm);
                                Ok(())
                            })
                            .map(|_| ())
                        } else {
                            f.field(c, k, ns, 1)
                        }
                    })?;
                    if blk {
                        chk_dkb(Ind.tag(), f.b[0], false, false, 0, false)
                            .map_err(|_| pe("unsafe ind"))?;
                        val_ind_blk(ds, &bt, &bm).map_err(pe)?;
                        for t in bt {
                            sibs.insert(t, bm.clone());
                        }
                    } else {
                        let (nm, d) = f.finish(Ind, ns, false)?;
                        ins_decl(ds, ord, ns, nm, d)?;
                    }
                    *top += 1;
                }
                _ => return Err(OE::ke(E_P)),
            }
            Ok(())
        })?;
        cur.expect_eof()?;
        ck!(tk == if hd { 1 } else { 2 }, E_P);
        match (hd, ids) {
            (true, [None, None, None]) => {}
            (false, [Some(i), None, None]) => {
                let c = p(nnm)?;
                if p(check_export_id_insert(
                    i,
                    ns.ds.len(),
                    !ns.sp.is_empty(),
                    ns.get_by_export_id(i).is_some(),
                ))? {
                    ns.ds.push(c);
                } else {
                    ns.sp.insert(i, c);
                }
            }
            (false, [None, Some(i), None]) => ck!(lv.insert(i, p(lrec)?).is_none(), E_P),
            (false, [None, None, Some(i)]) => {
                let e = p(ee)?;
                let d = hash_expr(
                    &e,
                    &mut (),
                    |_, q| Ok(lk_lvl(lv, 0, q)?.1),
                    |_, q| {
                        let x = ex.get(&q);
                        p(check_export_dag_node_acyclic_ref(i, q, x.is_some()))?;
                        p(x.map(|y| y.1))
                    },
                    |n, h| ns.hash_into(n, h),
                )?;
                ck!(ex.insert(i, Er(e, d)).is_none(), E_P);
            }
            _ => return Err(OE::ke(E_P)),
        }
        Ok(true)
    }
    im! {
        s;
        pub get_level(id: u64) -> O<El> => s.lv.get(&id).map(|r| r.0);
        pub level_nat_val(id: u64) -> O<u64> => s.lv.get(&id).and_then(|l| (l.2 != u32::MAX).then_some(l.2 as u64));
        pub get_expr(id: u64) -> O<&Ex> => s.ex.get(&id).map(|r| &r.0);
        pub strip_mdata_id(id: u64) -> R<u64> => Ok(smdata(s, id));
        pub get_decl(n: u32) -> O<&Ed> => s.decls.get(&n);
        pub get_decl_by_str(n: &str) -> O<&Ed> => s.lk(n).and_then(|k| s.decls.get(&k));
        pub decl_count() -> U => s.decls.len();
        pub inductive_siblings(ty: u32) -> O<&[u32]> => s.sibs.get(&ty).map(V::as_slice);
        pub format_version() -> O<&str> => s.fver.as_deref();
        pub expr_merkle_digest(id: u64) -> R<B3> => p(s.ed(id));
        pub expr_references_const(r: u64, t: &str) -> R<B> => {
            let mut deps = S::new();
            cdeps(s, r, false, &mut deps)?;
            Ok(s.lk(t).is_some_and(|c| deps.contains(&c)))
        };
        dec_bytes(ty: O<(u64, B)>, vid: u64, l: Bl, auth: &S3) -> R<V<u8>> => {
            let chk = |nm, ctx: &str| s.require_authorized_prelude_public(nm, auth, ctx);
            let ev = BE { env: s, strict: false, chk: &chk };
            if let Some((tid, lets)) = ty { ev.vlist(&(tid, None), l, lets)?; }
            ev.decode(vid, l)
        };
        pub decode_bytes_def_with_base(def: &str, l: Bl, auth: &S3) -> R<V<u8>> => {
            let (_, d, vid) = res_mono(s, def, Ek::Def, E_A)?;
            s.dec_bytes(Some((d.type_expr, true)), vid, l, auth)
        };
        pub collect_expr_deps_public(r: u64, out: &mut S3) -> R => cdeps(s, r, false, out);
        pub verify_exact_ast_public(id: u64, exp: &Ast, ec: &'static str) -> R => vast(s, id, exp, ec, 0);
        pub decode_bytes_expr_public(r: u64, l: Bl, auth: &S3) -> R<V<u8>> => s.dec_bytes(None, r, l, auth);
        fresh_dig(id: u32) -> R<B3> => Ok(tdig_fresh(s, id, &mut Ctx::new(), 0, false)?.0);
        pub compute_transitive_decl_digest_with_detail(n: u32, ctx: &mut Ctx, d: U) -> R<(B3, B)> => tdig_fresh(s, n, ctx, d, true);
        pub compute_transitive_decl_digest(n: &str) -> R<B3> => s.fresh_dig(s.lk(n).ek(E_B)?);
        pub(crate) compute_nested_detail_digest(did: u32) -> R<B3> => {
            let d = s.decls.get(&did).ek(E_B)?;
            ck!(matches!(d.kind, Ek::Ind | Ek::Ctor | Ek::Rec), E_P);
            let (mut lm, mut em) = (M::new(), M::new());
            let mut dh = DH::new(s, Bh::new(), &mut lm, &mut em);
            dh.full(PINNED_NESTED_DETAIL_DOMAIN, did, d, Dhm::OptB)?;
            Ok(dh.finish())
        };
    }
    pub fn require_authorized_prelude_public(&self, nm: u32, auth: &S3, ctx: &str) -> R {
        ensure!(auth.contains(&nm), oerr(E_B, ctx));
        Ok(())
    }
    pub(crate) fn is_pinned_lean435_nested_decl(&self, did: u32) -> B {
        macro_rules! ps {
            ($($s:literal => $v:ident),*) => { [$((concat!("Lean.Syntax", $s), Pnk::$v)),*] };
        }
        const PS: [(&str, Pnk); 8] = ps!(
            "" => LeanSyntax, ".missing" => LeanSyntaxMissing, ".node" => LeanSyntaxNode,
            ".atom" => LeanSyntaxAtom, ".ident" => LeanSyntaxIdent,
            ".rec" => LeanSyntaxRec, ".rec_1" => LeanSyntaxRec1, ".rec_2" => LeanSyntaxRec2
        );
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
impl Lvl {
    pub fn from_nat(n: u64) -> Self {
        (0..n).fold(Self::Zero, |c, _| Self::Succ(Box::new(c)))
    }
}
impl Ast {
    pub fn const_levels(name: impl Into<String>, levels: V<Lvl>) -> Self {
        Self::ConstLevels(name.into(), levels)
    }
    pub fn app(func: Self, arg: Self) -> Self {
        Self::App(Box::new(func), Box::new(arg))
    }
    pub fn app_chain(head: Self, args: V<Self>) -> Self {
        args.into_iter().fold(head, Self::app)
    }
    pub(crate) fn visit_consts<E>(
        &self,
        max_n: U,
        on_lim: impl FnOnce() -> E,
        mut f: impl FnMut(&str, B) -> Result<B, E>,
    ) -> Result<B, E> {
        use Ast::*;
        let (mut st, mut vis) = (vec![self], 0usize);
        while let Some(n) = st.pop() {
            vis = vis.saturating_add(1);
            ensure!(vis <= max_n, on_lim());
            match n {
                Const(s) | ConstLevels(s, _) => {
                    if f(s, false)? {
                        return Ok(true);
                    }
                }
                App(a, b) | Lam { ty: a, body: b } | ForallE { ty: a, body: b } => {
                    st.extend([&**a, &**b])
                }
                LetE { ty, val, body } => st.extend([&**ty, &**val, &**body]),
                Proj {
                    type_name: tn,
                    idx: _,
                    struct_expr: se,
                } => {
                    if f(tn, true)? {
                        return Ok(true);
                    }
                    st.push(se);
                }
                BVar(_) | Sort(_) | NatVal(_) | StrVal(_) => {}
            }
        }
        Ok(false)
    }
}
pub_structs! {
    pub struct OptionBNoStdExpectedDef { name: String, expected: Edv }
    pub struct NoStdOptionBBinding {
        theorem_name: String,
        expected_statement: Ast,
        expected_defs: V<Edf>,
        pinned_base_decls: M<String, B3>,
        protected_namespaces: V<String>,
        max_export_bytes: U,
    }
}
sealed_record! {
    pub struct OptionBNoStdAuditReport(
        0 copy export_blake3: B3,
        1 ref format_version: String => str,
        2 ref theorem_name: String => str,
        3 copy theorem_type_blake3: B3,
        4 copy decl_count: U,
        5 copy top_level_decl_count: U,
        6 ref axioms: V<String> => [String],
        7 copy verified_base_decls: U,
        8 copy value_bound_defs: U,
    )
}
mod axiom_witness {
    use super::{check_axiom_name_and_type_pin_sound, Pce};
    use crate::{option_b_dag::t::*, recipe::sealed_record};
    sealed_record! {
        pub struct VerifiedPinnedAxiom(0 ref name: String => str, 1 cref digest: B3)
    }
    impl VerifiedPinnedAxiom {
        pub fn verify(name: String, digest: B3, ok_n: B, ok_p: B) -> Result<Self, Pce> {
            check_axiom_name_and_type_pin_sound(ok_n, ok_p)?;
            Ok(Self(name, digest))
        }
    }
}
pub use axiom_witness::VerifiedPinnedAxiom;
fn chk_ax(nm: String, act: B3, ok_n: B, ok_p: B) -> R<Vpa> {
    match Vpa::verify(nm.clone(), act, ok_n, ok_p) {
        Ok(w) => Ok(w),
        Err(Pce::InvalidRecordEnvelope) => Err(oerr(E_F, format!("forbidden axiom `{nm}`"))),
        Err(_) => Err(oerr(
            E_B,
            format!("forged axiom `{nm}` Merkle digest `{}`", encode_hex(&act)),
        )),
    }
}
#[derive(Clone, Debug)]
pub struct AxiomPinnedExportDag(Dag, V<String>, V<Vpa>);
impl_getters!(AxiomPinnedExportDag {
    cref dag at 0: Dag,
    ref verified_axioms at 1: [String],
    ref verified_axiom_witnesses at 2: [Vpa],
});
impl Apd {
    pub fn parse_and_pin_axioms(raw: &[u8], max_bytes: U) -> R<Self> {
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
                None => ([0; 32], None),
            };
            wits.push(chk_ax(nm, act, pin.is_some(), bit.is_some())?);
            if let Some(b) = bit {
                mask |= b;
            }
        }
        Ok(Self(dag, ax_mask(mask), wits))
    }
    im!(val s; pub into_dag() -> Dag => s.0);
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
pub(crate) fn cdeps<E: EV + ?Sized>(env: &E, root: u64, lit_t: B, deps: &mut S3) -> R {
    let (mut st, mut vis) = (vec![root], S::new());
    while let Some(raw) = st.pop() {
        let id = smdata(env, raw);
        if !vis.insert(id) {
            continue;
        }
        let e = p(env.ex(id))?;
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
fn lvl_match<E: EV + ?Sized>(env: &E, id: u64, exp: &Lvl, d: U) -> B {
    if d > D_MAX {
        return false;
    }
    match (env.lv(id), exp) {
        (Some(El::Zero), Lvl::Zero) => true,
        (Some(El::Succ(a)), Lvl::Succ(e)) => lvl_match(env, a, e, d + 1),
        (Some(El::Max(a1, a2)), Lvl::Max(e1, e2)) | (Some(El::IMax(a1, a2)), Lvl::IMax(e1, e2)) => {
            lvl_match(env, a1, e1, d + 1) && lvl_match(env, a2, e2, d + 1)
        }
        (Some(El::Param(nm)), Lvl::Param(e)) => env.nm(nm, e),
        _ => false,
    }
}
pub(crate) fn vast<E: EV + ?Sized>(env: &E, id: u64, exp: &Ast, ec: &'static str, depth: U) -> R {
    use {Ast as A, Ex as X};
    ck!(depth <= D_MAX, ec);
    let act = env.ex(smdata(env, id)).ek(ec)?;
    let r = |i, e| vast(env, i, e, ec, depth + 1);
    match (act, exp) {
        (
            X::App {
                fn_expr: a,
                arg_expr: b,
            },
            A::App(x, y),
        )
        | (
            X::Lam {
                binder_name: _,
                binder_info: _,
                ty: a,
                body: b,
            },
            A::Lam { ty: x, body: y },
        )
        | (
            X::ForallE {
                binder_name: _,
                binder_info: _,
                ty: a,
                body: b,
            },
            A::ForallE { ty: x, body: y },
        ) => {
            r(*a, x)?;
            r(*b, y)
        }
        (
            X::LetE {
                decl_name: _,
                ty: a,
                val: b,
                body: c,
                nondep: _,
            },
            A::LetE {
                ty: x,
                val: y,
                body: z,
            },
        ) => {
            r(*a, x)?;
            r(*b, y)?;
            r(*c, z)
        }
        (
            X::Proj {
                type_name,
                idx,
                struct_expr,
            },
            A::Proj {
                type_name: en,
                idx: ei,
                struct_expr: es,
            },
        ) if env.nm(*type_name, en) && idx == ei => r(*struct_expr, es),
        (X::BVar(a), A::BVar(e)) if a == e => Ok(()),
        (X::Sort(l), A::Sort(e)) if env.ln(*l, *e) => Ok(()),
        (X::Lit(Elit::NatVal(a)), A::NatVal(e)) | (X::Lit(Elit::StrVal(a)), A::StrVal(e))
            if a == e =>
        {
            Ok(())
        }
        (X::Const { name, us: _ }, A::Const(e)) if env.nm(*name, e) => Ok(()),
        (X::Const { name, us }, A::ConstLevels(en, eu))
            if env.nm(*name, en)
                && us.len() == eu.len()
                && us.iter().zip(eu).all(|(&al, el)| lvl_match(env, al, el, 0)) =>
        {
            Ok(())
        }
        _ => Err(OE::ke(ec)),
    }
}
fn res_mono<'a>(dag: &'a Dag, nm: &str, k: Ek, ec: &'static str) -> R<(u32, &'a Ed, u64)> {
    let key = dag.lk(nm).ek(ec)?;
    let d = dag.decls.get(&key).filter(|d| d.kind == k).ek(ec)?;
    chk_dkb(
        d.kind.tag(),
        false,
        true,
        d.value_expr.is_some(),
        d.level_params.len(),
        true,
    )
    .ek(ec)?;
    Ok((key, d, d.value_expr.ek(ec)?))
}
pub fn audit_option_b_export_nostd(raw: &[u8], b: &NoStdOptionBBinding) -> R<(Dag, Ar)> {
    let Apd(dag, axioms, _) = Apd::parse_and_pin_axioms(raw, b.max_export_bytes)?;
    let fver = p(dag.format_version())?.into();
    let (mut ctx, mut lm, mut em) = (Ctx::new(), M::new(), M::new());
    let mut tdig = |id| tdig_env(&dag, id, &mut ctx, &mut lm, &mut em, 0, false).map(|x| x.0);
    for &ax in &dag.axioms {
        let nm = dag.dp(ax);
        if let Some(exp) = b.pinned_base_decls.get(&nm) {
            let act = tdig(ax)?;
            chk_ax(
                nm.clone(),
                act,
                NOSTD_PERMITTED_AXIOMS.contains(&nm.as_str()),
                chk_axw(nm.as_bytes(), &act, exp).is_ok(),
            )?;
        }
    }
    for (dn, exp) in &b.pinned_base_decls {
        let key = dag.lk(dn).filter(|k| dag.decls.contains_key(k)).ek(E_B)?;
        ck!(tdig(key)? == *exp, E_B);
    }
    let auth = ctx.authorized;
    macro_rules! gd {
        ($id:expr, $m:ident) => {
            dag.decls
                .get(&$id)
                .and_then(|x| x.detail.$m().map(|v| (x, v)))
        };
    }
    let pin = |id| dag.is_pinned_lean435_nested_decl(id);
    for (&did, d) in &dag.decls {
        ck!(
            !(b.protected_namespaces
                .iter()
                .any(|p| dag.names.in_protected_namespace(did, p))
                && !auth.contains(&did)),
            E_B
        );
        let (dn, lps, ve) = (d.name, &d.level_params, d.value_expr);
        let lpc = p(check_export_dag_level_param_count_and_unique(lps, D_MAX))?;
        if let DD::Quot { quot_kind: q } = &d.detail {
            p(check_quot_decl_header_and_arity(
                q.tag(),
                dag.nm(dn, q.expected_name()),
                lpc,
                ve.is_some(),
            ))?;
        } else if let Some((np, all, ctors, nn)) = d.detail.as_ind() {
            ck!(
                ve.is_none()
                    && (nn == 0 || pin(dn))
                    && all.contains(&dn)
                    && all.iter().all(|&sib| gd!(sib, as_ind).is_some_and(
                        |(sd, (snp, sall, _, sn))| {
                            sd.level_params == *lps
                                && (snp, sall, sn) == (np, all, nn)
                                && (sn == 0 || pin(sib))
                        }
                    ))
                    && ctors
                        .iter()
                        .enumerate()
                        .all(|(ci, &cn)| gd!(cn, as_ctor).is_some_and(
                            |(cd, (i, cidx, cnp, _))| {
                                cd.level_params == *lps && (i, cidx, cnp) == (dn, ci as u64, np)
                            }
                        )),
                E_P
            );
        } else if let Some((induct, cidx, np, _)) = d.detail.as_ctor() {
            ck!(
                ve.is_none()
                    && gd!(induct, as_ind)
                        .is_some_and(|(id, (inp, _, ic, _))| *lps == id.level_params
                            && np == inp
                            && U::try_from(cidx).ok().and_then(|i| ic.get(i)) == Some(&dn)),
                E_P
            );
        } else if let Some((all, np, rules)) = d.detail.as_rec() {
            let &first = p(all.first())?;
            ck!(
                ve.is_none()
                    && gd!(first, as_ind).is_some_and(|(_, (inp, iall, _, n))| {
                        (np, iall) == (inp, all) && (n == 0 || (pin(dn) && pin(first)))
                    })
                    && rules.iter().all(|ru| gd!(ru.ctor, as_ctor)
                        .is_some_and(|(_, (_, _, _, nf))| ru.nfields == nf)),
                E_P
            );
        }
    }
    let res = |n: &str, k, c| res_mono(&dag, n, k, c);
    let (_, thm, _) = res(&b.theorem_name, Ek::Thm, E_T)?;
    vast(&dag, thm.type_expr, &b.expected_statement, E_S, 0)?;
    let (ttb, mut vb, mut evs) = (
        dag.expr_merkle_digest(thm.type_expr)?,
        S::new(),
        vec![thm.type_expr],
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
                ck!(dec.len() == *el && blake3_bytes(&dec) == *eb, E_A);
                k
            }
        };
        vb.insert(key);
    }
    for eid in evs {
        let mut deps = S::new();
        cdeps(&dag, eid, false, &mut deps)?;
        ck!(deps.iter().all(|d| auth.contains(d) || vb.contains(d)), E_U);
    }
    let r = Ar(
        dag.rb,
        fver,
        b.theorem_name.clone(),
        ttb,
        dag.decls.len(),
        dag.top,
        axioms,
        b.pinned_base_decls.len(),
        vb.len(),
    );
    Ok((dag, r))
}
