#![forbid(unsafe_code)]
use crate::{
    npkg_core::read_arr_with,
    option_b_dag::{
        is_canonical_decimal_nat, Dhm, ExportDag, ExportDeclKind, QuotKind, ReducibilityHint, DH,
        OPTB_BASE_DECL_DIGEST_DOMAIN,
    },
    recipe::*,
};
use alloc::{
    collections::{BTreeMap as M, BTreeSet as S},
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;
use noble_pcc_elf_core::{
    binary_delta_core::{
        self as bc, decode_uleb128_bounded, verify_nld1_header_envelope,
        Nld1CoreError as BdCoreError, ULEB128_MAX_BYTES_U32, ULEB128_MAX_BYTES_U64,
    },
    dag_scc_core::is_valid_delta_str_segment,
    nld1_nfat_core::{self as cn, *},
};
macro_rules! pub_consts {
    ($($t:ty: $($n:ident = $v:expr),+ $(,)?);+ $(;)?) => {
        $($(pub const $n: $t = $v;)+)+
    };
}
pub const NLD1_MAGIC: [u8; 4] = *b"NLD1";
pub_strs!(
    NLD1_SCHEMA_ID = "noble-lean-delta/v1",
    NLD1_PAYLOAD_DIGEST_DOMAIN = "noble-lean-delta-export/v1",
    NLD1_BASE_CLOSURE_DIGEST_DOMAIN = "noble-lean-delta-base-closure/v1",
    NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN = "noble-nld1-base-profile-allowlist/v1",
);
pub_consts! {
    u16:
        NLD1_VERSION = 1,
        MIN_PRODUCER_LEAN_MAJOR = 4,
        MIN_PRODUCER_LEAN_MINOR = 35,
        MIN_PRODUCER_LEAN_PATCH = 0;
    usize:
        NLD1_HEADER_BYTES = 96,
        MAX_DELTA_WIRE_BYTES = 16 * 1024 * 1024,
        MAX_DELTA_STRINGS = 250_000,
        MAX_DELTA_STRING_BYTES = 1024 * 1024,
        MAX_DELTA_NAMES = 250_000,
        MAX_DELTA_LEVELS = 250_000,
        MAX_DELTA_EXPRS = 500_000,
        MAX_DELTA_DECLS = 50_000,
        MAX_DELTA_LIST_ITEMS = 16_384,
        MAX_DELTA_RECURSION_DEPTH = 2_048,
        MAX_BASE_PROFILE_ALLOWLIST_ENTRIES = 64,
        MAX_SEM_PROFILE_ID_BYTES = 128;
    u8:
        NAME_TAG_STR = 1,
        NAME_TAG_NUM = 2,
        LEVEL_TAG_SUCC = 1,
        LEVEL_TAG_MAX = 2,
        LEVEL_TAG_IMAX = 3,
        LEVEL_TAG_PARAM = 4,
        EXPR_TAG_BVAR = 0,
        EXPR_TAG_SORT = 1,
        EXPR_TAG_CONST = 2,
        EXPR_TAG_APP = 3,
        EXPR_TAG_LAM = 4,
        EXPR_TAG_FORALL = 5,
        EXPR_TAG_LET = 6,
        EXPR_TAG_NAT_LIT = 7,
        EXPR_TAG_STR_LIT = 8,
        EXPR_TAG_PROJ = 9,
        DECL_TAG_AXIOM = 0,
        DECL_TAG_DEF = 1,
        DECL_TAG_THM = 2,
        DECL_TAG_OPAQUE = 3,
        DECL_TAG_QUOT = 4,
        DECL_TAG_IND = 5,
        DECL_TAG_CTOR = 6,
        DECL_TAG_REC = 7,
        HINT_TAG_OPAQUE = 0,
        HINT_TAG_ABBREV = 1,
        HINT_TAG_REGULAR = 2,
        QUOT_TAG_TYPE = 0,
        QUOT_TAG_CTOR = 1,
        QUOT_TAG_LIFT = 2,
        QUOT_TAG_IND = 3,
        BINDER_DEFAULT = 0,
        BINDER_IMPLICIT = 1,
        BINDER_STRICT_IMPLICIT = 2,
        BINDER_INST_IMPLICIT = 3;
}
const _: () = assert!(
    NLD1_HEADER_BYTES == cn::NLD1_HEADER_BYTES
        && NLD1_HEADER_BYTES == bc::NLD1_HEADER_BYTES as usize
        && NLD1_VERSION == cn::NLD1_VERSION
        && NLD1_VERSION == bc::NLD1_VERSION
        && MAX_DELTA_WIRE_BYTES == MAX_NLD1_WIRE_BYTES
        && MAX_DELTA_WIRE_BYTES == bc::MAX_NLD1_WIRE_BYTES as usize
        && MAX_DELTA_DECLS == MAX_NLD1_DECLS as usize
        && MAX_DELTA_STRINGS == MAX_NLD1_STRINGS as usize
        && MAX_DELTA_NAMES == MAX_NLD1_NAMES as usize
        && MAX_DELTA_LEVELS == MAX_NLD1_LEVELS as usize
        && MAX_DELTA_EXPRS == MAX_NLD1_EXPRS as usize
        && NAME_TAG_STR == 1
        && NAME_TAG_NUM == 2
        && LEVEL_TAG_PARAM == 4
        && EXPR_TAG_PROJ == 9
        && HINT_TAG_REGULAR == 2
        && BINDER_INST_IMPLICIT == 3
);
pub_err_codes!(
    E_DELTA_INVALID_MAGIC,
    E_DELTA_UNSUPPORTED_VERSION,
    E_DELTA_INVALID_FLAGS,
    E_DELTA_TRUNCATED,
    E_DELTA_TRAILING_BYTES,
    E_DELTA_PAYLOAD_HASH_MISMATCH,
    E_DELTA_LIMIT_EXCEEDED,
    E_DELTA_INVALID_TAG,
    E_DELTA_INVALID_UTF8,
    E_DELTA_INVALID_INDEX,
    E_DELTA_INVALID_NAT_LIT,
    E_DELTA_DUPLICATE_DECL,
    E_DELTA_SHADOWS_BASE_DECL,
    E_DELTA_BASE_CLOSURE_MISMATCH,
    E_DELTA_FORBIDDEN_AXIOM,
    E_DELTA_UNPINNED_NESTED_INDUCTIVE,
    E_DELTA_DEPTH_EXCEEDED,
    E_DELTA_ENCODE_FAILED,
    E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
    E_NLD1_INVALID_PROFILE_ID,
    E_NLD1_DUPLICATE_BASE_PROFILE,
    E_NLD1_UNKNOWN_BASE_PROFILE,
    E_NLD1_PROFILE_TABLE_EMPTY,
    E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED
);
define_coded_error!(BinaryDeltaError, fn derr);
type R<T> = Result<T, BinaryDeltaError>;
type B3 = [u8; 32];
type Dn = DeltaNameEntry;
type Dl = DeltaLevel;
type De = DeltaExpr;
type Dd = DeltaDeclDetail;
type Ek = ExportDeclKind;
type Rh = ReducibilityHint;
type Qk = QuotKind;
type Ver = ProducerLeanVersion;
type Prof = PinnedBaseProfile;
type Exp = BinaryDeltaExport;
const E_MAG: &str = E_DELTA_INVALID_MAGIC;
const E_UV: &str = E_DELTA_UNSUPPORTED_VERSION;
const E_FLG: &str = E_DELTA_INVALID_FLAGS;
const E_TRL: &str = E_DELTA_TRAILING_BYTES;
const E_TAG: &str = E_DELTA_INVALID_TAG;
const E_LIM: &str = E_DELTA_LIMIT_EXCEEDED;
const E_TR: &str = E_DELTA_TRUNCATED;
const E_ENC: &str = E_DELTA_ENCODE_FAILED;
const E_DUP: &str = E_DELTA_DUPLICATE_DECL;
const E_U8: &str = E_DELTA_INVALID_UTF8;
const E_VER: &str = E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION;
macro_rules! req_d {
    ($c:expr, $k:expr, $m:expr) => {
        ensure!($c, derr($k, $m))
    };
}
fn cap<T>(n: u32, rem: usize) -> Vec<T> {
    Vec::with_capacity((n as usize).min(rem))
}
pub_structs! {
    #[derive(Copy)]
    pub struct BinaryDeltaHeader {
        version: u16,
        flags: u16,
        base_closure_blake3: B3,
        base_decl_count: u32,
        delta_decl_count: u32,
        string_table_len: u32,
        name_table_len: u32,
        level_table_len: u32,
        expr_table_len: u32,
        delta_payload_blake3: B3,
    }
    #[derive(Copy)]
    pub struct DeltaRecRule {
        ctor: u32,
        nfields: u64,
        rhs: u32,
    }
    pub struct DeltaDecl {
        name: u32,
        kind: Ek,
        level_params: Vec<u32>,
        type_expr: u32,
        value_expr: Option<u32>,
        detail: Dd,
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DeltaNameEntry {
    Str { parent: u32, str_idx: u32 },
    Num { parent: u32, val: u64 },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DeltaLevel {
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DeltaExpr {
    BVar(u64),
    Sort(u32),
    Const {
        name: u32,
        us: Vec<u32>,
    },
    App {
        fn_expr: u32,
        arg_expr: u32,
    },
    Lam {
        binder_name: u32,
        binder_info: u8,
        ty: u32,
        body: u32,
    },
    ForallE {
        binder_name: u32,
        binder_info: u8,
        ty: u32,
        body: u32,
    },
    LetE {
        decl_name: u32,
        ty: u32,
        val: u32,
        body: u32,
        nondep: bool,
    },
    NatLit(u32),
    StrLit(u32),
    Proj {
        type_name: u32,
        idx: u64,
        struct_expr: u32,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeltaDeclDetail {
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
        rules: Vec<DeltaRecRule>,
        k: bool,
    },
}
sealed_record! {
    pub struct BinaryDeltaExport {
        cref header: BinaryDeltaHeader,
        copy wire_bytes_len: usize,
        ref strings: Vec<String> => [String],
        ref names: Vec<Dn> => [Dn],
        ref levels: Vec<Dl> => [Dl],
        ref exprs: Vec<De> => [De],
        ref decls: Vec<DeltaDecl> => [DeltaDecl],
    }
}
delegate_getters!(BinaryDeltaExport => header {
    copy base_closure_blake3: B3,
    copy base_decl_count: u32,
    copy delta_decl_count: u32,
    copy delta_payload_blake3: B3,
});
impl Exp {
    pub fn display_name(&self, mut idx: u32) -> String {
        use DeltaNameEntry::*;
        let (mut ch, mut out) = (Vec::with_capacity(8), String::new());
        for _ in 0..=MAX_DELTA_RECURSION_DEPTH {
            let Some(&e) = idx.checked_sub(1).and_then(|j| self.names.get(j as usize)) else {
                break;
            };
            ch.push(e);
            idx = match e {
                Str { parent, str_idx: _ } | Num { parent, val: _ } => parent,
            };
        }
        for (i, e) in ch.into_iter().rev().enumerate() {
            if i > 0 {
                out.push('.');
            }
            match e {
                Str { parent: _, str_idx } => out.push_str(
                    self.strings
                        .get(str_idx as usize)
                        .map_or("", String::as_str),
                ),
                Num { parent: _, val } => {
                    out.push('#');
                    out.push_str(&val.to_string());
                }
            }
        }
        out
    }
}
pub fn compute_base_closure_blake3(dag: &ExportDag, base_names: &S<String>) -> R<B3> {
    let n2i: M<String, u32> = dag
        .decl_order()
        .iter()
        .filter_map(|&nm| {
            let d = dag.names().display(nm);
            base_names.contains(&d).then_some((d, nm))
        })
        .collect();
    let (mut lm, mut em) = (M::new(), M::new());
    let mut dh = DH::new(
        dag,
        hash_domain(NLD1_BASE_CLOSURE_DIGEST_DOMAIN),
        &mut lm,
        &mut em,
    );
    hash_u64(&mut dh.h, base_names.len() as u64);
    for ns in base_names {
        let nm = n2i
            .get(ns)
            .copied()
            .ok_or_else(|| derr(E_ENC, format!("base `{ns}` absent")))?;
        let d = dag
            .get_decl(nm)
            .ok_or_else(|| derr(E_ENC, "base missing"))?;
        dh.full(OPTB_BASE_DECL_DIGEST_DOMAIN, d.name, d, Dhm::Nld1Closure)
            .map_err(|e| derr(E_ENC, e.message))?;
    }
    Ok(dh.finish())
}
pub fn compute_payload_blake3(hdr64: &[u8], pay: &[u8]) -> B3 {
    blake3_slices(&[NLD1_PAYLOAD_DIGEST_DOMAIN.as_bytes(), &[0], hdr64, pay])
}
pub fn is_valid_name_segment(s: &str) -> bool {
    is_valid_delta_str_segment(s.as_bytes())
}
fn map_nld1(e: Nld1CoreError) -> BinaryDeltaError {
    use Nld1CoreError as E;
    derr(
        match e {
            E::WireTooLarge
            | E::DeclCountExceedsMax
            | E::StringTableExceedsMax
            | E::NameTableExceedsMax
            | E::LevelTableExceedsMax
            | E::ExprTableExceedsMax => E_LIM,
            E::TruncatedHeader
            | E::SectionOverflow
            | E::SectionOutOfBounds
            | E::SectionNotContiguous
            | E::TruncatedPayload => E_TR,
            E::BadMagic => E_MAG,
            E::UnsupportedVersion => E_UV,
            E::NonZeroFlags => E_FLG,
            E::LengthNotExhausted | E::TrailingBytes => E_TRL,
        },
        format!("NLD1:{e:?}"),
    )
}
fn map_bd(e: BdCoreError) -> BinaryDeltaError {
    use BdCoreError as E;
    derr(
        match e {
            E::BadMagic => E_MAG,
            E::UnsupportedVersion => E_UV,
            E::NonZeroFlags => E_FLG,
            E::WireTooLarge | E::SectionCountExceedsMax | E::HeaderPayloadOverflow => E_LIM,
            E::TruncatedHeader
            | E::TruncatedPayload
            | E::OffsetOutOfBounds
            | E::Uleb128Truncated => E_TR,
            E::TrailingBytes => E_TRL,
            E::ZeroSections | E::InvalidMaxBytes | E::Uleb128Overflow | E::Uleb128NonCanonical => {
                E_TAG
            }
        },
        format!("NLD1c:{e:?}"),
    )
}
struct Cur<'a> {
    b: &'a [u8],
    p: usize,
}
impl<'a> Cur<'a> {
    fn rem(&self) -> usize {
        self.b.len().saturating_sub(self.p)
    }
    fn sl(&mut self, len: usize) -> R<&'a [u8]> {
        let end = validate_nld1_cursor_advance(self.p, len, self.b.len()).map_err(map_nld1)?;
        let s = self.b.get(self.p..end).ok_or_else(|| derr(E_TR, "EOF"))?;
        self.p = end;
        Ok(s)
    }
    fn u8(&mut self) -> R<u8> {
        self.sl(1).map(|s| s[0])
    }
    fn tag<T: Copy>(&mut self, ts: &[T], m: &str) -> R<T> {
        ts.get(self.u8()? as usize)
            .copied()
            .ok_or_else(|| derr(E_TAG, m))
    }
    fn bool(&mut self) -> R<bool> {
        self.tag(&[false, true], "bool")
    }
    fn vi(&mut self, mb: usize) -> R<u64> {
        let (v, nx) = decode_uleb128_bounded(self.b, self.p, mb).map_err(map_bd)?;
        self.p = nx;
        Ok(v)
    }
    fn v32(&mut self) -> R<u32> {
        u32::try_from(self.vi(ULEB128_MAX_BYTES_U32)?).map_err(|_| derr(E_TAG, "u32 ovf"))
    }
    fn v64(&mut self) -> R<u64> {
        self.vi(ULEB128_MAX_BYTES_U64)
    }
    fn v64s<const N: usize>(&mut self) -> R<[u64; N]> {
        let mut out = [0u64; N];
        for s in &mut out {
            *s = self.v64()?;
        }
        Ok(out)
    }
    fn vec<T>(&mut self, mut f: impl FnMut(&mut Self) -> R<T>) -> R<Vec<T>> {
        let len = self.v32()? as usize;
        req_d!(len <= MAX_DELTA_LIST_ITEMS, E_LIM, "list");
        (0..len).map(|_| f(self)).collect()
    }
    fn idx(&mut self, min: u32, max: u32, ex: bool) -> R<u32> {
        let i = self.v32()?;
        req_d!(
            i >= min && if ex { i < max } else { i <= max },
            E_DELTA_INVALID_INDEX,
            "OOB"
        );
        Ok(i)
    }
    fn lt(&mut self, max: u32) -> R<u32> {
        self.idx(0, max, true)
    }
    fn le(&mut self, max: u32) -> R<u32> {
        self.idx(0, max, false)
    }
    fn nz(&mut self, max: u32) -> R<u32> {
        self.idx(1, max, false)
    }
    fn p(&mut self, max: u32) -> R<(u32, u32)> {
        Ok((self.lt(max)?, self.lt(max)?))
    }
    fn nzs(&mut self, max: u32) -> R<Vec<u32>> {
        self.vec(|c| c.nz(max))
    }
    fn tbl<T>(&self, n: u32) -> (usize, Vec<T>, Vec<u16>) {
        (self.p, cap(n, self.rem()), cap(n, self.rem()))
    }
}
fn chk_d(d: usize) -> R<u16> {
    req_d!(
        d <= MAX_DELTA_RECURSION_DEPTH,
        E_DELTA_DEPTH_EXCEEDED,
        "depth"
    );
    Ok(d as u16)
}
fn d1(ds: &[u16], i: u32) -> usize {
    i.checked_sub(1).map_or(0, |j| usize::from(ds[j as usize]))
}
pub fn decode_binary_delta_export(b: &[u8]) -> R<Exp> {
    decode_binary_delta_export_with_limit(b, MAX_DELTA_WIRE_BYTES)
}
pub fn decode_binary_delta_export_with_limit(b: &[u8], max_b: usize) -> R<Exp> {
    use {DeltaExpr::*, DeltaLevel::*, DeltaNameEntry::*};
    let env = parse_nld1_header_envelope(b, max_b).map_err(map_nld1)?;
    let hdr = verify_nld1_header_envelope(
        &[b[0], b[1], b[2], b[3]],
        env.version,
        env.flags,
        5,
        env.payload_len as u64,
        env.total_len as u64,
    )
    .map_err(map_bd)?;
    let (poff, tlen, nl, ll, el) = (
        hdr.header_len() as usize,
        hdr.total_bytes() as usize,
        env.name_table_len,
        env.level_table_len,
        env.expr_table_len,
    );
    let he = || derr(E_TR, "hdr");
    let (bcb, dpb) = (
        read_arr_with(b, 8, he)?,
        read_arr_with(b, NLD1_HEADER_PREFIX_BYTES, he)?,
    );
    req_d!(
        compute_payload_blake3(&b[..NLD1_HEADER_PREFIX_BYTES], &b[poff..tlen]) == dpb,
        E_DELTA_PAYLOAD_HASH_MISMATCH,
        "hash"
    );
    validate_nld1_table_bounds(env).map_err(map_nld1)?;
    let mut c = Cur { b, p: poff };
    let mut strings = cap(env.string_table_len, c.rem());
    for _ in 0..env.string_table_len {
        let slen = c.v32()? as usize;
        req_d!(slen <= MAX_DELTA_STRING_BYTES, E_LIM, "str");
        strings.push(
            core::str::from_utf8(c.sl(slen)?)
                .map_err(|_| derr(E_U8, "UTF-8"))?
                .to_string(),
        );
    }
    let sl = strings.len() as u32;
    let (se, mut names, mut nd) = c.tbl(nl);
    for i in 1..=nl {
        let (t, parent) = (c.u8()?, c.lt(i)?);
        nd.push(chk_d(d1(&nd, parent) + 1)?);
        names.push(match t {
            1 => {
                let str_idx = c.lt(sl)?;
                req_d!(
                    is_valid_name_segment(&strings[str_idx as usize]),
                    E_U8,
                    "seg"
                );
                Str { parent, str_idx }
            }
            2 => Num {
                parent,
                val: c.v64()?,
            },
            _ => return Err(derr(E_TAG, "name")),
        });
    }
    let (ne1, mut levels, mut ld) = c.tbl(ll);
    for i in 1..=ll {
        let (l, d) = match c.u8()? {
            1 => {
                let a = c.lt(i)?;
                (Succ(a), d1(&ld, a) + 1)
            }
            t @ (2 | 3) => {
                let (a, b) = c.p(i)?;
                (
                    if t == 2 { Max(a, b) } else { IMax(a, b) },
                    d1(&ld, a).max(d1(&ld, b)) + 1,
                )
            }
            4 => (Param(c.nz(nl)?), 1),
            _ => return Err(derr(E_TAG, "level")),
        };
        ld.push(chk_d(d)?);
        levels.push(l);
    }
    let (le, mut exprs, mut ed) = c.tbl(el);
    for i in 0..el {
        let d0 = |x: u32| usize::from(ed[x as usize]);
        let (e, d) = match c.u8()? {
            0 => (BVar(c.v64()?), 1),
            1 => (Sort(c.le(ll)?), 1),
            2 => (
                Const {
                    name: c.nz(nl)?,
                    us: c.vec(|x| x.le(ll))?,
                },
                1,
            ),
            3 => {
                let (fn_expr, arg_expr) = c.p(i)?;
                (App { fn_expr, arg_expr }, d0(fn_expr).max(d0(arg_expr)) + 1)
            }
            t @ (4 | 5) => {
                let (binder_name, binder_info) = (c.le(nl)?, c.u8()?);
                req_d!(binder_info <= 3, E_TAG, "binder");
                let (ty, body) = c.p(i)?;
                (
                    if t == 4 {
                        Lam {
                            binder_name,
                            binder_info,
                            ty,
                            body,
                        }
                    } else {
                        ForallE {
                            binder_name,
                            binder_info,
                            ty,
                            body,
                        }
                    },
                    d0(ty).max(d0(body)) + 1,
                )
            }
            6 => {
                let (decl_name, nondep, ty, (val, body)) =
                    (c.le(nl)?, c.bool()?, c.lt(i)?, c.p(i)?);
                (
                    LetE {
                        decl_name,
                        ty,
                        val,
                        body,
                        nondep,
                    },
                    d0(ty).max(d0(val)).max(d0(body)) + 1,
                )
            }
            7 => {
                let si = c.lt(sl)?;
                req_d!(
                    is_canonical_decimal_nat(&strings[si as usize]),
                    E_DELTA_INVALID_NAT_LIT,
                    "nat"
                );
                (NatLit(si), 1)
            }
            8 => (StrLit(c.lt(sl)?), 1),
            9 => {
                let (type_name, idx, struct_expr) = (c.nz(nl)?, c.v64()?, c.lt(i)?);
                (
                    Proj {
                        type_name,
                        idx,
                        struct_expr,
                    },
                    d0(struct_expr) + 1,
                )
            }
            _ => return Err(derr(E_TAG, "expr")),
        };
        ed.push(chk_d(d)?);
        exprs.push(e);
    }
    const KS: [Ek; 8] = [
        Ek::Axiom,
        Ek::Def,
        Ek::Thm,
        Ek::Opaque,
        Ek::Quot,
        Ek::Ind,
        Ek::Ctor,
        Ek::Rec,
    ];
    const QS: [Qk; 4] = [Qk::Type, Qk::Ctor, Qk::Lift, Qk::Ind];
    let (ee, mut decls, mut sn) = (c.p, cap(env.delta_decl_count, c.rem()), S::new());
    for _ in 0..env.delta_decl_count {
        let kind = c.tag(&KS, "decl")?;
        let name = c.nz(nl)?;
        req_d!(sn.insert(name), E_DUP, "dup");
        let (level_params, type_expr) = (c.nzs(nl)?, c.lt(el)?);
        let (value_expr, detail) = match kind {
            Ek::Axiom => (None, Dd::Axiom),
            Ek::Thm | Ek::Opaque => (
                Some(c.lt(el)?),
                if kind == Ek::Thm { Dd::Thm } else { Dd::Opaque },
            ),
            Ek::Def => (
                Some(c.lt(el)?),
                Dd::Def {
                    hints: match c.u8()? {
                        0 => Rh::Opaque,
                        1 => Rh::Abbrev,
                        2 => Rh::Regular(c.v32()?),
                        _ => return Err(derr(E_TAG, "hint")),
                    },
                },
            ),
            Ek::Quot => (
                None,
                Dd::Quot {
                    quot_kind: c.tag(&QS, "quot")?,
                },
            ),
            Ek::Ind => {
                let ([num_params, num_indices], all, ctors, f) =
                    (c.v64s()?, c.nzs(nl)?, c.nzs(nl)?, c.u8()?);
                req_d!(f <= 3, E_TAG, "ind");
                (
                    None,
                    Dd::Ind {
                        num_params,
                        num_indices,
                        all,
                        ctors,
                        is_rec: (f & 1) != 0,
                        is_reflexive: (f & 2) != 0,
                        num_nested: c.v64()?,
                    },
                )
            }
            Ek::Ctor => {
                let (induct, [cidx, num_params, num_fields]) = (c.nz(nl)?, c.v64s()?);
                (
                    None,
                    Dd::Ctor {
                        induct,
                        cidx,
                        num_params,
                        num_fields,
                    },
                )
            }
            Ek::Rec => {
                let (all, [num_params, num_indices, num_motives, num_minors], k) =
                    (c.nzs(nl)?, c.v64s()?, c.bool()?);
                let rules = c.vec(|x| {
                    Ok(DeltaRecRule {
                        ctor: x.nz(nl)?,
                        nfields: x.v64()?,
                        rhs: x.lt(el)?,
                    })
                })?;
                (
                    None,
                    Dd::Rec {
                        all,
                        num_params,
                        num_indices,
                        num_motives,
                        num_minors,
                        rules,
                        k,
                    },
                )
            }
        };
        decls.push(DeltaDecl {
            name,
            kind,
            level_params,
            type_expr,
            value_expr,
            detail,
        });
    }
    validate_nld1_contiguous_sections(poff, tlen, &[se, ne1, le, ee, c.p]).map_err(map_nld1)?;
    validate_nld1_stream_exhaustion(c.p, tlen).map_err(map_nld1)?;
    let dec = Exp {
        header: BinaryDeltaHeader {
            version: hdr.version(),
            flags: hdr.flags(),
            base_closure_blake3: bcb,
            base_decl_count: env.base_decl_count,
            delta_decl_count: env.delta_decl_count,
            string_table_len: env.string_table_len,
            name_table_len: nl,
            level_table_len: ll,
            expr_table_len: el,
            delta_payload_blake3: dpb,
        },
        wire_bytes_len: b.len(),
        strings,
        names,
        levels,
        exprs,
        decls,
    };
    let mut sd = S::new();
    for d in &dec.decls {
        req_d!(sd.insert(dec.display_name(d.name)), E_DUP, "dup name");
    }
    Ok(dec)
}
sealed_record! {
    #[derive(Copy, PartialOrd, Ord)]
    pub struct ProducerLeanVersion {
        copy major: u16,
        copy minor: u16,
        copy patch: u16,
    }
}
fn ensure_ver(a: Ver, r: Ver, ctx: &str) -> R<()> {
    req_d!(a >= r, E_VER, format!("{ctx}: {a} < {r}"));
    Ok(())
}
impl Ver {
    pub const LEAN_4_35_0: Self = Self {
        major: MIN_PRODUCER_LEAN_MAJOR,
        minor: MIN_PRODUCER_LEAN_MINOR,
        patch: MIN_PRODUCER_LEAN_PATCH,
    };
    pub fn new(major: u16, minor: u16, patch: u16) -> R<Self> {
        let v = Self {
            major,
            minor,
            patch,
        };
        ensure_ver(v, Self::LEAN_4_35_0, "ver")?;
        Ok(v)
    }
    pub fn parse_strict(raw: &str) -> R<Self> {
        let (mut ps, mut ns) = (raw.split('.'), [0u16; 3]);
        for s in &mut ns {
            *s = ps
                .next()
                .filter(|x| is_canonical_decimal_nat(x))
                .and_then(|x| x.parse().ok())
                .ok_or_else(|| derr(E_VER, "bad ver"))?;
        }
        req_d!(ps.next().is_none(), E_VER, "bad ver");
        Self::new(ns[0], ns[1], ns[2])
    }
    pub fn meets_minimum(self, min: Self) -> bool {
        self >= min
    }
}
impl fmt::Display for Ver {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}.{}", self.major, self.minor, self.patch)
    }
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SemProfileId(String);
impl SemProfileId {
    pub fn new(raw: impl Into<String>) -> R<Self> {
        let s = raw.into();
        req_d!(
            !s.is_empty()
                && s.len() <= MAX_SEM_PROFILE_ID_BYTES
                && !s.contains("..")
                && s.bytes().all(
                    |b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b':' | b'/' | b'-')
                ),
            E_NLD1_INVALID_PROFILE_ID,
            "bad SemProfileId"
        );
        Ok(Self(s))
    }
    pub fn as_str(&self) -> &str {
        &self.0
    }
}
impl fmt::Display for SemProfileId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}
sealed_record! {
    pub struct PinnedBaseProfile {
        ref profile_id: SemProfileId,
        copy min_producer_version: Ver,
        copy base_closure_blake3: B3,
        copy base_decl_count: u32,
    }
}
impl Prof {
    pub fn new(
        profile_id: SemProfileId,
        min_producer_version: Ver,
        base_closure_blake3: B3,
        base_decl_count: u32,
    ) -> R<Self> {
        req_d!(
            nz32(&base_closure_blake3),
            E_DELTA_BASE_CLOSURE_MISMATCH,
            "zero closure"
        );
        ensure_ver(min_producer_version, Ver::LEAN_4_35_0, "min_ver")?;
        Ok(Self {
            profile_id,
            min_producer_version,
            base_closure_blake3,
            base_decl_count,
        })
    }
}
sealed_record! {
    pub struct BaseProfileAllowlist {
        ref profiles: Vec<Prof> => [Prof],
        copy table_digest_blake3: B3,
    }
}
pub type BaseClosureProfileTable = BaseProfileAllowlist;
impl BaseProfileAllowlist {
    pub fn new(mut ps: Vec<Prof>) -> R<Self> {
        req_d!(!ps.is_empty(), E_NLD1_PROFILE_TABLE_EMPTY, "empty");
        req_d!(
            ps.len() <= MAX_BASE_PROFILE_ALLOWLIST_ENTRIES,
            E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED,
            "cap"
        );
        ps.sort_by(|a, b| a.profile_id.cmp(&b.profile_id));
        let (mut si, mut sc, mut h) = (
            S::new(),
            S::new(),
            H::dom(NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN),
        );
        h.u64(ps.len() as u64);
        for p in &ps {
            req_d!(
                si.insert(p.profile_id.as_str())
                    && sc.insert((p.base_closure_blake3, p.base_decl_count)),
                E_NLD1_DUPLICATE_BASE_PROFILE,
                "dup"
            );
            h.ls(p.profile_id.as_str());
            let v = p.min_producer_version;
            for x in [v.major, v.minor, v.patch] {
                h.u(&x.to_le_bytes());
            }
            h.u(&p.base_closure_blake3).u32(p.base_decl_count);
        }
        Ok(Self {
            profiles: ps,
            table_digest_blake3: h.fin(),
        })
    }
    pub fn get_by_profile_id(&self, id: &SemProfileId) -> Option<&Prof> {
        self.profiles
            .binary_search_by(|p| p.profile_id.cmp(id))
            .ok()
            .map(|i| &self.profiles[i])
    }
    pub fn admit_delta(&self, d: &Exp, ver: Ver) -> R<&Prof> {
        ensure_ver(ver, Ver::LEAN_4_35_0, "producer")?;
        let p = self
            .profiles
            .iter()
            .find(|p| {
                p.base_closure_blake3 == d.base_closure_blake3()
                    && p.base_decl_count == d.base_decl_count()
            })
            .ok_or_else(|| derr(E_NLD1_UNKNOWN_BASE_PROFILE, "unknown base"))?;
        ensure_ver(ver, p.min_producer_version, "min")?;
        Ok(p)
    }
    pub fn admit_wire_bytes(&self, w: &[u8], ver: Ver) -> R<(Exp, &Prof)> {
        let d = decode_binary_delta_export(w)?;
        let p = self.admit_delta(&d, ver)?;
        Ok((d, p))
    }
}
