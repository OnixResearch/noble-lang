#![forbid(unsafe_code)]
use crate::{
    npkg_core::{pub_consts, read_arr_with},
    option_b_dag::{t::*, *},
    recipe::*,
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
pub_codes!(
    E_DELTA_INVALID_MAGIC => EM,
    E_DELTA_UNSUPPORTED_VERSION => EU,
    E_DELTA_INVALID_FLAGS => EF,
    E_DELTA_TRUNCATED => ER,
    E_DELTA_TRAILING_BYTES => EL,
    E_DELTA_PAYLOAD_HASH_MISMATCH => EH,
    E_DELTA_LIMIT_EXCEEDED => EX,
    E_DELTA_INVALID_TAG => ET,
    E_DELTA_INVALID_UTF8 => E8,
    E_DELTA_INVALID_INDEX => EI,
    E_DELTA_INVALID_NAT_LIT => EN,
    E_DELTA_DUPLICATE_DECL => ED,
    E_DELTA_SHADOWS_BASE_DECL,
    E_DELTA_BASE_CLOSURE_MISMATCH => EB,
    E_DELTA_FORBIDDEN_AXIOM,
    E_DELTA_UNPINNED_NESTED_INDUCTIVE,
    E_DELTA_DEPTH_EXCEEDED => EP,
    E_DELTA_ENCODE_FAILED => EE,
    E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION => EV,
    E_NLD1_INVALID_PROFILE_ID => EIP,
    E_NLD1_DUPLICATE_BASE_PROFILE => EDP,
    E_NLD1_UNKNOWN_BASE_PROFILE => EUP,
    E_NLD1_PROFILE_TABLE_EMPTY => EEP,
    E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED => ELP,
);
define_coded_error!(BinaryDeltaError, fn derr);
type R<T = ()> = Result<T, BinaryDeltaError>;
type Dn = DeltaNameEntry;
type Dd = DeltaDeclDetail;
type Ver = ProducerLeanVersion;
type Prof = PinnedBaseProfile;
type Exp = BinaryDeltaExport;
fn de(k: &'static str) -> BinaryDeltaError {
    derr(k, "")
}
macro_rules! oe {
    ($v:expr, $k:expr) => {
        $v.ok_or_else(|| de($k))
    };
}
macro_rules! rk {
    ($c:expr, $k:expr) => {
        ensure!($c, de($k))
    };
}
fn cap<T>(n: u32, rem: U) -> V<T> {
    V::with_capacity((n as U).min(rem))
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
    pub struct DeltaRecRule { ctor: u32, nfields: u64, rhs: u32 }
    pub struct DeltaDecl {
        name: u32,
        kind: Ek,
        level_params: V3,
        type_expr: u32,
        value_expr: O<u32>,
        detail: Dd,
    }
}
der_c! {
    #[derive(PartialOrd, Ord)]
    pub enum DeltaNameEntry { Str { parent: u32, str_idx: u32 }, Num { parent: u32, val: u64 } }
    #[derive(PartialOrd, Ord)]
    pub enum DeltaLevel { Succ(u32), Max(u32, u32), IMax(u32, u32), Param(u32) }
}
der_eq! {
    #[derive(PartialOrd, Ord)]
    pub enum DeltaExpr {
        BVar(u64),
        Sort(u32),
        Const { name: u32, us: V3 },
        App { fn_expr: u32, arg_expr: u32 },
        Lam { binder_name: u32, binder_info: u8, ty: u32, body: u32 },
        ForallE { binder_name: u32, binder_info: u8, ty: u32, body: u32 },
        LetE { decl_name: u32, ty: u32, val: u32, body: u32, nondep: B },
        NatLit(u32),
        StrLit(u32),
        Proj { type_name: u32, idx: u64, struct_expr: u32 },
    }
    pub enum DeltaDeclDetail {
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
            rules: V<DeltaRecRule>,
            k: B,
        },
    }
    #[derive(PartialOrd, Ord)]
    pub struct SemProfileId(String);
}
sealed_record! {
    pub struct BinaryDeltaExport {
        cref header: BinaryDeltaHeader,
        copy wire_bytes_len: U,
        ref strings: V<String> => [String],
        ref names: V<Dn> => [Dn],
        ref levels: V<DeltaLevel> => [DeltaLevel],
        ref exprs: V<DeltaExpr> => [DeltaExpr],
        ref decls: V<DeltaDecl> => [DeltaDecl],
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
        let (mut ch, mut out) = (V::with_capacity(8), String::new());
        for _ in 0..=MAX_DELTA_RECURSION_DEPTH {
            let Some(&e) = idx.checked_sub(1).and_then(|j| self.names.get(j as U)) else {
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
                Str { parent: _, str_idx } => {
                    out.push_str(self.strings.get(str_idx as U).map_or("", String::as_str))
                }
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
        let nm = oe!(n2i.get(ns).copied(), EE)?;
        let d = oe!(dag.get_decl(nm), EE)?;
        dh.full(OPTB_BASE_DECL_DIGEST_DOMAIN, d.name, d, Dhm::Nld1Closure)
            .map_err(|e| derr(EE, e.message))?;
    }
    Ok(dh.finish())
}
pub fn compute_payload_blake3(hdr64: &[u8], pay: &[u8]) -> B3 {
    blake3_slices(&[NLD1_PAYLOAD_DIGEST_DOMAIN.as_bytes(), &[0], hdr64, pay])
}
pub fn is_valid_name_segment(s: &str) -> B {
    is_valid_delta_str_segment(s.as_bytes())
}
fn mn<T>(r: Result<T, Nld1CoreError>) -> R<T> {
    use Nld1CoreError::*;
    r.map_err(|e| {
        de(match e {
            WireTooLarge
            | DeclCountExceedsMax
            | StringTableExceedsMax
            | NameTableExceedsMax
            | LevelTableExceedsMax
            | ExprTableExceedsMax => EX,
            TruncatedHeader | SectionOverflow | SectionOutOfBounds | SectionNotContiguous
            | TruncatedPayload => ER,
            BadMagic => EM,
            UnsupportedVersion => EU,
            NonZeroFlags => EF,
            LengthNotExhausted | TrailingBytes => EL,
        })
    })
}
fn mb<T>(r: Result<T, BdCoreError>) -> R<T> {
    use BdCoreError::*;
    r.map_err(|e| {
        de(match e {
            BadMagic => EM,
            UnsupportedVersion => EU,
            NonZeroFlags => EF,
            WireTooLarge | SectionCountExceedsMax | HeaderPayloadOverflow => EX,
            TruncatedHeader | TruncatedPayload | OffsetOutOfBounds | Uleb128Truncated => ER,
            TrailingBytes => EL,
            ZeroSections | InvalidMaxBytes | Uleb128Overflow | Uleb128NonCanonical => ET,
        })
    })
}
struct Cur<'a> {
    b: &'a [u8],
    p: U,
}
impl<'a> Cur<'a> {
    im! {
        c;
        rem() -> U => c.b.len().saturating_sub(c.p);
    }
    fn sl(&mut self, len: U) -> R<&'a [u8]> {
        let end = mn(validate_nld1_cursor_advance(self.p, len, self.b.len()))?;
        let s = oe!(self.b.get(self.p..end), ER)?;
        self.p = end;
        Ok(s)
    }
    fn vi(&mut self, mb_: U) -> R<u64> {
        let (v, nx) = mb(decode_uleb128_bounded(self.b, self.p, mb_))?;
        self.p = nx;
        Ok(v)
    }
    im! {
        mut c;
        u8() -> R<u8> => c.sl(1).map(|s| s[0]);
        bool() -> R<B> => c.tag(&[false, true]);
        v32() -> R<u32> => u32::try_from(c.vi(ULEB128_MAX_BYTES_U32)?).map_err(|_| de(ET));
        v64() -> R<u64> => c.vi(ULEB128_MAX_BYTES_U64);
        idx(min: u32, max: u32, ex: B) -> R<u32> => { let i = c.v32()?; rk!(i >= min && if ex { i < max } else { i <= max }, EI); Ok(i) };
        lt(m: u32) -> R<u32> => c.idx(0, m, true);
        le(m: u32) -> R<u32> => c.idx(0, m, false);
        nz(m: u32) -> R<u32> => c.idx(1, m, false);
        p(m: u32) -> R<(u32, u32)> => Ok((c.lt(m)?, c.lt(m)?));
        nzs(m: u32) -> R<V3> => c.vec(|x| x.nz(m));
    }
    fn tag<T: Copy>(&mut self, ts: &[T]) -> R<T> {
        oe!(ts.get(self.u8()? as U).copied(), ET)
    }
    fn v64s<const N: U>(&mut self) -> R<[u64; N]> {
        let mut out = [0u64; N];
        for s in &mut out {
            *s = self.v64()?;
        }
        Ok(out)
    }
    fn vec<T>(&mut self, mut f: impl FnMut(&mut Self) -> R<T>) -> R<V<T>> {
        let len = self.v32()? as U;
        rk!(len <= MAX_DELTA_LIST_ITEMS, EX);
        (0..len).map(|_| f(self)).collect()
    }
    fn tbl<T>(&self, n: u32) -> (U, V<T>, V<u16>) {
        (self.p, cap(n, self.rem()), cap(n, self.rem()))
    }
}
fn chk_d(d: U) -> R<u16> {
    rk!(d <= MAX_DELTA_RECURSION_DEPTH, EP);
    Ok(d as u16)
}
fn d1(ds: &[u16], i: u32) -> U {
    i.checked_sub(1).map_or(0, |j| U::from(ds[j as U]))
}
pub fn decode_binary_delta_export(b: &[u8]) -> R<Exp> {
    decode_binary_delta_export_with_limit(b, MAX_DELTA_WIRE_BYTES)
}
pub fn decode_binary_delta_export_with_limit(b: &[u8], max_b: U) -> R<Exp> {
    use {Dd as D, DeltaExpr::*, DeltaLevel::*, DeltaNameEntry::*, ExportDeclKind::*};
    let env = mn(parse_nld1_header_envelope(b, max_b))?;
    let hdr = mb(verify_nld1_header_envelope(
        &[b[0], b[1], b[2], b[3]],
        env.version,
        env.flags,
        5,
        env.payload_len as u64,
        env.total_len as u64,
    ))?;
    let (poff, tlen, nl, ll, el, he) = (
        hdr.header_len() as U,
        hdr.total_bytes() as U,
        env.name_table_len,
        env.level_table_len,
        env.expr_table_len,
        || de(ER),
    );
    let (bcb, dpb) = (
        read_arr_with(b, 8, he)?,
        read_arr_with(b, NLD1_HEADER_PREFIX_BYTES, he)?,
    );
    rk!(
        compute_payload_blake3(&b[..NLD1_HEADER_PREFIX_BYTES], &b[poff..tlen]) == dpb,
        EH
    );
    mn(validate_nld1_table_bounds(env))?;
    let mut c = Cur { b, p: poff };
    let mut strings = cap(env.string_table_len, c.rem());
    for _ in 0..env.string_table_len {
        let slen = c.v32()? as U;
        rk!(slen <= MAX_DELTA_STRING_BYTES, EX);
        strings.push(
            core::str::from_utf8(c.sl(slen)?)
                .map_err(|_| de(E8))?
                .to_string(),
        );
    }
    let (sl, (se, mut names, mut nd)) = (strings.len() as u32, c.tbl(nl));
    for i in 1..=nl {
        let (t, parent) = (c.u8()?, c.lt(i)?);
        nd.push(chk_d(d1(&nd, parent) + 1)?);
        names.push(match t {
            1 => {
                let str_idx = c.lt(sl)?;
                rk!(is_valid_name_segment(&strings[str_idx as U]), E8);
                Str { parent, str_idx }
            }
            2 => Num {
                parent,
                val: c.v64()?,
            },
            _ => return Err(de(ET)),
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
            _ => return Err(de(ET)),
        };
        ld.push(chk_d(d)?);
        levels.push(l);
    }
    let (le, mut exprs, mut ed) = c.tbl(el);
    for i in 0..el {
        let d0 = |x: u32| U::from(ed[x as U]);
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
                rk!(binder_info <= 3, ET);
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
                rk!(is_canonical_decimal_nat(&strings[si as U]), EN);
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
            _ => return Err(de(ET)),
        };
        ed.push(chk_d(d)?);
        exprs.push(e);
    }
    let (ee, mut decls, mut sn) = (c.p, cap(env.delta_decl_count, c.rem()), S::new());
    for _ in 0..env.delta_decl_count {
        let (kind, name) = (
            c.tag(&[Axiom, Def, Thm, Opaque, Quot, Ind, Ctor, Rec])?,
            c.nz(nl)?,
        );
        rk!(sn.insert(name), ED);
        let (level_params, type_expr) = (c.nzs(nl)?, c.lt(el)?);
        let (value_expr, detail) = match kind {
            Axiom => (None, D::Axiom),
            Thm | Opaque => (
                Some(c.lt(el)?),
                if kind == Thm { D::Thm } else { D::Opaque },
            ),
            Def => (
                Some(c.lt(el)?),
                D::Def {
                    hints: match c.u8()? {
                        0 => Rh::Opaque,
                        1 => Rh::Abbrev,
                        2 => Rh::Regular(c.v32()?),
                        _ => return Err(de(ET)),
                    },
                },
            ),
            Quot => (
                None,
                D::Quot {
                    quot_kind: c.tag(&[Qk::Type, Qk::Ctor, Qk::Lift, Qk::Ind])?,
                },
            ),
            Ind => {
                let ([num_params, num_indices], all, ctors, f) =
                    (c.v64s()?, c.nzs(nl)?, c.nzs(nl)?, c.u8()?);
                rk!(f <= 3, ET);
                (
                    None,
                    D::Ind {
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
            Ctor => {
                let (induct, [cidx, num_params, num_fields]) = (c.nz(nl)?, c.v64s()?);
                (
                    None,
                    D::Ctor {
                        induct,
                        cidx,
                        num_params,
                        num_fields,
                    },
                )
            }
            Rec => {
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
                    D::Rec {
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
    mn(validate_nld1_contiguous_sections(
        poff,
        tlen,
        &[se, ne1, le, ee, c.p],
    ))?;
    mn(validate_nld1_stream_exhaustion(c.p, tlen))?;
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
    rk!(
        dec.decls
            .iter()
            .all(|d| sd.insert(dec.display_name(d.name))),
        ED
    );
    Ok(dec)
}
sealed_record! {
    #[derive(Copy, PartialOrd, Ord)]
    pub struct ProducerLeanVersion { copy major: u16, copy minor: u16, copy patch: u16 }
}
fn ck_ver(a: Ver, r: Ver) -> R {
    rk!(a >= r, EV);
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
        ck_ver(v, Self::LEAN_4_35_0)?;
        Ok(v)
    }
    pub fn parse_strict(raw: &str) -> R<Self> {
        let (mut ps, mut ns) = (raw.split('.'), [0u16; 3]);
        for s in &mut ns {
            *s = oe!(
                ps.next()
                    .filter(|x| is_canonical_decimal_nat(x))
                    .and_then(|x| x.parse().ok()),
                EV
            )?;
        }
        rk!(ps.next().is_none(), EV);
        Self::new(ns[0], ns[1], ns[2])
    }
    im! { val v; pub meets_minimum(min: Self) -> B => v >= min; }
}
impl fmt::Display for Ver {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}.{}", self.major, self.minor, self.patch)
    }
}
impl SemProfileId {
    pub fn new(raw: impl Into<String>) -> R<Self> {
        let s = raw.into();
        rk!(
            !s.is_empty()
                && s.len() <= MAX_SEM_PROFILE_ID_BYTES
                && !s.contains("..")
                && s.bytes().all(
                    |b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b':' | b'/' | b'-')
                ),
            EIP
        );
        Ok(Self(s))
    }
    im! { s; pub as_str() -> &str => &s.0; }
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
        rk!(nz32(&base_closure_blake3), EB);
        ck_ver(min_producer_version, Ver::LEAN_4_35_0)?;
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
        ref profiles: V<Prof> => [Prof],
        copy table_digest_blake3: B3,
    }
}
pub type BaseClosureProfileTable = BaseProfileAllowlist;
impl BaseProfileAllowlist {
    pub fn new(mut ps: V<Prof>) -> R<Self> {
        rk!(!ps.is_empty(), EEP);
        rk!(ps.len() <= MAX_BASE_PROFILE_ALLOWLIST_ENTRIES, ELP);
        ps.sort_by(|a, b| a.profile_id.cmp(&b.profile_id));
        let (mut si, mut sc, mut h) = (
            S::new(),
            S::new(),
            H::dom(NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN),
        );
        h.u64(ps.len() as u64);
        for p in &ps {
            rk!(
                si.insert(p.profile_id.as_str())
                    && sc.insert((p.base_closure_blake3, p.base_decl_count)),
                EDP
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
    im! {
        s;
        pub get_by_profile_id(id: &SemProfileId) -> O<&Prof> => s.profiles.binary_search_by(|p| p.profile_id.cmp(id)).ok().map(|i| &s.profiles[i]);
        pub admit_delta(d: &Exp, ver: Ver) -> R<&Prof> => {
            ck_ver(ver, Ver::LEAN_4_35_0)?;
            let p = oe!(
                s.profiles.iter().find(|p| p.base_closure_blake3 == d.base_closure_blake3() && p.base_decl_count == d.base_decl_count()),
                EUP
            )?;
            ck_ver(ver, p.min_producer_version)?;
            Ok(p)
        };
        pub admit_wire_bytes(w: &[u8], ver: Ver) -> R<(Exp, &Prof)> => { let d = decode_binary_delta_export(w)?; let p = s.admit_delta(&d, ver)?; Ok((d, p)) };
    }
}
