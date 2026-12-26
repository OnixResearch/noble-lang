#![forbid(unsafe_code)]
use crate::{
    npkg_core::{pub_consts, read_arr_with},
    option_b_dag::{t::*, *},
    recipe::*,
};
use core::fmt::{Display, Formatter, Result as Fr};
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
    U:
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
        NAME_TAG_STR = 1, NAME_TAG_NUM = 2,
        LEVEL_TAG_SUCC = 1, LEVEL_TAG_MAX = 2, LEVEL_TAG_IMAX = 3, LEVEL_TAG_PARAM = 4,
        EXPR_TAG_BVAR = 0, EXPR_TAG_SORT = 1, EXPR_TAG_CONST = 2, EXPR_TAG_APP = 3,
        EXPR_TAG_LAM = 4, EXPR_TAG_FORALL = 5, EXPR_TAG_LET = 6, EXPR_TAG_NAT_LIT = 7,
        EXPR_TAG_STR_LIT = 8, EXPR_TAG_PROJ = 9,
        DECL_TAG_AXIOM = 0, DECL_TAG_DEF = 1, DECL_TAG_THM = 2, DECL_TAG_OPAQUE = 3,
        DECL_TAG_QUOT = 4, DECL_TAG_IND = 5, DECL_TAG_CTOR = 6, DECL_TAG_REC = 7,
        HINT_TAG_OPAQUE = 0, HINT_TAG_ABBREV = 1, HINT_TAG_REGULAR = 2,
        QUOT_TAG_TYPE = 0, QUOT_TAG_CTOR = 1, QUOT_TAG_LIFT = 2, QUOT_TAG_IND = 3,
        BINDER_DEFAULT = 0, BINDER_IMPLICIT = 1, BINDER_STRICT_IMPLICIT = 2,
        BINDER_INST_IMPLICIT = 3;
}
const _: () = assert!(
    NLD1_HEADER_BYTES == cn::NLD1_HEADER_BYTES
        && NLD1_HEADER_BYTES == bc::NLD1_HEADER_BYTES as U
        && NLD1_VERSION == cn::NLD1_VERSION
        && NLD1_VERSION == bc::NLD1_VERSION
        && MAX_DELTA_WIRE_BYTES == MAX_NLD1_WIRE_BYTES
        && MAX_DELTA_WIRE_BYTES == bc::MAX_NLD1_WIRE_BYTES as U
        && MAX_DELTA_DECLS == MAX_NLD1_DECLS as U
        && MAX_DELTA_STRINGS == MAX_NLD1_STRINGS as U
        && MAX_DELTA_NAMES == MAX_NLD1_NAMES as U
        && MAX_DELTA_LEVELS == MAX_NLD1_LEVELS as U
        && MAX_DELTA_EXPRS == MAX_NLD1_EXPRS as U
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
define_coded_error!(BinaryDeltaError);
use {
    BinaryDeltaError as E, BinaryDeltaExport as Exp, BinaryDeltaHeader as Hdr, DeltaDecl as Ddcl,
    DeltaDeclDetail as Dd, DeltaNameEntry as Dn, DeltaRecRule as Drr, PinnedBaseProfile as Prof,
    ProducerLeanVersion as Ver, SemProfileId as Spid,
};
type R<T = ()> = Result<T, E>;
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
}
decl_types!(DeltaRecRule, DeltaDecl, DeltaDeclDetail, u32);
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
    #[derive(PartialOrd, Ord)]
    pub struct SemProfileId(String);
}
sealed_record! {
    pub struct BinaryDeltaExport(
        0 cref header: Hdr,
        1 copy wire_bytes_len: U,
        2 ref strings: V<String> => [String],
        3 ref names: V<Dn> => [Dn],
        4 ref levels: V<DeltaLevel> => [DeltaLevel],
        5 ref exprs: V<DeltaExpr> => [DeltaExpr],
        6 ref decls: V<Ddcl> => [Ddcl],
    )
}
delegate_getters!(BinaryDeltaExport => 0 {
    copy base_closure_blake3: B3,
    copy base_decl_count: u32,
    copy delta_decl_count: u32,
    copy delta_payload_blake3: B3,
});
impl Exp {
    pub fn display_name(&self, mut idx: u32) -> String {
        let mut ch = V::with_capacity(8);
        for _ in 0..=MAX_DELTA_RECURSION_DEPTH {
            let Some(&e) = idx.checked_sub(1).and_then(|j| self.3.get(j as U)) else {
                break;
            };
            ch.push(e);
            idx = match e {
                Dn::Str { parent, str_idx: _ } | Dn::Num { parent, val: _ } => parent,
            };
        }
        seg_fmt(ch.into_iter().rev().map(|e| match e {
            Dn::Str { parent: _, str_idx } => {
                (1, self.2.get(str_idx as U).map_or("", String::as_str), 0)
            }
            Dn::Num { parent: _, val } => (2, "", val),
        }))
    }
}
pub fn compute_base_closure_blake3(dag: &Dag, base_names: &S<String>) -> R<B3> {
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
        let d = dag.get_decl(n2i.get(ns).copied().ek(EE)?).ek(EE)?;
        dh.full(OPTB_BASE_DECL_DIGEST_DOMAIN, d.name, d, Dhm::Nld1Closure)
            .map_err(|e| E::new(EE, e.message))?;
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
        E::ke(match e {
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
        E::ke(match e {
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
struct Cur<'a>(&'a [u8], U);
impl<'a> Cur<'a> {
    fn sl(&mut self, len: U) -> R<&'a [u8]> {
        let end = mn(validate_nld1_cursor_advance(self.1, len, self.0.len()))?;
        let s = self.0.get(self.1..end).ek(ER)?;
        self.1 = end;
        Ok(s)
    }
    fn vi(&mut self, m: U) -> R<u64> {
        let (v, nx) = mb(decode_uleb128_bounded(self.0, self.1, m))?;
        self.1 = nx;
        Ok(v)
    }
    im! {
        mut c;
        u8() -> R<u8> => c.sl(1).map(|s| s[0]);
        bool() -> R<B> => c.tag(&[false, true]);
        v32() -> R<u32> => u32::try_from(c.vi(ULEB128_MAX_BYTES_U32)?).ek(ET);
        v64() -> R<u64> => c.vi(ULEB128_MAX_BYTES_U64);
        idx(min: u32, max: u32, ex: B) -> R<u32> => { let i = c.v32()?; ck!(i >= min && if ex { i < max } else { i <= max }, EI); Ok(i) };
        lt(m: u32) -> R<u32> => c.idx(0, m, true);
        le(m: u32) -> R<u32> => c.idx(0, m, false);
        nz(m: u32) -> R<u32> => c.idx(1, m, false);
        p(m: u32) -> R<(u32, u32)> => Ok((c.lt(m)?, c.lt(m)?));
        nzs(m: u32) -> R<V3> => c.vec(|x| x.nz(m));
    }
    fn tag<T: Copy>(&mut self, ts: &[T]) -> R<T> {
        ts.get(self.u8()? as U).copied().ek(ET)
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
        ck!(len <= MAX_DELTA_LIST_ITEMS, EX);
        (0..len).map(|_| f(self)).collect()
    }
    fn cap<T>(&self, n: u32) -> V<T> {
        V::with_capacity((n as U).min(self.0.len().saturating_sub(self.1)))
    }
    fn tbl<T>(&self, n: u32) -> (U, V<T>, V<u16>) {
        (self.1, self.cap(n), self.cap(n))
    }
}
fn chk_d(d: U) -> R<u16> {
    ck!(d <= MAX_DELTA_RECURSION_DEPTH, EP);
    Ok(d as u16)
}
fn d1(ds: &[u16], i: u32) -> U {
    i.checked_sub(1).map_or(0, |j| U::from(ds[j as U]))
}
pub fn decode_binary_delta_export(b: &[u8]) -> R<Exp> {
    decode_binary_delta_export_with_limit(b, MAX_DELTA_WIRE_BYTES)
}
pub fn decode_binary_delta_export_with_limit(b: &[u8], max_b: U) -> R<Exp> {
    use {Dd as D, DeltaExpr::*, DeltaLevel::*, Dn::*, Ek::*};
    let env = mn(parse_nld1_header_envelope(b, max_b))?;
    let ValidatedNld1HeaderEnvelope {
        version,
        flags,
        base_decl_count,
        delta_decl_count,
        string_table_len,
        name_table_len: nl,
        level_table_len: ll,
        expr_table_len: el,
        payload_off: _,
        payload_len,
        total_len,
    } = env;
    let hdr = mb(verify_nld1_header_envelope(
        &[b[0], b[1], b[2], b[3]],
        version,
        flags,
        5,
        payload_len as u64,
        total_len as u64,
    ))?;
    let (poff, tlen, he) = (hdr.header_len() as U, hdr.total_bytes() as U, || E::ke(ER));
    let (base_closure_blake3, delta_payload_blake3) = (
        read_arr_with(b, 8, he)?,
        read_arr_with(b, NLD1_HEADER_PREFIX_BYTES, he)?,
    );
    ck!(
        compute_payload_blake3(&b[..NLD1_HEADER_PREFIX_BYTES], &b[poff..tlen])
            == delta_payload_blake3,
        EH
    );
    mn(validate_nld1_table_bounds(env))?;
    let mut c = Cur(b, poff);
    let mut strings = c.cap(string_table_len);
    for _ in 0..string_table_len {
        let slen = c.v32()? as U;
        ck!(slen <= MAX_DELTA_STRING_BYTES, EX);
        strings.push(core::str::from_utf8(c.sl(slen)?).ek(E8)?.to_string());
    }
    let (sl, (se, mut names, mut nd)) = (strings.len() as u32, c.tbl(nl));
    for i in 1..=nl {
        let (t, parent) = (c.u8()?, c.lt(i)?);
        nd.push(chk_d(d1(&nd, parent) + 1)?);
        names.push(match t {
            1 => {
                let str_idx = c.lt(sl)?;
                ck!(is_valid_name_segment(&strings[str_idx as U]), E8);
                Str { parent, str_idx }
            }
            2 => Num {
                parent,
                val: c.v64()?,
            },
            _ => return Err(E::ke(ET)),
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
            _ => return Err(E::ke(ET)),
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
                ck!(binder_info <= 3, ET);
                let (ty, body) = c.p(i)?;
                let e = if t == 4 {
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
                };
                (e, d0(ty).max(d0(body)) + 1)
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
                ck!(is_canonical_decimal_nat(&strings[si as U]), EN);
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
            _ => return Err(E::ke(ET)),
        };
        ed.push(chk_d(d)?);
        exprs.push(e);
    }
    let (ee, mut decls, mut sn) = (c.1, c.cap(delta_decl_count), S::new());
    for _ in 0..delta_decl_count {
        let (kind, name) = (
            c.tag(&[Axiom, Def, Thm, Opaque, Quot, Ind, Ctor, Rec])?,
            c.nz(nl)?,
        );
        ck!(sn.insert(name), ED);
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
                        _ => return Err(E::ke(ET)),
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
                ck!(f <= 3, ET);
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
                    Ok(Drr {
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
        decls.push(Ddcl {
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
        &[se, ne1, le, ee, c.1],
    ))?;
    mn(validate_nld1_stream_exhaustion(c.1, tlen))?;
    let dec = Exp(
        Hdr {
            version: hdr.version(),
            flags: hdr.flags(),
            base_closure_blake3,
            base_decl_count,
            delta_decl_count,
            string_table_len,
            name_table_len: nl,
            level_table_len: ll,
            expr_table_len: el,
            delta_payload_blake3,
        },
        b.len(),
        strings,
        names,
        levels,
        exprs,
        decls,
    );
    let mut sd = S::new();
    ck!(
        dec.6.iter().all(|d| sd.insert(dec.display_name(d.name))),
        ED
    );
    Ok(dec)
}
sealed_record! {
    #[derive(Copy, PartialOrd, Ord)]
    pub struct ProducerLeanVersion(0 copy major: u16, 1 copy minor: u16, 2 copy patch: u16)
}
impl Ver {
    pub const LEAN_4_35_0: Self = Self(
        MIN_PRODUCER_LEAN_MAJOR,
        MIN_PRODUCER_LEAN_MINOR,
        MIN_PRODUCER_LEAN_PATCH,
    );
    pub fn new(major: u16, minor: u16, patch: u16) -> R<Self> {
        let v = Self(major, minor, patch);
        ck!(v >= Self::LEAN_4_35_0, EV);
        Ok(v)
    }
    pub fn parse_strict(raw: &str) -> R<Self> {
        let (mut ps, mut ns) = (raw.split('.'), [0u16; 3]);
        for s in &mut ns {
            *s = ps
                .next()
                .filter(|x| is_canonical_decimal_nat(x))
                .and_then(|x| x.parse().ok())
                .ek(EV)?;
        }
        ck!(ps.next().is_none(), EV);
        Self::new(ns[0], ns[1], ns[2])
    }
    im!(val v; pub meets_minimum(min: Self) -> B => v >= min);
}
impl Display for Ver {
    fn fmt(&self, f: &mut Formatter<'_>) -> Fr {
        write!(f, "{}.{}.{}", self.0, self.1, self.2)
    }
}
impl Spid {
    pub fn new(raw: impl Into<String>) -> R<Self> {
        let s = raw.into();
        ck!(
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
    im!(s; pub as_str() -> &str => &s.0);
}
impl Display for Spid {
    fn fmt(&self, f: &mut Formatter<'_>) -> Fr {
        Display::fmt(&self.0, f)
    }
}
sealed_record! {
    pub struct PinnedBaseProfile(
        0 ref profile_id: Spid,
        1 copy min_producer_version: Ver,
        2 copy base_closure_blake3: B3,
        3 copy base_decl_count: u32,
    )
}
impl Prof {
    pub fn new(id: Spid, ver: Ver, bcb: B3, cnt: u32) -> R<Self> {
        ck!(nz32(&bcb), EB);
        ck!(ver >= Ver::LEAN_4_35_0, EV);
        Ok(Self(id, ver, bcb, cnt))
    }
}
sealed_record! {
    pub struct BaseProfileAllowlist(
        0 ref profiles: V<Prof> => [Prof],
        1 copy table_digest_blake3: B3,
    )
}
pub type BaseClosureProfileTable = BaseProfileAllowlist;
impl BaseProfileAllowlist {
    pub fn new(mut ps: V<Prof>) -> R<Self> {
        ck!(!ps.is_empty(), EEP);
        ck!(ps.len() <= MAX_BASE_PROFILE_ALLOWLIST_ENTRIES, ELP);
        ps.sort_by(|a, b| a.0.cmp(&b.0));
        let (mut si, mut sc, mut h) = (
            S::new(),
            S::new(),
            H::dom(NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN),
        );
        h.u64(ps.len() as u64);
        for p in &ps {
            ck!(si.insert(p.0.as_str()) && sc.insert((p.2, p.3)), EDP);
            h.ls(p.0.as_str());
            for x in [p.1 .0, p.1 .1, p.1 .2] {
                h.u(&x.to_le_bytes());
            }
            h.u(&p.2).u32(p.3);
        }
        Ok(Self(ps, h.fin()))
    }
    im! {
        s;
        pub get_by_profile_id(id: &Spid) -> O<&Prof> => s.0.binary_search_by(|p| p.0.cmp(id)).ok().map(|i| &s.0[i]);
        pub admit_delta(d: &Exp, ver: Ver) -> R<&Prof> => {
            ck!(ver >= Ver::LEAN_4_35_0, EV);
            let p = s.0.iter().find(|p| p.2 == d.base_closure_blake3() && p.3 == d.base_decl_count()).ek(EUP)?;
            ck!(ver >= p.1, EV);
            Ok(p)
        };
        pub admit_wire_bytes(w: &[u8], ver: Ver) -> R<(Exp, &Prof)> => { let d = decode_binary_delta_export(w)?; let p = s.admit_delta(&d, ver)?; Ok((d, p)) };
    }
}
