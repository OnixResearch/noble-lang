#![forbid(unsafe_code)]
use crate::{
    option_b_dag::{
        is_canonical_decimal_nat, DeclDetailHashMode, DeclHasher, ExportDag, ExportDeclKind,
        QuotKind, ReducibilityHint, OPTB_BASE_DECL_DIGEST_DOMAIN,
    },
    recipe::*,
};
use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;
use noble_pcc_elf_core::{
    binary_delta_core::{
        self as bd_core, decode_uleb128_bounded, verify_nld1_header_envelope,
        Nld1CoreError as BdCoreError, ULEB128_MAX_BYTES_U32, ULEB128_MAX_BYTES_U64,
    },
    dag_scc_core::is_valid_delta_str_segment,
    nld1_nfat_core::{self as core_nld1, *},
};
pub const NLD1_MAGIC: [u8; 4] = *b"NLD1";
pub const NLD1_VERSION: u16 = 1;
pub const NLD1_SCHEMA_ID: &str = "noble-lean-delta/v1";
pub const NLD1_PAYLOAD_DIGEST_DOMAIN: &str = "noble-lean-delta-export/v1";
pub const NLD1_BASE_CLOSURE_DIGEST_DOMAIN: &str = "noble-lean-delta-base-closure/v1";
pub const NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN: &str = "noble-nld1-base-profile-allowlist/v1";
pub const NLD1_HEADER_BYTES: usize = 96;
pub const MAX_DELTA_WIRE_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_DELTA_STRINGS: usize = 250_000;
pub const MAX_DELTA_STRING_BYTES: usize = 1024 * 1024;
pub const MAX_DELTA_NAMES: usize = 250_000;
pub const MAX_DELTA_LEVELS: usize = 250_000;
pub const MAX_DELTA_EXPRS: usize = 500_000;
pub const MAX_DELTA_DECLS: usize = 50_000;
pub const MAX_DELTA_LIST_ITEMS: usize = 16_384;
pub const MAX_DELTA_RECURSION_DEPTH: usize = 2_048;
pub const MIN_PRODUCER_LEAN_MAJOR: u16 = 4;
pub const MIN_PRODUCER_LEAN_MINOR: u16 = 35;
pub const MIN_PRODUCER_LEAN_PATCH: u16 = 0;
pub const MAX_BASE_PROFILE_ALLOWLIST_ENTRIES: usize = 64;
pub const MAX_SEM_PROFILE_ID_BYTES: usize = 128;
const _: () = assert!(
    NLD1_HEADER_BYTES == core_nld1::NLD1_HEADER_BYTES
        && NLD1_HEADER_BYTES == bd_core::NLD1_HEADER_BYTES as usize
        && NLD1_VERSION == core_nld1::NLD1_VERSION
        && NLD1_VERSION == bd_core::NLD1_VERSION
        && MAX_DELTA_WIRE_BYTES == MAX_NLD1_WIRE_BYTES
        && MAX_DELTA_WIRE_BYTES == bd_core::MAX_NLD1_WIRE_BYTES as usize
        && MAX_DELTA_DECLS == MAX_NLD1_DECLS as usize
        && MAX_DELTA_STRINGS == MAX_NLD1_STRINGS as usize
        && MAX_DELTA_NAMES == MAX_NLD1_NAMES as usize
        && MAX_DELTA_LEVELS == MAX_NLD1_LEVELS as usize
        && MAX_DELTA_EXPRS == MAX_NLD1_EXPRS as usize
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
pub const NAME_TAG_STR: u8 = 1;
pub const NAME_TAG_NUM: u8 = 2;
pub const LEVEL_TAG_SUCC: u8 = 1;
pub const LEVEL_TAG_MAX: u8 = 2;
pub const LEVEL_TAG_IMAX: u8 = 3;
pub const LEVEL_TAG_PARAM: u8 = 4;
pub const EXPR_TAG_BVAR: u8 = 0;
pub const EXPR_TAG_SORT: u8 = 1;
pub const EXPR_TAG_CONST: u8 = 2;
pub const EXPR_TAG_APP: u8 = 3;
pub const EXPR_TAG_LAM: u8 = 4;
pub const EXPR_TAG_FORALL: u8 = 5;
pub const EXPR_TAG_LET: u8 = 6;
pub const EXPR_TAG_NAT_LIT: u8 = 7;
pub const EXPR_TAG_STR_LIT: u8 = 8;
pub const EXPR_TAG_PROJ: u8 = 9;
pub const DECL_TAG_AXIOM: u8 = 0;
pub const DECL_TAG_DEF: u8 = 1;
pub const DECL_TAG_THM: u8 = 2;
pub const DECL_TAG_OPAQUE: u8 = 3;
pub const DECL_TAG_QUOT: u8 = 4;
pub const DECL_TAG_IND: u8 = 5;
pub const DECL_TAG_CTOR: u8 = 6;
pub const DECL_TAG_REC: u8 = 7;
pub const HINT_TAG_OPAQUE: u8 = 0;
pub const HINT_TAG_ABBREV: u8 = 1;
pub const HINT_TAG_REGULAR: u8 = 2;
pub const QUOT_TAG_TYPE: u8 = 0;
pub const QUOT_TAG_CTOR: u8 = 1;
pub const QUOT_TAG_LIFT: u8 = 2;
pub const QUOT_TAG_IND: u8 = 3;
pub const BINDER_DEFAULT: u8 = 0;
pub const BINDER_IMPLICIT: u8 = 1;
pub const BINDER_STRICT_IMPLICIT: u8 = 2;
pub const BINDER_INST_IMPLICIT: u8 = 3;
define_coded_error!(BinaryDeltaError);
type BdRes<T> = Result<T, BinaryDeltaError>;
macro_rules! derr {
    ($c:expr, $m:expr) => {
        BinaryDeltaError::new($c, $m)
    };
}
macro_rules! fail {
    ($c:expr, $m:expr) => {
        Err(derr!($c, $m))
    };
}
macro_rules! req_d {
    ($c:expr, $code:expr, $m:expr) => {
        ensure!($c, derr!($code, $m))
    };
}
fn alloc_cap<T>(n: u32, rem: usize) -> Vec<T> {
    Vec::with_capacity((n as usize).min(rem))
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BinaryDeltaHeader {
    pub version: u16,
    pub flags: u16,
    pub base_closure_blake3: [u8; 32],
    pub base_decl_count: u32,
    pub delta_decl_count: u32,
    pub string_table_len: u32,
    pub name_table_len: u32,
    pub level_table_len: u32,
    pub expr_table_len: u32,
    pub delta_payload_blake3: [u8; 32],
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeltaRecRule {
    pub ctor: u32,
    pub nfields: u64,
    pub rhs: u32,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeltaDeclDetail {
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
        rules: Vec<DeltaRecRule>,
        k: bool,
    },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaDecl {
    pub name: u32,
    pub kind: ExportDeclKind,
    pub level_params: Vec<u32>,
    pub type_expr: u32,
    pub value_expr: Option<u32>,
    pub detail: DeltaDeclDetail,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryDeltaExport {
    header: BinaryDeltaHeader,
    wire_bytes_len: usize,
    strings: Vec<String>,
    names: Vec<DeltaNameEntry>,
    levels: Vec<DeltaLevel>,
    exprs: Vec<DeltaExpr>,
    decls: Vec<DeltaDecl>,
}
impl_getters!(BinaryDeltaExport {
    cref header: BinaryDeltaHeader,
    copy wire_bytes_len: usize,
    ref strings: [String],
    ref names: [DeltaNameEntry],
    ref levels: [DeltaLevel],
    ref exprs: [DeltaExpr],
    ref decls: [DeltaDecl],
});
delegate_getters!(BinaryDeltaExport => header {
    copy base_closure_blake3: [u8; 32],
    copy base_decl_count: u32,
    copy delta_decl_count: u32,
    copy delta_payload_blake3: [u8; 32],
});
impl BinaryDeltaExport {
    pub fn display_name(&self, mut idx: u32) -> String {
        let (mut ch, mut g, mut out) = (Vec::with_capacity(8), 0usize, String::new());
        while idx != 0 && g <= MAX_DELTA_RECURSION_DEPTH {
            let Some(&e) = self.names.get((idx - 1) as usize) else {
                break;
            };
            ch.push(e);
            idx = match e {
                DeltaNameEntry::Str { parent, str_idx: _ }
                | DeltaNameEntry::Num { parent, val: _ } => parent,
            };
            g += 1;
        }
        for (i, e) in ch.into_iter().rev().enumerate() {
            if i > 0 {
                out.push('.');
            }
            match e {
                DeltaNameEntry::Str { parent: _, str_idx } => {
                    out.push_str(
                        self.strings
                            .get(str_idx as usize)
                            .map_or("", String::as_str),
                    );
                }
                DeltaNameEntry::Num { parent: _, val } => {
                    out.push('#');
                    out.push_str(&val.to_string());
                }
            }
        }
        out
    }
}
pub fn compute_base_closure_blake3(
    dag: &ExportDag,
    base_decl_names: &BTreeSet<String>,
) -> BdRes<[u8; 32]> {
    let name_to_id: BTreeMap<String, u32> = dag
        .decl_order()
        .iter()
        .filter_map(|&nm| {
            let d = dag.names().display(nm);
            base_decl_names.contains(&d).then_some((d, nm))
        })
        .collect();
    let (mut lm, mut em) = (BTreeMap::new(), BTreeMap::new());
    let mut dh = DeclHasher::new(
        dag,
        hash_domain(NLD1_BASE_CLOSURE_DIGEST_DOMAIN),
        &mut lm,
        &mut em,
    );
    hash_u64(&mut dh.h, base_decl_names.len() as u64);
    for ns in base_decl_names {
        let nm = name_to_id
            .get(ns)
            .copied()
            .ok_or_else(|| derr!(E_DELTA_ENCODE_FAILED, format!("base `{ns}` absent")))?;
        let decl = dag
            .get_decl(nm)
            .ok_or_else(|| derr!(E_DELTA_ENCODE_FAILED, "base missing"))?;
        dh.full(
            OPTB_BASE_DECL_DIGEST_DOMAIN,
            decl.name,
            decl,
            DeclDetailHashMode::Nld1Closure,
        )
        .map_err(|e| derr!(E_DELTA_ENCODE_FAILED, e.message))?;
    }
    Ok(dh.finish())
}
pub fn compute_payload_blake3(header_prefix_64: &[u8], payload: &[u8]) -> [u8; 32] {
    blake3_slices(&[
        NLD1_PAYLOAD_DIGEST_DOMAIN.as_bytes(),
        &[0u8],
        header_prefix_64,
        payload,
    ])
}
pub fn is_valid_name_segment(s: &str) -> bool {
    is_valid_delta_str_segment(s.as_bytes())
}
fn map_nld1_err(err: Nld1CoreError) -> BinaryDeltaError {
    use Nld1CoreError as E;
    derr!(
        match err {
            E::WireTooLarge
            | E::DeclCountExceedsMax
            | E::StringTableExceedsMax
            | E::NameTableExceedsMax
            | E::LevelTableExceedsMax
            | E::ExprTableExceedsMax => E_DELTA_LIMIT_EXCEEDED,
            E::TruncatedHeader
            | E::SectionOverflow
            | E::SectionOutOfBounds
            | E::SectionNotContiguous
            | E::TruncatedPayload => E_DELTA_TRUNCATED,
            E::BadMagic => E_DELTA_INVALID_MAGIC,
            E::UnsupportedVersion => E_DELTA_UNSUPPORTED_VERSION,
            E::NonZeroFlags => E_DELTA_INVALID_FLAGS,
            E::LengthNotExhausted | E::TrailingBytes => E_DELTA_TRAILING_BYTES,
        },
        format!("NLD1: {err:?}")
    )
}
fn map_bd_err(err: BdCoreError) -> BinaryDeltaError {
    use BdCoreError as E;
    derr!(
        match err {
            E::BadMagic => E_DELTA_INVALID_MAGIC,
            E::UnsupportedVersion => E_DELTA_UNSUPPORTED_VERSION,
            E::NonZeroFlags => E_DELTA_INVALID_FLAGS,
            E::WireTooLarge | E::SectionCountExceedsMax | E::HeaderPayloadOverflow => {
                E_DELTA_LIMIT_EXCEEDED
            }
            E::TruncatedHeader
            | E::TruncatedPayload
            | E::OffsetOutOfBounds
            | E::Uleb128Truncated => E_DELTA_TRUNCATED,
            E::TrailingBytes => E_DELTA_TRAILING_BYTES,
            E::ZeroSections | E::InvalidMaxBytes | E::Uleb128Overflow | E::Uleb128NonCanonical => {
                E_DELTA_INVALID_TAG
            }
        },
        format!("NLD1 core: {err:?}")
    )
}
struct WireCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}
impl<'a> WireCursor<'a> {
    fn rem(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }
    fn slice(&mut self, len: usize) -> BdRes<&'a [u8]> {
        let end =
            validate_nld1_cursor_advance(self.pos, len, self.bytes.len()).map_err(map_nld1_err)?;
        let s = self
            .bytes
            .get(self.pos..end)
            .ok_or_else(|| derr!(E_DELTA_TRUNCATED, "EOF"))?;
        self.pos = end;
        Ok(s)
    }
    fn u8(&mut self) -> BdRes<u8> {
        self.slice(1).map(|s| s[0])
    }
    fn bool(&mut self) -> BdRes<bool> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            o => fail!(E_DELTA_INVALID_TAG, format!("bad bool 0x{o:02x}")),
        }
    }
    fn varint(&mut self, max_b: usize) -> BdRes<u64> {
        let (val, next) =
            decode_uleb128_bounded(self.bytes, self.pos, max_b).map_err(map_bd_err)?;
        self.pos = next;
        Ok(val)
    }
    fn vu32(&mut self) -> BdRes<u32> {
        u32::try_from(self.varint(ULEB128_MAX_BYTES_U32)?)
            .map_err(|_| derr!(E_DELTA_INVALID_TAG, "u32 varint overflow"))
    }
    fn vu64(&mut self) -> BdRes<u64> {
        self.varint(ULEB128_MAX_BYTES_U64)
    }
    fn vu64s<const N: usize>(&mut self) -> BdRes<[u64; N]> {
        let mut out = [0u64; N];
        for s in &mut out {
            *s = self.vu64()?;
        }
        Ok(out)
    }
    fn vec<T>(&mut self, mut f: impl FnMut(&mut Self) -> BdRes<T>) -> BdRes<Vec<T>> {
        let len = self.vu32()? as usize;
        req_d!(
            len <= MAX_DELTA_LIST_ITEMS,
            E_DELTA_LIMIT_EXCEEDED,
            "list > cap"
        );
        (0..len).map(|_| f(self)).collect()
    }
    fn idx(&mut self, min: u32, max: u32, excl: bool) -> BdRes<u32> {
        let i = self.vu32()?;
        req_d!(
            i >= min && if excl { i < max } else { i <= max },
            E_DELTA_INVALID_INDEX,
            "idx OOB"
        );
        Ok(i)
    }
    fn lt(&mut self, max: u32) -> BdRes<u32> {
        self.idx(0, max, true)
    }
    fn nz(&mut self, max: u32) -> BdRes<u32> {
        self.idx(1, max, false)
    }
    fn names_nz(&mut self, max: u32) -> BdRes<Vec<u32>> {
        self.vec(|c| c.nz(max))
    }
    fn tbl<T>(&self, n: u32) -> (usize, Vec<T>, Vec<u16>) {
        (self.pos, alloc_cap(n, self.rem()), alloc_cap(n, self.rem()))
    }
}
fn chk_d(depth: usize) -> BdRes<u16> {
    req_d!(
        depth <= MAX_DELTA_RECURSION_DEPTH,
        E_DELTA_DEPTH_EXCEEDED,
        "depth > cap"
    );
    Ok(depth as u16)
}
fn d1(depths: &[u16], idx: u32) -> usize {
    idx.checked_sub(1)
        .map_or(0, |j| usize::from(depths[j as usize]))
}
pub fn decode_binary_delta_export(bytes: &[u8]) -> BdRes<BinaryDeltaExport> {
    decode_binary_delta_export_with_limit(bytes, MAX_DELTA_WIRE_BYTES)
}
pub fn decode_binary_delta_export_with_limit(
    bytes: &[u8],
    max_wire_bytes: usize,
) -> BdRes<BinaryDeltaExport> {
    use DeltaDeclDetail as DD;
    use DeltaExpr as DE;
    use ExportDeclKind as K;
    let env = parse_nld1_header_envelope(bytes, max_wire_bytes).map_err(map_nld1_err)?;
    let hdr = verify_nld1_header_envelope(
        &[bytes[0], bytes[1], bytes[2], bytes[3]],
        env.version,
        env.flags,
        5,
        env.payload_len as u64,
        env.total_len as u64,
    )
    .map_err(map_bd_err)?;
    let (poff, tlen, nl, ll, el, mut bcb, mut dpb) = (
        hdr.header_len() as usize,
        hdr.total_bytes() as usize,
        env.name_table_len,
        env.level_table_len,
        env.expr_table_len,
        [0u8; 32],
        [0u8; 32],
    );
    bcb.copy_from_slice(&bytes[8..40]);
    dpb.copy_from_slice(&bytes[NLD1_HEADER_PREFIX_BYTES..poff]);
    req_d!(
        compute_payload_blake3(&bytes[0..NLD1_HEADER_PREFIX_BYTES], &bytes[poff..tlen]) == dpb,
        E_DELTA_PAYLOAD_HASH_MISMATCH,
        "NLD1 hash"
    );
    validate_nld1_table_bounds(env).map_err(map_nld1_err)?;
    let mut cur = WireCursor { bytes, pos: poff };
    let mut strings = alloc_cap(env.string_table_len, cur.rem());
    for _ in 0..env.string_table_len {
        let slen = cur.vu32()? as usize;
        req_d!(
            slen <= MAX_DELTA_STRING_BYTES,
            E_DELTA_LIMIT_EXCEEDED,
            "str > cap"
        );
        strings.push(
            core::str::from_utf8(cur.slice(slen)?)
                .map_err(|_| derr!(E_DELTA_INVALID_UTF8, "bad UTF-8"))?
                .to_string(),
        );
    }
    let sl = strings.len() as u32;
    let (se, mut names, mut nd) = cur.tbl(nl);
    for i in 1..=nl {
        let (tag, parent) = (cur.u8()?, cur.lt(i)?);
        nd.push(chk_d(d1(&nd, parent) + 1)?);
        names.push(match tag {
            NAME_TAG_STR => {
                let si = cur.lt(sl)?;
                req_d!(
                    is_valid_name_segment(&strings[si as usize]),
                    E_DELTA_INVALID_UTF8,
                    "bad seg"
                );
                DeltaNameEntry::Str {
                    parent,
                    str_idx: si,
                }
            }
            NAME_TAG_NUM => DeltaNameEntry::Num {
                parent,
                val: cur.vu64()?,
            },
            _ => return fail!(E_DELTA_INVALID_TAG, "bad name tag"),
        });
    }
    let (ne1, mut levels, mut ld) = cur.tbl(ll);
    for i in 1..=ll {
        let tag = cur.u8()?;
        let (lvl, d) = match tag {
            LEVEL_TAG_SUCC => {
                let a = cur.lt(i)?;
                (DeltaLevel::Succ(a), d1(&ld, a) + 1)
            }
            LEVEL_TAG_MAX | LEVEL_TAG_IMAX => {
                let (a, b) = (cur.lt(i)?, cur.lt(i)?);
                (
                    if tag == LEVEL_TAG_MAX {
                        DeltaLevel::Max(a, b)
                    } else {
                        DeltaLevel::IMax(a, b)
                    },
                    d1(&ld, a).max(d1(&ld, b)) + 1,
                )
            }
            LEVEL_TAG_PARAM => (DeltaLevel::Param(cur.nz(nl)?), 1),
            _ => return fail!(E_DELTA_INVALID_TAG, "bad level tag"),
        };
        ld.push(chk_d(d)?);
        levels.push(lvl);
    }
    let (le, mut exprs, mut ed) = cur.tbl(el);
    for i in 0..el {
        let (tag, d0) = (cur.u8()?, |x: u32| usize::from(ed[x as usize]));
        let (expr, d) = match tag {
            EXPR_TAG_BVAR => (DE::BVar(cur.vu64()?), 1),
            EXPR_TAG_SORT => (DE::Sort(cur.idx(0, ll, false)?), 1),
            EXPR_TAG_CONST => (
                DE::Const {
                    name: cur.nz(nl)?,
                    us: cur.vec(|c| c.idx(0, ll, false))?,
                },
                1,
            ),
            EXPR_TAG_APP => {
                let (f, a) = (cur.lt(i)?, cur.lt(i)?);
                (
                    DE::App {
                        fn_expr: f,
                        arg_expr: a,
                    },
                    d0(f).max(d0(a)) + 1,
                )
            }
            EXPR_TAG_LAM | EXPR_TAG_FORALL => {
                let (binder_name, binder_info) = (cur.idx(0, nl, false)?, cur.u8()?);
                req_d!(
                    binder_info <= BINDER_INST_IMPLICIT,
                    E_DELTA_INVALID_TAG,
                    "bad binder"
                );
                let (ty, body) = (cur.lt(i)?, cur.lt(i)?);
                let e = if tag == EXPR_TAG_LAM {
                    DE::Lam {
                        binder_name,
                        binder_info,
                        ty,
                        body,
                    }
                } else {
                    DE::ForallE {
                        binder_name,
                        binder_info,
                        ty,
                        body,
                    }
                };
                (e, d0(ty).max(d0(body)) + 1)
            }
            EXPR_TAG_LET => {
                let (dn, nondep, ty, val, body) = (
                    cur.idx(0, nl, false)?,
                    cur.bool()?,
                    cur.lt(i)?,
                    cur.lt(i)?,
                    cur.lt(i)?,
                );
                (
                    DE::LetE {
                        decl_name: dn,
                        ty,
                        val,
                        body,
                        nondep,
                    },
                    d0(ty).max(d0(val)).max(d0(body)) + 1,
                )
            }
            EXPR_TAG_NAT_LIT => {
                let si = cur.lt(sl)?;
                req_d!(
                    is_canonical_decimal_nat(&strings[si as usize]),
                    E_DELTA_INVALID_NAT_LIT,
                    "bad natLit"
                );
                (DE::NatLit(si), 1)
            }
            EXPR_TAG_STR_LIT => (DE::StrLit(cur.lt(sl)?), 1),
            EXPR_TAG_PROJ => {
                let (tn, idx, se) = (cur.nz(nl)?, cur.vu64()?, cur.lt(i)?);
                (
                    DE::Proj {
                        type_name: tn,
                        idx,
                        struct_expr: se,
                    },
                    d0(se) + 1,
                )
            }
            _ => return fail!(E_DELTA_INVALID_TAG, "bad expr tag"),
        };
        ed.push(chk_d(d)?);
        exprs.push(expr);
    }
    const KINDS: [K; 8] = [
        K::Axiom,
        K::Def,
        K::Thm,
        K::Opaque,
        K::Quot,
        K::Ind,
        K::Ctor,
        K::Rec,
    ];
    const QUOTS: [QuotKind; 4] = [
        QuotKind::Type,
        QuotKind::Ctor,
        QuotKind::Lift,
        QuotKind::Ind,
    ];
    let (ee, mut decls, mut sn) = (
        cur.pos,
        alloc_cap(env.delta_decl_count, cur.rem()),
        BTreeSet::new(),
    );
    for _ in 0..env.delta_decl_count {
        let kind = *KINDS
            .get(cur.u8()? as usize)
            .ok_or_else(|| derr!(E_DELTA_INVALID_TAG, "bad decl tag"))?;
        let name = cur.nz(nl)?;
        req_d!(sn.insert(name), E_DELTA_DUPLICATE_DECL, "dup decl");
        let (level_params, type_expr) = (cur.names_nz(nl)?, cur.lt(el)?);
        let (value_expr, detail) = match kind {
            K::Axiom => (None, DD::Axiom),
            K::Thm => (Some(cur.lt(el)?), DD::Thm),
            K::Opaque => (Some(cur.lt(el)?), DD::Opaque),
            K::Def => (
                Some(cur.lt(el)?),
                DD::Def {
                    hints: match cur.u8()? {
                        HINT_TAG_OPAQUE => ReducibilityHint::Opaque,
                        HINT_TAG_ABBREV => ReducibilityHint::Abbrev,
                        HINT_TAG_REGULAR => ReducibilityHint::Regular(cur.vu32()?),
                        _ => return fail!(E_DELTA_INVALID_TAG, "bad hint"),
                    },
                },
            ),
            K::Quot => (
                None,
                DD::Quot {
                    quot_kind: *QUOTS
                        .get(cur.u8()? as usize)
                        .ok_or_else(|| derr!(E_DELTA_INVALID_TAG, "bad quot"))?,
                },
            ),
            K::Ind => {
                let ([np, ni], all, ctors, f) = (
                    cur.vu64s()?,
                    cur.names_nz(nl)?,
                    cur.names_nz(nl)?,
                    cur.u8()?,
                );
                req_d!((f & !0x03) == 0, E_DELTA_INVALID_TAG, "bad ind flags");
                (
                    None,
                    DD::Ind {
                        num_params: np,
                        num_indices: ni,
                        all,
                        ctors,
                        is_rec: (f & 1) != 0,
                        is_reflexive: (f & 2) != 0,
                        num_nested: cur.vu64()?,
                    },
                )
            }
            K::Ctor => {
                let (induct, [cidx, num_params, num_fields]) = (cur.nz(nl)?, cur.vu64s()?);
                (
                    None,
                    DD::Ctor {
                        induct,
                        cidx,
                        num_params,
                        num_fields,
                    },
                )
            }
            K::Rec => {
                let (all, [np, ni, nm, nmin], k) = (cur.names_nz(nl)?, cur.vu64s()?, cur.bool()?);
                let rules = cur.vec(|c| {
                    Ok(DeltaRecRule {
                        ctor: c.nz(nl)?,
                        nfields: c.vu64()?,
                        rhs: c.lt(el)?,
                    })
                })?;
                (
                    None,
                    DD::Rec {
                        all,
                        num_params: np,
                        num_indices: ni,
                        num_motives: nm,
                        num_minors: nmin,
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
    validate_nld1_contiguous_sections(poff, tlen, &[se, ne1, le, ee, cur.pos])
        .map_err(map_nld1_err)?;
    validate_nld1_stream_exhaustion(cur.pos, tlen).map_err(map_nld1_err)?;
    let decoded = BinaryDeltaExport {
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
        wire_bytes_len: bytes.len(),
        strings,
        names,
        levels,
        exprs,
        decls,
    };
    let mut sd = BTreeSet::new();
    for d in &decoded.decls {
        req_d!(
            sd.insert(decoded.display_name(d.name)),
            E_DELTA_DUPLICATE_DECL,
            "dup delta name"
        );
    }
    Ok(decoded)
}
const E_VER: &str = E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION;
type Ver = ProducerLeanVersion;
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ProducerLeanVersion {
    major: u16,
    minor: u16,
    patch: u16,
}
fn ensure_min_ver(actual: Ver, req: Ver, ctx: &str) -> BdRes<()> {
    req_d!(actual >= req, E_VER, format!("{ctx}: {actual} < {req}"));
    Ok(())
}
impl_getters!(ProducerLeanVersion {
    copy major: u16,
    copy minor: u16,
    copy patch: u16,
});
impl ProducerLeanVersion {
    pub const LEAN_4_35_0: Self = Self {
        major: MIN_PRODUCER_LEAN_MAJOR,
        minor: MIN_PRODUCER_LEAN_MINOR,
        patch: MIN_PRODUCER_LEAN_PATCH,
    };
    pub fn new(major: u16, minor: u16, patch: u16) -> BdRes<Self> {
        let v = Self {
            major,
            minor,
            patch,
        };
        ensure_min_ver(v, Self::LEAN_4_35_0, "version")?;
        Ok(v)
    }
    pub fn parse_strict(raw: &str) -> BdRes<Self> {
        let (mut parts, mut nums) = (raw.split('.'), [0u16; 3]);
        for slot in &mut nums {
            *slot = parts
                .next()
                .filter(|s| is_canonical_decimal_nat(s))
                .ok_or_else(|| derr!(E_VER, "bad version"))?
                .parse::<u16>()
                .map_err(|_| derr!(E_VER, "ver ovf"))?;
        }
        req_d!(parts.next().is_none(), E_VER, "too many components");
        Self::new(nums[0], nums[1], nums[2])
    }
    pub fn meets_minimum(self, min_required: Self) -> bool {
        self >= min_required
    }
}
impl fmt::Display for ProducerLeanVersion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}.{}", self.major, self.minor, self.patch)
    }
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SemProfileId(String);
impl SemProfileId {
    pub fn new(raw: impl Into<String>) -> BdRes<Self> {
        let s = raw.into();
        ensure!(
            !s.is_empty()
                && s.len() <= MAX_SEM_PROFILE_ID_BYTES
                && !s.contains("..")
                && s.bytes().all(
                    |b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b':' | b'/' | b'-')
                ),
            derr!(E_NLD1_INVALID_PROFILE_ID, "bad SemProfileId")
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedBaseProfile {
    profile_id: SemProfileId,
    min_producer_version: ProducerLeanVersion,
    base_closure_blake3: [u8; 32],
    base_decl_count: u32,
}
impl_getters!(PinnedBaseProfile {
    ref profile_id: SemProfileId,
    copy min_producer_version: ProducerLeanVersion,
    copy base_closure_blake3: [u8; 32],
    copy base_decl_count: u32,
});
impl PinnedBaseProfile {
    pub fn new(
        profile_id: SemProfileId,
        min_producer_version: ProducerLeanVersion,
        base_closure_blake3: [u8; 32],
        base_decl_count: u32,
    ) -> BdRes<Self> {
        ensure!(
            base_closure_blake3 != [0u8; 32],
            derr!(E_DELTA_BASE_CLOSURE_MISMATCH, "zero closure")
        );
        ensure_min_ver(min_producer_version, Ver::LEAN_4_35_0, "min_ver")?;
        Ok(Self {
            profile_id,
            min_producer_version,
            base_closure_blake3,
            base_decl_count,
        })
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseProfileAllowlist {
    profiles: Vec<PinnedBaseProfile>,
    table_digest_blake3: [u8; 32],
}
pub type BaseClosureProfileTable = BaseProfileAllowlist;
impl_getters!(BaseProfileAllowlist {
    ref profiles: [PinnedBaseProfile],
    copy table_digest_blake3: [u8; 32],
});
impl BaseProfileAllowlist {
    pub fn new(mut profiles: Vec<PinnedBaseProfile>) -> BdRes<Self> {
        ensure!(
            !profiles.is_empty(),
            derr!(E_NLD1_PROFILE_TABLE_EMPTY, "empty allowlist")
        );
        ensure!(
            profiles.len() <= MAX_BASE_PROFILE_ALLOWLIST_ENTRIES,
            derr!(E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED, "allowlist > cap")
        );
        profiles.sort_by(|a, b| a.profile_id.cmp(&b.profile_id));
        let (mut si, mut sc, mut h) = (
            BTreeSet::new(),
            BTreeSet::new(),
            hash_domain(NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN),
        );
        hash_u64(&mut h, profiles.len() as u64);
        for p in &profiles {
            req_d!(
                si.insert(p.profile_id.as_str())
                    && sc.insert((p.base_closure_blake3, p.base_decl_count)),
                E_NLD1_DUPLICATE_BASE_PROFILE,
                "dup profile"
            );
            let PinnedBaseProfile {
                ref profile_id,
                min_producer_version:
                    ProducerLeanVersion {
                        major,
                        minor,
                        patch,
                    },
                base_closure_blake3,
                base_decl_count,
            } = *p;
            hash_len_str(&mut h, profile_id.as_str());
            for v in [major, minor, patch] {
                h.update(&v.to_le_bytes());
            }
            h.update(&base_closure_blake3);
            hash_u32(&mut h, base_decl_count);
        }
        Ok(Self {
            profiles,
            table_digest_blake3: *h.finalize().as_bytes(),
        })
    }
    pub fn get_by_profile_id(&self, profile_id: &SemProfileId) -> Option<&PinnedBaseProfile> {
        self.profiles
            .binary_search_by(|p| p.profile_id.cmp(profile_id))
            .ok()
            .and_then(|i| self.profiles.get(i))
    }
    pub fn admit_delta(
        &self,
        delta: &BinaryDeltaExport,
        producer_version: ProducerLeanVersion,
    ) -> BdRes<&PinnedBaseProfile> {
        ensure_min_ver(producer_version, Ver::LEAN_4_35_0, "producer")?;
        let p = self
            .profiles
            .iter()
            .find(|p| {
                p.base_closure_blake3 == delta.base_closure_blake3()
                    && p.base_decl_count == delta.base_decl_count()
            })
            .ok_or_else(|| derr!(E_NLD1_UNKNOWN_BASE_PROFILE, "unknown base"))?;
        ensure_min_ver(producer_version, p.min_producer_version, "profile min")?;
        Ok(p)
    }
    pub fn admit_wire_bytes(
        &self,
        wire: &[u8],
        producer_version: ProducerLeanVersion,
    ) -> BdRes<(BinaryDeltaExport, &PinnedBaseProfile)> {
        let d = decode_binary_delta_export(wire)?;
        let p = self.admit_delta(&d, producer_version)?;
        Ok((d, p))
    }
}
