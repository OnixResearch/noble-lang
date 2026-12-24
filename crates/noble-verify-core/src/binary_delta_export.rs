#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` deterministic binary Merkle-delta wire format (`NLD1` / `noble-lean-delta/v1`).

use alloc::{collections::{BTreeMap, BTreeSet}, format, string::{String, ToString}, vec::Vec};
use core::fmt;
use noble_pcc_elf_core::{dag_scc_core::is_valid_delta_str_segment, nld1_nfat_core::{self as core_nld1, *}};
use crate::{option_b_dag::{hash_decl_detail_in_env, hash_name_list_in_env, is_canonical_decimal_nat, DeclDetailHashMode, ExportDag, ExportDecl, ExportDeclKind, QuotKind, ReducibilityHint, OPTB_BASE_DECL_DIGEST_DOMAIN}, recipe::*};

pub const NLD1_MAGIC: [u8; 4] = *b"NLD1"; pub const NLD1_VERSION: u16 = 1; pub const NLD1_SCHEMA_ID: &str = "noble-lean-delta/v1";
pub const NLD1_PAYLOAD_DIGEST_DOMAIN: &str = "noble-lean-delta-export/v1"; pub const NLD1_BASE_CLOSURE_DIGEST_DOMAIN: &str = "noble-lean-delta-base-closure/v1";
pub const NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN: &str = "noble-nld1-base-profile-allowlist/v1";
pub const NLD1_HEADER_BYTES: usize = 96; pub const MAX_DELTA_WIRE_BYTES: usize = 16 * 1024 * 1024; pub const MAX_DELTA_STRINGS: usize = 250_000; pub const MAX_DELTA_STRING_BYTES: usize = 1024 * 1024;
pub const MAX_DELTA_NAMES: usize = 250_000; pub const MAX_DELTA_LEVELS: usize = 250_000; pub const MAX_DELTA_EXPRS: usize = 500_000; pub const MAX_DELTA_DECLS: usize = 50_000;
pub const MAX_DELTA_LIST_ITEMS: usize = 16_384; pub const MAX_DELTA_RECURSION_DEPTH: usize = 2_048; pub const MIN_PRODUCER_LEAN_MAJOR: u16 = 4; pub const MIN_PRODUCER_LEAN_MINOR: u16 = 35; pub const MIN_PRODUCER_LEAN_PATCH: u16 = 0;
pub const MAX_BASE_PROFILE_ALLOWLIST_ENTRIES: usize = 64; pub const MAX_SEM_PROFILE_ID_BYTES: usize = 128;
const _: () = assert!(NLD1_HEADER_BYTES == core_nld1::NLD1_HEADER_BYTES && NLD1_VERSION == core_nld1::NLD1_VERSION && MAX_DELTA_WIRE_BYTES == MAX_NLD1_WIRE_BYTES && MAX_DELTA_DECLS == MAX_NLD1_DECLS as usize && MAX_DELTA_STRINGS == MAX_NLD1_STRINGS as usize && MAX_DELTA_NAMES == MAX_NLD1_NAMES as usize && MAX_DELTA_LEVELS == MAX_NLD1_LEVELS as usize && MAX_DELTA_EXPRS == MAX_NLD1_EXPRS as usize);

pub_err_codes!(E_DELTA_INVALID_MAGIC, E_DELTA_UNSUPPORTED_VERSION, E_DELTA_INVALID_FLAGS, E_DELTA_TRUNCATED, E_DELTA_TRAILING_BYTES, E_DELTA_PAYLOAD_HASH_MISMATCH, E_DELTA_LIMIT_EXCEEDED, E_DELTA_INVALID_TAG, E_DELTA_INVALID_UTF8, E_DELTA_INVALID_INDEX, E_DELTA_INVALID_NAT_LIT, E_DELTA_DUPLICATE_DECL, E_DELTA_SHADOWS_BASE_DECL, E_DELTA_BASE_CLOSURE_MISMATCH, E_DELTA_FORBIDDEN_AXIOM, E_DELTA_UNPINNED_NESTED_INDUCTIVE, E_DELTA_DEPTH_EXCEEDED, E_DELTA_ENCODE_FAILED, E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, E_NLD1_INVALID_PROFILE_ID, E_NLD1_DUPLICATE_BASE_PROFILE, E_NLD1_UNKNOWN_BASE_PROFILE, E_NLD1_PROFILE_TABLE_EMPTY, E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED);
pub const NAME_TAG_STR: u8 = 1; pub const NAME_TAG_NUM: u8 = 2; pub const LEVEL_TAG_SUCC: u8 = 1; pub const LEVEL_TAG_MAX: u8 = 2; pub const LEVEL_TAG_IMAX: u8 = 3; pub const LEVEL_TAG_PARAM: u8 = 4;
pub const EXPR_TAG_BVAR: u8 = 0; pub const EXPR_TAG_SORT: u8 = 1; pub const EXPR_TAG_CONST: u8 = 2; pub const EXPR_TAG_APP: u8 = 3; pub const EXPR_TAG_LAM: u8 = 4; pub const EXPR_TAG_FORALL: u8 = 5; pub const EXPR_TAG_LET: u8 = 6; pub const EXPR_TAG_NAT_LIT: u8 = 7; pub const EXPR_TAG_STR_LIT: u8 = 8; pub const EXPR_TAG_PROJ: u8 = 9;
pub const DECL_TAG_AXIOM: u8 = 0; pub const DECL_TAG_DEF: u8 = 1; pub const DECL_TAG_THM: u8 = 2; pub const DECL_TAG_OPAQUE: u8 = 3; pub const DECL_TAG_QUOT: u8 = 4; pub const DECL_TAG_IND: u8 = 5; pub const DECL_TAG_CTOR: u8 = 6; pub const DECL_TAG_REC: u8 = 7;
pub const HINT_TAG_OPAQUE: u8 = 0; pub const HINT_TAG_ABBREV: u8 = 1; pub const HINT_TAG_REGULAR: u8 = 2; pub const QUOT_TAG_TYPE: u8 = 0; pub const QUOT_TAG_CTOR: u8 = 1; pub const QUOT_TAG_LIFT: u8 = 2; pub const QUOT_TAG_IND: u8 = 3;
pub const BINDER_DEFAULT: u8 = 0; pub const BINDER_IMPLICIT: u8 = 1; pub const BINDER_STRICT_IMPLICIT: u8 = 2; pub const BINDER_INST_IMPLICIT: u8 = 3;

define_coded_error!(BinaryDeltaError);
#[inline] fn derr(code: &'static str, msg: impl Into<String>) -> BinaryDeltaError { BinaryDeltaError::new(code, msg) }
#[inline] fn fail<T>(code: &'static str, msg: impl Into<String>) -> Result<T, BinaryDeltaError> { Err(derr(code, msg)) }

#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct BinaryDeltaHeader { pub version: u16, pub flags: u16, pub base_closure_blake3: [u8; 32], pub base_decl_count: u32, pub delta_decl_count: u32, pub string_table_len: u32, pub name_table_len: u32, pub level_table_len: u32, pub expr_table_len: u32, pub delta_payload_blake3: [u8; 32] }
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)] pub enum DeltaNameEntry { Str { parent: u32, str_idx: u32 }, Num { parent: u32, val: u64 } }
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)] pub enum DeltaLevel { Succ(u32), Max(u32, u32), IMax(u32, u32), Param(u32) }
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)] pub enum DeltaExpr { BVar(u64), Sort(u32), Const { name: u32, us: Vec<u32> }, App { fn_expr: u32, arg_expr: u32 }, Lam { binder_name: u32, binder_info: u8, ty: u32, body: u32 }, ForallE { binder_name: u32, binder_info: u8, ty: u32, body: u32 }, LetE { decl_name: u32, ty: u32, val: u32, body: u32, nondep: bool }, NatLit(u32), StrLit(u32), Proj { type_name: u32, idx: u64, struct_expr: u32 } }
#[derive(Clone, Copy, Debug, PartialEq, Eq)] pub struct DeltaRecRule { pub ctor: u32, pub nfields: u64, pub rhs: u32 }
#[derive(Clone, Debug, PartialEq, Eq)] pub enum DeltaDeclDetail { Axiom, Def { hints: ReducibilityHint }, Thm, Opaque, Quot { quot_kind: QuotKind }, Ind { num_params: u64, num_indices: u64, all: Vec<u32>, ctors: Vec<u32>, is_rec: bool, is_reflexive: bool, num_nested: u64 }, Ctor { induct: u32, cidx: u64, num_params: u64, num_fields: u64 }, Rec { all: Vec<u32>, num_params: u64, num_indices: u64, num_motives: u64, num_minors: u64, rules: Vec<DeltaRecRule>, k: bool } }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct DeltaDecl { pub name: u32, pub kind: ExportDeclKind, pub level_params: Vec<u32>, pub type_expr: u32, pub value_expr: Option<u32>, pub detail: DeltaDeclDetail }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct BinaryDeltaExport { header: BinaryDeltaHeader, wire_bytes_len: usize, strings: Vec<String>, names: Vec<DeltaNameEntry>, levels: Vec<DeltaLevel>, exprs: Vec<DeltaExpr>, decls: Vec<DeltaDecl> }
impl_getters!(BinaryDeltaExport { cref header: BinaryDeltaHeader, copy wire_bytes_len: usize, ref strings: [String], ref names: [DeltaNameEntry], ref levels: [DeltaLevel], ref exprs: [DeltaExpr], ref decls: [DeltaDecl] });
impl BinaryDeltaExport {
    pub const fn base_closure_blake3(&self) -> [u8; 32] { self.header.base_closure_blake3 } pub const fn base_decl_count(&self) -> u32 { self.header.base_decl_count }
    pub const fn delta_decl_count(&self) -> u32 { self.header.delta_decl_count } pub const fn delta_payload_blake3(&self) -> [u8; 32] { self.header.delta_payload_blake3 }
    pub fn display_name(&self, mut name_idx: u32) -> String {
        let (mut chain, mut guard) = (Vec::with_capacity(8), 0usize);
        while name_idx != 0 && guard <= MAX_DELTA_RECURSION_DEPTH { let Some(&entry) = self.names.get((name_idx - 1) as usize) else { break }; chain.push(entry); name_idx = match entry { DeltaNameEntry::Str { parent, str_idx: _ } | DeltaNameEntry::Num { parent, val: _ } => parent }; guard += 1; }
        let mut out = String::new();
        for (i, entry) in chain.into_iter().rev().enumerate() { if i > 0 { out.push('.'); } match entry { DeltaNameEntry::Str { parent: _, str_idx } => if let Some(s) = self.strings.get(str_idx as usize) { out.push_str(s); }, DeltaNameEntry::Num { parent: _, val } => { out.push('#'); out.push_str(&val.to_string()); } } } out
    }
}

pub fn compute_base_closure_blake3(dag: &ExportDag, base_decl_names: &BTreeSet<String>) -> Result<[u8; 32], BinaryDeltaError> {
    let mut name_to_id = BTreeMap::new(); for &nm in dag.decl_order() { let d = dag.names().display(nm); if base_decl_names.contains(&d) { name_to_id.insert(d, nm); } }
    let (mut h, mut lm, mut em) = (hash_domain(NLD1_BASE_CLOSURE_DIGEST_DOMAIN), BTreeMap::new(), BTreeMap::new());
    hash_u64(&mut h, base_decl_names.len() as u64);
    for name_str in base_decl_names {
        let nm = name_to_id.get(name_str).copied().ok_or_else(|| derr(E_DELTA_ENCODE_FAILED, format!("base `{name_str}` absent")))?;
        let ExportDecl { name, kind, ref level_params, type_expr, value_expr, ref detail } = *dag.get_decl(nm).ok_or_else(|| derr(E_DELTA_ENCODE_FAILED, format!("base `{name_str}` missing")))?;
        hash_cstr(&mut h, OPTB_BASE_DECL_DIGEST_DOMAIN); hash_cstr(&mut h, kind.as_str()); dag.names().hash_into(name, &mut h); hash_name_list_in_env(dag, level_params, &mut h);
        h.update(&dag.expr_merkle_digest(type_expr).map_err(|e| derr(E_DELTA_ENCODE_FAILED, e.message))?);
        match value_expr { Some(v) => { h.update(&[1]); h.update(&dag.expr_merkle_digest(v).map_err(|e| derr(E_DELTA_ENCODE_FAILED, e.message))?); } None => { h.update(&[0]); } }
        hash_decl_detail_in_env(dag, detail, DeclDetailHashMode::Nld1Closure, &mut h, &mut lm, &mut em, None).map_err(|e| derr(E_DELTA_ENCODE_FAILED, e.message))?;
    } Ok(*h.finalize().as_bytes())
}

pub fn compute_payload_blake3(header_prefix_64: &[u8], payload: &[u8]) -> [u8; 32] { let mut h = hash_domain(NLD1_PAYLOAD_DIGEST_DOMAIN); h.update(header_prefix_64); h.update(payload); *h.finalize().as_bytes() }
pub fn is_valid_name_segment(s: &str) -> bool { is_valid_delta_str_segment(s.as_bytes()) }
fn map_nld1_err(err: Nld1CoreError) -> BinaryDeltaError {
    use Nld1CoreError as E;
    derr(match err { E::WireTooLarge | E::DeclCountExceedsMax | E::StringTableExceedsMax | E::NameTableExceedsMax | E::LevelTableExceedsMax | E::ExprTableExceedsMax => E_DELTA_LIMIT_EXCEEDED, E::TruncatedHeader | E::SectionOverflow | E::SectionOutOfBounds | E::SectionNotContiguous | E::TruncatedPayload => E_DELTA_TRUNCATED, E::BadMagic => E_DELTA_INVALID_MAGIC, E::UnsupportedVersion => E_DELTA_UNSUPPORTED_VERSION, E::NonZeroFlags => E_DELTA_INVALID_FLAGS, E::LengthNotExhausted | E::TrailingBytes => E_DELTA_TRAILING_BYTES }, format!("NLD1 failed: {err:?}"))
}

struct WireCursor<'a> { bytes: &'a [u8], pos: usize }
impl<'a> WireCursor<'a> {
    fn rem(&self) -> usize { self.bytes.len().saturating_sub(self.pos) }
    fn slice(&mut self, len: usize) -> Result<&'a [u8], BinaryDeltaError> { let end = validate_nld1_cursor_advance(self.pos, len, self.bytes.len()).map_err(map_nld1_err)?; let s = self.bytes.get(self.pos..end).ok_or_else(|| derr(E_DELTA_TRUNCATED, "EOF"))?; self.pos = end; Ok(s) }
    fn u8(&mut self) -> Result<u8, BinaryDeltaError> { self.slice(1).map(|s| s[0]) }
    fn bool(&mut self) -> Result<bool, BinaryDeltaError> { match self.u8()? { 0 => Ok(false), 1 => Ok(true), o => fail(E_DELTA_INVALID_TAG, format!("bad bool 0x{o:02x}")) } }
    fn varint(&mut self, max_steps: usize, mask: u8) -> Result<u64, BinaryDeltaError> {
        let (mut acc, mut shift) = (0u64, 0u32);
        for step in 0..max_steps { let b = self.u8()?; ensure!((step + 1 < max_steps || (b & mask) == 0) && (step == 0 || b != 0), derr(E_DELTA_INVALID_TAG, "bad varint")); acc |= u64::from(b & 0x7f) << shift; if (b & 0x80) == 0 { return Ok(acc); } shift += 7; }
        fail(E_DELTA_INVALID_TAG, "unterminated varint")
    }
    fn vu32(&mut self) -> Result<u32, BinaryDeltaError> { self.varint(5, 0xf0).map(|v| v as u32) }
    fn vu64(&mut self) -> Result<u64, BinaryDeltaError> { self.varint(10, 0xfe) }
    fn vec<T>(&mut self, mut f: impl FnMut(&mut Self) -> Result<T, BinaryDeltaError>) -> Result<Vec<T>, BinaryDeltaError> { let len = self.vu32()? as usize; ensure!(len <= MAX_DELTA_LIST_ITEMS, derr(E_DELTA_LIMIT_EXCEEDED, "list len > cap")); let mut out = Vec::with_capacity(len.min(self.rem())); for _ in 0..len { out.push(f(self)?); } Ok(out) }
    fn incl(&mut self, min: u32, max: u32) -> Result<u32, BinaryDeltaError> { let idx = self.vu32()?; ensure!(idx >= min && idx <= max, derr(E_DELTA_INVALID_INDEX, format!("idx {idx} OOB"))); Ok(idx) }
    fn lt(&mut self, bound: u32) -> Result<u32, BinaryDeltaError> { let idx = self.vu32()?; ensure!(idx < bound, derr(E_DELTA_INVALID_INDEX, format!("idx {idx} >= {bound}"))); Ok(idx) }
    fn names_nz(&mut self, max: u32) -> Result<Vec<u32>, BinaryDeltaError> { self.vec(|c| c.incl(1, max)) }
}
fn chk_d(depth: usize) -> Result<u16, BinaryDeltaError> { ensure!(depth <= MAX_DELTA_RECURSION_DEPTH, derr(E_DELTA_DEPTH_EXCEEDED, "depth > cap")); Ok(depth as u16) }
fn d1(depths: &[u16], idx: u32) -> usize { if idx == 0 { 0 } else { usize::from(depths[(idx - 1) as usize]) } }

pub fn decode_binary_delta_export(bytes: &[u8]) -> Result<BinaryDeltaExport, BinaryDeltaError> { decode_binary_delta_export_with_limit(bytes, MAX_DELTA_WIRE_BYTES) }
pub fn decode_binary_delta_export_with_limit(bytes: &[u8], max_wire_bytes: usize) -> Result<BinaryDeltaExport, BinaryDeltaError> {
    let env = parse_nld1_header_envelope(bytes, max_wire_bytes).map_err(map_nld1_err)?;
    let (nl, ll, el, mut base_closure_blake3, mut delta_payload_blake3) = (env.name_table_len, env.level_table_len, env.expr_table_len, [0u8; 32], [0u8; 32]);
    base_closure_blake3.copy_from_slice(&bytes[8..40]); delta_payload_blake3.copy_from_slice(&bytes[NLD1_HEADER_PREFIX_BYTES..env.payload_off]);
    ensure!(compute_payload_blake3(&bytes[0..NLD1_HEADER_PREFIX_BYTES], &bytes[env.payload_off..env.total_len]) == delta_payload_blake3, derr(E_DELTA_PAYLOAD_HASH_MISMATCH, "NLD1 payload BLAKE3 mismatch"));
    validate_nld1_table_bounds(env).map_err(map_nld1_err)?;
    let (mut cur, cap) = (WireCursor { bytes, pos: env.payload_off }, |n: u32, r: usize| (n as usize).min(r));
    let mut strings = Vec::with_capacity(cap(env.string_table_len, cur.rem()));
    for _ in 0..env.string_table_len { let slen = cur.vu32()? as usize; ensure!(slen <= MAX_DELTA_STRING_BYTES, derr(E_DELTA_LIMIT_EXCEEDED, "string > cap")); strings.push(core::str::from_utf8(cur.slice(slen)?).map_err(|_| derr(E_DELTA_INVALID_UTF8, "bad UTF-8"))?.to_string()); }
    let strings_end = cur.pos;
    let (mut names, mut nd) = (Vec::with_capacity(cap(nl, cur.rem())), Vec::with_capacity(cap(nl, cur.rem())));
    for i in 1..=nl {
        let (tag, parent) = (cur.u8()?, cur.lt(i)?); nd.push(chk_d(d1(&nd, parent) + 1)?);
        names.push(match tag { NAME_TAG_STR => { let si = cur.lt(strings.len() as u32)?; ensure!(is_valid_name_segment(&strings[si as usize]), derr(E_DELTA_INVALID_UTF8, "illegal name seg")); DeltaNameEntry::Str { parent, str_idx: si } } NAME_TAG_NUM => DeltaNameEntry::Num { parent, val: cur.vu64()? }, o => return fail(E_DELTA_INVALID_TAG, format!("bad name tag 0x{o:02x}")) });
    }
    let names_end = cur.pos;
    let (mut levels, mut ld) = (Vec::with_capacity(cap(ll, cur.rem())), Vec::with_capacity(cap(ll, cur.rem())));
    for i in 1..=ll {
        let tag = cur.u8()?;
        let (lvl, d) = match tag {
            LEVEL_TAG_SUCC => { let a = cur.lt(i)?; (DeltaLevel::Succ(a), d1(&ld, a) + 1) }
            LEVEL_TAG_MAX | LEVEL_TAG_IMAX => { let (a, b) = (cur.lt(i)?, cur.lt(i)?); (if tag == LEVEL_TAG_MAX { DeltaLevel::Max(a, b) } else { DeltaLevel::IMax(a, b) }, d1(&ld, a).max(d1(&ld, b)) + 1) }
            LEVEL_TAG_PARAM => (DeltaLevel::Param(cur.incl(1, nl)?), 1), o => return fail(E_DELTA_INVALID_TAG, format!("bad level tag 0x{o:02x}")),
        };
        ld.push(chk_d(d)?); levels.push(lvl);
    }
    let levels_end = cur.pos;
    let (mut exprs, mut ed) = (Vec::with_capacity(cap(el, cur.rem())), Vec::with_capacity(cap(el, cur.rem())));
    for i in 0..el {
        let tag = cur.u8()?;
        let (expr, d) = match tag {
            EXPR_TAG_BVAR => (DeltaExpr::BVar(cur.vu64()?), 1usize), EXPR_TAG_SORT => (DeltaExpr::Sort(cur.incl(0, ll)?), 1usize),
            EXPR_TAG_CONST => (DeltaExpr::Const { name: cur.incl(1, nl)?, us: cur.vec(|c| c.incl(0, ll))? }, 1usize),
            EXPR_TAG_APP => { let (f, a) = (cur.lt(i)?, cur.lt(i)?); (DeltaExpr::App { fn_expr: f, arg_expr: a }, usize::from(ed[f as usize]).max(usize::from(ed[a as usize])) + 1) }
            EXPR_TAG_LAM | EXPR_TAG_FORALL => { let (bn, bi) = (cur.incl(0, nl)?, cur.u8()?); ensure!(bi <= BINDER_INST_IMPLICIT, derr(E_DELTA_INVALID_TAG, "bad binder_info")); let (ty, body) = (cur.lt(i)?, cur.lt(i)?); (if tag == EXPR_TAG_LAM { DeltaExpr::Lam { binder_name: bn, binder_info: bi, ty, body } } else { DeltaExpr::ForallE { binder_name: bn, binder_info: bi, ty, body } }, usize::from(ed[ty as usize]).max(usize::from(ed[body as usize])) + 1) }
            EXPR_TAG_LET => { let (dn, nondep, ty, val, body) = (cur.incl(0, nl)?, cur.bool()?, cur.lt(i)?, cur.lt(i)?, cur.lt(i)?); (DeltaExpr::LetE { decl_name: dn, ty, val, body, nondep }, usize::from(ed[ty as usize]).max(usize::from(ed[val as usize])).max(usize::from(ed[body as usize])) + 1) }
            EXPR_TAG_NAT_LIT => { let si = cur.lt(strings.len() as u32)?; ensure!(is_canonical_decimal_nat(&strings[si as usize]), derr(E_DELTA_INVALID_NAT_LIT, "bad natLit")); (DeltaExpr::NatLit(si), 1usize) }
            EXPR_TAG_STR_LIT => (DeltaExpr::StrLit(cur.lt(strings.len() as u32)?), 1usize),
            EXPR_TAG_PROJ => { let (tn, idx, se) = (cur.incl(1, nl)?, cur.vu64()?, cur.lt(i)?); (DeltaExpr::Proj { type_name: tn, idx, struct_expr: se }, usize::from(ed[se as usize]) + 1) }
            o => return fail(E_DELTA_INVALID_TAG, format!("bad expr tag 0x{o:02x}")),
        };
        ed.push(chk_d(d)?); exprs.push(expr);
    }
    let exprs_end = cur.pos;
    let (mut decls, mut seen_names) = (Vec::with_capacity(cap(env.delta_decl_count, cur.rem())), BTreeSet::new());
    for _ in 0..env.delta_decl_count {
        let kind = match cur.u8()? { DECL_TAG_AXIOM => ExportDeclKind::Axiom, DECL_TAG_DEF => ExportDeclKind::Def, DECL_TAG_THM => ExportDeclKind::Thm, DECL_TAG_OPAQUE => ExportDeclKind::Opaque, DECL_TAG_QUOT => ExportDeclKind::Quot, DECL_TAG_IND => ExportDeclKind::Ind, DECL_TAG_CTOR => ExportDeclKind::Ctor, DECL_TAG_REC => ExportDeclKind::Rec, o => return fail(E_DELTA_INVALID_TAG, format!("bad decl tag 0x{o:02x}")) };
        let name = cur.incl(1, nl)?; ensure!(seen_names.insert(name), derr(E_DELTA_DUPLICATE_DECL, "dup delta decl"));
        let (level_params, type_expr) = (cur.names_nz(nl)?, cur.lt(el)?);
        let (value_expr, detail) = match kind {
            ExportDeclKind::Axiom => (None, DeltaDeclDetail::Axiom), ExportDeclKind::Thm => (Some(cur.lt(el)?), DeltaDeclDetail::Thm), ExportDeclKind::Opaque => (Some(cur.lt(el)?), DeltaDeclDetail::Opaque),
            ExportDeclKind::Def => (Some(cur.lt(el)?), DeltaDeclDetail::Def { hints: match cur.u8()? { HINT_TAG_OPAQUE => ReducibilityHint::Opaque, HINT_TAG_ABBREV => ReducibilityHint::Abbrev, HINT_TAG_REGULAR => ReducibilityHint::Regular(cur.vu32()?), o => return fail(E_DELTA_INVALID_TAG, format!("bad hint 0x{o:02x}")) } }),
            ExportDeclKind::Quot => (None, DeltaDeclDetail::Quot { quot_kind: match cur.u8()? { QUOT_TAG_TYPE => QuotKind::Type, QUOT_TAG_CTOR => QuotKind::Ctor, QUOT_TAG_LIFT => QuotKind::Lift, QUOT_TAG_IND => QuotKind::Ind, o => return fail(E_DELTA_INVALID_TAG, format!("bad quot 0x{o:02x}")) } }),
            ExportDeclKind::Ind => { let (np, ni, all, ctors, f) = (cur.vu64()?, cur.vu64()?, cur.names_nz(nl)?, cur.names_nz(nl)?, cur.u8()?); ensure!((f & !0x03) == 0, derr(E_DELTA_INVALID_TAG, "bad ind flags")); (None, DeltaDeclDetail::Ind { num_params: np, num_indices: ni, all, ctors, is_rec: (f & 1) != 0, is_reflexive: (f & 2) != 0, num_nested: cur.vu64()? }) }
            ExportDeclKind::Ctor => (None, DeltaDeclDetail::Ctor { induct: cur.incl(1, nl)?, cidx: cur.vu64()?, num_params: cur.vu64()?, num_fields: cur.vu64()? }),
            ExportDeclKind::Rec => { let (all, np, ni, nm, nmin, k) = (cur.names_nz(nl)?, cur.vu64()?, cur.vu64()?, cur.vu64()?, cur.vu64()?, cur.bool()?); let rules = cur.vec(|c| Ok(DeltaRecRule { ctor: c.incl(1, nl)?, nfields: c.vu64()?, rhs: c.lt(el)? }))?; (None, DeltaDeclDetail::Rec { all, num_params: np, num_indices: ni, num_motives: nm, num_minors: nmin, rules, k }) }
        };
        decls.push(DeltaDecl { name, kind, level_params, type_expr, value_expr, detail });
    }
    validate_nld1_contiguous_sections(env.payload_off, env.total_len, &[strings_end, names_end, levels_end, exprs_end, cur.pos]).map_err(map_nld1_err)?;
    validate_nld1_stream_exhaustion(cur.pos, env.total_len).map_err(map_nld1_err)?;
    let decoded = BinaryDeltaExport { header: BinaryDeltaHeader { version: env.version, flags: env.flags, base_closure_blake3, base_decl_count: env.base_decl_count, delta_decl_count: env.delta_decl_count, string_table_len: env.string_table_len, name_table_len: nl, level_table_len: ll, expr_table_len: el, delta_payload_blake3 }, wire_bytes_len: bytes.len(), strings, names, levels, exprs, decls };
    let mut seen_disp = BTreeSet::new(); for decl in &decoded.decls { ensure!(seen_disp.insert(decoded.display_name(decl.name)), derr(E_DELTA_DUPLICATE_DECL, "dup delta display name")); } Ok(decoded)
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)] pub struct ProducerLeanVersion { major: u16, minor: u16, patch: u16 }
fn ensure_min_ver(actual: ProducerLeanVersion, req: ProducerLeanVersion, ctx: &str) -> Result<(), BinaryDeltaError> { ensure!(actual >= req, derr(E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, format!("{ctx}: {actual} < {req}"))); Ok(()) }
impl ProducerLeanVersion {
    pub const LEAN_4_35_0: Self = Self { major: MIN_PRODUCER_LEAN_MAJOR, minor: MIN_PRODUCER_LEAN_MINOR, patch: MIN_PRODUCER_LEAN_PATCH };
    pub fn new(major: u16, minor: u16, patch: u16) -> Result<Self, BinaryDeltaError> { let v = Self { major, minor, patch }; ensure_min_ver(v, Self::LEAN_4_35_0, "version")?; Ok(v) }
    pub fn parse_strict(raw: &str) -> Result<Self, BinaryDeltaError> {
        let (mut parts, mut nums) = (raw.split('.'), [0u16; 3]);
        for slot in &mut nums { *slot = parts.next().filter(|s| is_canonical_decimal_nat(s)).ok_or_else(|| derr(E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, "bad version"))?.parse::<u16>().map_err(|_| derr(E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, "version overflow"))?; }
        ensure!(parts.next().is_none(), derr(E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, "too many components")); Self::new(nums[0], nums[1], nums[2])
    }
    pub const fn major(self) -> u16 { self.major } pub const fn minor(self) -> u16 { self.minor } pub const fn patch(self) -> u16 { self.patch }
    pub fn meets_minimum(self, min_required: Self) -> bool { self >= min_required }
}
impl fmt::Display for ProducerLeanVersion { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { write!(f, "{}.{}.{}", self.major, self.minor, self.patch) } }
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)] pub struct SemProfileId(String);
impl SemProfileId {
    pub fn new(raw: impl Into<String>) -> Result<Self, BinaryDeltaError> { let s = raw.into(); ensure!(!s.is_empty() && s.len() <= MAX_SEM_PROFILE_ID_BYTES && !s.contains("..") && s.bytes().all(|b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b':' | b'/' | b'-')), derr(E_NLD1_INVALID_PROFILE_ID, "invalid SemProfileId")); Ok(Self(s)) }
    pub fn as_str(&self) -> &str { &self.0 }
}
impl fmt::Display for SemProfileId { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(&self.0) } }
#[derive(Clone, Debug, PartialEq, Eq)] pub struct PinnedBaseProfile { profile_id: SemProfileId, min_producer_version: ProducerLeanVersion, base_closure_blake3: [u8; 32], base_decl_count: u32 }
impl_getters!(PinnedBaseProfile { ref profile_id: SemProfileId, copy min_producer_version: ProducerLeanVersion, copy base_closure_blake3: [u8; 32], copy base_decl_count: u32 });
impl PinnedBaseProfile {
    pub fn new(profile_id: SemProfileId, min_producer_version: ProducerLeanVersion, base_closure_blake3: [u8; 32], base_decl_count: u32) -> Result<Self, BinaryDeltaError> {
        ensure!(base_closure_blake3 != [0u8; 32], derr(E_DELTA_BASE_CLOSURE_MISMATCH, "zero base_closure_blake3")); ensure_min_ver(min_producer_version, ProducerLeanVersion::LEAN_4_35_0, "min_producer_version")?;
        Ok(Self { profile_id, min_producer_version, base_closure_blake3, base_decl_count })
    }
}
#[derive(Clone, Debug, PartialEq, Eq)] pub struct BaseProfileAllowlist { profiles: Vec<PinnedBaseProfile>, table_digest_blake3: [u8; 32] }
pub type BaseClosureProfileTable = BaseProfileAllowlist;
impl_getters!(BaseProfileAllowlist { ref profiles: [PinnedBaseProfile], copy table_digest_blake3: [u8; 32] });
impl BaseProfileAllowlist {
    pub fn new(mut profiles: Vec<PinnedBaseProfile>) -> Result<Self, BinaryDeltaError> {
        ensure!(!profiles.is_empty(), derr(E_NLD1_PROFILE_TABLE_EMPTY, "empty allowlist")); ensure!(profiles.len() <= MAX_BASE_PROFILE_ALLOWLIST_ENTRIES, derr(E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED, "allowlist > cap"));
        profiles.sort_by(|a, b| a.profile_id.cmp(&b.profile_id));
        let (mut seen_ids, mut seen_closures, mut h) = (BTreeSet::new(), BTreeSet::new(), hash_domain(NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN));
        hash_u64(&mut h, profiles.len() as u64);
        for p in &profiles {
            ensure!(seen_ids.insert(p.profile_id.as_str()) && seen_closures.insert((p.base_closure_blake3, p.base_decl_count)), derr(E_NLD1_DUPLICATE_BASE_PROFILE, format!("dup profile `{}`", p.profile_id)));
            let PinnedBaseProfile { ref profile_id, min_producer_version: ProducerLeanVersion { major, minor, patch }, base_closure_blake3, base_decl_count } = *p;
            hash_len_str(&mut h, profile_id.as_str()); for v in [major, minor, patch] { h.update(&v.to_le_bytes()); } h.update(&base_closure_blake3); hash_u32(&mut h, base_decl_count);
        } Ok(Self { profiles, table_digest_blake3: *h.finalize().as_bytes() })
    }
    pub fn get_by_profile_id(&self, profile_id: &SemProfileId) -> Option<&PinnedBaseProfile> { self.profiles.binary_search_by(|p| p.profile_id.cmp(profile_id)).ok().and_then(|i| self.profiles.get(i)) }
    pub fn admit_delta(&self, delta: &BinaryDeltaExport, producer_version: ProducerLeanVersion) -> Result<&PinnedBaseProfile, BinaryDeltaError> {
        ensure_min_ver(producer_version, ProducerLeanVersion::LEAN_4_35_0, "producer version")?;
        let p = self.profiles.iter().find(|p| p.base_closure_blake3 == delta.base_closure_blake3() && p.base_decl_count == delta.base_decl_count()).ok_or_else(|| derr(E_NLD1_UNKNOWN_BASE_PROFILE, "unknown base profile"))?;
        ensure_min_ver(producer_version, p.min_producer_version, "profile min version")?; Ok(p)
    }
    pub fn admit_wire_bytes(&self, wire: &[u8], producer_version: ProducerLeanVersion) -> Result<(BinaryDeltaExport, &PinnedBaseProfile), BinaryDeltaError> { let d = decode_binary_delta_export(wire)?; let p = self.admit_delta(&d, producer_version)?; Ok((d, p)) }
}
