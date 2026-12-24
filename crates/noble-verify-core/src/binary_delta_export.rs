#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` deterministic binary Merkle-delta wire format (`NLD1` / `noble-lean-delta/v1`).

use alloc::{collections::{BTreeMap, BTreeSet}, format, string::{String, ToString}, vec::Vec};
use core::fmt;
use noble_pcc_elf_core::dag_scc_core::is_valid_delta_str_segment;
use noble_pcc_elf_core::nld1_nfat_core::{
    parse_nld1_header_envelope, validate_nld1_contiguous_sections, validate_nld1_cursor_advance,
    validate_nld1_stream_exhaustion, validate_nld1_table_bounds, Nld1CoreError, MAX_NLD1_DECLS,
    MAX_NLD1_EXPRS, MAX_NLD1_LEVELS, MAX_NLD1_NAMES, MAX_NLD1_STRINGS, MAX_NLD1_WIRE_BYTES,
    NLD1_HEADER_BYTES as CORE_NLD1_HEADER_BYTES, NLD1_HEADER_PREFIX_BYTES as CORE_NLD1_HEADER_PREFIX_BYTES,
    NLD1_VERSION as CORE_NLD1_VERSION,
};
use crate::option_b_dag::{is_canonical_decimal_nat, ExportDag, ExportDecl, ExportDeclDetail, ExportDeclKind, ExportRecRule, QuotKind, ReducibilityHint, OPTB_BASE_DECL_DIGEST_DOMAIN};
use crate::recipe::{define_coded_error, ensure, hash_cstr, hash_domain, hash_len_str, hash_u64, impl_getters, pub_err_codes};

pub const NLD1_MAGIC: [u8; 4] = *b"NLD1"; pub const NLD1_VERSION: u16 = 1;
pub const NLD1_SCHEMA_ID: &str = "noble-lean-delta/v1";
pub const NLD1_PAYLOAD_DIGEST_DOMAIN: &str = "noble-lean-delta-export/v1";
pub const NLD1_BASE_CLOSURE_DIGEST_DOMAIN: &str = "noble-lean-delta-base-closure/v1";
pub const NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN: &str = "noble-nld1-base-profile-allowlist/v1";
pub const NLD1_HEADER_BYTES: usize = 96; pub const MAX_DELTA_WIRE_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_DELTA_STRINGS: usize = 250_000; pub const MAX_DELTA_STRING_BYTES: usize = 1024 * 1024;
pub const MAX_DELTA_NAMES: usize = 250_000; pub const MAX_DELTA_LEVELS: usize = 250_000;
pub const MAX_DELTA_EXPRS: usize = 500_000; pub const MAX_DELTA_DECLS: usize = 50_000;
pub const MAX_DELTA_LIST_ITEMS: usize = 16_384; pub const MAX_DELTA_RECURSION_DEPTH: usize = 2_048;
pub const MIN_PRODUCER_LEAN_MAJOR: u16 = 4; pub const MIN_PRODUCER_LEAN_MINOR: u16 = 35; pub const MIN_PRODUCER_LEAN_PATCH: u16 = 0;
pub const MAX_BASE_PROFILE_ALLOWLIST_ENTRIES: usize = 64; pub const MAX_SEM_PROFILE_ID_BYTES: usize = 128;

const _: () = assert!(
    NLD1_HEADER_BYTES == CORE_NLD1_HEADER_BYTES && NLD1_VERSION == CORE_NLD1_VERSION
        && MAX_DELTA_WIRE_BYTES == MAX_NLD1_WIRE_BYTES && MAX_DELTA_DECLS == MAX_NLD1_DECLS as usize
        && MAX_DELTA_STRINGS == MAX_NLD1_STRINGS as usize && MAX_DELTA_NAMES == MAX_NLD1_NAMES as usize
        && MAX_DELTA_LEVELS == MAX_NLD1_LEVELS as usize && MAX_DELTA_EXPRS == MAX_NLD1_EXPRS as usize
);

pub_err_codes!(
    E_DELTA_INVALID_MAGIC, E_DELTA_UNSUPPORTED_VERSION, E_DELTA_INVALID_FLAGS, E_DELTA_TRUNCATED,
    E_DELTA_TRAILING_BYTES, E_DELTA_PAYLOAD_HASH_MISMATCH, E_DELTA_LIMIT_EXCEEDED, E_DELTA_INVALID_TAG,
    E_DELTA_INVALID_UTF8, E_DELTA_INVALID_INDEX, E_DELTA_INVALID_NAT_LIT, E_DELTA_DUPLICATE_DECL,
    E_DELTA_SHADOWS_BASE_DECL, E_DELTA_BASE_CLOSURE_MISMATCH, E_DELTA_FORBIDDEN_AXIOM,
    E_DELTA_UNPINNED_NESTED_INDUCTIVE, E_DELTA_DEPTH_EXCEEDED, E_DELTA_ENCODE_FAILED,
    E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, E_NLD1_INVALID_PROFILE_ID, E_NLD1_DUPLICATE_BASE_PROFILE,
    E_NLD1_UNKNOWN_BASE_PROFILE, E_NLD1_PROFILE_TABLE_EMPTY, E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED,
);

pub const NAME_TAG_STR: u8 = 1; pub const NAME_TAG_NUM: u8 = 2;
pub const LEVEL_TAG_SUCC: u8 = 1; pub const LEVEL_TAG_MAX: u8 = 2; pub const LEVEL_TAG_IMAX: u8 = 3; pub const LEVEL_TAG_PARAM: u8 = 4;
pub const EXPR_TAG_BVAR: u8 = 0; pub const EXPR_TAG_SORT: u8 = 1; pub const EXPR_TAG_CONST: u8 = 2; pub const EXPR_TAG_APP: u8 = 3;
pub const EXPR_TAG_LAM: u8 = 4; pub const EXPR_TAG_FORALL: u8 = 5; pub const EXPR_TAG_LET: u8 = 6; pub const EXPR_TAG_NAT_LIT: u8 = 7;
pub const EXPR_TAG_STR_LIT: u8 = 8; pub const EXPR_TAG_PROJ: u8 = 9;
pub const DECL_TAG_AXIOM: u8 = 0; pub const DECL_TAG_DEF: u8 = 1; pub const DECL_TAG_THM: u8 = 2; pub const DECL_TAG_OPAQUE: u8 = 3;
pub const DECL_TAG_QUOT: u8 = 4; pub const DECL_TAG_IND: u8 = 5; pub const DECL_TAG_CTOR: u8 = 6; pub const DECL_TAG_REC: u8 = 7;
pub const HINT_TAG_OPAQUE: u8 = 0; pub const HINT_TAG_ABBREV: u8 = 1; pub const HINT_TAG_REGULAR: u8 = 2;
pub const QUOT_TAG_TYPE: u8 = 0; pub const QUOT_TAG_CTOR: u8 = 1; pub const QUOT_TAG_LIFT: u8 = 2; pub const QUOT_TAG_IND: u8 = 3;
pub const BINDER_DEFAULT: u8 = 0; pub const BINDER_IMPLICIT: u8 = 1; pub const BINDER_STRICT_IMPLICIT: u8 = 2; pub const BINDER_INST_IMPLICIT: u8 = 3;

define_coded_error!(BinaryDeltaError);
fn fail<T>(code: &'static str, msg: impl Into<String>) -> Result<T, BinaryDeltaError> { Err(BinaryDeltaError::new(code, msg)) }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BinaryDeltaHeader {
    pub version: u16, pub flags: u16, pub base_closure_blake3: [u8; 32], pub base_decl_count: u32,
    pub delta_decl_count: u32, pub string_table_len: u32, pub name_table_len: u32, pub level_table_len: u32,
    pub expr_table_len: u32, pub delta_payload_blake3: [u8; 32],
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DeltaNameEntry { Str { parent: u32, str_idx: u32 }, Num { parent: u32, val: u64 } }
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DeltaLevel { Succ(u32), Max(u32, u32), IMax(u32, u32), Param(u32) }
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DeltaExpr {
    BVar(u64), Sort(u32), Const { name: u32, us: Vec<u32> }, App { fn_expr: u32, arg_expr: u32 },
    Lam { binder_name: u32, binder_info: u8, ty: u32, body: u32 }, ForallE { binder_name: u32, binder_info: u8, ty: u32, body: u32 },
    LetE { decl_name: u32, ty: u32, val: u32, body: u32, nondep: bool }, NatLit(u32), StrLit(u32), Proj { type_name: u32, idx: u64, struct_expr: u32 },
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeltaRecRule { pub ctor: u32, pub nfields: u64, pub rhs: u32 }
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeltaDeclDetail {
    Axiom, Def { hints: ReducibilityHint }, Thm, Opaque, Quot { quot_kind: QuotKind },
    Ind { num_params: u64, num_indices: u64, all: Vec<u32>, ctors: Vec<u32>, is_rec: bool, is_reflexive: bool, num_nested: u64 },
    Ctor { induct: u32, cidx: u64, num_params: u64, num_fields: u64 },
    Rec { all: Vec<u32>, num_params: u64, num_indices: u64, num_motives: u64, num_minors: u64, rules: Vec<DeltaRecRule>, k: bool },
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaDecl { pub name: u32, pub kind: ExportDeclKind, pub level_params: Vec<u32>, pub type_expr: u32, pub value_expr: Option<u32>, pub detail: DeltaDeclDetail }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryDeltaExport {
    header: BinaryDeltaHeader, wire_bytes_len: usize, strings: Vec<String>, names: Vec<DeltaNameEntry>,
    levels: Vec<DeltaLevel>, exprs: Vec<DeltaExpr>, decls: Vec<DeltaDecl>,
}
impl_getters!(BinaryDeltaExport {
    cref header: BinaryDeltaHeader, copy wire_bytes_len: usize, ref strings: [String],
    ref names: [DeltaNameEntry], ref levels: [DeltaLevel], ref exprs: [DeltaExpr], ref decls: [DeltaDecl],
});
impl BinaryDeltaExport {
    pub const fn base_closure_blake3(&self) -> [u8; 32] { self.header.base_closure_blake3 }
    pub const fn base_decl_count(&self) -> u32 { self.header.base_decl_count }
    pub const fn delta_decl_count(&self) -> u32 { self.header.delta_decl_count }
    pub const fn delta_payload_blake3(&self) -> [u8; 32] { self.header.delta_payload_blake3 }
    pub fn display_name(&self, mut name_idx: u32) -> String {
        if name_idx == 0 { return String::new(); }
        let (mut chain, mut guard) = (Vec::with_capacity(8), 0usize);
        while name_idx != 0 && guard <= MAX_DELTA_RECURSION_DEPTH {
            let Some(&entry) = self.names.get(name_idx.saturating_sub(1) as usize) else { break };
            chain.push(entry);
            name_idx = match entry { DeltaNameEntry::Str { parent, str_idx: _ } | DeltaNameEntry::Num { parent, val: _ } => parent };
            guard = guard.saturating_add(1);
        }
        let mut out = String::new();
        for (i, entry) in chain.into_iter().rev().enumerate() {
            if i > 0 { out.push('.'); }
            match entry {
                DeltaNameEntry::Str { parent: _, str_idx } => { if let Some(s) = self.strings.get(str_idx as usize) { out.push_str(s); } }
                DeltaNameEntry::Num { parent: _, val } => { out.push('#'); out.push_str(&val.to_string()); }
            }
        }
        out
    }
}

pub fn compute_base_closure_blake3(dag: &ExportDag, base_decl_names: &BTreeSet<String>) -> Result<[u8; 32], BinaryDeltaError> {
    let mut name_to_id = BTreeMap::new();
    for &nm in dag.decl_order() {
        let d = dag.names().display(nm);
        if base_decl_names.contains(&d) { name_to_id.insert(d, nm); }
    }
    let mut h = hash_domain(NLD1_BASE_CLOSURE_DIGEST_DOMAIN);
    hash_u64(&mut h, base_decl_names.len() as u64);
    for name_str in base_decl_names {
        let nm = name_to_id.get(name_str).copied().ok_or_else(|| BinaryDeltaError::new(E_DELTA_ENCODE_FAILED, format!("base decl `{name_str}` absent")))?;
        let decl = dag.get_decl(nm).ok_or_else(|| BinaryDeltaError::new(E_DELTA_ENCODE_FAILED, format!("base decl `{name_str}` missing")))?;
        hash_decl_into_closure(dag, decl, &mut h)?;
    }
    Ok(*h.finalize().as_bytes())
}

fn hash_name_list(dag: &ExportDag, names: &[u32], h: &mut blake3::Hasher) {
    hash_u64(h, names.len() as u64); for &n in names { dag.names().hash_into(n, h); }
}
fn hash_u64s(h: &mut blake3::Hasher, vals: &[u64]) { for &v in vals { hash_u64(h, v); } }
fn hash_expr_digest(dag: &ExportDag, expr: u64, decl_name: u32, label: &str, h: &mut blake3::Hasher) -> Result<(), BinaryDeltaError> {
    let d = dag.expr_merkle_digest(expr).map_err(|e| BinaryDeltaError::new(E_DELTA_ENCODE_FAILED, format!("base decl `{}` {label} digest failed: {e}", dag.names().display(decl_name))))?;
    h.update(&d); Ok(())
}

fn hash_decl_into_closure(dag: &ExportDag, decl: &ExportDecl, h: &mut blake3::Hasher) -> Result<(), BinaryDeltaError> {
    let ExportDecl { name, kind, ref level_params, type_expr, value_expr, ref detail } = *decl;
    hash_cstr(h, OPTB_BASE_DECL_DIGEST_DOMAIN); hash_cstr(h, kind.as_str());
    dag.names().hash_into(name, h); hash_name_list(dag, level_params, h);
    hash_expr_digest(dag, type_expr, name, "type_expr", h)?;
    match value_expr { Some(v) => { h.update(&[1u8]); hash_expr_digest(dag, v, name, "value_expr", h)?; } None => { h.update(&[0u8]); } }
    match *detail {
        ExportDeclDetail::Axiom => { h.update(b"detail:axiom\0"); }
        ExportDeclDetail::Thm => { h.update(b"detail:thm\0"); }
        ExportDeclDetail::Opaque => { h.update(b"detail:opaque\0"); }
        ExportDeclDetail::Def { hints } => {
            h.update(b"detail:def\0");
            match hints {
                ReducibilityHint::Opaque => { h.update(&[HINT_TAG_OPAQUE]); }
                ReducibilityHint::Abbrev => { h.update(&[HINT_TAG_ABBREV]); }
                ReducibilityHint::Regular(v) => { h.update(&[HINT_TAG_REGULAR]); h.update(&v.to_le_bytes()); }
            }
        }
        ExportDeclDetail::Quot { quot_kind } => {
            h.update(b"detail:quot\0");
            h.update(&[match quot_kind { QuotKind::Type => QUOT_TAG_TYPE, QuotKind::Ctor => QUOT_TAG_CTOR, QuotKind::Lift => QUOT_TAG_LIFT, QuotKind::Ind => QUOT_TAG_IND }]);
        }
        ExportDeclDetail::Ind { num_params, num_indices, ref all, ref ctors, is_rec, is_reflexive, num_nested } => {
            h.update(b"detail:ind\0"); hash_u64s(h, &[num_params, num_indices]);
            h.update(&[u8::from(is_rec), u8::from(is_reflexive)]); hash_u64(h, num_nested);
            hash_name_list(dag, all, h); hash_name_list(dag, ctors, h);
        }
        ExportDeclDetail::Ctor { induct, cidx, num_params, num_fields } => {
            h.update(b"detail:ctor\0"); dag.names().hash_into(induct, h); hash_u64s(h, &[cidx, num_params, num_fields]);
        }
        ExportDeclDetail::Rec { ref all, num_params, num_indices, num_motives, num_minors, ref rules, k } => {
            h.update(b"detail:rec\0"); hash_u64s(h, &[num_params, num_indices, num_motives, num_minors]);
            h.update(&[u8::from(k)]); hash_name_list(dag, all, h); hash_u64(h, rules.len() as u64);
            for &ExportRecRule { ctor, nfields, rhs } in rules {
                dag.names().hash_into(ctor, h); hash_u64(h, nfields); hash_expr_digest(dag, rhs, name, "rec rule rhs", h)?;
            }
        }
    }
    Ok(())
}

pub fn compute_payload_blake3(header_prefix_64: &[u8], payload: &[u8]) -> [u8; 32] {
    let mut h = hash_domain(NLD1_PAYLOAD_DIGEST_DOMAIN); h.update(header_prefix_64); h.update(payload); *h.finalize().as_bytes()
}
pub fn is_valid_name_segment(s: &str) -> bool { is_valid_delta_str_segment(s.as_bytes()) }

fn map_nld1_core_error(err: Nld1CoreError) -> BinaryDeltaError {
    let code = match err {
        Nld1CoreError::WireTooLarge | Nld1CoreError::DeclCountExceedsMax | Nld1CoreError::StringTableExceedsMax | Nld1CoreError::NameTableExceedsMax | Nld1CoreError::LevelTableExceedsMax | Nld1CoreError::ExprTableExceedsMax => E_DELTA_LIMIT_EXCEEDED,
        Nld1CoreError::TruncatedHeader | Nld1CoreError::SectionOverflow | Nld1CoreError::SectionOutOfBounds | Nld1CoreError::SectionNotContiguous | Nld1CoreError::TruncatedPayload => E_DELTA_TRUNCATED,
        Nld1CoreError::BadMagic => E_DELTA_INVALID_MAGIC,
        Nld1CoreError::UnsupportedVersion => E_DELTA_UNSUPPORTED_VERSION,
        Nld1CoreError::NonZeroFlags => E_DELTA_INVALID_FLAGS,
        Nld1CoreError::LengthNotExhausted | Nld1CoreError::TrailingBytes => E_DELTA_TRAILING_BYTES,
    };
    BinaryDeltaError::new(code, format!("NLD1 validation failed: {err:?}"))
}

struct WireCursor<'a> { bytes: &'a [u8], pos: usize }
impl<'a> WireCursor<'a> {
    fn remaining(&self) -> usize { self.bytes.len().saturating_sub(self.pos) }
    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], BinaryDeltaError> {
        let end = validate_nld1_cursor_advance(self.pos, len, self.bytes.len()).map_err(map_nld1_core_error)?;
        let s = self.bytes.get(self.pos..end).ok_or_else(|| BinaryDeltaError::new(E_DELTA_TRUNCATED, "unexpected EOF"))?;
        self.pos = end; Ok(s)
    }
    fn read_u8(&mut self) -> Result<u8, BinaryDeltaError> { self.read_slice(1).map(|s| s[0]) }
    fn read_bool_strict(&mut self) -> Result<bool, BinaryDeltaError> {
        match self.read_u8()? { 0 => Ok(false), 1 => Ok(true), o => fail(E_DELTA_INVALID_TAG, format!("invalid bool 0x{o:02x}")) }
    }
    fn read_varint(&mut self, max_steps: usize, overflow_mask: u8, label: &str) -> Result<u64, BinaryDeltaError> {
        let (mut acc, mut shift) = (0u64, 0u32);
        for step in 0..max_steps {
            let b = self.read_u8()?;
            ensure!(step + 1 < max_steps || (b & overflow_mask) == 0, BinaryDeltaError::new(E_DELTA_INVALID_TAG, format!("varint {label} overflow")));
            ensure!(step == 0 || b != 0, BinaryDeltaError::new(E_DELTA_INVALID_TAG, format!("overlong varint {label}")));
            acc |= u64::from(b & 0x7f) << shift;
            if (b & 0x80) == 0 { return Ok(acc); }
            shift = shift.saturating_add(7);
        }
        fail(E_DELTA_INVALID_TAG, format!("unterminated varint {label}"))
    }
    fn read_var_u32(&mut self) -> Result<u32, BinaryDeltaError> { self.read_varint(5, 0xf0, "u32").map(|v| v as u32) }
    fn read_var_u64(&mut self) -> Result<u64, BinaryDeltaError> { self.read_varint(10, 0xfe, "u64") }
    fn read_bounded_vec<T>(&mut self, label: &str, mut f: impl FnMut(&mut Self) -> Result<T, BinaryDeltaError>) -> Result<Vec<T>, BinaryDeltaError> {
        let len = self.read_var_u32()? as usize;
        ensure!(len <= MAX_DELTA_LIST_ITEMS, BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, format!("{label} len {len} > cap")));
        let mut out = Vec::with_capacity(len.min(self.remaining()));
        for _ in 0..len { out.push(f(self)?); }
        Ok(out)
    }
    fn read_idx_incl(&mut self, min: u32, max: u32, label: &str) -> Result<u32, BinaryDeltaError> {
        let idx = self.read_var_u32()?;
        ensure!(idx >= min && idx <= max, BinaryDeltaError::new(E_DELTA_INVALID_INDEX, format!("{label} index {idx} out of {min}..={max}"))); Ok(idx)
    }
    fn read_idx_lt(&mut self, bound: u32, label: &str) -> Result<u32, BinaryDeltaError> {
        let idx = self.read_var_u32()?;
        ensure!(idx < bound, BinaryDeltaError::new(E_DELTA_INVALID_INDEX, format!("{label} index {idx} >= {bound}"))); Ok(idx)
    }
    fn read_name_nz(&mut self, max: u32, label: &str) -> Result<u32, BinaryDeltaError> { self.read_idx_incl(1, max, label) }
    fn read_name_opt(&mut self, max: u32, label: &str) -> Result<u32, BinaryDeltaError> { self.read_idx_incl(0, max, label) }
    fn read_level(&mut self, max: u32, label: &str) -> Result<u32, BinaryDeltaError> { self.read_idx_incl(0, max, label) }
    fn read_name_nz_vec(&mut self, max: u32, label: &str) -> Result<Vec<u32>, BinaryDeltaError> { self.read_bounded_vec(label, |c| c.read_name_nz(max, label)) }
}

fn check_depth(depth: usize, label: &str, i: u32) -> Result<u16, BinaryDeltaError> {
    ensure!(depth <= MAX_DELTA_RECURSION_DEPTH, BinaryDeltaError::new(E_DELTA_DEPTH_EXCEEDED, format!("{label}[{i}] depth {depth} > cap"))); Ok(depth as u16)
}
fn depth_1based(depths: &[u16], idx: u32) -> usize { if idx == 0 { 0 } else { usize::from(depths[(idx - 1) as usize]) } }

pub fn decode_binary_delta_export(bytes: &[u8]) -> Result<BinaryDeltaExport, BinaryDeltaError> {
    decode_binary_delta_export_with_limit(bytes, MAX_DELTA_WIRE_BYTES)
}

pub fn decode_binary_delta_export_with_limit(bytes: &[u8], max_wire_bytes: usize) -> Result<BinaryDeltaExport, BinaryDeltaError> {
    let env = parse_nld1_header_envelope(bytes, max_wire_bytes).map_err(map_nld1_core_error)?;
    let (name_len, level_len, expr_len) = (env.name_table_len, env.level_table_len, env.expr_table_len);
    let (mut base_closure_blake3, mut delta_payload_blake3) = ([0u8; 32], [0u8; 32]);
    base_closure_blake3.copy_from_slice(&bytes[8..40]);
    delta_payload_blake3.copy_from_slice(&bytes[CORE_NLD1_HEADER_PREFIX_BYTES..env.payload_off]);
    ensure!(compute_payload_blake3(&bytes[0..CORE_NLD1_HEADER_PREFIX_BYTES], &bytes[env.payload_off..env.total_len]) == delta_payload_blake3, BinaryDeltaError::new(E_DELTA_PAYLOAD_HASH_MISMATCH, "NLD1 payload BLAKE3 mismatch"));
    validate_nld1_table_bounds(env).map_err(map_nld1_core_error)?;
    let mut cur = WireCursor { bytes, pos: env.payload_off };

    let mut strings = Vec::with_capacity((env.string_table_len as usize).min(cur.remaining()));
    for idx in 0..env.string_table_len {
        let slen = cur.read_var_u32()? as usize;
        ensure!(slen <= MAX_DELTA_STRING_BYTES, BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, format!("string[{idx}] len {slen} > cap")));
        let s = core::str::from_utf8(cur.read_slice(slen)?).map_err(|_| BinaryDeltaError::new(E_DELTA_INVALID_UTF8, format!("string[{idx}] invalid UTF-8")))?;
        strings.push(s.to_string());
    }
    let strings_end = cur.pos;

    let (mut names, mut name_depths) = (Vec::with_capacity((name_len as usize).min(cur.remaining())), Vec::with_capacity((name_len as usize).min(cur.remaining())));
    for i in 1..=name_len {
        let (tag, parent) = (cur.read_u8()?, cur.read_idx_lt(i, "name.parent")?);
        let depth = check_depth(depth_1based(&name_depths, parent).saturating_add(1), "name", i)?;
        let entry = match tag {
            NAME_TAG_STR => {
                let str_idx = cur.read_idx_lt(strings.len() as u32, "name.str")?;
                ensure!(is_valid_name_segment(&strings[str_idx as usize]), BinaryDeltaError::new(E_DELTA_INVALID_UTF8, format!("illegal Lean name segment at name[{i}]")));
                DeltaNameEntry::Str { parent, str_idx }
            }
            NAME_TAG_NUM => DeltaNameEntry::Num { parent, val: cur.read_var_u64()? },
            o => return fail(E_DELTA_INVALID_TAG, format!("invalid name tag 0x{o:02x}")),
        };
        names.push(entry); name_depths.push(depth);
    }
    let names_end = cur.pos;

    let (mut levels, mut level_depths) = (Vec::with_capacity((level_len as usize).min(cur.remaining())), Vec::with_capacity((level_len as usize).min(cur.remaining())));
    for i in 1..=level_len {
        let tag = cur.read_u8()?;
        let (lvl, d) = match tag {
            LEVEL_TAG_SUCC => { let a = cur.read_idx_lt(i, "level.succ")?; (DeltaLevel::Succ(a), depth_1based(&level_depths, a).saturating_add(1)) }
            LEVEL_TAG_MAX | LEVEL_TAG_IMAX => {
                let (a, b) = (cur.read_idx_lt(i, "level.a")?, cur.read_idx_lt(i, "level.b")?);
                let d = depth_1based(&level_depths, a).max(depth_1based(&level_depths, b)).saturating_add(1);
                (if tag == LEVEL_TAG_MAX { DeltaLevel::Max(a, b) } else { DeltaLevel::IMax(a, b) }, d)
            }
            LEVEL_TAG_PARAM => (DeltaLevel::Param(cur.read_name_nz(name_len, "level.param")?), 1),
            o => return fail(E_DELTA_INVALID_TAG, format!("invalid level tag 0x{o:02x}")),
        };
        level_depths.push(check_depth(d, "level", i)?); levels.push(lvl);
    }
    let levels_end = cur.pos;

    let (mut exprs, mut expr_depths) = (Vec::with_capacity((expr_len as usize).min(cur.remaining())), Vec::with_capacity((expr_len as usize).min(cur.remaining())));
    for i in 0..expr_len {
        let tag = cur.read_u8()?;
        let (expr, d) = match tag {
            EXPR_TAG_BVAR => (DeltaExpr::BVar(cur.read_var_u64()?), 1usize),
            EXPR_TAG_SORT => (DeltaExpr::Sort(cur.read_level(level_len, "expr.sort")?), 1usize),
            EXPR_TAG_CONST => {
                let name = cur.read_name_nz(name_len, "expr.const")?;
                let us = cur.read_bounded_vec("expr.const.us", |c| c.read_level(level_len, "expr.const.us"))?;
                (DeltaExpr::Const { name, us }, 1usize)
            }
            EXPR_TAG_APP => {
                let (f, a) = (cur.read_idx_lt(i, "expr.app.fn")?, cur.read_idx_lt(i, "expr.app.arg")?);
                (DeltaExpr::App { fn_expr: f, arg_expr: a }, usize::from(expr_depths[f as usize]).max(usize::from(expr_depths[a as usize])).saturating_add(1))
            }
            EXPR_TAG_LAM | EXPR_TAG_FORALL => {
                let (binder_name, binder_info) = (cur.read_name_opt(name_len, "expr.binder")?, cur.read_u8()?);
                ensure!(binder_info <= BINDER_INST_IMPLICIT, BinaryDeltaError::new(E_DELTA_INVALID_TAG, format!("invalid binder_info {binder_info}")));
                let (ty, body) = (cur.read_idx_lt(i, "expr.binder.ty")?, cur.read_idx_lt(i, "expr.binder.body")?);
                let d = usize::from(expr_depths[ty as usize]).max(usize::from(expr_depths[body as usize])).saturating_add(1);
                (if tag == EXPR_TAG_LAM { DeltaExpr::Lam { binder_name, binder_info, ty, body } } else { DeltaExpr::ForallE { binder_name, binder_info, ty, body } }, d)
            }
            EXPR_TAG_LET => {
                let (decl_name, nondep) = (cur.read_name_opt(name_len, "expr.let")?, cur.read_bool_strict()?);
                let (ty, val, body) = (cur.read_idx_lt(i, "expr.let.ty")?, cur.read_idx_lt(i, "expr.let.val")?, cur.read_idx_lt(i, "expr.let.body")?);
                let d = usize::from(expr_depths[ty as usize]).max(usize::from(expr_depths[val as usize])).max(usize::from(expr_depths[body as usize])).saturating_add(1);
                (DeltaExpr::LetE { decl_name, ty, val, body, nondep }, d)
            }
            EXPR_TAG_NAT_LIT => {
                let si = cur.read_idx_lt(strings.len() as u32, "expr.natLit")?;
                ensure!(is_canonical_decimal_nat(&strings[si as usize]), BinaryDeltaError::new(E_DELTA_INVALID_NAT_LIT, "non-canonical natLit"));
                (DeltaExpr::NatLit(si), 1usize)
            }
            EXPR_TAG_STR_LIT => (DeltaExpr::StrLit(cur.read_idx_lt(strings.len() as u32, "expr.strLit")?), 1usize),
            EXPR_TAG_PROJ => {
                let (type_name, idx, struct_expr) = (cur.read_name_nz(name_len, "expr.proj")?, cur.read_var_u64()?, cur.read_idx_lt(i, "expr.proj.struct")?);
                (DeltaExpr::Proj { type_name, idx, struct_expr }, usize::from(expr_depths[struct_expr as usize]).saturating_add(1))
            }
            o => return fail(E_DELTA_INVALID_TAG, format!("invalid expr tag 0x{o:02x}")),
        };
        expr_depths.push(check_depth(d, "expr", i)?); exprs.push(expr);
    }
    let exprs_end = cur.pos;

    let (mut decls, mut seen_names) = (Vec::with_capacity((env.delta_decl_count as usize).min(cur.remaining())), BTreeSet::new());
    for _ in 0..env.delta_decl_count {
        let kind = match cur.read_u8()? {
            DECL_TAG_AXIOM => ExportDeclKind::Axiom, DECL_TAG_DEF => ExportDeclKind::Def, DECL_TAG_THM => ExportDeclKind::Thm,
            DECL_TAG_OPAQUE => ExportDeclKind::Opaque, DECL_TAG_QUOT => ExportDeclKind::Quot, DECL_TAG_IND => ExportDeclKind::Ind,
            DECL_TAG_CTOR => ExportDeclKind::Ctor, DECL_TAG_REC => ExportDeclKind::Rec,
            o => return fail(E_DELTA_INVALID_TAG, format!("invalid decl tag 0x{o:02x}")),
        };
        let name = cur.read_name_nz(name_len, "decl.name")?;
        ensure!(seen_names.insert(name), BinaryDeltaError::new(E_DELTA_DUPLICATE_DECL, format!("duplicate delta decl name {name}")));
        let (level_params, type_expr) = (cur.read_name_nz_vec(name_len, "decl.levelParam")?, cur.read_idx_lt(expr_len, "decl.type")?);
        let (value_expr, detail) = match kind {
            ExportDeclKind::Axiom => (None, DeltaDeclDetail::Axiom),
            ExportDeclKind::Thm => (Some(cur.read_idx_lt(expr_len, "thm.value")?), DeltaDeclDetail::Thm),
            ExportDeclKind::Opaque => (Some(cur.read_idx_lt(expr_len, "opaque.value")?), DeltaDeclDetail::Opaque),
            ExportDeclKind::Def => {
                let v = cur.read_idx_lt(expr_len, "def.value")?;
                let hints = match cur.read_u8()? { HINT_TAG_OPAQUE => ReducibilityHint::Opaque, HINT_TAG_ABBREV => ReducibilityHint::Abbrev, HINT_TAG_REGULAR => ReducibilityHint::Regular(cur.read_var_u32()?), o => return fail(E_DELTA_INVALID_TAG, format!("invalid hint tag 0x{o:02x}")) };
                (Some(v), DeltaDeclDetail::Def { hints })
            }
            ExportDeclKind::Quot => {
                let quot_kind = match cur.read_u8()? { QUOT_TAG_TYPE => QuotKind::Type, QUOT_TAG_CTOR => QuotKind::Ctor, QUOT_TAG_LIFT => QuotKind::Lift, QUOT_TAG_IND => QuotKind::Ind, o => return fail(E_DELTA_INVALID_TAG, format!("invalid quot tag 0x{o:02x}")) };
                (None, DeltaDeclDetail::Quot { quot_kind })
            }
            ExportDeclKind::Ind => {
                let (num_params, num_indices, all, ctors, ind_flags) = (cur.read_var_u64()?, cur.read_var_u64()?, cur.read_name_nz_vec(name_len, "ind.all")?, cur.read_name_nz_vec(name_len, "ind.ctors")?, cur.read_u8()?);
                ensure!((ind_flags & !0x03) == 0, BinaryDeltaError::new(E_DELTA_INVALID_TAG, format!("invalid ind flags 0x{ind_flags:02x}")));
                (None, DeltaDeclDetail::Ind { num_params, num_indices, all, ctors, is_rec: (ind_flags & 1) != 0, is_reflexive: (ind_flags & 2) != 0, num_nested: cur.read_var_u64()? })
            }
            ExportDeclKind::Ctor => (None, DeltaDeclDetail::Ctor { induct: cur.read_name_nz(name_len, "ctor.induct")?, cidx: cur.read_var_u64()?, num_params: cur.read_var_u64()?, num_fields: cur.read_var_u64()? }),
            ExportDeclKind::Rec => {
                let (all, num_params, num_indices, num_motives, num_minors, k) = (cur.read_name_nz_vec(name_len, "rec.all")?, cur.read_var_u64()?, cur.read_var_u64()?, cur.read_var_u64()?, cur.read_var_u64()?, cur.read_bool_strict()?);
                let rules = cur.read_bounded_vec("rec.rules", |c| Ok(DeltaRecRule { ctor: c.read_name_nz(name_len, "rec.rule.ctor")?, nfields: c.read_var_u64()?, rhs: c.read_idx_lt(expr_len, "rec.rule.rhs")? }))?;
                (None, DeltaDeclDetail::Rec { all, num_params, num_indices, num_motives, num_minors, rules, k })
            }
        };
        decls.push(DeltaDecl { name, kind, level_params, type_expr, value_expr, detail });
    }
    let decls_end = cur.pos;

    validate_nld1_contiguous_sections(env.payload_off, env.total_len, &[strings_end, names_end, levels_end, exprs_end, decls_end]).map_err(map_nld1_core_error)?;
    validate_nld1_stream_exhaustion(cur.pos, env.total_len).map_err(map_nld1_core_error)?;
    let decoded = BinaryDeltaExport {
        header: BinaryDeltaHeader { version: env.version, flags: env.flags, base_closure_blake3, base_decl_count: env.base_decl_count, delta_decl_count: env.delta_decl_count, string_table_len: env.string_table_len, name_table_len: name_len, level_table_len: level_len, expr_table_len: expr_len, delta_payload_blake3 },
        wire_bytes_len: bytes.len(), strings, names, levels, exprs, decls,
    };
    let mut seen_disp = BTreeSet::new();
    for decl in &decoded.decls {
        let disp = decoded.display_name(decl.name);
        ensure!(seen_disp.insert(disp.clone()), BinaryDeltaError::new(E_DELTA_DUPLICATE_DECL, format!("duplicate delta decl display name `{disp}`")));
    }
    Ok(decoded)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ProducerLeanVersion { major: u16, minor: u16, patch: u16 }
fn ensure_min_producer_version(actual: ProducerLeanVersion, required: ProducerLeanVersion, ctx: &str) -> Result<(), BinaryDeltaError> {
    ensure!(actual.meets_minimum(required), BinaryDeltaError::new(E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, format!("{ctx}: {actual} < {required}"))); Ok(())
}
impl ProducerLeanVersion {
    pub const LEAN_4_35_0: Self = Self { major: MIN_PRODUCER_LEAN_MAJOR, minor: MIN_PRODUCER_LEAN_MINOR, patch: MIN_PRODUCER_LEAN_PATCH };
    pub fn new(major: u16, minor: u16, patch: u16) -> Result<Self, BinaryDeltaError> {
        ensure!((major, minor, patch) >= (MIN_PRODUCER_LEAN_MAJOR, MIN_PRODUCER_LEAN_MINOR, MIN_PRODUCER_LEAN_PATCH), BinaryDeltaError::new(E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, format!("version {major}.{minor}.{patch} < {}", Self::LEAN_4_35_0)));
        Ok(Self { major, minor, patch })
    }
    pub fn parse_strict(raw: &str) -> Result<Self, BinaryDeltaError> {
        let (mut parts, mut nums) = (raw.split('.'), [0u16; 3]);
        for (slot, lbl) in nums.iter_mut().zip(["major", "minor", "patch"]) {
            let seg = parts.next().ok_or_else(|| BinaryDeltaError::new(E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, format!("missing {lbl} in `{raw}`")))?;
            ensure!(is_canonical_decimal_nat(seg), BinaryDeltaError::new(E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, format!("non-canonical {lbl} `{seg}`")));
            *slot = seg.parse::<u16>().map_err(|_| BinaryDeltaError::new(E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, format!("{lbl} overflow in `{raw}`")))?;
        }
        ensure!(parts.next().is_none(), BinaryDeltaError::new(E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, format!("too many components in `{raw}`")));
        Self::new(nums[0], nums[1], nums[2])
    }
    pub const fn major(self) -> u16 { self.major }
    pub const fn minor(self) -> u16 { self.minor }
    pub const fn patch(self) -> u16 { self.patch }
    pub fn meets_minimum(self, min_required: Self) -> bool { self >= min_required }
    fn hash_into(self, h: &mut blake3::Hasher) { let Self { major, minor, patch } = self; for v in [major, minor, patch] { h.update(&v.to_le_bytes()); } }
}
impl fmt::Display for ProducerLeanVersion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { let Self { major, minor, patch } = *self; write!(f, "{major}.{minor}.{patch}") }
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SemProfileId(String);
impl SemProfileId {
    pub fn new(raw: impl Into<String>) -> Result<Self, BinaryDeltaError> {
        let s = raw.into();
        ensure!(!s.is_empty() && s.len() <= MAX_SEM_PROFILE_ID_BYTES, BinaryDeltaError::new(E_NLD1_INVALID_PROFILE_ID, "SemProfileId length out of range"));
        ensure!(!s.contains(".."), BinaryDeltaError::new(E_NLD1_INVALID_PROFILE_ID, "SemProfileId must not contain `..`"));
        ensure!(s.bytes().all(|b| matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b':' | b'/' | b'-')), BinaryDeltaError::new(E_NLD1_INVALID_PROFILE_ID, "SemProfileId contains forbidden byte"));
        Ok(Self(s))
    }
    pub fn as_str(&self) -> &str { &self.0 }
}
impl fmt::Display for SemProfileId { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(&self.0) } }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedBaseProfile { profile_id: SemProfileId, min_producer_version: ProducerLeanVersion, base_closure_blake3: [u8; 32], base_decl_count: u32 }
impl_getters!(PinnedBaseProfile { ref profile_id: SemProfileId, copy min_producer_version: ProducerLeanVersion, copy base_closure_blake3: [u8; 32], copy base_decl_count: u32 });
impl PinnedBaseProfile {
    pub fn new(profile_id: SemProfileId, min_producer_version: ProducerLeanVersion, base_closure_blake3: [u8; 32], base_decl_count: u32) -> Result<Self, BinaryDeltaError> {
        ensure!(base_closure_blake3 != [0u8; 32], BinaryDeltaError::new(E_DELTA_BASE_CLOSURE_MISMATCH, "PinnedBaseProfile forbids all-zero base_closure_blake3"));
        ensure_min_producer_version(min_producer_version, ProducerLeanVersion::LEAN_4_35_0, "PinnedBaseProfile min_producer_version")?;
        Ok(Self { profile_id, min_producer_version, base_closure_blake3, base_decl_count })
    }
    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self { ref profile_id, min_producer_version, base_closure_blake3, base_decl_count } = *self;
        hash_len_str(h, profile_id.as_str()); min_producer_version.hash_into(h); h.update(&base_closure_blake3); h.update(&base_decl_count.to_le_bytes());
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseProfileAllowlist { profiles: Vec<PinnedBaseProfile>, table_digest_blake3: [u8; 32] }
pub type BaseClosureProfileTable = BaseProfileAllowlist;
impl_getters!(BaseProfileAllowlist { ref profiles: [PinnedBaseProfile], copy table_digest_blake3: [u8; 32] });
impl BaseProfileAllowlist {
    pub fn new(mut profiles: Vec<PinnedBaseProfile>) -> Result<Self, BinaryDeltaError> {
        ensure!(!profiles.is_empty(), BinaryDeltaError::new(E_NLD1_PROFILE_TABLE_EMPTY, "BaseProfileAllowlist requires >= 1 profile"));
        ensure!(profiles.len() <= MAX_BASE_PROFILE_ALLOWLIST_ENTRIES, BinaryDeltaError::new(E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED, "BaseProfileAllowlist exceeds cap"));
        profiles.sort_by(|a, b| a.profile_id.cmp(&b.profile_id));
        let (mut seen_ids, mut seen_closures, mut h) = (BTreeSet::new(), BTreeSet::new(), hash_domain(NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN));
        hash_u64(&mut h, profiles.len() as u64);
        for p in &profiles {
            ensure!(seen_ids.insert(p.profile_id.as_str()), BinaryDeltaError::new(E_NLD1_DUPLICATE_BASE_PROFILE, format!("duplicate SemProfileId `{}`", p.profile_id)));
            ensure!(seen_closures.insert((p.base_closure_blake3, p.base_decl_count)), BinaryDeltaError::new(E_NLD1_DUPLICATE_BASE_PROFILE, format!("duplicate base closure for `{}`", p.profile_id)));
            p.hash_into(&mut h);
        }
        Ok(Self { profiles, table_digest_blake3: *h.finalize().as_bytes() })
    }
    pub fn get_by_profile_id(&self, profile_id: &SemProfileId) -> Option<&PinnedBaseProfile> {
        self.profiles.binary_search_by(|p| p.profile_id.cmp(profile_id)).ok().and_then(|i| self.profiles.get(i))
    }
    pub fn admit_delta(&self, delta: &BinaryDeltaExport, producer_version: ProducerLeanVersion) -> Result<&PinnedBaseProfile, BinaryDeltaError> {
        ensure_min_producer_version(producer_version, ProducerLeanVersion::LEAN_4_35_0, "producer Lean version below floor")?;
        let (th, tc) = (delta.base_closure_blake3(), delta.base_decl_count());
        let p = self.profiles.iter().find(|p| p.base_closure_blake3 == th && p.base_decl_count == tc)
            .ok_or_else(|| BinaryDeltaError::new(E_NLD1_UNKNOWN_BASE_PROFILE, format!("no allowlisted profile matches base_decl_count={tc}")))?;
        ensure_min_producer_version(producer_version, p.min_producer_version, "producer Lean version below profile min")?;
        Ok(p)
    }
    pub fn admit_wire_bytes(&self, wire: &[u8], producer_version: ProducerLeanVersion) -> Result<(BinaryDeltaExport, &PinnedBaseProfile), BinaryDeltaError> {
        let decoded = decode_binary_delta_export(wire)?;
        let profile = self.admit_delta(&decoded, producer_version)?;
        Ok((decoded, profile))
    }
}
