#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` deterministic binary Merkle-delta wire format (`NLD1` /
//! `noble-lean-delta/v1`) for Lean 4.35 Option B proof exports.
//!
//! TCB Invariants: `#![forbid(unsafe_code)]`, `#![no_std]` + `alloc`, zero OS/serde deps,
//! zero `#[allow(...)]`, zero `Deserialize`, zero `..` struct wildcards, strict topological
//! DAG order (`parent < i`, `child < i`), domain-separated BLAKE3, canonical LEB128 varints,
//! hard table/depth/list caps, and zero trailing bytes.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

use noble_pcc_elf_core::dag_scc_core::is_valid_delta_str_segment;
use noble_pcc_elf_core::nld1_nfat_core::{
    parse_nld1_header_envelope, validate_nld1_contiguous_sections, validate_nld1_cursor_advance,
    validate_nld1_stream_exhaustion, validate_nld1_table_bounds, Nld1CoreError, MAX_NLD1_DECLS,
    MAX_NLD1_EXPRS, MAX_NLD1_LEVELS, MAX_NLD1_NAMES, MAX_NLD1_STRINGS, MAX_NLD1_WIRE_BYTES,
    NLD1_HEADER_BYTES as CORE_NLD1_HEADER_BYTES,
    NLD1_HEADER_PREFIX_BYTES as CORE_NLD1_HEADER_PREFIX_BYTES,
    NLD1_VERSION as CORE_NLD1_VERSION,
};

use crate::option_b_dag::{
    is_canonical_decimal_nat, ExportDag, ExportDecl, ExportDeclDetail, ExportDeclKind,
    ExportRecRule, QuotKind, ReducibilityHint, OPTB_BASE_DECL_DIGEST_DOMAIN,
};

pub const NLD1_MAGIC: [u8; 4] = *b"NLD1";
pub const NLD1_VERSION: u16 = 1;
pub const NLD1_SCHEMA_ID: &str = "noble-lean-delta/v1";
pub const NLD1_PAYLOAD_DIGEST_DOMAIN: &str = "noble-lean-delta-export/v1";
pub const NLD1_BASE_CLOSURE_DIGEST_DOMAIN: &str = "noble-lean-delta-base-closure/v1";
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

const _: () = {
    assert!(NLD1_HEADER_BYTES == CORE_NLD1_HEADER_BYTES);
    assert!(NLD1_VERSION == CORE_NLD1_VERSION);
    assert!(MAX_DELTA_WIRE_BYTES == MAX_NLD1_WIRE_BYTES);
    assert!(MAX_DELTA_DECLS == MAX_NLD1_DECLS as usize);
    assert!(MAX_DELTA_STRINGS == MAX_NLD1_STRINGS as usize);
    assert!(MAX_DELTA_NAMES == MAX_NLD1_NAMES as usize);
    assert!(MAX_DELTA_LEVELS == MAX_NLD1_LEVELS as usize);
    assert!(MAX_DELTA_EXPRS == MAX_NLD1_EXPRS as usize);
};

pub const E_DELTA_INVALID_MAGIC: &str = "E_DELTA_INVALID_MAGIC";
pub const E_DELTA_UNSUPPORTED_VERSION: &str = "E_DELTA_UNSUPPORTED_VERSION";
pub const E_DELTA_INVALID_FLAGS: &str = "E_DELTA_INVALID_FLAGS";
pub const E_DELTA_TRUNCATED: &str = "E_DELTA_TRUNCATED";
pub const E_DELTA_TRAILING_BYTES: &str = "E_DELTA_TRAILING_BYTES";
pub const E_DELTA_PAYLOAD_HASH_MISMATCH: &str = "E_DELTA_PAYLOAD_HASH_MISMATCH";
pub const E_DELTA_LIMIT_EXCEEDED: &str = "E_DELTA_LIMIT_EXCEEDED";
pub const E_DELTA_INVALID_TAG: &str = "E_DELTA_INVALID_TAG";
pub const E_DELTA_INVALID_UTF8: &str = "E_DELTA_INVALID_UTF8";
pub const E_DELTA_INVALID_INDEX: &str = "E_DELTA_INVALID_INDEX";
pub const E_DELTA_INVALID_NAT_LIT: &str = "E_DELTA_INVALID_NAT_LIT";
pub const E_DELTA_DUPLICATE_DECL: &str = "E_DELTA_DUPLICATE_DECL";
pub const E_DELTA_SHADOWS_BASE_DECL: &str = "E_DELTA_SHADOWS_BASE_DECL";
pub const E_DELTA_BASE_CLOSURE_MISMATCH: &str = "E_DELTA_BASE_CLOSURE_MISMATCH";
pub const E_DELTA_FORBIDDEN_AXIOM: &str = "E_DELTA_FORBIDDEN_AXIOM";
pub const E_DELTA_UNPINNED_NESTED_INDUCTIVE: &str = "E_DELTA_UNPINNED_NESTED_INDUCTIVE";
pub const E_DELTA_DEPTH_EXCEEDED: &str = "E_DELTA_DEPTH_EXCEEDED";
pub const E_DELTA_ENCODE_FAILED: &str = "E_DELTA_ENCODE_FAILED";
pub const E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION: &str = "E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION";
pub const E_NLD1_INVALID_PROFILE_ID: &str = "E_NLD1_INVALID_PROFILE_ID";
pub const E_NLD1_DUPLICATE_BASE_PROFILE: &str = "E_NLD1_DUPLICATE_BASE_PROFILE";
pub const E_NLD1_UNKNOWN_BASE_PROFILE: &str = "E_NLD1_UNKNOWN_BASE_PROFILE";
pub const E_NLD1_PROFILE_TABLE_EMPTY: &str = "E_NLD1_PROFILE_TABLE_EMPTY";
pub const E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED: &str = "E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED";

pub const MIN_PRODUCER_LEAN_MAJOR: u16 = 4;
pub const MIN_PRODUCER_LEAN_MINOR: u16 = 35;
pub const MIN_PRODUCER_LEAN_PATCH: u16 = 0;
pub const MAX_BASE_PROFILE_ALLOWLIST_ENTRIES: usize = 64;
pub const MAX_SEM_PROFILE_ID_BYTES: usize = 128;
pub const NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN: &str =
    "noble-nld1-base-profile-allowlist/v1";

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

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryDeltaError {
    pub code: &'static str,
    pub message: String,
}

impl BinaryDeltaError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self { code, message: message.into() }
    }
}

impl fmt::Display for BinaryDeltaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

#[inline]
fn fail<T>(code: &'static str, msg: impl Into<String>) -> Result<T, BinaryDeltaError> {
    Err(BinaryDeltaError::new(code, msg))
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
    Const { name: u32, us: Vec<u32> },
    App { fn_expr: u32, arg_expr: u32 },
    Lam { binder_name: u32, binder_info: u8, ty: u32, body: u32 },
    ForallE { binder_name: u32, binder_info: u8, ty: u32, body: u32 },
    LetE { decl_name: u32, ty: u32, val: u32, body: u32, nondep: bool },
    NatLit(u32),
    StrLit(u32),
    Proj { type_name: u32, idx: u64, struct_expr: u32 },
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
    Def { hints: ReducibilityHint },
    Thm,
    Opaque,
    Quot { quot_kind: QuotKind },
    Ind {
        num_params: u64,
        num_indices: u64,
        all: Vec<u32>,
        ctors: Vec<u32>,
        is_rec: bool,
        is_reflexive: bool,
        num_nested: u64,
    },
    Ctor { induct: u32, cidx: u64, num_params: u64, num_fields: u64 },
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

/// Strictly validated decoded `NLD1` binary Merkle-delta export (private fields; zero `Deserialize`).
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

impl BinaryDeltaExport {
    pub const fn header(&self) -> &BinaryDeltaHeader { &self.header }
    pub const fn base_closure_blake3(&self) -> [u8; 32] { self.header.base_closure_blake3 }
    pub const fn base_decl_count(&self) -> u32 { self.header.base_decl_count }
    pub const fn delta_decl_count(&self) -> u32 { self.header.delta_decl_count }
    pub const fn delta_payload_blake3(&self) -> [u8; 32] { self.header.delta_payload_blake3 }
    pub const fn wire_bytes_len(&self) -> usize { self.wire_bytes_len }
    pub fn strings(&self) -> &[String] { &self.strings }
    pub fn names(&self) -> &[DeltaNameEntry] { &self.names }
    pub fn levels(&self) -> &[DeltaLevel] { &self.levels }
    pub fn exprs(&self) -> &[DeltaExpr] { &self.exprs }
    pub fn decls(&self) -> &[DeltaDecl] { &self.decls }

    /// Format a 1-based delta name index (`0` = `""`) into exact `ExportNameArena::display` parity.
    pub fn display_name(&self, mut name_idx: u32) -> String {
        if name_idx == 0 {
            return String::new();
        }
        let mut chain: Vec<DeltaNameEntry> = Vec::with_capacity(8);
        let mut guard: usize = 0;
        while name_idx != 0 && guard <= MAX_DELTA_RECURSION_DEPTH {
            let Some(&entry) = self.names.get((name_idx.saturating_sub(1)) as usize) else {
                break;
            };
            chain.push(entry);
            name_idx = match entry {
                DeltaNameEntry::Str { parent, str_idx: _ } => parent,
                DeltaNameEntry::Num { parent, val: _ } => parent,
            };
            guard = guard.saturating_add(1);
        }
        chain.reverse();
        let mut out = String::new();
        for (i, entry) in chain.into_iter().enumerate() {
            if i > 0 {
                out.push('.');
            }
            match entry {
                DeltaNameEntry::Str { parent: _, str_idx } => {
                    if let Some(s) = self.strings.get(str_idx as usize) {
                        out.push_str(s);
                    }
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

// ============================================================================
// 1. Deterministic Base Closure Merkle Digest (`NLD1_BASE_CLOSURE_DIGEST_DOMAIN`)
// ============================================================================

/// Compute the deterministic, export-ID-independent structural BLAKE3 digest committing to
/// every declaration named in `base_decl_names` inside `dag`.
pub fn compute_base_closure_blake3(
    dag: &ExportDag,
    base_decl_names: &BTreeSet<String>,
) -> Result<[u8; 32], BinaryDeltaError> {
    let mut name_to_id: BTreeMap<String, u32> = BTreeMap::new();
    for &nm in dag.decl_order() {
        let disp = dag.names().display(nm);
        if base_decl_names.contains(&disp) {
            name_to_id.insert(disp, nm);
        }
    }

    let mut hasher = blake3::Hasher::new();
    hasher.update(NLD1_BASE_CLOSURE_DIGEST_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(&(base_decl_names.len() as u64).to_le_bytes());

    for name_str in base_decl_names {
        let nm = name_to_id.get(name_str).copied().ok_or_else(|| {
            BinaryDeltaError::new(E_DELTA_ENCODE_FAILED, format!("base declaration `{name_str}` absent from ExportDag"))
        })?;
        let decl = dag.get_decl(nm).ok_or_else(|| {
            BinaryDeltaError::new(E_DELTA_ENCODE_FAILED, format!("base declaration `{name_str}` missing ExportDecl record"))
        })?;
        hash_decl_into_closure(dag, decl, &mut hasher)?;
    }

    Ok(*hasher.finalize().as_bytes())
}

fn hash_name_list(dag: &ExportDag, names: &[u32], hasher: &mut blake3::Hasher) {
    hasher.update(&(names.len() as u64).to_le_bytes());
    for &n in names {
        dag.names().hash_into(n, hasher);
    }
}

fn hash_u64s(hasher: &mut blake3::Hasher, vals: &[u64]) {
    for v in vals {
        hasher.update(&v.to_le_bytes());
    }
}

fn hash_expr_digest(
    dag: &ExportDag,
    expr: u64,
    decl_name: u32,
    label: &str,
    hasher: &mut blake3::Hasher,
) -> Result<(), BinaryDeltaError> {
    let digest = dag.expr_merkle_digest(expr).map_err(|e| {
        BinaryDeltaError::new(
            E_DELTA_ENCODE_FAILED,
            format!("base decl `{}` {label} digest failed: {e}", dag.names().display(decl_name)),
        )
    })?;
    hasher.update(&digest);
    Ok(())
}

fn hash_decl_into_closure(
    dag: &ExportDag,
    decl: &ExportDecl,
    hasher: &mut blake3::Hasher,
) -> Result<(), BinaryDeltaError> {
    let ExportDecl { name, kind, ref level_params, type_expr, value_expr, ref detail } = *decl;

    hasher.update(OPTB_BASE_DECL_DIGEST_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(kind.as_str().as_bytes());
    hasher.update(&[0u8]);
    dag.names().hash_into(name, hasher);
    hash_name_list(dag, level_params, hasher);
    hash_expr_digest(dag, type_expr, name, "type_expr", hasher)?;

    match value_expr {
        Some(v) => {
            hasher.update(&[1u8]);
            hash_expr_digest(dag, v, name, "value_expr", hasher)?;
        }
        None => { hasher.update(&[0u8]); }
    }

    match *detail {
        ExportDeclDetail::Axiom => { hasher.update(b"detail:axiom\0"); }
        ExportDeclDetail::Def { hints } => {
            hasher.update(b"detail:def\0");
            match hints {
                ReducibilityHint::Opaque => { hasher.update(&[HINT_TAG_OPAQUE]); }
                ReducibilityHint::Abbrev => { hasher.update(&[HINT_TAG_ABBREV]); }
                ReducibilityHint::Regular(h) => {
                    hasher.update(&[HINT_TAG_REGULAR]);
                    hasher.update(&h.to_le_bytes());
                }
            }
        }
        ExportDeclDetail::Thm => { hasher.update(b"detail:thm\0"); }
        ExportDeclDetail::Opaque => { hasher.update(b"detail:opaque\0"); }
        ExportDeclDetail::Quot { quot_kind } => {
            hasher.update(b"detail:quot\0");
            let tag = match quot_kind {
                QuotKind::Type => QUOT_TAG_TYPE,
                QuotKind::Ctor => QUOT_TAG_CTOR,
                QuotKind::Lift => QUOT_TAG_LIFT,
                QuotKind::Ind => QUOT_TAG_IND,
            };
            hasher.update(&[tag]);
        }
        ExportDeclDetail::Ind {
            num_params, num_indices, ref all, ref ctors, is_rec, is_reflexive, num_nested,
        } => {
            hasher.update(b"detail:ind\0");
            hash_u64s(hasher, &[num_params, num_indices]);
            hasher.update(&[u8::from(is_rec), u8::from(is_reflexive)]);
            hasher.update(&num_nested.to_le_bytes());
            hash_name_list(dag, all, hasher);
            hash_name_list(dag, ctors, hasher);
        }
        ExportDeclDetail::Ctor { induct, cidx, num_params, num_fields } => {
            hasher.update(b"detail:ctor\0");
            dag.names().hash_into(induct, hasher);
            hash_u64s(hasher, &[cidx, num_params, num_fields]);
        }
        ExportDeclDetail::Rec {
            ref all, num_params, num_indices, num_motives, num_minors, ref rules, k,
        } => {
            hasher.update(b"detail:rec\0");
            hash_u64s(hasher, &[num_params, num_indices, num_motives, num_minors]);
            hasher.update(&[u8::from(k)]);
            hash_name_list(dag, all, hasher);
            hasher.update(&(rules.len() as u64).to_le_bytes());
            for &ExportRecRule { ctor, nfields, rhs } in rules {
                dag.names().hash_into(ctor, hasher);
                hasher.update(&nfields.to_le_bytes());
                hash_expr_digest(dag, rhs, name, "rec rule rhs", hasher)?;
            }
        }
    }
    Ok(())
}

// ============================================================================
// 2. Canonical LEB128 Varint & Domain-Separated Payload Hash Helpers
// ============================================================================

pub fn compute_payload_blake3(header_prefix_64: &[u8], payload: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(NLD1_PAYLOAD_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(header_prefix_64);
    h.update(payload);
    *h.finalize().as_bytes()
}

pub fn is_valid_name_segment(s: &str) -> bool {
    is_valid_delta_str_segment(s.as_bytes())
}

// ============================================================================
// 3. Strict Bounded Zero-Serde Binary Decoder (`NLD1`)
// ============================================================================

fn map_nld1_core_error(err: Nld1CoreError) -> BinaryDeltaError {
    let (code, detail) = match err {
        Nld1CoreError::WireTooLarge => (E_DELTA_LIMIT_EXCEEDED, "delta wire size exceeds cap"),
        Nld1CoreError::TruncatedHeader => (E_DELTA_TRUNCATED, "delta wire buffer shorter than 96-byte NLD1 header"),
        Nld1CoreError::BadMagic => (E_DELTA_INVALID_MAGIC, "invalid binary delta magic (expected NLD1)"),
        Nld1CoreError::UnsupportedVersion => (E_DELTA_UNSUPPORTED_VERSION, "unsupported binary delta version (expected 1)"),
        Nld1CoreError::NonZeroFlags => (E_DELTA_INVALID_FLAGS, "unsupported non-zero binary delta header flags"),
        Nld1CoreError::DeclCountExceedsMax => (E_DELTA_LIMIT_EXCEEDED, "delta_decl_count exceeds MAX_DELTA_DECLS"),
        Nld1CoreError::StringTableExceedsMax => (E_DELTA_LIMIT_EXCEEDED, "string_table_len exceeds MAX_DELTA_STRINGS"),
        Nld1CoreError::NameTableExceedsMax => (E_DELTA_LIMIT_EXCEEDED, "name_table_len exceeds MAX_DELTA_NAMES"),
        Nld1CoreError::LevelTableExceedsMax => (E_DELTA_LIMIT_EXCEEDED, "level_table_len exceeds MAX_DELTA_LEVELS"),
        Nld1CoreError::ExprTableExceedsMax => (E_DELTA_LIMIT_EXCEEDED, "expr_table_len exceeds MAX_DELTA_EXPRS"),
        Nld1CoreError::SectionOverflow
        | Nld1CoreError::SectionOutOfBounds
        | Nld1CoreError::SectionNotContiguous
        | Nld1CoreError::TruncatedPayload => (E_DELTA_TRUNCATED, "NLD1 payload truncated or non-contiguous"),
        Nld1CoreError::LengthNotExhausted | Nld1CoreError::TrailingBytes => {
            (E_DELTA_TRAILING_BYTES, "unexpected trailing byte(s) after NLD1 payload")
        }
    };
    BinaryDeltaError::new(code, detail)
}

struct WireCursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> WireCursor<'a> {
    fn new(bytes: &'a [u8], pos: usize) -> Self {
        Self { bytes, pos }
    }

    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], BinaryDeltaError> {
        let end = validate_nld1_cursor_advance(self.pos, len, self.bytes.len())
            .map_err(map_nld1_core_error)?;
        let slice = self.bytes.get(self.pos..end).ok_or_else(|| {
            BinaryDeltaError::new(
                E_DELTA_TRUNCATED,
                format!("unexpected EOF reading {len} bytes at offset {} (len={})", self.pos, self.bytes.len()),
            )
        })?;
        self.pos = end;
        Ok(slice)
    }

    fn read_u8(&mut self) -> Result<u8, BinaryDeltaError> {
        self.read_slice(1).map(|s| s[0])
    }

    fn read_bool_strict(&mut self) -> Result<bool, BinaryDeltaError> {
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            other => fail(E_DELTA_INVALID_TAG, format!("invalid boolean byte 0x{other:02x} (expected 0 or 1)")),
        }
    }

    fn read_varint(&mut self, max_steps: usize, overflow_mask: u8, label: &str) -> Result<u64, BinaryDeltaError> {
        let mut acc: u64 = 0;
        let mut shift: u32 = 0;
        for step in 0..max_steps {
            let b = self.read_u8()?;
            if step == max_steps.saturating_sub(1) && (b & overflow_mask) != 0 {
                return fail(E_DELTA_INVALID_TAG, format!("varint {label} overflow"));
            }
            if step > 0 && b == 0 {
                return fail(E_DELTA_INVALID_TAG, format!("non-canonical overlong varint {label} encoding"));
            }
            acc |= u64::from(b & 0x7f) << shift;
            if (b & 0x80) == 0 {
                return Ok(acc);
            }
            shift = shift.saturating_add(7);
        }
        fail(E_DELTA_INVALID_TAG, format!("unterminated varint {label}"))
    }

    fn read_var_u32(&mut self) -> Result<u32, BinaryDeltaError> {
        self.read_varint(5, 0xf0, "u32").map(|v| v as u32)
    }

    fn read_var_u64(&mut self) -> Result<u64, BinaryDeltaError> {
        self.read_varint(10, 0xfe, "u64")
    }

    fn read_bounded_vec<T>(
        &mut self,
        label: &str,
        mut read_item: impl FnMut(&mut Self) -> Result<T, BinaryDeltaError>,
    ) -> Result<Vec<T>, BinaryDeltaError> {
        let len = self.read_var_u32()? as usize;
        if len > MAX_DELTA_LIST_ITEMS {
            return fail(E_DELTA_LIMIT_EXCEEDED, format!("{label} len {len} exceeds MAX_DELTA_LIST_ITEMS"));
        }
        let mut out = Vec::with_capacity(len.min(self.remaining()));
        for _ in 0..len {
            out.push(read_item(self)?);
        }
        Ok(out)
    }

    fn read_idx_incl(&mut self, min: u32, max_incl: u32, kind: &str, label: &str) -> Result<u32, BinaryDeltaError> {
        let idx = self.read_var_u32()?;
        if idx < min || idx > max_incl {
            return fail(E_DELTA_INVALID_INDEX, format!("{label} {kind} index {idx} out of bounds ({min}..={max_incl})"));
        }
        Ok(idx)
    }

    fn read_idx_lt(&mut self, bound: u32, label: &str) -> Result<u32, BinaryDeltaError> {
        let idx = self.read_var_u32()?;
        if idx >= bound {
            return fail(E_DELTA_INVALID_INDEX, format!("{label} index {idx} out of bounds (< {bound})"));
        }
        Ok(idx)
    }

    fn read_name_nz(&mut self, max: u32, label: &str) -> Result<u32, BinaryDeltaError> {
        self.read_idx_incl(1, max, "name", label)
    }

    fn read_name_opt(&mut self, max: u32, label: &str) -> Result<u32, BinaryDeltaError> {
        self.read_idx_incl(0, max, "name", label)
    }

    fn read_level(&mut self, max: u32, label: &str) -> Result<u32, BinaryDeltaError> {
        self.read_idx_incl(0, max, "level", label)
    }

    fn read_expr(&mut self, max: u32, label: &str) -> Result<u32, BinaryDeltaError> {
        self.read_idx_lt(max, label)
    }

    fn read_name_nz_vec(&mut self, max: u32, label: &str) -> Result<Vec<u32>, BinaryDeltaError> {
        self.read_bounded_vec(label, |c| c.read_name_nz(max, label))
    }
}

fn check_depth(depth: usize, label: &str, i: u32) -> Result<u16, BinaryDeltaError> {
    if depth > MAX_DELTA_RECURSION_DEPTH {
        return fail(E_DELTA_DEPTH_EXCEEDED, format!("{label}[{i}] depth {depth} exceeds MAX_DELTA_RECURSION_DEPTH"));
    }
    Ok(depth as u16)
}

fn depth_1based(depths: &[u16], idx: u32) -> usize {
    if idx == 0 { 0 } else { usize::from(depths[(idx.saturating_sub(1)) as usize]) }
}

/// Strictly decode and authenticate an `NLD1` binary Merkle-delta export using default hard caps.
pub fn decode_binary_delta_export(bytes: &[u8]) -> Result<BinaryDeltaExport, BinaryDeltaError> {
    decode_binary_delta_export_with_limit(bytes, MAX_DELTA_WIRE_BYTES)
}

/// Strictly decode and authenticate an `NLD1` binary Merkle-delta export with an explicit
/// `max_wire_bytes` cap (clamped to `MAX_DELTA_WIRE_BYTES`).
pub fn decode_binary_delta_export_with_limit(
    bytes: &[u8],
    max_wire_bytes: usize,
) -> Result<BinaryDeltaExport, BinaryDeltaError> {
    let env = parse_nld1_header_envelope(bytes, max_wire_bytes).map_err(map_nld1_core_error)?;
    let (name_len, level_len, expr_len) = (env.name_table_len, env.level_table_len, env.expr_table_len);

    let mut base_closure_blake3 = [0u8; 32];
    base_closure_blake3.copy_from_slice(&bytes[8..40]);
    let mut delta_payload_blake3 = [0u8; 32];
    delta_payload_blake3.copy_from_slice(&bytes[CORE_NLD1_HEADER_PREFIX_BYTES..env.payload_off]);

    // Authenticate domain-separated BLAKE3 over header prefix (0..64) + payload (96..) before table allocs.
    let computed_digest = compute_payload_blake3(
        &bytes[0..CORE_NLD1_HEADER_PREFIX_BYTES],
        &bytes[env.payload_off..env.total_len],
    );
    if computed_digest != delta_payload_blake3 {
        return fail(E_DELTA_PAYLOAD_HASH_MISMATCH, "domain-separated BLAKE3 mismatch on NLD1 binary delta payload");
    }
    validate_nld1_table_bounds(env).map_err(map_nld1_core_error)?;

    let mut cur = WireCursor::new(bytes, env.payload_off);

    // 1. string_table
    let mut strings = Vec::with_capacity((env.string_table_len as usize).min(cur.remaining()));
    for idx in 0..env.string_table_len {
        let slen = cur.read_var_u32()? as usize;
        if slen > MAX_DELTA_STRING_BYTES {
            return fail(E_DELTA_LIMIT_EXCEEDED, format!("string[{idx}] length {slen} exceeds MAX_DELTA_STRING_BYTES"));
        }
        let s = core::str::from_utf8(cur.read_slice(slen)?).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_INVALID_UTF8, format!("string[{idx}] is not valid UTF-8"))
        })?;
        strings.push(s.to_string());
    }
    let strings_end = cur.pos;

    // 2. name_table (1-based; strict parent < i DAG order)
    let mut names = Vec::with_capacity((name_len as usize).min(cur.remaining()));
    let mut name_depths: Vec<u16> = Vec::with_capacity(names.capacity());
    for i in 1..=name_len {
        let tag = cur.read_u8()?;
        let parent = cur.read_idx_lt(i, "name.parent")?;
        let depth = check_depth(depth_1based(&name_depths, parent).saturating_add(1), "name", i)?;
        let entry = match tag {
            NAME_TAG_STR => {
                let str_idx = cur.read_idx_lt(strings.len() as u32, "name.str")?;
                let seg = &strings[str_idx as usize];
                if !is_valid_name_segment(seg) {
                    return fail(E_DELTA_INVALID_UTF8, format!("name[{i}] contains illegal Lean name segment `{seg}`"));
                }
                DeltaNameEntry::Str { parent, str_idx }
            }
            NAME_TAG_NUM => DeltaNameEntry::Num { parent, val: cur.read_var_u64()? },
            other => return fail(E_DELTA_INVALID_TAG, format!("invalid name entry tag 0x{other:02x} at name[{i}]")),
        };
        names.push(entry);
        name_depths.push(depth);
    }
    let names_end = cur.pos;

    // 3. level_table (1-based; strict child < i DAG order)
    let mut levels = Vec::with_capacity((level_len as usize).min(cur.remaining()));
    let mut level_depths: Vec<u16> = Vec::with_capacity(levels.capacity());
    for i in 1..=level_len {
        let tag = cur.read_u8()?;
        let (lvl, depth) = match tag {
            LEVEL_TAG_SUCC => {
                let a = cur.read_idx_lt(i, "level.succ")?;
                (DeltaLevel::Succ(a), depth_1based(&level_depths, a).saturating_add(1))
            }
            LEVEL_TAG_MAX | LEVEL_TAG_IMAX => {
                let a = cur.read_idx_lt(i, "level.bin.a")?;
                let b = cur.read_idx_lt(i, "level.bin.b")?;
                let d = depth_1based(&level_depths, a).max(depth_1based(&level_depths, b)).saturating_add(1);
                let node = if tag == LEVEL_TAG_MAX { DeltaLevel::Max(a, b) } else { DeltaLevel::IMax(a, b) };
                (node, d)
            }
            LEVEL_TAG_PARAM => (DeltaLevel::Param(cur.read_name_nz(name_len, "level.param")?), 1),
            other => return fail(E_DELTA_INVALID_TAG, format!("invalid level entry tag 0x{other:02x} at level[{i}]")),
        };
        level_depths.push(check_depth(depth, "level", i)?);
        levels.push(lvl);
    }
    let levels_end = cur.pos;

    // 4. expr_table (0-based; strict child < i DAG order)
    let mut exprs = Vec::with_capacity((expr_len as usize).min(cur.remaining()));
    let mut expr_depths: Vec<u16> = Vec::with_capacity(exprs.capacity());
    for i in 0..expr_len {
        let tag = cur.read_u8()?;
        let (expr, depth) = match tag {
            EXPR_TAG_BVAR => (DeltaExpr::BVar(cur.read_var_u64()?), 1usize),
            EXPR_TAG_SORT => (DeltaExpr::Sort(cur.read_level(level_len, "expr.sort")?), 1usize),
            EXPR_TAG_CONST => {
                let name = cur.read_name_nz(name_len, "expr.const")?;
                let us = cur.read_bounded_vec("expr.const.us", |c| c.read_level(level_len, "expr.const.us"))?;
                (DeltaExpr::Const { name, us }, 1usize)
            }
            EXPR_TAG_APP => {
                let fn_expr = cur.read_idx_lt(i, "expr.app.fn")?;
                let arg_expr = cur.read_idx_lt(i, "expr.app.arg")?;
                let d = usize::from(expr_depths[fn_expr as usize]).max(usize::from(expr_depths[arg_expr as usize])).saturating_add(1);
                (DeltaExpr::App { fn_expr, arg_expr }, d)
            }
            EXPR_TAG_LAM | EXPR_TAG_FORALL => {
                let binder_name = cur.read_name_opt(name_len, "expr.binder")?;
                let binder_info = cur.read_u8()?;
                if binder_info > BINDER_INST_IMPLICIT {
                    return fail(E_DELTA_INVALID_TAG, format!("invalid binder_info {binder_info} at expr[{i}]"));
                }
                let ty = cur.read_idx_lt(i, "expr.binder.ty")?;
                let body = cur.read_idx_lt(i, "expr.binder.body")?;
                let d = usize::from(expr_depths[ty as usize]).max(usize::from(expr_depths[body as usize])).saturating_add(1);
                let node = if tag == EXPR_TAG_LAM {
                    DeltaExpr::Lam { binder_name, binder_info, ty, body }
                } else {
                    DeltaExpr::ForallE { binder_name, binder_info, ty, body }
                };
                (node, d)
            }
            EXPR_TAG_LET => {
                let decl_name = cur.read_name_opt(name_len, "expr.let")?;
                let nondep = cur.read_bool_strict()?;
                let ty = cur.read_idx_lt(i, "expr.let.ty")?;
                let val = cur.read_idx_lt(i, "expr.let.val")?;
                let body = cur.read_idx_lt(i, "expr.let.body")?;
                let d = usize::from(expr_depths[ty as usize])
                    .max(usize::from(expr_depths[val as usize]))
                    .max(usize::from(expr_depths[body as usize]))
                    .saturating_add(1);
                (DeltaExpr::LetE { decl_name, ty, val, body, nondep }, d)
            }
            EXPR_TAG_NAT_LIT => {
                let si = cur.read_idx_lt(strings.len() as u32, "expr.natLit")?;
                let s = &strings[si as usize];
                if !is_canonical_decimal_nat(s) {
                    return fail(E_DELTA_INVALID_NAT_LIT, format!("non-canonical natLit `{s}` at expr[{i}]"));
                }
                (DeltaExpr::NatLit(si), 1usize)
            }
            EXPR_TAG_STR_LIT => (DeltaExpr::StrLit(cur.read_idx_lt(strings.len() as u32, "expr.strLit")?), 1usize),
            EXPR_TAG_PROJ => {
                let type_name = cur.read_name_nz(name_len, "expr.proj")?;
                let idx = cur.read_var_u64()?;
                let struct_expr = cur.read_idx_lt(i, "expr.proj.struct")?;
                let d = usize::from(expr_depths[struct_expr as usize]).saturating_add(1);
                (DeltaExpr::Proj { type_name, idx, struct_expr }, d)
            }
            other => return fail(E_DELTA_INVALID_TAG, format!("invalid expr entry tag 0x{other:02x} at expr[{i}]")),
        };
        expr_depths.push(check_depth(depth, "expr", i)?);
        exprs.push(expr);
    }
    let exprs_end = cur.pos;

    // 5. delta_decls (rejecting duplicate declaration names)
    let mut decls = Vec::with_capacity((env.delta_decl_count as usize).min(cur.remaining()));
    let mut seen_decl_names: BTreeSet<u32> = BTreeSet::new();
    for d_idx in 0..env.delta_decl_count {
        let kind = match cur.read_u8()? {
            DECL_TAG_AXIOM => ExportDeclKind::Axiom,
            DECL_TAG_DEF => ExportDeclKind::Def,
            DECL_TAG_THM => ExportDeclKind::Thm,
            DECL_TAG_OPAQUE => ExportDeclKind::Opaque,
            DECL_TAG_QUOT => ExportDeclKind::Quot,
            DECL_TAG_IND => ExportDeclKind::Ind,
            DECL_TAG_CTOR => ExportDeclKind::Ctor,
            DECL_TAG_REC => ExportDeclKind::Rec,
            other => return fail(E_DELTA_INVALID_TAG, format!("invalid decl kind tag 0x{other:02x} at decl[{d_idx}]")),
        };
        let name = cur.read_name_nz(name_len, "decl.name")?;
        if !seen_decl_names.insert(name) {
            return fail(E_DELTA_DUPLICATE_DECL, format!("duplicate delta declaration name index {name}"));
        }
        let level_params = cur.read_name_nz_vec(name_len, "decl.levelParam")?;
        let type_expr = cur.read_expr(expr_len, "decl.type")?;

        let (value_expr, detail) = match kind {
            ExportDeclKind::Axiom => (None, DeltaDeclDetail::Axiom),
            ExportDeclKind::Def => {
                let v = cur.read_expr(expr_len, "def.value")?;
                let hints = match cur.read_u8()? {
                    HINT_TAG_OPAQUE => ReducibilityHint::Opaque,
                    HINT_TAG_ABBREV => ReducibilityHint::Abbrev,
                    HINT_TAG_REGULAR => ReducibilityHint::Regular(cur.read_var_u32()?),
                    other => return fail(E_DELTA_INVALID_TAG, format!("invalid def hint tag 0x{other:02x} at decl[{d_idx}]")),
                };
                (Some(v), DeltaDeclDetail::Def { hints })
            }
            ExportDeclKind::Thm => (Some(cur.read_expr(expr_len, "thm.value")?), DeltaDeclDetail::Thm),
            ExportDeclKind::Opaque => (Some(cur.read_expr(expr_len, "opaque.value")?), DeltaDeclDetail::Opaque),
            ExportDeclKind::Quot => {
                let quot_kind = match cur.read_u8()? {
                    QUOT_TAG_TYPE => QuotKind::Type,
                    QUOT_TAG_CTOR => QuotKind::Ctor,
                    QUOT_TAG_LIFT => QuotKind::Lift,
                    QUOT_TAG_IND => QuotKind::Ind,
                    other => return fail(E_DELTA_INVALID_TAG, format!("invalid quot kind tag 0x{other:02x} at decl[{d_idx}]")),
                };
                (None, DeltaDeclDetail::Quot { quot_kind })
            }
            ExportDeclKind::Ind => {
                let (num_params, num_indices) = (cur.read_var_u64()?, cur.read_var_u64()?);
                let all = cur.read_name_nz_vec(name_len, "ind.all")?;
                let ctors = cur.read_name_nz_vec(name_len, "ind.ctors")?;
                let ind_flags = cur.read_u8()?;
                if (ind_flags & !0x03) != 0 {
                    return fail(E_DELTA_INVALID_TAG, format!("invalid ind flags byte 0x{ind_flags:02x}"));
                }
                let num_nested = cur.read_var_u64()?;
                (None, DeltaDeclDetail::Ind {
                    num_params, num_indices, all, ctors,
                    is_rec: (ind_flags & 0x01) != 0,
                    is_reflexive: (ind_flags & 0x02) != 0,
                    num_nested,
                })
            }
            ExportDeclKind::Ctor => (None, DeltaDeclDetail::Ctor {
                induct: cur.read_name_nz(name_len, "ctor.induct")?,
                cidx: cur.read_var_u64()?,
                num_params: cur.read_var_u64()?,
                num_fields: cur.read_var_u64()?,
            }),
            ExportDeclKind::Rec => {
                let all = cur.read_name_nz_vec(name_len, "rec.all")?;
                let (num_params, num_indices, num_motives, num_minors) = (
                    cur.read_var_u64()?, cur.read_var_u64()?, cur.read_var_u64()?, cur.read_var_u64()?,
                );
                let k = cur.read_bool_strict()?;
                let rules = cur.read_bounded_vec("rec.rules", |c| Ok(DeltaRecRule {
                    ctor: c.read_name_nz(name_len, "rec.rule.ctor")?,
                    nfields: c.read_var_u64()?,
                    rhs: c.read_expr(expr_len, "rec.rule.rhs")?,
                }))?;
                (None, DeltaDeclDetail::Rec { all, num_params, num_indices, num_motives, num_minors, rules, k })
            }
        };
        decls.push(DeltaDecl { name, kind, level_params, type_expr, value_expr, detail });
    }
    let decls_end = cur.pos;

    validate_nld1_contiguous_sections(
        env.payload_off,
        env.total_len,
        &[strings_end, names_end, levels_end, exprs_end, decls_end],
    )
    .map_err(map_nld1_core_error)?;
    validate_nld1_stream_exhaustion(cur.pos, env.total_len).map_err(map_nld1_core_error)?;

    let decoded = BinaryDeltaExport {
        header: BinaryDeltaHeader {
            version: env.version,
            flags: env.flags,
            base_closure_blake3,
            base_decl_count: env.base_decl_count,
            delta_decl_count: env.delta_decl_count,
            string_table_len: env.string_table_len,
            name_table_len: name_len,
            level_table_len: level_len,
            expr_table_len: expr_len,
            delta_payload_blake3,
        },
        wire_bytes_len: bytes.len(),
        strings,
        names,
        levels,
        exprs,
        decls,
    };

    // Guard against distinct name_table entries rendering to identical dotted names.
    let mut seen_display_names: BTreeSet<String> = BTreeSet::new();
    for decl in &decoded.decls {
        let disp = decoded.display_name(decl.name);
        if !seen_display_names.insert(disp.clone()) {
            return fail(E_DELTA_DUPLICATE_DECL, format!("duplicate delta declaration display name `{disp}`"));
        }
    }

    Ok(decoded)
}

// ============================================================================
// 4. Producer-Agnostic Forward-Only Versioned Base-Closure Profile Allowlist
// ============================================================================

/// Validated forward-only Lean producer version (`>= 4.35.0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ProducerLeanVersion {
    major: u16,
    minor: u16,
    patch: u16,
}

fn ensure_min_producer_version(
    actual: ProducerLeanVersion,
    required: ProducerLeanVersion,
    ctx: &str,
) -> Result<(), BinaryDeltaError> {
    if !actual.meets_minimum(required) {
        return fail(E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, format!("{ctx}: {actual} < {required}"));
    }
    Ok(())
}

impl ProducerLeanVersion {
    pub const LEAN_4_35_0: Self = Self {
        major: MIN_PRODUCER_LEAN_MAJOR,
        minor: MIN_PRODUCER_LEAN_MINOR,
        patch: MIN_PRODUCER_LEAN_PATCH,
    };

    pub fn new(major: u16, minor: u16, patch: u16) -> Result<Self, BinaryDeltaError> {
        let floor = (MIN_PRODUCER_LEAN_MAJOR, MIN_PRODUCER_LEAN_MINOR, MIN_PRODUCER_LEAN_PATCH);
        if (major, minor, patch) < floor {
            return fail(
                E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
                format!("producer Lean version {major}.{minor}.{patch} violates monotonic >= {} floor", Self::LEAN_4_35_0),
            );
        }
        Ok(Self { major, minor, patch })
    }

    /// Strictly parse `"major.minor.patch"` and enforce the monotonic `>= 4.35.0` floor.
    pub fn parse_strict(raw: &str) -> Result<Self, BinaryDeltaError> {
        let mut parts = raw.split('.');
        let mut nums = [0u16; 3];
        for (slot, label) in nums.iter_mut().zip(["major", "minor", "patch"]) {
            let seg = parts.next().ok_or_else(|| {
                BinaryDeltaError::new(
                    E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
                    format!("malformed producer Lean version `{raw}` (missing {label})"),
                )
            })?;
            if !is_canonical_decimal_nat(seg) {
                return fail(E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, format!("non-canonical {label} `{seg}` in `{raw}`"));
            }
            *slot = seg.parse::<u16>().map_err(|_| {
                BinaryDeltaError::new(E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, format!("{label} `{seg}` overflows u16 in `{raw}`"))
            })?;
        }
        if parts.next().is_some() {
            return fail(E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION, format!("malformed producer Lean version `{raw}` (too many components)"));
        }
        Self::new(nums[0], nums[1], nums[2])
    }

    pub const fn major(self) -> u16 { self.major }
    pub const fn minor(self) -> u16 { self.minor }
    pub const fn patch(self) -> u16 { self.patch }
    pub fn meets_minimum(self, min_required: Self) -> bool { self >= min_required }

    fn hash_into(self, hasher: &mut blake3::Hasher) {
        let Self { major, minor, patch } = self;
        for v in [major, minor, patch] {
            hasher.update(&v.to_le_bytes());
        }
    }
}

impl fmt::Display for ProducerLeanVersion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self { major, minor, patch } = *self;
        write!(f, "{major}.{minor}.{patch}")
    }
}

/// Validated canonical semantic base-closure profile identifier (`[a-z0-9._:/-]`, no `..`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SemProfileId(String);

impl SemProfileId {
    pub fn new(raw: impl Into<String>) -> Result<Self, BinaryDeltaError> {
        let s = raw.into();
        if s.is_empty() || s.len() > MAX_SEM_PROFILE_ID_BYTES {
            return fail(E_NLD1_INVALID_PROFILE_ID, format!("SemProfileId length {} outside 1..={MAX_SEM_PROFILE_ID_BYTES}", s.len()));
        }
        if s.contains("..") {
            return fail(E_NLD1_INVALID_PROFILE_ID, format!("SemProfileId `{s}` must not contain `..`"));
        }
        if let Some(b) = s.bytes().find(|b| !matches!(b, b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b':' | b'/' | b'-')) {
            return fail(E_NLD1_INVALID_PROFILE_ID, format!("SemProfileId `{s}` contains forbidden byte 0x{b:02x}"));
        }
        Ok(Self(s))
    }

    pub fn as_str(&self) -> &str { &self.0 }
}

impl fmt::Display for SemProfileId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { f.write_str(&self.0) }
}

/// Single audited base-closure profile binding `(profile_id, min_producer_version, base_closure_blake3, base_decl_count)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinnedBaseProfile {
    profile_id: SemProfileId,
    min_producer_version: ProducerLeanVersion,
    base_closure_blake3: [u8; 32],
    base_decl_count: u32,
}

impl PinnedBaseProfile {
    pub fn new(
        profile_id: SemProfileId,
        min_producer_version: ProducerLeanVersion,
        base_closure_blake3: [u8; 32],
        base_decl_count: u32,
    ) -> Result<Self, BinaryDeltaError> {
        if base_closure_blake3 == [0u8; 32] {
            return fail(E_DELTA_BASE_CLOSURE_MISMATCH, format!("PinnedBaseProfile `{profile_id}` forbids all-zero base_closure_blake3"));
        }
        ensure_min_producer_version(
            min_producer_version,
            ProducerLeanVersion::LEAN_4_35_0,
            &format!("PinnedBaseProfile `{profile_id}` min_producer_version"),
        )?;
        Ok(Self { profile_id, min_producer_version, base_closure_blake3, base_decl_count })
    }

    pub fn profile_id(&self) -> &SemProfileId { &self.profile_id }
    pub const fn min_producer_version(&self) -> ProducerLeanVersion { self.min_producer_version }
    pub const fn base_closure_blake3(&self) -> [u8; 32] { self.base_closure_blake3 }
    pub const fn base_decl_count(&self) -> u32 { self.base_decl_count }

    fn hash_into(&self, hasher: &mut blake3::Hasher) {
        let Self { ref profile_id, min_producer_version, base_closure_blake3, base_decl_count } = *self;
        let id_bytes = profile_id.as_str().as_bytes();
        hasher.update(&(id_bytes.len() as u64).to_le_bytes());
        hasher.update(id_bytes);
        min_producer_version.hash_into(hasher);
        hasher.update(&base_closure_blake3);
        hasher.update(&base_decl_count.to_le_bytes());
    }
}

/// Immutable, canonically ordered allowlist of audited [`PinnedBaseProfile`] entries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseProfileAllowlist {
    profiles: Vec<PinnedBaseProfile>,
    table_digest_blake3: [u8; 32],
}

pub type BaseClosureProfileTable = BaseProfileAllowlist;

impl BaseProfileAllowlist {
    pub fn new(mut profiles: Vec<PinnedBaseProfile>) -> Result<Self, BinaryDeltaError> {
        if profiles.is_empty() {
            return fail(E_NLD1_PROFILE_TABLE_EMPTY, "BaseProfileAllowlist requires at least one PinnedBaseProfile");
        }
        if profiles.len() > MAX_BASE_PROFILE_ALLOWLIST_ENTRIES {
            return fail(
                E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED,
                format!("BaseProfileAllowlist count {} exceeds MAX_BASE_PROFILE_ALLOWLIST_ENTRIES ({MAX_BASE_PROFILE_ALLOWLIST_ENTRIES})", profiles.len()),
            );
        }
        profiles.sort_by(|a, b| a.profile_id.cmp(&b.profile_id));

        let mut seen_ids: BTreeSet<&str> = BTreeSet::new();
        let mut seen_closures: BTreeSet<([u8; 32], u32)> = BTreeSet::new();
        let mut hasher = blake3::Hasher::new();
        hasher.update(NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(&(profiles.len() as u64).to_le_bytes());

        for profile in &profiles {
            if !seen_ids.insert(profile.profile_id.as_str()) {
                return fail(E_NLD1_DUPLICATE_BASE_PROFILE, format!("duplicate SemProfileId `{}` in BaseProfileAllowlist", profile.profile_id));
            }
            if !seen_closures.insert((profile.base_closure_blake3, profile.base_decl_count)) {
                return fail(
                    E_NLD1_DUPLICATE_BASE_PROFILE,
                    format!("duplicate (base_closure_blake3, base_decl_count={}) for profile `{}`", profile.base_decl_count, profile.profile_id),
                );
            }
            profile.hash_into(&mut hasher);
        }

        let table_digest_blake3 = *hasher.finalize().as_bytes();
        Ok(Self { profiles, table_digest_blake3 })
    }

    pub fn profiles(&self) -> &[PinnedBaseProfile] { &self.profiles }
    pub const fn table_digest_blake3(&self) -> [u8; 32] { self.table_digest_blake3 }

    pub fn get_by_profile_id(&self, profile_id: &SemProfileId) -> Option<&PinnedBaseProfile> {
        self.profiles
            .binary_search_by(|p| p.profile_id.cmp(profile_id))
            .ok()
            .and_then(|idx| self.profiles.get(idx))
    }

    pub fn admit_delta(
        &self,
        delta: &BinaryDeltaExport,
        producer_version: ProducerLeanVersion,
    ) -> Result<&PinnedBaseProfile, BinaryDeltaError> {
        ensure_min_producer_version(producer_version, ProducerLeanVersion::LEAN_4_35_0, "producer Lean version below floor")?;
        let (target_hash, target_count) = (delta.base_closure_blake3(), delta.base_decl_count());
        let Some(profile) = self.profiles.iter().find(|p| p.base_closure_blake3 == target_hash && p.base_decl_count == target_count) else {
            return fail(E_NLD1_UNKNOWN_BASE_PROFILE, format!("no allowlisted PinnedBaseProfile matches delta base_decl_count={target_count}"));
        };
        ensure_min_producer_version(
            producer_version,
            profile.min_producer_version,
            &format!("producer Lean version below profile `{}` min_producer_version", profile.profile_id),
        )?;
        Ok(profile)
    }

    pub fn admit_wire_bytes(
        &self,
        wire: &[u8],
        producer_version: ProducerLeanVersion,
    ) -> Result<(BinaryDeltaExport, &PinnedBaseProfile), BinaryDeltaError> {
        let decoded = decode_binary_delta_export(wire)?;
        let profile = self.admit_delta(&decoded, producer_version)?;
        Ok((decoded, profile))
    }
}
