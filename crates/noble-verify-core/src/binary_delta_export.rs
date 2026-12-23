#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` deterministic binary Merkle-delta wire format (`NLD1` /
//! `noble-lean-delta/v1`) for Lean 4.35 Option B proof exports.
//!
//! Eliminates redundant O(4,000+) base-environment NDJSON parsing and re-verification by
//! encoding ONLY the declarations, interned strings/names, universe levels, and hash-consed
//! expressions introduced on top of a cryptographically committed base closure
//! (`base_closure_blake3`).
//!
//! TCB Invariants:
//! - `#![forbid(unsafe_code)]`, `#![no_std]` + `alloc`, ZERO POSIX/OS/serde deps.
//! - ZERO `#[allow(...)]`, ZERO `Deserialize`, ZERO `..` struct wildcards.
//! - Strict topological DAG ordering on wire (`parent < i`, `child < i` -> acyclic by construction).
//! - Domain-separated BLAKE3 (`noble-lean-delta-export/v1`) covers header + full payload.
//! - Strict canonical LEB128 varints, hard table/depth/list caps, and zero trailing bytes.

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

/// 4-byte wire magic for `noble-lean-delta/v1` binary Merkle-delta exports.
pub const NLD1_MAGIC: [u8; 4] = *b"NLD1";

/// Binary wire format version (`1`).
pub const NLD1_VERSION: u16 = 1;

/// Schema identifier string for `NLD1` binary Merkle-delta exports.
pub const NLD1_SCHEMA_ID: &str = "noble-lean-delta/v1";

/// Domain separation tag for `delta_payload_blake3` in `NLD1` headers.
pub const NLD1_PAYLOAD_DIGEST_DOMAIN: &str = "noble-lean-delta-export/v1";

/// Domain separation tag for structural `base_closure_blake3` digests.
pub const NLD1_BASE_CLOSURE_DIGEST_DOMAIN: &str = "noble-lean-delta-base-closure/v1";

/// Exact fixed byte length of the `NLD1` header:
/// `magic[4] || version[2] || flags[2] || base_closure_blake3[32] || base_decl_count[4] ||
///  delta_decl_count[4] || string_table_len[4] || name_table_len[4] || level_table_len[4] ||
///  expr_table_len[4] || delta_payload_blake3[32]` = 96 bytes.
pub const NLD1_HEADER_BYTES: usize = 96;

/// Hard upper bound on total `NLD1` wire payload size (16 MiB).
pub const MAX_DELTA_WIRE_BYTES: usize = 16 * 1024 * 1024;

/// Hard upper bound on `string_table_len`.
pub const MAX_DELTA_STRINGS: usize = 250_000;

/// Hard upper bound on any single UTF-8 string in `string_table` (1 MiB).
pub const MAX_DELTA_STRING_BYTES: usize = 1024 * 1024;

/// Hard upper bound on `name_table_len`.
pub const MAX_DELTA_NAMES: usize = 250_000;

/// Hard upper bound on `level_table_len`.
pub const MAX_DELTA_LEVELS: usize = 250_000;

/// Hard upper bound on `expr_table_len`.
pub const MAX_DELTA_EXPRS: usize = 500_000;

/// Hard upper bound on `delta_decl_count`.
pub const MAX_DELTA_DECLS: usize = 50_000;

/// Hard upper bound on any single list (`us`, `level_params`, `all`, `ctors`, `rules`).
pub const MAX_DELTA_LIST_ITEMS: usize = 16_384;

/// Hard upper bound on name, level, or expression DAG depth.
pub const MAX_DELTA_RECURSION_DEPTH: usize = 2_048;

const _: () = assert!(NLD1_HEADER_BYTES == CORE_NLD1_HEADER_BYTES);
const _: () = assert!(NLD1_VERSION == CORE_NLD1_VERSION);
const _: () = assert!(MAX_DELTA_WIRE_BYTES == MAX_NLD1_WIRE_BYTES);
const _: () = assert!(MAX_DELTA_DECLS == MAX_NLD1_DECLS as usize);
const _: () = assert!(MAX_DELTA_STRINGS == MAX_NLD1_STRINGS as usize);
const _: () = assert!(MAX_DELTA_NAMES == MAX_NLD1_NAMES as usize);
const _: () = assert!(MAX_DELTA_LEVELS == MAX_NLD1_LEVELS as usize);
const _: () = assert!(MAX_DELTA_EXPRS == MAX_NLD1_EXPRS as usize);

/// Denial code: header magic does not equal `b"NLD1"`.
pub const E_DELTA_INVALID_MAGIC: &str = "E_DELTA_INVALID_MAGIC";
/// Denial code: header version is not `1`.
pub const E_DELTA_UNSUPPORTED_VERSION: &str = "E_DELTA_UNSUPPORTED_VERSION";
/// Denial code: unrecognized non-zero flags bits in header.
pub const E_DELTA_INVALID_FLAGS: &str = "E_DELTA_INVALID_FLAGS";
/// Denial code: wire buffer ended prematurely before all declared fields were decoded.
pub const E_DELTA_TRUNCATED: &str = "E_DELTA_TRUNCATED";
/// Denial code: unexpected trailing bytes remain after the final declaration record.
pub const E_DELTA_TRAILING_BYTES: &str = "E_DELTA_TRAILING_BYTES";
/// Denial code: recomputed domain-separated BLAKE3 disagrees with `delta_payload_blake3`.
pub const E_DELTA_PAYLOAD_HASH_MISMATCH: &str = "E_DELTA_PAYLOAD_HASH_MISMATCH";
/// Denial code: wire size, table count, string length, or list length exceeded hard cap.
pub const E_DELTA_LIMIT_EXCEEDED: &str = "E_DELTA_LIMIT_EXCEEDED";
/// Denial code: unrecognized enum discriminant tag or non-canonical varint/bool encoding.
pub const E_DELTA_INVALID_TAG: &str = "E_DELTA_INVALID_TAG";
/// Denial code: invalid UTF-8 or illegal Lean name segment characters.
pub const E_DELTA_INVALID_UTF8: &str = "E_DELTA_INVALID_UTF8";
/// Denial code: out-of-range or forward-referencing string/name/level/expr index.
pub const E_DELTA_INVALID_INDEX: &str = "E_DELTA_INVALID_INDEX";
/// Denial code: non-canonical or invalid `NatLit` decimal string (e.g. `"00"` or empty).
pub const E_DELTA_INVALID_NAT_LIT: &str = "E_DELTA_INVALID_NAT_LIT";
/// Denial code: duplicate declaration name inside delta export.
pub const E_DELTA_DUPLICATE_DECL: &str = "E_DELTA_DUPLICATE_DECL";
/// Denial code: delta declaration attempts to redefine/shadow a base checkpoint declaration.
pub const E_DELTA_SHADOWS_BASE_DECL: &str = "E_DELTA_SHADOWS_BASE_DECL";
/// Denial code: delta `base_closure_blake3` or `base_decl_count` disagrees with base checkpoint.
pub const E_DELTA_BASE_CLOSURE_MISMATCH: &str = "E_DELTA_BASE_CLOSURE_MISMATCH";
/// Denial code: delta declares an unpermitted axiom outside `propext`/`Classical.choice`/`Quot.sound`.
pub const E_DELTA_FORBIDDEN_AXIOM: &str = "E_DELTA_FORBIDDEN_AXIOM";
/// Denial code: delta declares an unpinned `num_nested != 0` inductive type.
pub const E_DELTA_UNPINNED_NESTED_INDUCTIVE: &str = "E_DELTA_UNPINNED_NESTED_INDUCTIVE";
/// Denial code: name/level/expression DAG depth exceeded `MAX_DELTA_RECURSION_DEPTH`.
pub const E_DELTA_DEPTH_EXCEEDED: &str = "E_DELTA_DEPTH_EXCEEDED";
/// Denial code: encoding from text `leanexport` or `ExportDag` failed.
pub const E_DELTA_ENCODE_FAILED: &str = "E_DELTA_ENCODE_FAILED";
/// Denial code: producer Lean version is below the forward-only `>= 4.35.0` floor or below
/// the admitted profile's `min_producer_version`.
pub const E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION: &str = "E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION";
/// Denial code: malformed or empty semantic base-closure profile identifier (`SemProfileId`).
pub const E_NLD1_INVALID_PROFILE_ID: &str = "E_NLD1_INVALID_PROFILE_ID";
/// Denial code: duplicate `profile_id` or duplicate `(base_closure_blake3, base_decl_count)` in
/// [`BaseProfileAllowlist`].
pub const E_NLD1_DUPLICATE_BASE_PROFILE: &str = "E_NLD1_DUPLICATE_BASE_PROFILE";
/// Denial code: `NLD1` export base closure or requested `profile_id` is absent from
/// [`BaseProfileAllowlist`].
pub const E_NLD1_UNKNOWN_BASE_PROFILE: &str = "E_NLD1_UNKNOWN_BASE_PROFILE";
/// Denial code: [`BaseProfileAllowlist`] cannot be constructed empty.
pub const E_NLD1_PROFILE_TABLE_EMPTY: &str = "E_NLD1_PROFILE_TABLE_EMPTY";
/// Denial code: [`BaseProfileAllowlist`] exceeded `MAX_BASE_PROFILE_ALLOWLIST_ENTRIES`.
pub const E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED: &str = "E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED";

/// Minimum supported Lean major version for producer-agnostic `NLD1` base-closure admission.
pub const MIN_PRODUCER_LEAN_MAJOR: u16 = 4;
/// Minimum supported Lean minor version (`>= 4.35.0` forward-only floor; `< 4.35` rejected).
pub const MIN_PRODUCER_LEAN_MINOR: u16 = 35;
/// Minimum supported Lean patch version at the `4.35.0` floor.
pub const MIN_PRODUCER_LEAN_PATCH: u16 = 0;
/// Hard upper bound on entries in a [`BaseProfileAllowlist`].
pub const MAX_BASE_PROFILE_ALLOWLIST_ENTRIES: usize = 64;
/// Hard upper bound on byte length of a [`SemProfileId`].
pub const MAX_SEM_PROFILE_ID_BYTES: usize = 128;
/// Domain separation tag for canonical [`BaseProfileAllowlist`] digest commitments.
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

/// Fail-closed error returned by `NLD1` binary Merkle-delta encoding and decoding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinaryDeltaError {
    pub code: &'static str,
    pub message: String,
}

impl BinaryDeltaError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for BinaryDeltaError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Validated fixed 96-byte header of an `NLD1` binary Merkle-delta export.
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

/// Hierarchical Lean name entry in the `NLD1` interned name table (1-based; `0` = `Anon`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DeltaNameEntry {
    Str { parent: u32, str_idx: u32 },
    Num { parent: u32, val: u64 },
}

/// Universe level entry in the `NLD1` interned level table (1-based; `0` = `Zero`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DeltaLevel {
    Succ(u32),
    Max(u32, u32),
    IMax(u32, u32),
    Param(u32),
}

/// Hash-consed Lean 4.35 expression entry in the `NLD1` expression table (0-based).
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

/// Recursor constructor reduction rule inside [`DeltaDeclDetail::Rec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeltaRecRule {
    pub ctor: u32,
    pub nfields: u64,
    pub rhs: u32,
}

/// Kind-specific metadata for a decoded [`DeltaDecl`].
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

/// Decoded delta-only `ConstantInfo` declaration record inside [`BinaryDeltaExport`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeltaDecl {
    pub name: u32,
    pub kind: ExportDeclKind,
    pub level_params: Vec<u32>,
    pub type_expr: u32,
    pub value_expr: Option<u32>,
    pub detail: DeltaDeclDetail,
}

/// Strictly validated decoded `NLD1` binary Merkle-delta export.
///
/// Private fields, constructible ONLY via [`decode_binary_delta_export`] /
/// [`decode_binary_delta_export_with_limit`]; ZERO `Deserialize`, ZERO `Default`.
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
    pub const fn header(&self) -> &BinaryDeltaHeader {
        &self.header
    }

    pub const fn base_closure_blake3(&self) -> [u8; 32] {
        self.header.base_closure_blake3
    }

    pub const fn base_decl_count(&self) -> u32 {
        self.header.base_decl_count
    }

    pub const fn delta_decl_count(&self) -> u32 {
        self.header.delta_decl_count
    }

    pub const fn delta_payload_blake3(&self) -> [u8; 32] {
        self.header.delta_payload_blake3
    }

    pub const fn wire_bytes_len(&self) -> usize {
        self.wire_bytes_len
    }

    pub fn strings(&self) -> &[String] {
        &self.strings
    }

    pub fn names(&self) -> &[DeltaNameEntry] {
        &self.names
    }

    pub fn levels(&self) -> &[DeltaLevel] {
        &self.levels
    }

    pub fn exprs(&self) -> &[DeltaExpr] {
        &self.exprs
    }

    pub fn decls(&self) -> &[DeltaDecl] {
        &self.decls
    }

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
///
/// Covers EVERY field of `ExportDecl` and `ExportDeclDetail` (kind, name, level params,
/// expression Merkle digests, reducibility hints, quotient kinds, inductive/ctor/rec metadata,
/// and recursor reduction rule RHS digests) with ZERO `..` wildcards.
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
            BinaryDeltaError::new(
                E_DELTA_ENCODE_FAILED,
                format!("base declaration `{name_str}` absent from ExportDag"),
            )
        })?;
        let decl = dag.get_decl(nm).ok_or_else(|| {
            BinaryDeltaError::new(
                E_DELTA_ENCODE_FAILED,
                format!("base declaration `{name_str}` missing ExportDecl record"),
            )
        })?;
        hash_decl_into_closure(dag, decl, &mut hasher)?;
    }

    Ok(*hasher.finalize().as_bytes())
}

fn hash_decl_into_closure(
    dag: &ExportDag,
    decl: &ExportDecl,
    hasher: &mut blake3::Hasher,
) -> Result<(), BinaryDeltaError> {
    let ExportDecl {
        name,
        kind,
        ref level_params,
        type_expr,
        value_expr,
        ref detail,
    } = *decl;

    hasher.update(OPTB_BASE_DECL_DIGEST_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(kind.as_str().as_bytes());
    hasher.update(&[0u8]);
    dag.names().hash_into(name, hasher);
    hasher.update(&(level_params.len() as u64).to_le_bytes());
    for &lp in level_params {
        dag.names().hash_into(lp, hasher);
    }

    let ty_digest = dag.expr_merkle_digest(type_expr).map_err(|e| {
        BinaryDeltaError::new(
            E_DELTA_ENCODE_FAILED,
            format!("base decl `{}` type_expr digest failed: {e}", dag.names().display(name)),
        )
    })?;
    hasher.update(&ty_digest);

    match value_expr {
        Some(v) => {
            let val_digest = dag.expr_merkle_digest(v).map_err(|e| {
                BinaryDeltaError::new(
                    E_DELTA_ENCODE_FAILED,
                    format!(
                        "base decl `{}` value_expr digest failed: {e}",
                        dag.names().display(name)
                    ),
                )
            })?;
            hasher.update(&[1u8]);
            hasher.update(&val_digest);
        }
        None => {
            hasher.update(&[0u8]);
        }
    }

    match *detail {
        ExportDeclDetail::Axiom => {
            hasher.update(b"detail:axiom\0");
        }
        ExportDeclDetail::Def { hints } => {
            hasher.update(b"detail:def\0");
            match hints {
                ReducibilityHint::Opaque => {
                    hasher.update(&[HINT_TAG_OPAQUE]);
                }
                ReducibilityHint::Abbrev => {
                    hasher.update(&[HINT_TAG_ABBREV]);
                }
                ReducibilityHint::Regular(h) => {
                    hasher.update(&[HINT_TAG_REGULAR]);
                    hasher.update(&h.to_le_bytes());
                }
            }
        }
        ExportDeclDetail::Thm => {
            hasher.update(b"detail:thm\0");
        }
        ExportDeclDetail::Opaque => {
            hasher.update(b"detail:opaque\0");
        }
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
            num_params,
            num_indices,
            ref all,
            ref ctors,
            is_rec,
            is_reflexive,
            num_nested,
        } => {
            hasher.update(b"detail:ind\0");
            hasher.update(&num_params.to_le_bytes());
            hasher.update(&num_indices.to_le_bytes());
            hasher.update(&[u8::from(is_rec), u8::from(is_reflexive)]);
            hasher.update(&num_nested.to_le_bytes());
            hasher.update(&(all.len() as u64).to_le_bytes());
            for &a in all {
                dag.names().hash_into(a, hasher);
            }
            hasher.update(&(ctors.len() as u64).to_le_bytes());
            for &c in ctors {
                dag.names().hash_into(c, hasher);
            }
        }
        ExportDeclDetail::Ctor {
            induct,
            cidx,
            num_params,
            num_fields,
        } => {
            hasher.update(b"detail:ctor\0");
            dag.names().hash_into(induct, hasher);
            hasher.update(&cidx.to_le_bytes());
            hasher.update(&num_params.to_le_bytes());
            hasher.update(&num_fields.to_le_bytes());
        }
        ExportDeclDetail::Rec {
            ref all,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            ref rules,
            k,
        } => {
            hasher.update(b"detail:rec\0");
            hasher.update(&num_params.to_le_bytes());
            hasher.update(&num_indices.to_le_bytes());
            hasher.update(&num_motives.to_le_bytes());
            hasher.update(&num_minors.to_le_bytes());
            hasher.update(&[u8::from(k)]);
            hasher.update(&(all.len() as u64).to_le_bytes());
            for &a in all {
                dag.names().hash_into(a, hasher);
            }
            hasher.update(&(rules.len() as u64).to_le_bytes());
            for &ExportRecRule { ctor, nfields, rhs } in rules {
                dag.names().hash_into(ctor, hasher);
                hasher.update(&nfields.to_le_bytes());
                let rhs_digest = dag.expr_merkle_digest(rhs).map_err(|e| {
                    BinaryDeltaError::new(
                        E_DELTA_ENCODE_FAILED,
                        format!(
                            "base decl `{}` rec rule rhs digest failed: {e}",
                            dag.names().display(name)
                        ),
                    )
                })?;
                hasher.update(&rhs_digest);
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
// 4. Strict Bounded Zero-Serde Binary Decoder (`NLD1`)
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
    fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    fn read_u8(&mut self) -> Result<u8, BinaryDeltaError> {
        let end = validate_nld1_cursor_advance(self.pos, 1, self.bytes.len())
            .map_err(map_nld1_core_error)?;
        let b = self.bytes.get(self.pos).copied().ok_or_else(|| {
            BinaryDeltaError::new(
                E_DELTA_TRUNCATED,
                format!("unexpected EOF reading u8 at offset {}", self.pos),
            )
        })?;
        self.pos = end;
        Ok(b)
    }

    fn read_slice(&mut self, len: usize) -> Result<&'a [u8], BinaryDeltaError> {
        let end = validate_nld1_cursor_advance(self.pos, len, self.bytes.len())
            .map_err(map_nld1_core_error)?;
        let slice = self.bytes.get(self.pos..end).ok_or_else(|| {
            BinaryDeltaError::new(
                E_DELTA_TRUNCATED,
                format!(
                    "unexpected EOF reading {len} bytes at offset {} (len={})",
                    self.pos,
                    self.bytes.len()
                ),
            )
        })?;
        self.pos = end;
        Ok(slice)
    }

    fn read_bool_strict(&mut self) -> Result<bool, BinaryDeltaError> {
        match self.read_u8()? {
            0 => Ok(false),
            1 => Ok(true),
            other => Err(BinaryDeltaError::new(
                E_DELTA_INVALID_TAG,
                format!("invalid boolean byte 0x{other:02x} (expected 0 or 1)"),
            )),
        }
    }

    fn read_var_u32(&mut self) -> Result<u32, BinaryDeltaError> {
        let mut acc: u32 = 0;
        let mut shift: u32 = 0;
        for step in 0..5usize {
            let b = self.read_u8()?;
            if step == 4 && (b & 0xf0) != 0 {
                return Err(BinaryDeltaError::new(
                    E_DELTA_INVALID_TAG,
                    "varint u32 overflow (> 32 bits)",
                ));
            }
            if step > 0 && b == 0 {
                return Err(BinaryDeltaError::new(
                    E_DELTA_INVALID_TAG,
                    "non-canonical overlong varint u32 encoding",
                ));
            }
            acc |= u32::from(b & 0x7f) << shift;
            if (b & 0x80) == 0 {
                return Ok(acc);
            }
            shift = shift.saturating_add(7);
        }
        Err(BinaryDeltaError::new(
            E_DELTA_INVALID_TAG,
            "unterminated varint u32",
        ))
    }

    fn read_var_u64(&mut self) -> Result<u64, BinaryDeltaError> {
        let mut acc: u64 = 0;
        let mut shift: u32 = 0;
        for step in 0..10usize {
            let b = self.read_u8()?;
            if step == 9 && (b & 0xfe) != 0 {
                return Err(BinaryDeltaError::new(
                    E_DELTA_INVALID_TAG,
                    "varint u64 overflow (> 64 bits)",
                ));
            }
            if step > 0 && b == 0 {
                return Err(BinaryDeltaError::new(
                    E_DELTA_INVALID_TAG,
                    "non-canonical overlong varint u64 encoding",
                ));
            }
            acc |= u64::from(b & 0x7f) << shift;
            if (b & 0x80) == 0 {
                return Ok(acc);
            }
            shift = shift.saturating_add(7);
        }
        Err(BinaryDeltaError::new(
            E_DELTA_INVALID_TAG,
            "unterminated varint u64",
        ))
    }
}

fn check_name_idx_nonzero(idx: u32, name_table_len: u32, label: &str) -> Result<u32, BinaryDeltaError> {
    if idx == 0 || idx > name_table_len {
        return Err(BinaryDeltaError::new(
            E_DELTA_INVALID_INDEX,
            format!("{label} name index {idx} out of bounds (1..={name_table_len})"),
        ));
    }
    Ok(idx)
}

fn check_name_idx_opt(idx: u32, name_table_len: u32, label: &str) -> Result<u32, BinaryDeltaError> {
    if idx > name_table_len {
        return Err(BinaryDeltaError::new(
            E_DELTA_INVALID_INDEX,
            format!("{label} name index {idx} out of bounds (0..={name_table_len})"),
        ));
    }
    Ok(idx)
}

fn check_level_idx(idx: u32, level_table_len: u32, label: &str) -> Result<u32, BinaryDeltaError> {
    if idx > level_table_len {
        return Err(BinaryDeltaError::new(
            E_DELTA_INVALID_INDEX,
            format!("{label} level index {idx} out of bounds (0..={level_table_len})"),
        ));
    }
    Ok(idx)
}

fn check_expr_idx(idx: u32, expr_table_len: u32, label: &str) -> Result<u32, BinaryDeltaError> {
    if idx >= expr_table_len {
        return Err(BinaryDeltaError::new(
            E_DELTA_INVALID_INDEX,
            format!("{label} expr index {idx} out of bounds (0..{expr_table_len})"),
        ));
    }
    Ok(idx)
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
    let version = env.version;
    let flags = env.flags;
    let base_decl_count = env.base_decl_count;
    let delta_decl_count = env.delta_decl_count;
    let string_table_len = env.string_table_len;
    let name_table_len = env.name_table_len;
    let level_table_len = env.level_table_len;
    let expr_table_len = env.expr_table_len;

    let mut base_closure_blake3 = [0u8; 32];
    base_closure_blake3.copy_from_slice(&bytes[8..40]);
    let mut delta_payload_blake3 = [0u8; 32];
    delta_payload_blake3.copy_from_slice(&bytes[CORE_NLD1_HEADER_PREFIX_BYTES..env.payload_off]);

    // Authenticate domain-separated BLAKE3 over header prefix (0..64) + payload (96..) BEFORE
    // allocating any table buffers.
    let computed_digest = compute_payload_blake3(
        &bytes[0..CORE_NLD1_HEADER_PREFIX_BYTES],
        &bytes[env.payload_off..env.total_len],
    );
    if computed_digest != delta_payload_blake3 {
        return Err(BinaryDeltaError::new(
            E_DELTA_PAYLOAD_HASH_MISMATCH,
            "domain-separated BLAKE3 mismatch on NLD1 binary delta payload",
        ));
    }

    validate_nld1_table_bounds(env).map_err(map_nld1_core_error)?;

    let mut cur = WireCursor::new(bytes);
    cur.pos = env.payload_off;

    // 1. Decode string_table
    let mut strings: Vec<String> = Vec::with_capacity((string_table_len as usize).min(cur.remaining()));
    for idx in 0..string_table_len {
        let slen = cur.read_var_u32()? as usize;
        if slen > MAX_DELTA_STRING_BYTES {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!("string[{idx}] length {slen} exceeds MAX_DELTA_STRING_BYTES"),
            ));
        }
        let raw = cur.read_slice(slen)?;
        let s = core::str::from_utf8(raw).map_err(|_| {
            BinaryDeltaError::new(
                E_DELTA_INVALID_UTF8,
                format!("string[{idx}] is not valid UTF-8"),
            )
        })?;
        strings.push(s.to_string());
    }
    let strings_end = cur.pos;

    // 2. Decode name_table (1-based; strict parent < cur_idx DAG order)
    let mut names: Vec<DeltaNameEntry> = Vec::with_capacity((name_table_len as usize).min(cur.remaining()));
    let mut name_depths: Vec<u16> = Vec::with_capacity(names.capacity());
    for i in 1..=name_table_len {
        let tag = cur.read_u8()?;
        let parent = cur.read_var_u32()?;
        if parent >= i {
            return Err(BinaryDeltaError::new(
                E_DELTA_INVALID_INDEX,
                format!("name[{i}] parent {parent} violates strict DAG order (< {i})"),
            ));
        }
        let parent_depth = if parent == 0 {
            0usize
        } else {
            usize::from(name_depths[(parent.saturating_sub(1)) as usize])
        };
        let depth = parent_depth.saturating_add(1);
        if depth > MAX_DELTA_RECURSION_DEPTH {
            return Err(BinaryDeltaError::new(
                E_DELTA_DEPTH_EXCEEDED,
                format!("name[{i}] depth {depth} exceeds MAX_DELTA_RECURSION_DEPTH"),
            ));
        }
        let entry = match tag {
            NAME_TAG_STR => {
                let str_idx = cur.read_var_u32()?;
                let Some(seg) = strings.get(str_idx as usize) else {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        format!("name[{i}] string index {str_idx} out of bounds"),
                    ));
                };
                if !is_valid_name_segment(seg) {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_UTF8,
                        format!("name[{i}] contains illegal Lean name segment `{seg}`"),
                    ));
                }
                DeltaNameEntry::Str { parent, str_idx }
            }
            NAME_TAG_NUM => {
                let val = cur.read_var_u64()?;
                DeltaNameEntry::Num { parent, val }
            }
            other => {
                return Err(BinaryDeltaError::new(
                    E_DELTA_INVALID_TAG,
                    format!("invalid name entry tag 0x{other:02x} at name[{i}]"),
                ));
            }
        };
        names.push(entry);
        name_depths.push(depth as u16);
    }
    let names_end = cur.pos;

    // 3. Decode level_table (1-based; strict child < i DAG order)
    let mut levels: Vec<DeltaLevel> = Vec::with_capacity((level_table_len as usize).min(cur.remaining()));
    let mut level_depths: Vec<u16> = Vec::with_capacity(levels.capacity());
    let get_level_depth = |idx: u32, depths: &[u16]| -> usize {
        if idx == 0 {
            0
        } else {
            usize::from(depths[(idx.saturating_sub(1)) as usize])
        }
    };
    for i in 1..=level_table_len {
        let tag = cur.read_u8()?;
        let (lvl, depth) = match tag {
            LEVEL_TAG_SUCC => {
                let a = cur.read_var_u32()?;
                if a >= i {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        format!("level[{i}].succ child {a} violates strict DAG order (< {i})"),
                    ));
                }
                let d = get_level_depth(a, &level_depths).saturating_add(1);
                (DeltaLevel::Succ(a), d)
            }
            LEVEL_TAG_MAX => {
                let a = cur.read_var_u32()?;
                let b = cur.read_var_u32()?;
                if a >= i || b >= i {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        format!("level[{i}].max child ({a}, {b}) violates strict DAG order (< {i})"),
                    ));
                }
                let d = get_level_depth(a, &level_depths)
                    .max(get_level_depth(b, &level_depths))
                    .saturating_add(1);
                (DeltaLevel::Max(a, b), d)
            }
            LEVEL_TAG_IMAX => {
                let a = cur.read_var_u32()?;
                let b = cur.read_var_u32()?;
                if a >= i || b >= i {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        format!("level[{i}].imax child ({a}, {b}) violates strict DAG order (< {i})"),
                    ));
                }
                let d = get_level_depth(a, &level_depths)
                    .max(get_level_depth(b, &level_depths))
                    .saturating_add(1);
                (DeltaLevel::IMax(a, b), d)
            }
            LEVEL_TAG_PARAM => {
                let nm = check_name_idx_nonzero(cur.read_var_u32()?, name_table_len, "level.param")?;
                (DeltaLevel::Param(nm), 1)
            }
            other => {
                return Err(BinaryDeltaError::new(
                    E_DELTA_INVALID_TAG,
                    format!("invalid level entry tag 0x{other:02x} at level[{i}]"),
                ));
            }
        };
        if depth > MAX_DELTA_RECURSION_DEPTH {
            return Err(BinaryDeltaError::new(
                E_DELTA_DEPTH_EXCEEDED,
                format!("level[{i}] depth {depth} exceeds MAX_DELTA_RECURSION_DEPTH"),
            ));
        }
        levels.push(lvl);
        level_depths.push(depth as u16);
    }
    let levels_end = cur.pos;

    // 4. Decode expr_table (0-based; strict child < i DAG order)
    let mut exprs: Vec<DeltaExpr> = Vec::with_capacity((expr_table_len as usize).min(cur.remaining()));
    let mut expr_depths: Vec<u16> = Vec::with_capacity(exprs.capacity());
    for i in 0..expr_table_len {
        let tag = cur.read_u8()?;
        let (expr, depth) = match tag {
            EXPR_TAG_BVAR => {
                let v = cur.read_var_u64()?;
                (DeltaExpr::BVar(v), 1usize)
            }
            EXPR_TAG_SORT => {
                let lid = check_level_idx(cur.read_var_u32()?, level_table_len, "expr.sort")?;
                (DeltaExpr::Sort(lid), 1usize)
            }
            EXPR_TAG_CONST => {
                let nm = check_name_idx_nonzero(cur.read_var_u32()?, name_table_len, "expr.const")?;
                let us_len = cur.read_var_u32()? as usize;
                if us_len > MAX_DELTA_LIST_ITEMS {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_LIMIT_EXCEEDED,
                        format!("expr[{i}].const us_len {us_len} exceeds MAX_DELTA_LIST_ITEMS"),
                    ));
                }
                let mut us = Vec::with_capacity(us_len.min(cur.remaining()));
                for _ in 0..us_len {
                    us.push(check_level_idx(
                        cur.read_var_u32()?,
                        level_table_len,
                        "expr.const.us",
                    )?);
                }
                (DeltaExpr::Const { name: nm, us }, 1usize)
            }
            EXPR_TAG_APP => {
                let fn_expr = cur.read_var_u32()?;
                let arg_expr = cur.read_var_u32()?;
                if fn_expr >= i || arg_expr >= i {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        format!(
                            "expr[{i}].app child ({fn_expr}, {arg_expr}) violates strict DAG order (< {i})"
                        ),
                    ));
                }
                let d = usize::from(expr_depths[fn_expr as usize])
                    .max(usize::from(expr_depths[arg_expr as usize]))
                    .saturating_add(1);
                (DeltaExpr::App { fn_expr, arg_expr }, d)
            }
            EXPR_TAG_LAM | EXPR_TAG_FORALL => {
                let binder_name =
                    check_name_idx_opt(cur.read_var_u32()?, name_table_len, "expr.binder")?;
                let binder_info = cur.read_u8()?;
                if binder_info > BINDER_INST_IMPLICIT {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_TAG,
                        format!("invalid binder_info {binder_info} at expr[{i}]"),
                    ));
                }
                let ty = cur.read_var_u32()?;
                let body = cur.read_var_u32()?;
                if ty >= i || body >= i {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        format!("expr[{i}] binder child ({ty}, {body}) violates strict DAG order (< {i})"),
                    ));
                }
                let d = usize::from(expr_depths[ty as usize])
                    .max(usize::from(expr_depths[body as usize]))
                    .saturating_add(1);
                let node = if tag == EXPR_TAG_LAM {
                    DeltaExpr::Lam {
                        binder_name,
                        binder_info,
                        ty,
                        body,
                    }
                } else {
                    DeltaExpr::ForallE {
                        binder_name,
                        binder_info,
                        ty,
                        body,
                    }
                };
                (node, d)
            }
            EXPR_TAG_LET => {
                let decl_name =
                    check_name_idx_opt(cur.read_var_u32()?, name_table_len, "expr.let")?;
                let nondep = cur.read_bool_strict()?;
                let ty = cur.read_var_u32()?;
                let val = cur.read_var_u32()?;
                let body = cur.read_var_u32()?;
                if ty >= i || val >= i || body >= i {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        format!(
                            "expr[{i}].let child ({ty}, {val}, {body}) violates strict DAG order (< {i})"
                        ),
                    ));
                }
                let d = usize::from(expr_depths[ty as usize])
                    .max(usize::from(expr_depths[val as usize]))
                    .max(usize::from(expr_depths[body as usize]))
                    .saturating_add(1);
                (
                    DeltaExpr::LetE {
                        decl_name,
                        ty,
                        val,
                        body,
                        nondep,
                    },
                    d,
                )
            }
            EXPR_TAG_NAT_LIT => {
                let si = cur.read_var_u32()?;
                let Some(s) = strings.get(si as usize) else {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        format!("expr[{i}].natLit string index {si} out of bounds"),
                    ));
                };
                if !is_canonical_decimal_nat(s) {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_NAT_LIT,
                        format!("non-canonical natLit `{s}` at expr[{i}]"),
                    ));
                }
                (DeltaExpr::NatLit(si), 1usize)
            }
            EXPR_TAG_STR_LIT => {
                let si = cur.read_var_u32()?;
                if (si as usize) >= strings.len() {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        format!("expr[{i}].strLit string index {si} out of bounds"),
                    ));
                }
                (DeltaExpr::StrLit(si), 1usize)
            }
            EXPR_TAG_PROJ => {
                let type_name =
                    check_name_idx_nonzero(cur.read_var_u32()?, name_table_len, "expr.proj")?;
                let pidx = cur.read_var_u64()?;
                let struct_expr = cur.read_var_u32()?;
                if struct_expr >= i {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        format!(
                            "expr[{i}].proj struct_expr {struct_expr} violates strict DAG order (< {i})"
                        ),
                    ));
                }
                let d = usize::from(expr_depths[struct_expr as usize]).saturating_add(1);
                (
                    DeltaExpr::Proj {
                        type_name,
                        idx: pidx,
                        struct_expr,
                    },
                    d,
                )
            }
            other => {
                return Err(BinaryDeltaError::new(
                    E_DELTA_INVALID_TAG,
                    format!("invalid expr entry tag 0x{other:02x} at expr[{i}]"),
                ));
            }
        };
        if depth > MAX_DELTA_RECURSION_DEPTH {
            return Err(BinaryDeltaError::new(
                E_DELTA_DEPTH_EXCEEDED,
                format!("expr[{i}] depth {depth} exceeds MAX_DELTA_RECURSION_DEPTH"),
            ));
        }
        exprs.push(expr);
        expr_depths.push(depth as u16);
    }
    let exprs_end = cur.pos;

    // 5. Decode delta_decls (rejecting duplicate declaration names)
    let mut decls: Vec<DeltaDecl> = Vec::with_capacity((delta_decl_count as usize).min(cur.remaining()));
    let mut seen_decl_names: BTreeSet<u32> = BTreeSet::new();

    for d_idx in 0..delta_decl_count {
        let ktag = cur.read_u8()?;
        let kind = match ktag {
            DECL_TAG_AXIOM => ExportDeclKind::Axiom,
            DECL_TAG_DEF => ExportDeclKind::Def,
            DECL_TAG_THM => ExportDeclKind::Thm,
            DECL_TAG_OPAQUE => ExportDeclKind::Opaque,
            DECL_TAG_QUOT => ExportDeclKind::Quot,
            DECL_TAG_IND => ExportDeclKind::Ind,
            DECL_TAG_CTOR => ExportDeclKind::Ctor,
            DECL_TAG_REC => ExportDeclKind::Rec,
            other => {
                return Err(BinaryDeltaError::new(
                    E_DELTA_INVALID_TAG,
                    format!("invalid decl kind tag 0x{other:02x} at decl[{d_idx}]"),
                ));
            }
        };
        let name = check_name_idx_nonzero(cur.read_var_u32()?, name_table_len, "decl.name")?;
        if !seen_decl_names.insert(name) {
            return Err(BinaryDeltaError::new(
                E_DELTA_DUPLICATE_DECL,
                format!("duplicate delta declaration name index {name}"),
            ));
        }
        let lp_len = cur.read_var_u32()? as usize;
        if lp_len > MAX_DELTA_LIST_ITEMS {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!("decl[{d_idx}] level_params len {lp_len} exceeds MAX_DELTA_LIST_ITEMS"),
            ));
        }
        let mut level_params = Vec::with_capacity(lp_len.min(cur.remaining()));
        for _ in 0..lp_len {
            level_params.push(check_name_idx_nonzero(
                cur.read_var_u32()?,
                name_table_len,
                "decl.levelParam",
            )?);
        }
        let type_expr = check_expr_idx(cur.read_var_u32()?, expr_table_len, "decl.type")?;

        let (value_expr, detail) = match kind {
            ExportDeclKind::Axiom => (None, DeltaDeclDetail::Axiom),
            ExportDeclKind::Def => {
                let v = check_expr_idx(cur.read_var_u32()?, expr_table_len, "def.value")?;
                let hints = match cur.read_u8()? {
                    HINT_TAG_OPAQUE => ReducibilityHint::Opaque,
                    HINT_TAG_ABBREV => ReducibilityHint::Abbrev,
                    HINT_TAG_REGULAR => ReducibilityHint::Regular(cur.read_var_u32()?),
                    other => {
                        return Err(BinaryDeltaError::new(
                            E_DELTA_INVALID_TAG,
                            format!("invalid def hint tag 0x{other:02x} at decl[{d_idx}]"),
                        ));
                    }
                };
                (Some(v), DeltaDeclDetail::Def { hints })
            }
            ExportDeclKind::Thm => {
                let v = check_expr_idx(cur.read_var_u32()?, expr_table_len, "thm.value")?;
                (Some(v), DeltaDeclDetail::Thm)
            }
            ExportDeclKind::Opaque => {
                let v = check_expr_idx(cur.read_var_u32()?, expr_table_len, "opaque.value")?;
                (Some(v), DeltaDeclDetail::Opaque)
            }
            ExportDeclKind::Quot => {
                let quot_kind = match cur.read_u8()? {
                    QUOT_TAG_TYPE => QuotKind::Type,
                    QUOT_TAG_CTOR => QuotKind::Ctor,
                    QUOT_TAG_LIFT => QuotKind::Lift,
                    QUOT_TAG_IND => QuotKind::Ind,
                    other => {
                        return Err(BinaryDeltaError::new(
                            E_DELTA_INVALID_TAG,
                            format!("invalid quot kind tag 0x{other:02x} at decl[{d_idx}]"),
                        ));
                    }
                };
                (None, DeltaDeclDetail::Quot { quot_kind })
            }
            ExportDeclKind::Ind => {
                let num_params = cur.read_var_u64()?;
                let num_indices = cur.read_var_u64()?;
                let all_len = cur.read_var_u32()? as usize;
                if all_len > MAX_DELTA_LIST_ITEMS {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_LIMIT_EXCEEDED,
                        "ind.all exceeds MAX_DELTA_LIST_ITEMS",
                    ));
                }
                let mut all = Vec::with_capacity(all_len.min(cur.remaining()));
                for _ in 0..all_len {
                    all.push(check_name_idx_nonzero(
                        cur.read_var_u32()?,
                        name_table_len,
                        "ind.all",
                    )?);
                }
                let ctors_len = cur.read_var_u32()? as usize;
                if ctors_len > MAX_DELTA_LIST_ITEMS {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_LIMIT_EXCEEDED,
                        "ind.ctors exceeds MAX_DELTA_LIST_ITEMS",
                    ));
                }
                let mut ctors = Vec::with_capacity(ctors_len.min(cur.remaining()));
                for _ in 0..ctors_len {
                    ctors.push(check_name_idx_nonzero(
                        cur.read_var_u32()?,
                        name_table_len,
                        "ind.ctors",
                    )?);
                }
                let ind_flags = cur.read_u8()?;
                if (ind_flags & !0x03) != 0 {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_TAG,
                        format!("invalid ind flags byte 0x{ind_flags:02x}"),
                    ));
                }
                let is_rec = (ind_flags & 0x01) != 0;
                let is_reflexive = (ind_flags & 0x02) != 0;
                let num_nested = cur.read_var_u64()?;
                (
                    None,
                    DeltaDeclDetail::Ind {
                        num_params,
                        num_indices,
                        all,
                        ctors,
                        is_rec,
                        is_reflexive,
                        num_nested,
                    },
                )
            }
            ExportDeclKind::Ctor => {
                let induct =
                    check_name_idx_nonzero(cur.read_var_u32()?, name_table_len, "ctor.induct")?;
                let cidx = cur.read_var_u64()?;
                let num_params = cur.read_var_u64()?;
                let num_fields = cur.read_var_u64()?;
                (
                    None,
                    DeltaDeclDetail::Ctor {
                        induct,
                        cidx,
                        num_params,
                        num_fields,
                    },
                )
            }
            ExportDeclKind::Rec => {
                let all_len = cur.read_var_u32()? as usize;
                if all_len > MAX_DELTA_LIST_ITEMS {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_LIMIT_EXCEEDED,
                        "rec.all exceeds MAX_DELTA_LIST_ITEMS",
                    ));
                }
                let mut all = Vec::with_capacity(all_len.min(cur.remaining()));
                for _ in 0..all_len {
                    all.push(check_name_idx_nonzero(
                        cur.read_var_u32()?,
                        name_table_len,
                        "rec.all",
                    )?);
                }
                let num_params = cur.read_var_u64()?;
                let num_indices = cur.read_var_u64()?;
                let num_motives = cur.read_var_u64()?;
                let num_minors = cur.read_var_u64()?;
                let k = cur.read_bool_strict()?;
                let rules_len = cur.read_var_u32()? as usize;
                if rules_len > MAX_DELTA_LIST_ITEMS {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_LIMIT_EXCEEDED,
                        "rec.rules exceeds MAX_DELTA_LIST_ITEMS",
                    ));
                }
                let mut rules = Vec::with_capacity(rules_len.min(cur.remaining()));
                for _ in 0..rules_len {
                    let ctor = check_name_idx_nonzero(
                        cur.read_var_u32()?,
                        name_table_len,
                        "rec.rule.ctor",
                    )?;
                    let nfields = cur.read_var_u64()?;
                    let rhs =
                        check_expr_idx(cur.read_var_u32()?, expr_table_len, "rec.rule.rhs")?;
                    rules.push(DeltaRecRule { ctor, nfields, rhs });
                }
                (
                    None,
                    DeltaDeclDetail::Rec {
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
            version,
            flags,
            base_closure_blake3,
            base_decl_count,
            delta_decl_count,
            string_table_len,
            name_table_len,
            level_table_len,
            expr_table_len,
            delta_payload_blake3,
        },
        wire_bytes_len: bytes.len(),
        strings,
        names,
        levels,
        exprs,
        decls,
    };

    // Also guard against distinct name_table entries rendering to identical dotted names
    // (collision defense).
    let mut seen_display_names: BTreeSet<String> = BTreeSet::new();
    for decl in &decoded.decls {
        let disp = decoded.display_name(decl.name);
        if !seen_display_names.insert(disp.clone()) {
            return Err(BinaryDeltaError::new(
                E_DELTA_DUPLICATE_DECL,
                format!("duplicate delta declaration display name `{disp}`"),
            ));
        }
    }

    Ok(decoded)
}

// ============================================================================
// 5. Producer-Agnostic Forward-Only Versioned Base-Closure Profile Allowlist
// ============================================================================

/// Validated forward-only Lean producer version (`>= 4.35.0`).
///
/// Private fields make pre-`4.35.0` downgrade versions unrepresentable: every value MUST be
/// constructed via [`ProducerLeanVersion::new`] or [`ProducerLeanVersion::parse_strict`], which
/// fail closed with [`E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION`] on any version `< 4.35.0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ProducerLeanVersion {
    major: u16,
    minor: u16,
    patch: u16,
}

impl ProducerLeanVersion {
    /// Minimum audited forward-only baseline (`Lean 4.35.0`).
    pub const LEAN_4_35_0: Self = Self {
        major: MIN_PRODUCER_LEAN_MAJOR,
        minor: MIN_PRODUCER_LEAN_MINOR,
        patch: MIN_PRODUCER_LEAN_PATCH,
    };

    /// Construct a validated forward-only [`ProducerLeanVersion`], failing closed with
    /// [`E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION`] on any `(major, minor, patch) < (4, 35, 0)`.
    pub fn new(major: u16, minor: u16, patch: u16) -> Result<Self, BinaryDeltaError> {
        let floor = (
            MIN_PRODUCER_LEAN_MAJOR,
            MIN_PRODUCER_LEAN_MINOR,
            MIN_PRODUCER_LEAN_PATCH,
        );
        if (major, minor, patch) < floor {
            return Err(BinaryDeltaError::new(
                E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
                format!(
                    "producer Lean version {major}.{minor}.{patch} violates monotonic >= {}.{}.{} floor",
                    MIN_PRODUCER_LEAN_MAJOR, MIN_PRODUCER_LEAN_MINOR, MIN_PRODUCER_LEAN_PATCH
                ),
            ));
        }
        Ok(Self {
            major,
            minor,
            patch,
        })
    }

    /// Strictly parse a canonical `"major.minor.patch"` version string (no leading zeros except
    /// `"0"`, no suffixes) and enforce the monotonic `>= 4.35.0` floor.
    pub fn parse_strict(raw: &str) -> Result<Self, BinaryDeltaError> {
        let mut parts = raw.split('.');
        let s_major = parts.next().ok_or_else(|| {
            BinaryDeltaError::new(
                E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
                format!("malformed producer Lean version `{raw}` (expected major.minor.patch)"),
            )
        })?;
        let s_minor = parts.next().ok_or_else(|| {
            BinaryDeltaError::new(
                E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
                format!("malformed producer Lean version `{raw}` (missing minor)"),
            )
        })?;
        let s_patch = parts.next().ok_or_else(|| {
            BinaryDeltaError::new(
                E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
                format!("malformed producer Lean version `{raw}` (missing patch)"),
            )
        })?;
        if parts.next().is_some() {
            return Err(BinaryDeltaError::new(
                E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
                format!("malformed producer Lean version `{raw}` (too many components)"),
            ));
        }
        let parse_u16_canon = |seg: &str, label: &str| -> Result<u16, BinaryDeltaError> {
            if !is_canonical_decimal_nat(seg) {
                return Err(BinaryDeltaError::new(
                    E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
                    format!("non-canonical {label} component `{seg}` in `{raw}`"),
                ));
            }
            seg.parse::<u16>().map_err(|_| {
                BinaryDeltaError::new(
                    E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
                    format!("{label} component `{seg}` overflows u16 in `{raw}`"),
                )
            })
        };
        let major = parse_u16_canon(s_major, "major")?;
        let minor = parse_u16_canon(s_minor, "minor")?;
        let patch = parse_u16_canon(s_patch, "patch")?;
        Self::new(major, minor, patch)
    }

    pub const fn major(self) -> u16 {
        self.major
    }

    pub const fn minor(self) -> u16 {
        self.minor
    }

    pub const fn patch(self) -> u16 {
        self.patch
    }

    /// True iff `self` is greater than or equal to `min_required`.
    pub fn meets_minimum(self, min_required: Self) -> bool {
        self >= min_required
    }

    fn hash_into(self, hasher: &mut blake3::Hasher) {
        let Self {
            major,
            minor,
            patch,
        } = self;
        hasher.update(&major.to_le_bytes());
        hasher.update(&minor.to_le_bytes());
        hasher.update(&patch.to_le_bytes());
    }
}

impl fmt::Display for ProducerLeanVersion {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Self {
            major,
            minor,
            patch,
        } = *self;
        write!(f, "{major}.{minor}.{patch}")
    }
}

/// Validated canonical semantic base-closure profile identifier (e.g. `"noble-base-defs/v1"`,
/// `"noble-lean435-init/v1"`, `"noble-lean436-init/v1"`).
///
/// Restricted to non-empty ASCII `[a-z0-9._:/-]`, `<= MAX_SEM_PROFILE_ID_BYTES`, with zero
/// path-traversal `..` sequences.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SemProfileId(String);

impl SemProfileId {
    pub fn new(raw: impl Into<String>) -> Result<Self, BinaryDeltaError> {
        let s = raw.into();
        if s.is_empty() || s.len() > MAX_SEM_PROFILE_ID_BYTES {
            return Err(BinaryDeltaError::new(
                E_NLD1_INVALID_PROFILE_ID,
                format!(
                    "SemProfileId length {} outside 1..={MAX_SEM_PROFILE_ID_BYTES}",
                    s.len()
                ),
            ));
        }
        if s.contains("..") {
            return Err(BinaryDeltaError::new(
                E_NLD1_INVALID_PROFILE_ID,
                format!("SemProfileId `{s}` must not contain `..`"),
            ));
        }
        for b in s.bytes() {
            let valid = matches!(
                b,
                b'a'..=b'z' | b'0'..=b'9' | b'.' | b'_' | b':' | b'/' | b'-'
            );
            if !valid {
                return Err(BinaryDeltaError::new(
                    E_NLD1_INVALID_PROFILE_ID,
                    format!("SemProfileId `{s}` contains forbidden byte 0x{b:02x}"),
                ));
            }
        }
        Ok(Self(s))
    }

    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for SemProfileId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

/// Single audited base-closure profile binding `(profile_id, min_producer_version,
/// base_closure_blake3, base_decl_count)`.
///
/// Private fields enforce non-zero `base_closure_blake3` and monotonic `min_producer_version >= 4.35.0`.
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
            return Err(BinaryDeltaError::new(
                E_DELTA_BASE_CLOSURE_MISMATCH,
                format!(
                    "PinnedBaseProfile `{profile_id}` forbids all-zero placeholder base_closure_blake3"
                ),
            ));
        }
        // Defense-in-depth monotonic floor check even though ProducerLeanVersion enforces it.
        if !min_producer_version.meets_minimum(ProducerLeanVersion::LEAN_4_35_0) {
            return Err(BinaryDeltaError::new(
                E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
                format!(
                    "PinnedBaseProfile `{profile_id}` min_producer_version {min_producer_version} < {}",
                    ProducerLeanVersion::LEAN_4_35_0
                ),
            ));
        }
        Ok(Self {
            profile_id,
            min_producer_version,
            base_closure_blake3,
            base_decl_count,
        })
    }

    pub fn profile_id(&self) -> &SemProfileId {
        &self.profile_id
    }

    pub const fn min_producer_version(&self) -> ProducerLeanVersion {
        self.min_producer_version
    }

    pub const fn base_closure_blake3(&self) -> [u8; 32] {
        self.base_closure_blake3
    }

    pub const fn base_decl_count(&self) -> u32 {
        self.base_decl_count
    }

    fn hash_into(&self, hasher: &mut blake3::Hasher) {
        let Self {
            ref profile_id,
            min_producer_version,
            base_closure_blake3,
            base_decl_count,
        } = *self;
        let id_bytes = profile_id.as_str().as_bytes();
        hasher.update(&(id_bytes.len() as u64).to_le_bytes());
        hasher.update(id_bytes);
        min_producer_version.hash_into(hasher);
        hasher.update(&base_closure_blake3);
        hasher.update(&base_decl_count.to_le_bytes());
    }
}

/// Immutable, canonically ordered, producer-agnostic allowlist of audited [`PinnedBaseProfile`]
/// entries.
///
/// Allows Option B / `.npkg` v3 consumers to admit `NLD1` binary Merkle-delta exports across
/// multiple audited forward Lean releases (`>= 4.35.0`) without hardcoding a single `4.35` pin,
/// while rejecting unknown base closures and `< min_producer_version` downgrades fail-closed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BaseProfileAllowlist {
    profiles: Vec<PinnedBaseProfile>,
    table_digest_blake3: [u8; 32],
}

/// Canonical alias matching the producer-agnostic `BaseClosureProfileTable` specification term.
pub type BaseClosureProfileTable = BaseProfileAllowlist;

impl BaseProfileAllowlist {
    /// Construct a validated, canonically sorted [`BaseProfileAllowlist`].
    ///
    /// Enforces:
    /// - Non-empty (`E_NLD1_PROFILE_TABLE_EMPTY`)
    /// - `<= MAX_BASE_PROFILE_ALLOWLIST_ENTRIES` (`E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED`)
    /// - Unique `profile_id` and unique `(base_closure_blake3, base_decl_count)`
    ///   (`E_NLD1_DUPLICATE_BASE_PROFILE`)
    pub fn new(mut profiles: Vec<PinnedBaseProfile>) -> Result<Self, BinaryDeltaError> {
        if profiles.is_empty() {
            return Err(BinaryDeltaError::new(
                E_NLD1_PROFILE_TABLE_EMPTY,
                "BaseProfileAllowlist requires at least one PinnedBaseProfile",
            ));
        }
        if profiles.len() > MAX_BASE_PROFILE_ALLOWLIST_ENTRIES {
            return Err(BinaryDeltaError::new(
                E_NLD1_PROFILE_TABLE_LIMIT_EXCEEDED,
                format!(
                    "BaseProfileAllowlist count {} exceeds MAX_BASE_PROFILE_ALLOWLIST_ENTRIES ({MAX_BASE_PROFILE_ALLOWLIST_ENTRIES})",
                    profiles.len()
                ),
            ));
        }
        profiles.sort_by(|a, b| a.profile_id.cmp(&b.profile_id));

        let mut seen_ids: BTreeSet<String> = BTreeSet::new();
        let mut seen_closures: BTreeSet<([u8; 32], u32)> = BTreeSet::new();
        let mut hasher = blake3::Hasher::new();
        hasher.update(NLD1_BASE_PROFILE_ALLOWLIST_DIGEST_DOMAIN.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(&(profiles.len() as u64).to_le_bytes());

        for profile in &profiles {
            if !seen_ids.insert(profile.profile_id.as_str().to_string()) {
                return Err(BinaryDeltaError::new(
                    E_NLD1_DUPLICATE_BASE_PROFILE,
                    format!("duplicate SemProfileId `{}` in BaseProfileAllowlist", profile.profile_id),
                ));
            }
            let key = (profile.base_closure_blake3, profile.base_decl_count);
            if !seen_closures.insert(key) {
                return Err(BinaryDeltaError::new(
                    E_NLD1_DUPLICATE_BASE_PROFILE,
                    format!(
                        "duplicate (base_closure_blake3, base_decl_count={}) for profile `{}`",
                        profile.base_decl_count, profile.profile_id
                    ),
                ));
            }
            profile.hash_into(&mut hasher);
        }

        let table_digest_blake3 = *hasher.finalize().as_bytes();
        Ok(Self {
            profiles,
            table_digest_blake3,
        })
    }

    pub fn profiles(&self) -> &[PinnedBaseProfile] {
        &self.profiles
    }

    pub const fn table_digest_blake3(&self) -> [u8; 32] {
        self.table_digest_blake3
    }

    pub fn get_by_profile_id(&self, profile_id: &SemProfileId) -> Option<&PinnedBaseProfile> {
        self.profiles
            .binary_search_by(|p| p.profile_id.cmp(profile_id))
            .ok()
            .and_then(|idx| self.profiles.get(idx))
    }

    /// Admit a decoded [`BinaryDeltaExport`] by matching its `(base_closure_blake3,
    /// base_decl_count)` against this allowlist and enforcing the matched profile's forward-only
    /// `min_producer_version` (`>= 4.35.0`).
    pub fn admit_delta(
        &self,
        delta: &BinaryDeltaExport,
        producer_version: ProducerLeanVersion,
    ) -> Result<&PinnedBaseProfile, BinaryDeltaError> {
        if !producer_version.meets_minimum(ProducerLeanVersion::LEAN_4_35_0) {
            return Err(BinaryDeltaError::new(
                E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
                format!(
                    "producer Lean version {producer_version} below forward-only floor {}",
                    ProducerLeanVersion::LEAN_4_35_0
                ),
            ));
        }
        let target_hash = delta.base_closure_blake3();
        let target_count = delta.base_decl_count();
        let matched = self.profiles.iter().find(|p| {
            p.base_closure_blake3 == target_hash && p.base_decl_count == target_count
        });
        let Some(profile) = matched else {
            return Err(BinaryDeltaError::new(
                E_NLD1_UNKNOWN_BASE_PROFILE,
                format!(
                    "no allowlisted PinnedBaseProfile matches delta base_decl_count={target_count}"
                ),
            ));
        };
        if !producer_version.meets_minimum(profile.min_producer_version) {
            return Err(BinaryDeltaError::new(
                E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
                format!(
                    "producer Lean version {producer_version} < profile `{}` min_producer_version {}",
                    profile.profile_id, profile.min_producer_version
                ),
            ));
        }
        Ok(profile)
    }

    /// Admit a decoded [`BinaryDeltaExport`] against an explicitly named `profile_id`, enforcing
    /// both exact `(base_closure_blake3, base_decl_count)` equality and `producer_version >=
    /// profile.min_producer_version`.
    pub fn admit_delta_for_profile(
        &self,
        profile_id: &SemProfileId,
        delta: &BinaryDeltaExport,
        producer_version: ProducerLeanVersion,
    ) -> Result<&PinnedBaseProfile, BinaryDeltaError> {
        let Some(profile) = self.get_by_profile_id(profile_id) else {
            return Err(BinaryDeltaError::new(
                E_NLD1_UNKNOWN_BASE_PROFILE,
                format!("profile `{profile_id}` is absent from BaseProfileAllowlist"),
            ));
        };
        if !producer_version.meets_minimum(profile.min_producer_version) {
            return Err(BinaryDeltaError::new(
                E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION,
                format!(
                    "producer Lean version {producer_version} < profile `{}` min_producer_version {}",
                    profile.profile_id, profile.min_producer_version
                ),
            ));
        }
        if delta.base_closure_blake3() != profile.base_closure_blake3
            || delta.base_decl_count() != profile.base_decl_count
        {
            return Err(BinaryDeltaError::new(
                E_DELTA_BASE_CLOSURE_MISMATCH,
                format!(
                    "delta base closure disagrees with profile `{}` (delta decls={}, profile decls={})",
                    profile.profile_id,
                    delta.base_decl_count(),
                    profile.base_decl_count
                ),
            ));
        }
        Ok(profile)
    }

    /// Strictly decode raw `NLD1` wire bytes and admit against this allowlist in one call.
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

