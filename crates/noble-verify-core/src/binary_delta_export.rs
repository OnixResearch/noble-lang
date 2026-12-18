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
    is_canonical_decimal_nat, BinderInfo, ExportDag, ExportDecl, ExportDeclDetail, ExportDeclKind,
    ExportExpr, ExportLevel, ExportLit, ExportRecRule, QuotKind, ReducibilityHint,
    OPTB_BASE_DECL_DIGEST_DOMAIN,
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

const NAME_TAG_STR: u8 = 1;
const NAME_TAG_NUM: u8 = 2;

const LEVEL_TAG_SUCC: u8 = 1;
const LEVEL_TAG_MAX: u8 = 2;
const LEVEL_TAG_IMAX: u8 = 3;
const LEVEL_TAG_PARAM: u8 = 4;

const EXPR_TAG_BVAR: u8 = 0;
const EXPR_TAG_SORT: u8 = 1;
const EXPR_TAG_CONST: u8 = 2;
const EXPR_TAG_APP: u8 = 3;
const EXPR_TAG_LAM: u8 = 4;
const EXPR_TAG_FORALL: u8 = 5;
const EXPR_TAG_LET: u8 = 6;
const EXPR_TAG_NAT_LIT: u8 = 7;
const EXPR_TAG_STR_LIT: u8 = 8;
const EXPR_TAG_PROJ: u8 = 9;

const DECL_TAG_AXIOM: u8 = 0;
const DECL_TAG_DEF: u8 = 1;
const DECL_TAG_THM: u8 = 2;
const DECL_TAG_OPAQUE: u8 = 3;
const DECL_TAG_QUOT: u8 = 4;
const DECL_TAG_IND: u8 = 5;
const DECL_TAG_CTOR: u8 = 6;
const DECL_TAG_REC: u8 = 7;

const HINT_TAG_OPAQUE: u8 = 0;
const HINT_TAG_ABBREV: u8 = 1;
const HINT_TAG_REGULAR: u8 = 2;

const QUOT_TAG_TYPE: u8 = 0;
const QUOT_TAG_CTOR: u8 = 1;
const QUOT_TAG_LIFT: u8 = 2;
const QUOT_TAG_IND: u8 = 3;

const BINDER_DEFAULT: u8 = 0;
const BINDER_IMPLICIT: u8 = 1;
const BINDER_STRICT_IMPLICIT: u8 = 2;
const BINDER_INST_IMPLICIT: u8 = 3;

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

fn write_var_u32(out: &mut Vec<u8>, mut v: u32) {
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
            out.push(byte);
        } else {
            out.push(byte);
            break;
        }
    }
}

fn write_var_u64(out: &mut Vec<u8>, mut v: u64) {
    loop {
        let mut byte = (v & 0x7f) as u8;
        v >>= 7;
        if v != 0 {
            byte |= 0x80;
            out.push(byte);
        } else {
            out.push(byte);
            break;
        }
    }
}

fn compute_payload_blake3(header_prefix_64: &[u8], payload: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(NLD1_PAYLOAD_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(header_prefix_64);
    h.update(payload);
    *h.finalize().as_bytes()
}

fn encode_binder_info(bi: BinderInfo) -> u8 {
    match bi {
        BinderInfo::Default => BINDER_DEFAULT,
        BinderInfo::Implicit => BINDER_IMPLICIT,
        BinderInfo::StrictImplicit => BINDER_STRICT_IMPLICIT,
        BinderInfo::InstImplicit => BINDER_INST_IMPLICIT,
    }
}

fn is_valid_name_segment(s: &str) -> bool {
    is_valid_delta_str_segment(s.as_bytes())
}

// ============================================================================
// 3. Deterministic Hash-Consed Encoder (`NLD1`)
// ============================================================================

struct DeltaEncoder<'a> {
    dag: &'a ExportDag,
    strings: Vec<String>,
    string_intern: BTreeMap<String, u32>,
    names: Vec<DeltaNameEntry>,
    name_intern: BTreeMap<DeltaNameEntry, u32>,
    dag_name_map: BTreeMap<u32, u32>,
    levels: Vec<DeltaLevel>,
    level_intern: BTreeMap<DeltaLevel, u32>,
    dag_level_map: BTreeMap<u64, u32>,
    exprs: Vec<DeltaExpr>,
    expr_intern: BTreeMap<DeltaExpr, u32>,
    dag_expr_map: BTreeMap<u64, u32>,
}

impl<'a> DeltaEncoder<'a> {
    fn new(dag: &'a ExportDag) -> Self {
        Self {
            dag,
            strings: Vec::with_capacity(64),
            string_intern: BTreeMap::new(),
            names: Vec::with_capacity(64),
            name_intern: BTreeMap::new(),
            dag_name_map: BTreeMap::new(),
            levels: Vec::with_capacity(32),
            level_intern: BTreeMap::new(),
            dag_level_map: BTreeMap::new(),
            exprs: Vec::with_capacity(128),
            expr_intern: BTreeMap::new(),
            dag_expr_map: BTreeMap::new(),
        }
    }

    fn intern_string(&mut self, s: &str) -> Result<u32, BinaryDeltaError> {
        if s.len() > MAX_DELTA_STRING_BYTES {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!(
                    "string length {} exceeds MAX_DELTA_STRING_BYTES ({MAX_DELTA_STRING_BYTES})",
                    s.len()
                ),
            ));
        }
        if let Some(&idx) = self.string_intern.get(s) {
            return Ok(idx);
        }
        if self.strings.len() >= MAX_DELTA_STRINGS {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!("string table exceeded MAX_DELTA_STRINGS ({MAX_DELTA_STRINGS})"),
            ));
        }
        let idx = u32::try_from(self.strings.len()).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "string table index overflow")
        })?;
        let owned = s.to_string();
        self.strings.push(owned.clone());
        self.string_intern.insert(owned, idx);
        Ok(idx)
    }

    fn intern_name_entry(&mut self, entry: DeltaNameEntry) -> Result<u32, BinaryDeltaError> {
        if let Some(&idx) = self.name_intern.get(&entry) {
            return Ok(idx);
        }
        if self.names.len() >= MAX_DELTA_NAMES {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!("name table exceeded MAX_DELTA_NAMES ({MAX_DELTA_NAMES})"),
            ));
        }
        // 1-based index (0 is implicit Anon)
        let idx = u32::try_from(self.names.len().saturating_add(1)).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "name table index overflow")
        })?;
        self.names.push(entry);
        self.name_intern.insert(entry, idx);
        Ok(idx)
    }

    fn encode_name(&mut self, dag_name: u32) -> Result<u32, BinaryDeltaError> {
        if dag_name == 0 {
            return Ok(0);
        }
        if let Some(&idx) = self.dag_name_map.get(&dag_name) {
            return Ok(idx);
        }
        let disp = self.dag.names().display(dag_name);
        if disp.is_empty() {
            return Ok(0);
        }
        let mut parent: u32 = 0;
        let mut seg_count: usize = 0;
        for seg in disp.split('.') {
            seg_count = seg_count.saturating_add(1);
            if seg_count > MAX_DELTA_RECURSION_DEPTH {
                return Err(BinaryDeltaError::new(
                    E_DELTA_DEPTH_EXCEEDED,
                    format!("name `{disp}` exceeds MAX_DELTA_RECURSION_DEPTH"),
                ));
            }
            let entry = if let Some(num_str) = seg.strip_prefix('#') {
                if is_canonical_decimal_nat(num_str) {
                    let val = num_str.parse::<u64>().map_err(|_| {
                        BinaryDeltaError::new(
                            E_DELTA_INVALID_UTF8,
                            format!("numeric name segment `{seg}` in `{disp}` overflows u64"),
                        )
                    })?;
                    DeltaNameEntry::Num { parent, val }
                } else {
                    if !is_valid_name_segment(seg) {
                        return Err(BinaryDeltaError::new(
                            E_DELTA_INVALID_UTF8,
                            format!("illegal name segment `{seg}` in `{disp}`"),
                        ));
                    }
                    let str_idx = self.intern_string(seg)?;
                    DeltaNameEntry::Str { parent, str_idx }
                }
            } else {
                if !is_valid_name_segment(seg) {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_UTF8,
                        format!("illegal name segment `{seg}` in `{disp}`"),
                    ));
                }
                let str_idx = self.intern_string(seg)?;
                DeltaNameEntry::Str { parent, str_idx }
            };
            parent = self.intern_name_entry(entry)?;
        }
        self.dag_name_map.insert(dag_name, parent);
        Ok(parent)
    }

    fn intern_level(&mut self, lvl: DeltaLevel) -> Result<u32, BinaryDeltaError> {
        if let Some(&idx) = self.level_intern.get(&lvl) {
            return Ok(idx);
        }
        if self.levels.len() >= MAX_DELTA_LEVELS {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!("level table exceeded MAX_DELTA_LEVELS ({MAX_DELTA_LEVELS})"),
            ));
        }
        // 1-based index (0 is implicit Zero)
        let idx = u32::try_from(self.levels.len().saturating_add(1)).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "level table index overflow")
        })?;
        self.levels.push(lvl);
        self.level_intern.insert(lvl, idx);
        Ok(idx)
    }

    fn encode_level(&mut self, export_id: u64, depth: usize) -> Result<u32, BinaryDeltaError> {
        if depth > MAX_DELTA_RECURSION_DEPTH {
            return Err(BinaryDeltaError::new(
                E_DELTA_DEPTH_EXCEEDED,
                "universe level encoding depth exceeded",
            ));
        }
        if let Some(&idx) = self.dag_level_map.get(&export_id) {
            return Ok(idx);
        }
        let raw = self.dag.get_level(export_id).ok_or_else(|| {
            BinaryDeltaError::new(
                E_DELTA_ENCODE_FAILED,
                format!("dangling universe level id {export_id}"),
            )
        })?;
        let idx = match raw {
            ExportLevel::Zero => 0,
            ExportLevel::Succ(a) => {
                let ea = self.encode_level(a, depth.saturating_add(1))?;
                self.intern_level(DeltaLevel::Succ(ea))?
            }
            ExportLevel::Max(a, b) => {
                let ea = self.encode_level(a, depth.saturating_add(1))?;
                let eb = self.encode_level(b, depth.saturating_add(1))?;
                self.intern_level(DeltaLevel::Max(ea, eb))?
            }
            ExportLevel::IMax(a, b) => {
                let ea = self.encode_level(a, depth.saturating_add(1))?;
                let eb = self.encode_level(b, depth.saturating_add(1))?;
                self.intern_level(DeltaLevel::IMax(ea, eb))?
            }
            ExportLevel::Param(nm) => {
                let en = self.encode_name(nm)?;
                if en == 0 {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        "universe level param cannot be Name.anonymous",
                    ));
                }
                self.intern_level(DeltaLevel::Param(en))?
            }
        };
        self.dag_level_map.insert(export_id, idx);
        Ok(idx)
    }

    fn intern_expr(&mut self, expr: DeltaExpr) -> Result<u32, BinaryDeltaError> {
        if let Some(&idx) = self.expr_intern.get(&expr) {
            return Ok(idx);
        }
        if self.exprs.len() >= MAX_DELTA_EXPRS {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!("expr table exceeded MAX_DELTA_EXPRS ({MAX_DELTA_EXPRS})"),
            ));
        }
        let idx = u32::try_from(self.exprs.len()).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "expr table index overflow")
        })?;
        self.exprs.push(expr.clone());
        self.expr_intern.insert(expr, idx);
        Ok(idx)
    }

    fn encode_expr(&mut self, export_id: u64, depth: usize) -> Result<u32, BinaryDeltaError> {
        if depth > MAX_DELTA_RECURSION_DEPTH {
            return Err(BinaryDeltaError::new(
                E_DELTA_DEPTH_EXCEEDED,
                "expression encoding depth exceeded",
            ));
        }
        if let Some(&idx) = self.dag_expr_map.get(&export_id) {
            return Ok(idx);
        }
        let raw = self.dag.get_expr(export_id).ok_or_else(|| {
            BinaryDeltaError::new(
                E_DELTA_ENCODE_FAILED,
                format!("dangling expression id {export_id}"),
            )
        })?;
        let idx = match raw {
            ExportExpr::MData { inner } => {
                self.encode_expr(*inner, depth.saturating_add(1))?
            }
            ExportExpr::BVar(v) => self.intern_expr(DeltaExpr::BVar(*v))?,
            ExportExpr::Sort(lid) => {
                let el = self.encode_level(*lid, 0)?;
                self.intern_expr(DeltaExpr::Sort(el))?
            }
            ExportExpr::Const { name, us } => {
                if us.len() > MAX_DELTA_LIST_ITEMS {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_LIMIT_EXCEEDED,
                        "const universe list exceeds MAX_DELTA_LIST_ITEMS",
                    ));
                }
                let en = self.encode_name(*name)?;
                if en == 0 {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        "const name cannot be Name.anonymous",
                    ));
                }
                let mut eus = Vec::with_capacity(us.len());
                for &u in us {
                    eus.push(self.encode_level(u, 0)?);
                }
                self.intern_expr(DeltaExpr::Const { name: en, us: eus })?
            }
            ExportExpr::App { fn_expr, arg_expr } => {
                let ef = self.encode_expr(*fn_expr, depth.saturating_add(1))?;
                let ea = self.encode_expr(*arg_expr, depth.saturating_add(1))?;
                self.intern_expr(DeltaExpr::App {
                    fn_expr: ef,
                    arg_expr: ea,
                })?
            }
            ExportExpr::Lam {
                binder_name,
                binder_info,
                ty,
                body,
            } => {
                let en = self.encode_name(*binder_name)?;
                let et = self.encode_expr(*ty, depth.saturating_add(1))?;
                let eb = self.encode_expr(*body, depth.saturating_add(1))?;
                self.intern_expr(DeltaExpr::Lam {
                    binder_name: en,
                    binder_info: encode_binder_info(*binder_info),
                    ty: et,
                    body: eb,
                })?
            }
            ExportExpr::ForallE {
                binder_name,
                binder_info,
                ty,
                body,
            } => {
                let en = self.encode_name(*binder_name)?;
                let et = self.encode_expr(*ty, depth.saturating_add(1))?;
                let eb = self.encode_expr(*body, depth.saturating_add(1))?;
                self.intern_expr(DeltaExpr::ForallE {
                    binder_name: en,
                    binder_info: encode_binder_info(*binder_info),
                    ty: et,
                    body: eb,
                })?
            }
            ExportExpr::LetE {
                decl_name,
                ty,
                val,
                body,
                nondep,
            } => {
                let en = self.encode_name(*decl_name)?;
                let et = self.encode_expr(*ty, depth.saturating_add(1))?;
                let ev = self.encode_expr(*val, depth.saturating_add(1))?;
                let eb = self.encode_expr(*body, depth.saturating_add(1))?;
                self.intern_expr(DeltaExpr::LetE {
                    decl_name: en,
                    ty: et,
                    val: ev,
                    body: eb,
                    nondep: *nondep,
                })?
            }
            ExportExpr::Lit(ExportLit::NatVal(s)) => {
                if !is_canonical_decimal_nat(s) {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_NAT_LIT,
                        format!("non-canonical natVal `{s}`"),
                    ));
                }
                let si = self.intern_string(s)?;
                self.intern_expr(DeltaExpr::NatLit(si))?
            }
            ExportExpr::Lit(ExportLit::StrVal(s)) => {
                let si = self.intern_string(s)?;
                self.intern_expr(DeltaExpr::StrLit(si))?
            }
            ExportExpr::Proj {
                type_name,
                idx,
                struct_expr,
            } => {
                let en = self.encode_name(*type_name)?;
                if en == 0 {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_INVALID_INDEX,
                        "proj typeName cannot be Name.anonymous",
                    ));
                }
                let es = self.encode_expr(*struct_expr, depth.saturating_add(1))?;
                self.intern_expr(DeltaExpr::Proj {
                    type_name: en,
                    idx: *idx,
                    struct_expr: es,
                })?
            }
        };
        self.dag_expr_map.insert(export_id, idx);
        Ok(idx)
    }

    fn encode_decl(&mut self, decl: &ExportDecl) -> Result<DeltaDecl, BinaryDeltaError> {
        let ExportDecl {
            name,
            kind,
            ref level_params,
            type_expr,
            value_expr,
            ref detail,
        } = *decl;

        if level_params.len() > MAX_DELTA_LIST_ITEMS {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                "declaration level_params exceeds MAX_DELTA_LIST_ITEMS",
            ));
        }

        let en = self.encode_name(name)?;
        if en == 0 {
            return Err(BinaryDeltaError::new(
                E_DELTA_INVALID_INDEX,
                "declaration name cannot be Name.anonymous",
            ));
        }
        let mut elps = Vec::with_capacity(level_params.len());
        for &lp in level_params {
            let elp = self.encode_name(lp)?;
            if elp == 0 {
                return Err(BinaryDeltaError::new(
                    E_DELTA_INVALID_INDEX,
                    "levelParam name cannot be Name.anonymous",
                ));
            }
            elps.push(elp);
        }
        let ety = self.encode_expr(type_expr, 0)?;
        let eval = match value_expr {
            Some(v) => Some(self.encode_expr(v, 0)?),
            None => None,
        };

        let ddetail = match *detail {
            ExportDeclDetail::Axiom => DeltaDeclDetail::Axiom,
            ExportDeclDetail::Def { hints } => DeltaDeclDetail::Def { hints },
            ExportDeclDetail::Thm => DeltaDeclDetail::Thm,
            ExportDeclDetail::Opaque => DeltaDeclDetail::Opaque,
            ExportDeclDetail::Quot { quot_kind } => DeltaDeclDetail::Quot { quot_kind },
            ExportDeclDetail::Ind {
                num_params,
                num_indices,
                ref all,
                ref ctors,
                is_rec,
                is_reflexive,
                num_nested,
            } => {
                if all.len() > MAX_DELTA_LIST_ITEMS || ctors.len() > MAX_DELTA_LIST_ITEMS {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_LIMIT_EXCEEDED,
                        "inductive all/ctors exceeds MAX_DELTA_LIST_ITEMS",
                    ));
                }
                let mut eall = Vec::with_capacity(all.len());
                for &a in all {
                    eall.push(self.encode_name(a)?);
                }
                let mut ectors = Vec::with_capacity(ctors.len());
                for &c in ctors {
                    ectors.push(self.encode_name(c)?);
                }
                DeltaDeclDetail::Ind {
                    num_params,
                    num_indices,
                    all: eall,
                    ctors: ectors,
                    is_rec,
                    is_reflexive,
                    num_nested,
                }
            }
            ExportDeclDetail::Ctor {
                induct,
                cidx,
                num_params,
                num_fields,
            } => DeltaDeclDetail::Ctor {
                induct: self.encode_name(induct)?,
                cidx,
                num_params,
                num_fields,
            },
            ExportDeclDetail::Rec {
                ref all,
                num_params,
                num_indices,
                num_motives,
                num_minors,
                ref rules,
                k,
            } => {
                if all.len() > MAX_DELTA_LIST_ITEMS || rules.len() > MAX_DELTA_LIST_ITEMS {
                    return Err(BinaryDeltaError::new(
                        E_DELTA_LIMIT_EXCEEDED,
                        "recursor all/rules exceeds MAX_DELTA_LIST_ITEMS",
                    ));
                }
                let mut eall = Vec::with_capacity(all.len());
                for &a in all {
                    eall.push(self.encode_name(a)?);
                }
                let mut erules = Vec::with_capacity(rules.len());
                for &ExportRecRule { ctor, nfields, rhs } in rules {
                    erules.push(DeltaRecRule {
                        ctor: self.encode_name(ctor)?,
                        nfields,
                        rhs: self.encode_expr(rhs, 0)?,
                    });
                }
                DeltaDeclDetail::Rec {
                    all: eall,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules: erules,
                    k,
                }
            }
        };

        Ok(DeltaDecl {
            name: en,
            kind,
            level_params: elps,
            type_expr: ety,
            value_expr: eval,
            detail: ddetail,
        })
    }

    fn serialize(
        &self,
        decls: &[DeltaDecl],
        base_decl_count: u32,
        base_closure_blake3: [u8; 32],
    ) -> Result<Vec<u8>, BinaryDeltaError> {
        let delta_decl_count = u32::try_from(decls.len()).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "delta_decl_count exceeds u32")
        })?;
        let string_table_len = u32::try_from(self.strings.len()).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "string_table_len exceeds u32")
        })?;
        let name_table_len = u32::try_from(self.names.len()).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "name_table_len exceeds u32")
        })?;
        let level_table_len = u32::try_from(self.levels.len()).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "level_table_len exceeds u32")
        })?;
        let expr_table_len = u32::try_from(self.exprs.len()).map_err(|_| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "expr_table_len exceeds u32")
        })?;

        let mut payload: Vec<u8> = Vec::with_capacity(1024);

        // 1. string_table
        for s in &self.strings {
            let slen = u32::try_from(s.len()).map_err(|_| {
                BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "string length exceeds u32")
            })?;
            write_var_u32(&mut payload, slen);
            payload.extend_from_slice(s.as_bytes());
        }

        // 2. name_table
        for &entry in &self.names {
            match entry {
                DeltaNameEntry::Str { parent, str_idx } => {
                    payload.push(NAME_TAG_STR);
                    write_var_u32(&mut payload, parent);
                    write_var_u32(&mut payload, str_idx);
                }
                DeltaNameEntry::Num { parent, val } => {
                    payload.push(NAME_TAG_NUM);
                    write_var_u32(&mut payload, parent);
                    write_var_u64(&mut payload, val);
                }
            }
        }

        // 3. level_table
        for &lvl in &self.levels {
            match lvl {
                DeltaLevel::Succ(a) => {
                    payload.push(LEVEL_TAG_SUCC);
                    write_var_u32(&mut payload, a);
                }
                DeltaLevel::Max(a, b) => {
                    payload.push(LEVEL_TAG_MAX);
                    write_var_u32(&mut payload, a);
                    write_var_u32(&mut payload, b);
                }
                DeltaLevel::IMax(a, b) => {
                    payload.push(LEVEL_TAG_IMAX);
                    write_var_u32(&mut payload, a);
                    write_var_u32(&mut payload, b);
                }
                DeltaLevel::Param(nm) => {
                    payload.push(LEVEL_TAG_PARAM);
                    write_var_u32(&mut payload, nm);
                }
            }
        }

        // 4. expr_table
        for expr in &self.exprs {
            match *expr {
                DeltaExpr::BVar(v) => {
                    payload.push(EXPR_TAG_BVAR);
                    write_var_u64(&mut payload, v);
                }
                DeltaExpr::Sort(lid) => {
                    payload.push(EXPR_TAG_SORT);
                    write_var_u32(&mut payload, lid);
                }
                DeltaExpr::Const { name, ref us } => {
                    payload.push(EXPR_TAG_CONST);
                    write_var_u32(&mut payload, name);
                    write_var_u32(&mut payload, us.len() as u32);
                    for &u in us {
                        write_var_u32(&mut payload, u);
                    }
                }
                DeltaExpr::App { fn_expr, arg_expr } => {
                    payload.push(EXPR_TAG_APP);
                    write_var_u32(&mut payload, fn_expr);
                    write_var_u32(&mut payload, arg_expr);
                }
                DeltaExpr::Lam {
                    binder_name,
                    binder_info,
                    ty,
                    body,
                } => {
                    payload.push(EXPR_TAG_LAM);
                    write_var_u32(&mut payload, binder_name);
                    payload.push(binder_info);
                    write_var_u32(&mut payload, ty);
                    write_var_u32(&mut payload, body);
                }
                DeltaExpr::ForallE {
                    binder_name,
                    binder_info,
                    ty,
                    body,
                } => {
                    payload.push(EXPR_TAG_FORALL);
                    write_var_u32(&mut payload, binder_name);
                    payload.push(binder_info);
                    write_var_u32(&mut payload, ty);
                    write_var_u32(&mut payload, body);
                }
                DeltaExpr::LetE {
                    decl_name,
                    ty,
                    val,
                    body,
                    nondep,
                } => {
                    payload.push(EXPR_TAG_LET);
                    write_var_u32(&mut payload, decl_name);
                    payload.push(u8::from(nondep));
                    write_var_u32(&mut payload, ty);
                    write_var_u32(&mut payload, val);
                    write_var_u32(&mut payload, body);
                }
                DeltaExpr::NatLit(si) => {
                    payload.push(EXPR_TAG_NAT_LIT);
                    write_var_u32(&mut payload, si);
                }
                DeltaExpr::StrLit(si) => {
                    payload.push(EXPR_TAG_STR_LIT);
                    write_var_u32(&mut payload, si);
                }
                DeltaExpr::Proj {
                    type_name,
                    idx,
                    struct_expr,
                } => {
                    payload.push(EXPR_TAG_PROJ);
                    write_var_u32(&mut payload, type_name);
                    write_var_u64(&mut payload, idx);
                    write_var_u32(&mut payload, struct_expr);
                }
            }
        }

        // 5. delta_decls
        for decl in decls {
            let DeltaDecl {
                name,
                kind,
                ref level_params,
                type_expr,
                value_expr,
                ref detail,
            } = *decl;
            let ktag = match kind {
                ExportDeclKind::Axiom => DECL_TAG_AXIOM,
                ExportDeclKind::Def => DECL_TAG_DEF,
                ExportDeclKind::Thm => DECL_TAG_THM,
                ExportDeclKind::Opaque => DECL_TAG_OPAQUE,
                ExportDeclKind::Quot => DECL_TAG_QUOT,
                ExportDeclKind::Ind => DECL_TAG_IND,
                ExportDeclKind::Ctor => DECL_TAG_CTOR,
                ExportDeclKind::Rec => DECL_TAG_REC,
            };
            payload.push(ktag);
            write_var_u32(&mut payload, name);
            write_var_u32(&mut payload, level_params.len() as u32);
            for &lp in level_params {
                write_var_u32(&mut payload, lp);
            }
            write_var_u32(&mut payload, type_expr);

            match *detail {
                DeltaDeclDetail::Axiom => {}
                DeltaDeclDetail::Def { hints } => {
                    let v = value_expr.ok_or_else(|| {
                        BinaryDeltaError::new(E_DELTA_ENCODE_FAILED, "def missing value_expr")
                    })?;
                    write_var_u32(&mut payload, v);
                    match hints {
                        ReducibilityHint::Opaque => payload.push(HINT_TAG_OPAQUE),
                        ReducibilityHint::Abbrev => payload.push(HINT_TAG_ABBREV),
                        ReducibilityHint::Regular(h) => {
                            payload.push(HINT_TAG_REGULAR);
                            write_var_u32(&mut payload, h);
                        }
                    }
                }
                DeltaDeclDetail::Thm | DeltaDeclDetail::Opaque => {
                    let v = value_expr.ok_or_else(|| {
                        BinaryDeltaError::new(
                            E_DELTA_ENCODE_FAILED,
                            "thm/opaque missing value_expr",
                        )
                    })?;
                    write_var_u32(&mut payload, v);
                }
                DeltaDeclDetail::Quot { quot_kind } => {
                    let qtag = match quot_kind {
                        QuotKind::Type => QUOT_TAG_TYPE,
                        QuotKind::Ctor => QUOT_TAG_CTOR,
                        QuotKind::Lift => QUOT_TAG_LIFT,
                        QuotKind::Ind => QUOT_TAG_IND,
                    };
                    payload.push(qtag);
                }
                DeltaDeclDetail::Ind {
                    num_params,
                    num_indices,
                    ref all,
                    ref ctors,
                    is_rec,
                    is_reflexive,
                    num_nested,
                } => {
                    write_var_u64(&mut payload, num_params);
                    write_var_u64(&mut payload, num_indices);
                    write_var_u32(&mut payload, all.len() as u32);
                    for &a in all {
                        write_var_u32(&mut payload, a);
                    }
                    write_var_u32(&mut payload, ctors.len() as u32);
                    for &c in ctors {
                        write_var_u32(&mut payload, c);
                    }
                    let ind_flags = u8::from(is_rec) | (u8::from(is_reflexive) << 1);
                    payload.push(ind_flags);
                    write_var_u64(&mut payload, num_nested);
                }
                DeltaDeclDetail::Ctor {
                    induct,
                    cidx,
                    num_params,
                    num_fields,
                } => {
                    write_var_u32(&mut payload, induct);
                    write_var_u64(&mut payload, cidx);
                    write_var_u64(&mut payload, num_params);
                    write_var_u64(&mut payload, num_fields);
                }
                DeltaDeclDetail::Rec {
                    ref all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    ref rules,
                    k,
                } => {
                    write_var_u32(&mut payload, all.len() as u32);
                    for &a in all {
                        write_var_u32(&mut payload, a);
                    }
                    write_var_u64(&mut payload, num_params);
                    write_var_u64(&mut payload, num_indices);
                    write_var_u64(&mut payload, num_motives);
                    write_var_u64(&mut payload, num_minors);
                    payload.push(u8::from(k));
                    write_var_u32(&mut payload, rules.len() as u32);
                    for &DeltaRecRule { ctor, nfields, rhs } in rules {
                        write_var_u32(&mut payload, ctor);
                        write_var_u64(&mut payload, nfields);
                        write_var_u32(&mut payload, rhs);
                    }
                }
            }
        }

        let total_len = NLD1_HEADER_BYTES.checked_add(payload.len()).ok_or_else(|| {
            BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "wire byte length overflow")
        })?;
        if total_len > MAX_DELTA_WIRE_BYTES {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!("encoded wire length {total_len} exceeds MAX_DELTA_WIRE_BYTES ({MAX_DELTA_WIRE_BYTES})"),
            ));
        }

        let mut header_prefix = [0u8; 64];
        header_prefix[0..4].copy_from_slice(&NLD1_MAGIC);
        header_prefix[4..6].copy_from_slice(&NLD1_VERSION.to_le_bytes());
        header_prefix[6..8].copy_from_slice(&0u16.to_le_bytes());
        header_prefix[8..40].copy_from_slice(&base_closure_blake3);
        header_prefix[40..44].copy_from_slice(&base_decl_count.to_le_bytes());
        header_prefix[44..48].copy_from_slice(&delta_decl_count.to_le_bytes());
        header_prefix[48..52].copy_from_slice(&string_table_len.to_le_bytes());
        header_prefix[52..56].copy_from_slice(&name_table_len.to_le_bytes());
        header_prefix[56..60].copy_from_slice(&level_table_len.to_le_bytes());
        header_prefix[60..64].copy_from_slice(&expr_table_len.to_le_bytes());

        let payload_digest = compute_payload_blake3(&header_prefix, &payload);

        let mut out = Vec::with_capacity(total_len);
        out.extend_from_slice(&header_prefix);
        out.extend_from_slice(&payload_digest);
        out.extend_from_slice(&payload);
        Ok(out)
    }
}

/// Encode a deterministic `NLD1` binary Merkle-delta wire payload directly from an already-parsed
/// [`ExportDag`], omitting all declarations whose canonical dotted name is in `base_decl_names`.
pub fn encode_delta_from_dag(
    full_dag: &ExportDag,
    base_decl_names: &BTreeSet<String>,
    base_closure_blake3: [u8; 32],
) -> Result<Vec<u8>, BinaryDeltaError> {
    let base_decl_count = u32::try_from(base_decl_names.len()).map_err(|_| {
        BinaryDeltaError::new(E_DELTA_LIMIT_EXCEEDED, "base_decl_names count exceeds u32")
    })?;
    let mut enc = DeltaEncoder::new(full_dag);
    let mut delta_decls: Vec<DeltaDecl> = Vec::new();
    let mut seen_delta: BTreeSet<u32> = BTreeSet::new();

    for &nm in full_dag.decl_order() {
        let disp = full_dag.names().display(nm);
        if base_decl_names.contains(&disp) {
            continue;
        }
        let decl = full_dag.get_decl(nm).ok_or_else(|| {
            BinaryDeltaError::new(
                E_DELTA_ENCODE_FAILED,
                format!("declaration `{disp}` absent from ExportDag"),
            )
        })?;
        if delta_decls.len() >= MAX_DELTA_DECLS {
            return Err(BinaryDeltaError::new(
                E_DELTA_LIMIT_EXCEEDED,
                format!("delta declaration count exceeds MAX_DELTA_DECLS ({MAX_DELTA_DECLS})"),
            ));
        }
        let encoded = enc.encode_decl(decl)?;
        if !seen_delta.insert(encoded.name) {
            return Err(BinaryDeltaError::new(
                E_DELTA_DUPLICATE_DECL,
                format!("duplicate delta declaration `{disp}`"),
            ));
        }
        delta_decls.push(encoded);
    }

    enc.serialize(&delta_decls, base_decl_count, base_closure_blake3)
}

/// Encode a deterministic `NLD1` binary Merkle-delta wire payload from a full Lean 4.35
/// text `leanexport` NDJSON string, emitting ONLY declarations outside `base_decl_names`.
pub fn encode_delta_from_text_export(
    full_text_export: &str,
    base_decl_names: &BTreeSet<String>,
    base_closure_blake3: [u8; 32],
) -> Result<Vec<u8>, BinaryDeltaError> {
    let raw = full_text_export.as_bytes();
    let max_text_bytes = raw.len().max(MAX_DELTA_WIRE_BYTES);
    let dag = ExportDag::parse_ndjson(raw, max_text_bytes).map_err(|e| {
        BinaryDeltaError::new(
            E_DELTA_ENCODE_FAILED,
            format!("failed to parse full text leanexport NDJSON: {e}"),
        )
    })?;
    encode_delta_from_dag(&dag, base_decl_names, base_closure_blake3)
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

/// Helper to recompute and rewrite `delta_payload_blake3` on an `NLD1` wire buffer (test/tooling
/// utility for constructing structurally mutated negative controls whose outer hash is valid).
pub fn seal_nld1_payload_digest(wire: &mut [u8]) -> Result<[u8; 32], BinaryDeltaError> {
    if wire.len() < NLD1_HEADER_BYTES {
        return Err(BinaryDeltaError::new(
            E_DELTA_TRUNCATED,
            "buffer shorter than NLD1_HEADER_BYTES",
        ));
    }
    let digest = compute_payload_blake3(&wire[0..64], &wire[NLD1_HEADER_BYTES..]);
    wire[64..96].copy_from_slice(&digest);
    Ok(digest)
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lean_kernel_nostd::{
        checkpoint_base_env, verify_binary_delta_export, BaseCheckpointRoots, DeltaVerifyPolicy,
        KernelCheckLimits,
    };

    #[test]
    fn roundtrip_synthetic_delta_and_wire_guards() {
        let text = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseProp\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"DeltaThm\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"x\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"bvar\":0}\n",
            "{\"ie\":2,\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":0}}\n",
            "{\"ie\":3,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":0}}\n",
            "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":2}}\n",
            "{\"ie\":4,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":2,\"type\":4,\"value\":3}}\n"
        );
        let dag = ExportDag::parse_ndjson(text.as_bytes(), 1024 * 1024).expect("parse text");
        let mut base_names = BTreeSet::new();
        base_names.insert("BaseProp".to_string());
        let base_hash = compute_base_closure_blake3(&dag, &base_names).expect("base hash");

        let wire =
            encode_delta_from_text_export(text, &base_names, base_hash).expect("encode delta");
        assert!(wire.len() < text.len());

        let decoded = decode_binary_delta_export(&wire).expect("decode delta");
        assert_eq!(decoded.base_closure_blake3(), base_hash);
        assert_eq!(decoded.base_decl_count(), 1);
        assert_eq!(decoded.delta_decl_count(), 1);
        assert_eq!(decoded.display_name(decoded.decls()[0].name), "DeltaThm");

        // 1-bit tamper fails closed with E_DELTA_PAYLOAD_HASH_MISMATCH
        let mut bad = wire.clone();
        let last = bad.len() - 1;
        bad[last] ^= 0x01;
        assert_eq!(
            decode_binary_delta_export(&bad).unwrap_err().code,
            E_DELTA_PAYLOAD_HASH_MISMATCH
        );

        // Trailing garbage byte (even with resealed digest) fails closed with E_DELTA_TRAILING_BYTES
        let mut trailing = wire.clone();
        trailing.push(0x00);
        seal_nld1_payload_digest(&mut trailing).expect("reseal");
        assert_eq!(
            decode_binary_delta_export(&trailing).unwrap_err().code,
            E_DELTA_TRAILING_BYTES
        );

        // Truncated wire (with resealed digest) fails closed with E_DELTA_TRUNCATED
        let mut trunc = wire[..wire.len() - 1].to_vec();
        seal_nld1_payload_digest(&mut trunc).expect("reseal");
        assert_eq!(
            decode_binary_delta_export(&trunc).unwrap_err().code,
            E_DELTA_TRUNCATED
        );
    }

    #[test]
    fn producer_lean_version_enforces_monotonic_4_35_floor() {
        let v435 = ProducerLeanVersion::new(4, 35, 0).expect("4.35.0 allowed");
        assert_eq!(v435, ProducerLeanVersion::LEAN_4_35_0);
        assert_eq!(format!("{v435}"), "4.35.0");

        let v435_1 = ProducerLeanVersion::parse_strict("4.35.1").expect("4.35.1 allowed");
        let v436 = ProducerLeanVersion::parse_strict("4.36.0").expect("4.36.0 allowed");
        let v500 = ProducerLeanVersion::parse_strict("5.0.0").expect("5.0.0 allowed");
        assert!(v435_1.meets_minimum(v435));
        assert!(v436.meets_minimum(v435_1));
        assert!(v500.meets_minimum(v436));
        assert!(!v435.meets_minimum(v436));

        for (maj, min, pat) in [(4, 34, 99), (4, 34, 0), (4, 0, 0), (3, 99, 99), (0, 0, 0)] {
            let err = ProducerLeanVersion::new(maj, min, pat).unwrap_err();
            assert_eq!(err.code, E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION);
        }
        for bad in ["4.34.9", "4.34.0", "3.50.0", "4.35", "4.35.0.1", "04.35.0", "4.35.0-rc1", ""] {
            let err = ProducerLeanVersion::parse_strict(bad).unwrap_err();
            assert_eq!(err.code, E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION);
        }
    }

    #[test]
    fn base_profile_allowlist_multi_profile_forward_admission_and_rejections() {
        let text = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"BaseProp\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"DeltaThm\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"x\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"bvar\":0}\n",
            "{\"ie\":2,\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":0}}\n",
            "{\"ie\":3,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":3,\"type\":0}}\n",
            "{\"def\":{\"hints\":\"abbrev\",\"levelParams\":[],\"name\":1,\"safety\":\"safe\",\"type\":0,\"value\":2}}\n",
            "{\"ie\":4,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":2,\"type\":4,\"value\":3}}\n"
        );
        let dag = ExportDag::parse_ndjson(text.as_bytes(), 1024 * 1024).expect("parse text");
        let mut base_names = BTreeSet::new();
        base_names.insert("BaseProp".to_string());
        let base_hash_435 = compute_base_closure_blake3(&dag, &base_names).expect("base hash");
        let base_hash_436 = *blake3::hash(b"simulated-lean-4.36-init-base-closure").as_bytes();

        let id_435 = SemProfileId::new("noble-lean435-base/v1").expect("valid profile id");
        let id_436 = SemProfileId::new("noble-lean436-base/v2").expect("valid profile id");
        assert_eq!(
            SemProfileId::new("").unwrap_err().code,
            E_NLD1_INVALID_PROFILE_ID
        );
        assert_eq!(
            SemProfileId::new("UpperCase").unwrap_err().code,
            E_NLD1_INVALID_PROFILE_ID
        );
        assert_eq!(
            SemProfileId::new("bad/../path").unwrap_err().code,
            E_NLD1_INVALID_PROFILE_ID
        );

        let v435 = ProducerLeanVersion::new(4, 35, 0).expect("4.35.0");
        let v436 = ProducerLeanVersion::new(4, 36, 0).expect("4.36.0");
        let v437 = ProducerLeanVersion::new(4, 37, 2).expect("4.37.2");

        // All-zero placeholder base closure hash must be rejected
        assert_eq!(
            PinnedBaseProfile::new(id_435.clone(), v435, [0u8; 32], 1).unwrap_err().code,
            E_DELTA_BASE_CLOSURE_MISMATCH
        );

        let p435 = PinnedBaseProfile::new(id_435.clone(), v435, base_hash_435, 1).expect("p435");
        let p436 = PinnedBaseProfile::new(id_436.clone(), v436, base_hash_436, 42).expect("p436");

        // Empty and duplicate allowlists fail closed
        assert_eq!(
            BaseProfileAllowlist::new(Vec::new()).unwrap_err().code,
            E_NLD1_PROFILE_TABLE_EMPTY
        );
        assert_eq!(
            BaseProfileAllowlist::new(alloc::vec![p435.clone(), p435.clone()]).unwrap_err().code,
            E_NLD1_DUPLICATE_BASE_PROFILE
        );

        // Canonical order & digest are independent of insertion order
        let table_ab =
            BaseClosureProfileTable::new(alloc::vec![p435.clone(), p436.clone()]).expect("ab");
        let table_ba =
            BaseClosureProfileTable::new(alloc::vec![p436.clone(), p435.clone()]).expect("ba");
        assert_eq!(table_ab.table_digest_blake3(), table_ba.table_digest_blake3());

        // Wire built against p435 is admitted for Lean 4.35.0 AND forward Lean 4.37.2
        let wire_435 =
            encode_delta_from_text_export(text, &base_names, base_hash_435).expect("encode 435");
        let (dec_a, prof_a) = table_ab.admit_wire_bytes(&wire_435, v435).expect("admit 4.35");
        assert_eq!(prof_a.profile_id(), &id_435);
        let (_, prof_fwd) = table_ab.admit_wire_bytes(&wire_435, v437).expect("admit 4.37 fwd");
        assert_eq!(prof_fwd.profile_id(), &id_435);

        // Profile p436 requires >= 4.36.0: Lean 4.35.0 MUST be rejected as downgrade!
        let mut wire_436 = wire_435.clone();
        wire_436[8..40].copy_from_slice(&base_hash_436);
        wire_436[40..44].copy_from_slice(&42u32.to_le_bytes());
        seal_nld1_payload_digest(&mut wire_436).expect("reseal 436");
        let err_downgrade = table_ab.admit_wire_bytes(&wire_436, v435).unwrap_err();
        assert_eq!(err_downgrade.code, E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION);
        let (_, prof_436) = table_ab.admit_wire_bytes(&wire_436, v436).expect("admit 4.36");
        assert_eq!(prof_436.profile_id(), &id_436);

        // Explicit named profile check rejects closure mismatch and downgrade
        assert_eq!(
            table_ab.admit_delta_for_profile(&id_436, &dec_a, v436).unwrap_err().code,
            E_DELTA_BASE_CLOSURE_MISMATCH
        );
        assert_eq!(
            table_ab.admit_delta_for_profile(&id_436, &dec_a, v435).unwrap_err().code,
            E_NLD1_UNSUPPORTED_DOWNGRADE_VERSION
        );

        // Unknown base closure hash fails closed with E_NLD1_UNKNOWN_BASE_PROFILE
        let mut wire_unknown = wire_435.clone();
        wire_unknown[8] ^= 0x80;
        seal_nld1_payload_digest(&mut wire_unknown).expect("reseal unknown");
        assert_eq!(
            table_ab.admit_wire_bytes(&wire_unknown, v436).unwrap_err().code,
            E_NLD1_UNKNOWN_BASE_PROFILE
        );
    }

    #[test]
    fn direct_nld1_exporter_live_parity_replay_and_tamper() {
        use std::path::PathBuf;
        use std::process::Command;

        // Locate Lean 4.35 binaries via NOBLE_LEAN_BIN_DIR or PATH (zero hardcoded /nix/store paths)
        let find_bin = |name: &str| -> Option<PathBuf> {
            if let Ok(dir) = std::env::var("NOBLE_LEAN_BIN_DIR") {
                let p = PathBuf::from(dir).join(name);
                if p.is_file() {
                    return Some(p);
                }
            }
            let path_var = std::env::var_os("PATH")?;
            for entry in std::env::split_paths(&path_var) {
                let p = entry.join(name);
                if p.is_file() {
                    return Some(p);
                }
            }
            None
        };
        let (Some(lean_bin), Some(leanexport_bin)) = (find_bin("lean"), find_bin("leanexport")) else {
            // Skip cleanly only when invoked in an environment without Lean on PATH.
            return;
        };
        let lean_bin_dir = lean_bin.parent().expect("lean parent dir").to_path_buf();
        let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
        let repo_root = manifest_dir
            .parent()
            .and_then(|p| p.parent())
            .expect("repo root");
        let exporter_lean = repo_root.join("tools/noble-nld1-export/DirectNld1Export.lean");
        assert!(exporter_lean.is_file(), "DirectNld1Export.lean must exist");

        let pid = std::process::id();
        let tmp = std::env::temp_dir().join(format!("noble-direct-nld1-live-{pid}"));
        let _ = std::fs::remove_dir_all(&tmp);
        std::fs::create_dir_all(&tmp).expect("mkdir tmp");

        let base_lean = tmp.join("DirectBase.lean");
        let delta_lean = tmp.join("DirectDelta.lean");
        std::fs::write(
            &base_lean,
            concat!(
                "inductive TinyTag where | a | b\n",
                "def tinyAdd (x y : Nat) : Nat := x + y\n",
                "theorem tinyBaseThm : tinyAdd 1 2 = 3 := rfl\n",
            ),
        )
        .expect("write base lean");
        std::fs::write(
            &delta_lean,
            concat!(
                "import DirectBase\n",
                "theorem directDeltaThm : tinyAdd 4 5 = 9 := rfl\n",
                "theorem directQuotPropextThm (p q : Prop) (hpq : p ↔ q) : p = q := propext hpq\n",
            ),
        )
        .expect("write delta lean");

        let run_path = format!(
            "{}:{}",
            lean_bin_dir.display(),
            std::env::var("PATH").unwrap_or_default()
        );

        let st1 = Command::new(&lean_bin)
            .args(["-R", tmp.to_str().unwrap(), "-o"])
            .arg(tmp.join("DirectBase.olean"))
            .arg(&base_lean)
            .env("PATH", &run_path)
            .env("LEAN_PATH", &tmp)
            .status()
            .expect("compile DirectBase");
        assert!(st1.success(), "DirectBase.lean compilation failed");

        let st2 = Command::new(&lean_bin)
            .args(["-R", tmp.to_str().unwrap(), "-o"])
            .arg(tmp.join("DirectDelta.olean"))
            .arg(&delta_lean)
            .env("PATH", &run_path)
            .env("LEAN_PATH", &tmp)
            .status()
            .expect("compile DirectDelta");
        assert!(st2.success(), "DirectDelta.lean compilation failed");

        // 1. Reference path: leanexport -> BaseEnvCheckpoint + encode_delta_from_text_export
        let base_export = Command::new(&leanexport_bin)
            .args(["DirectBase", "--", "tinyBaseThm", "TinyTag"])
            .env("PATH", &run_path)
            .env("LEAN_PATH", &tmp)
            .output()
            .expect("leanexport DirectBase");
        assert!(base_export.status.success(), "leanexport DirectBase failed");
        let full_export = Command::new(&leanexport_bin)
            .args([
                "DirectDelta",
                "--",
                "directDeltaThm",
                "directQuotPropextThm",
            ])
            .env("PATH", &run_path)
            .env("LEAN_PATH", &tmp)
            .output()
            .expect("leanexport DirectDelta");
        assert!(full_export.status.success(), "leanexport DirectDelta failed");

        let limits = KernelCheckLimits::default_nostd();
        let checkpoint = checkpoint_base_env(
            &base_export.stdout,
            BaseCheckpointRoots::AllDeclsInDag,
            16 * 1024 * 1024,
            &limits,
        )
        .expect("checkpoint base env");
        let full_text = core::str::from_utf8(&full_export.stdout).expect("utf8 export");
        let ref_wire = encode_delta_from_text_export(
            full_text,
            checkpoint.base_decl_names(),
            checkpoint.closure_blake3(),
        )
        .expect("reference encode_delta_from_text_export");

        // 2. Direct Lean 4.35 -> NLD1 binary exporter (zero leanexport NDJSON!)
        let direct_nld1_path = tmp.join("DirectDelta.nld1");
        let direct_out = Command::new(&lean_bin)
            .arg("--run")
            .arg(&exporter_lean)
            .args([
                "DirectDelta",
                "-o",
                direct_nld1_path.to_str().unwrap(),
                "--base-module",
                "DirectBase",
                "--base-roots",
                "tinyBaseThm,TinyTag",
                "--",
                "directDeltaThm",
                "directQuotPropextThm",
            ])
            .env("PATH", &run_path)
            .env("LEAN_PATH", &tmp)
            .output()
            .expect("run DirectNld1Export.lean");
        assert!(
            direct_out.status.success(),
            "DirectNld1Export.lean failed: {}",
            String::from_utf8_lossy(&direct_out.stderr)
        );
        let direct_wire = std::fs::read(&direct_nld1_path).expect("read DirectDelta.nld1");

        // 3. Exact base_closure_blake3 + wire + NoStdLeanKernel CIC replay + profile allowlist
        let direct_dec = decode_binary_delta_export(&direct_wire).expect("decode direct NLD1");
        let ref_dec = decode_binary_delta_export(&ref_wire).expect("decode ref NLD1");
        assert_eq!(direct_dec.base_closure_blake3(), checkpoint.closure_blake3());
        assert_eq!(direct_dec.base_decl_count(), checkpoint.base_decl_count() as u32);
        assert_eq!(direct_dec.delta_decl_count(), ref_dec.delta_decl_count());
        assert_eq!(direct_wire, ref_wire, "direct NLD1 must match reference byte-for-byte");

        let profile = PinnedBaseProfile::new(
            SemProfileId::new("direct-base/v1").unwrap(),
            ProducerLeanVersion::LEAN_4_35_0,
            checkpoint.closure_blake3(),
            checkpoint.base_decl_count() as u32,
        )
        .expect("profile");
        let allowlist = BaseProfileAllowlist::new(alloc::vec![profile]).expect("allowlist");
        let _ = allowlist
            .admit_wire_bytes(&direct_wire, ProducerLeanVersion::LEAN_4_35_0)
            .expect("allowlist admit");

        let policy = DeltaVerifyPolicy::for_target_root("directDeltaThm");
        let report =
            verify_binary_delta_export(&checkpoint, &direct_wire, &policy).expect("CIC replay ok");
        assert!(report.delta_checked_decls() >= 1);
        let policy2 = DeltaVerifyPolicy::for_target_root("directQuotPropextThm");
        let report2 = verify_binary_delta_export(&checkpoint, &direct_wire, &policy2)
            .expect("CIC replay propext ok");
        assert!(report2.delta_checked_decls() >= 1);

        // 4. 1-bit tamper on direct NLD1 MUST fail closed
        let mut tampered = direct_wire.clone();
        let mid = tampered.len() / 2;
        tampered[mid] ^= 0x01;
        assert_eq!(
            verify_binary_delta_export(&checkpoint, &tampered, &policy)
                .unwrap_err()
                .code,
            E_DELTA_PAYLOAD_HASH_MISMATCH
        );

        let _ = std::fs::remove_dir_all(&tmp);
    }
}
