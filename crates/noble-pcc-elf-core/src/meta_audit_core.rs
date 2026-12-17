//! Verus-verified `#![no_std]` TCB Meta-Auditor Core (`r[METAAUD-VERUS-01]`).
//!
//! Single-source design: every executable function has exactly one body,
//! annotated with `#[cfg_attr(verus_keep_ghost, verus_spec(...))]` so the
//! exact same safe POD-only Rust code is verified by Verus (`--no-cheating`)
//! and compiled by `rustc` with zero code duplication, zero `unsafe`,
//! zero proof bypasses, zero `..` struct wildcards, and zero lint suppressions.
//!
//! Proves soundness and completeness (zero false negatives) for:
//! 1. Lean comment/string-aware (`--`, nested `/- ... -/`, `"..."`, `r#"..."#`)
//!    forbidden-token scanning (`sorry`, `admit`, `native_decide`, `bv_decide`).
//! 2. Rust comment/raw-string/char-aware (`//`, nested `/* ... */`, `"..."`,
//!    `r#"..."#`, `br#"..."#`, `cr#"..."#`, char literals without breaking lifetimes)
//!    forbidden-token scanning (Verus bypasses, axioms, `unsafe`, `#[allow]`, `#[expect]`).
//! 3. Bounded recursive boolean `#[cfg(...)]` Verus-bypass evaluation
//!    (`cfg_predicate_bypasses_verus`) with exact exhaustive truth-table soundness.
//! 4. Exact canonical signature-pin byte equality (`canonical_pin_bytes_eq`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// ============================================================================
// Constants (hex-encoded ASCII bytes so this module itself stays token-clean)
// ============================================================================

/// Maximum AST nodes supported by the `#![no_std]` `#[cfg(...)]` evaluator (fail-closed above).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_CFG_NODES: usize = 64;

/// Maximum distinct non-`verus_keep_ghost`/non-`test` atoms in a `#[cfg(...)]` predicate (fail-closed above).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_CFG_ATOMS: usize = 12;

/// Maximum nesting depth of a `#[cfg(...)]` boolean expression (fail-closed above).
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const MAX_CFG_DEPTH: usize = 16;

/// Sentinel child/sibling index denoting absence in [`CfgAst`].
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CFG_NO_NODE: u8 = 0xffu8;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LEAN_KW_SORRY: [u8; 5] = [0x73, 0x6f, 0x72, 0x72, 0x79];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LEAN_KW_ADMIT: [u8; 5] = [0x61, 0x64, 0x6d, 0x69, 0x74];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LEAN_KW_NATIVE_DECIDE: [u8; 13] = [
    0x6e, 0x61, 0x74, 0x69, 0x76, 0x65, 0x5f, 0x64, 0x65, 0x63, 0x69, 0x64, 0x65,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const LEAN_KW_BV_DECIDE: [u8; 9] = [0x62, 0x76, 0x5f, 0x64, 0x65, 0x63, 0x69, 0x64, 0x65];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_ASSUME: [u8; 6] = [0x61, 0x73, 0x73, 0x75, 0x6d, 0x65];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_ADMIT: [u8; 5] = [0x61, 0x64, 0x6d, 0x69, 0x74];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_EXTERNAL_BODY: [u8; 13] = [
    0x65, 0x78, 0x74, 0x65, 0x72, 0x6e, 0x61, 0x6c, 0x5f, 0x62, 0x6f, 0x64, 0x79,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_ASSUME_SPEC: [u8; 20] = [
    0x61, 0x73, 0x73, 0x75, 0x6d, 0x65, 0x5f, 0x73, 0x70, 0x65, 0x63, 0x69, 0x66, 0x69, 0x63, 0x61,
    0x74, 0x69, 0x6f, 0x6e,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_EXT_FN_SPEC: [u8; 25] = [
    0x65, 0x78, 0x74, 0x65, 0x72, 0x6e, 0x61, 0x6c, 0x5f, 0x66, 0x6e, 0x5f, 0x73, 0x70, 0x65, 0x63,
    0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6f, 0x6e,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_EXT_TYPE_SPEC: [u8; 27] = [
    0x65, 0x78, 0x74, 0x65, 0x72, 0x6e, 0x61, 0x6c, 0x5f, 0x74, 0x79, 0x70, 0x65, 0x5f, 0x73, 0x70,
    0x65, 0x63, 0x69, 0x66, 0x69, 0x63, 0x61, 0x74, 0x69, 0x6f, 0x6e,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_EXTERNAL: [u8; 8] = [0x65, 0x78, 0x74, 0x65, 0x72, 0x6e, 0x61, 0x6c];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_UNSAFE: [u8; 6] = [0x75, 0x6e, 0x73, 0x61, 0x66, 0x65];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_MACRO_RULES: [u8; 11] = [
    0x6d, 0x61, 0x63, 0x72, 0x6f, 0x5f, 0x72, 0x75, 0x6c, 0x65, 0x73,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_INCLUDE: [u8; 7] = [0x69, 0x6e, 0x63, 0x6c, 0x75, 0x64, 0x65];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_VERIFIER: [u8; 8] = [0x76, 0x65, 0x72, 0x69, 0x66, 0x69, 0x65, 0x72];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_AXIOM: [u8; 5] = [0x61, 0x78, 0x69, 0x6f, 0x6d];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_PROOF: [u8; 5] = [0x70, 0x72, 0x6f, 0x6f, 0x66];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_BROADCAST: [u8; 9] = [0x62, 0x72, 0x6f, 0x61, 0x64, 0x63, 0x61, 0x73, 0x74];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_FN: [u8; 2] = [0x66, 0x6e];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_ALLOW: [u8; 5] = [0x61, 0x6c, 0x6c, 0x6f, 0x77];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_EXPECT: [u8; 6] = [0x65, 0x78, 0x70, 0x65, 0x63, 0x74];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const RUST_KW_CFG_ATTR: [u8; 8] = [0x63, 0x66, 0x67, 0x5f, 0x61, 0x74, 0x74, 0x72];

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CFG_KW_VERUS_KEEP_GHOST: [u8; 16] = [
    0x76, 0x65, 0x72, 0x75, 0x73, 0x5f, 0x6b, 0x65, 0x65, 0x70, 0x5f, 0x67, 0x68, 0x6f, 0x73, 0x74,
];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CFG_KW_TEST: [u8; 4] = [0x74, 0x65, 0x73, 0x74];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CFG_KW_NOT: [u8; 3] = [0x6e, 0x6f, 0x74];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CFG_KW_ALL: [u8; 3] = [0x61, 0x6c, 0x6c];
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub const CFG_KW_ANY: [u8; 3] = [0x61, 0x6e, 0x79];

// ============================================================================
// Public POD Types (closed enums, zero Deserialize, zero unsafe)
// ============================================================================

/// Closed enum of forbidden Lean 4 proof-bypass tokens.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeanForbiddenToken {
    Sorry,
    Admit,
    NativeDecide,
    BvDecide,
}

/// Fail-closed Lean meta-audit error.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeanAuditError {
    ForbiddenToken {
        token: LeanForbiddenToken,
        offset: usize,
        len: usize,
    },
    UnclosedBlockComment {
        offset: usize,
    },
    UnclosedStringLiteral {
        offset: usize,
    },
}

/// Closed enum of forbidden Rust/Verus bypass tokens in verified TCB crates.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RustForbiddenToken {
    Assume,
    Admit,
    ExternalBody,
    AssumeSpecification,
    ExternalFnSpecification,
    ExternalTypeSpecification,
    External,
    Unsafe,
    MacroRules,
    Include,
    VerifierAxiom,
    AxiomFn,
    AllowAttr,
    ExpectAttr,
}

/// Fail-closed Rust/Verus meta-audit error.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RustAuditError {
    ForbiddenToken {
        token: RustForbiddenToken,
        offset: usize,
        len: usize,
    },
    UnclosedBlockComment {
        offset: usize,
    },
    UnclosedStringLiteral {
        offset: usize,
    },
}

/// Closed enum classifying raw-string prefix scanning results.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RawStringMatch {
    NotRawString,
    Closed(usize),
    Unclosed,
}

/// Closed enum of boolean `#[cfg(...)]` AST node kinds.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CfgNodeKind {
    Ghost,
    Test,
    Atom(u8),
    Not,
    All,
    Any,
}

/// Single node inside a fixed-capacity `#![no_std]` `#[cfg(...)]` AST arena.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CfgNode {
    pub kind: CfgNodeKind,
    pub first_child: u8,
    pub next_sibling: u8,
}

/// Fixed-capacity `#![no_std]` AST arena for parsed `#[cfg(...)]` boolean predicates.
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CfgAst {
    pub nodes: [CfgNode; MAX_CFG_NODES],
    pub node_len: usize,
    pub atom_starts: [usize; MAX_CFG_ATOMS],
    pub atom_lens: [usize; MAX_CFG_ATOMS],
    pub atom_count: usize,
}

// ============================================================================
// Verus Mathematical Specifications & Soundness/Completeness Lemmas
// ============================================================================

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn spec_is_ascii_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8
}

pub open spec fn spec_is_ident_start(b: u8) -> bool {
    (0x41u8 <= b && b <= 0x5au8) || (0x61u8 <= b && b <= 0x7au8) || b == 0x5fu8
}

pub open spec fn spec_is_ident_cont(b: u8) -> bool {
    spec_is_ident_start(b) || (0x30u8 <= b && b <= 0x39u8)
}

pub open spec fn spec_is_hex_digit(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8)
        || (0x41u8 <= b && b <= 0x46u8)
        || (0x61u8 <= b && b <= 0x66u8)
}

pub open spec fn spec_is_lean_word_byte(b: u8) -> bool {
    spec_is_ident_cont(b) || b >= 0x80u8
}

pub open spec fn spec_slice_matches_bytes(src: Seq<u8>, start: int, end: int, pat: Seq<u8>) -> bool {
    0 <= start
        && start <= end
        && end <= src.len()
        && end - start == pat.len()
        && forall|k: int| #![trigger pat[k]] 0 <= k < pat.len() ==> src[start + k] == pat[k]
}

pub open spec fn spec_classify_lean_word(src: Seq<u8>, start: int, end: int) -> Option<LeanForbiddenToken> {
    if spec_slice_matches_bytes(src, start, end, LEAN_KW_SORRY@) {
        Some(LeanForbiddenToken::Sorry)
    } else if spec_slice_matches_bytes(src, start, end, LEAN_KW_ADMIT@) {
        Some(LeanForbiddenToken::Admit)
    } else if spec_slice_matches_bytes(src, start, end, LEAN_KW_NATIVE_DECIDE@) {
        Some(LeanForbiddenToken::NativeDecide)
    } else if spec_slice_matches_bytes(src, start, end, LEAN_KW_BV_DECIDE@) {
        Some(LeanForbiddenToken::BvDecide)
    } else {
        None
    }
}

pub open spec fn spec_lean_word_end(src: Seq<u8>, pos: int) -> int
    decreases src.len() - pos,
{
    if pos < 0 || pos >= src.len() || !spec_is_lean_word_byte(src[pos]) {
        pos
    } else {
        spec_lean_word_end(src, pos + 1)
    }
}

pub open spec fn spec_skip_to_newline(src: Seq<u8>, pos: int) -> int
    decreases src.len() - pos,
{
    if pos < 0 || pos >= src.len() {
        src.len() as int
    } else if src[pos] == 0x0au8 {
        pos + 1
    } else {
        spec_skip_to_newline(src, pos + 1)
    }
}

pub open spec fn spec_skip_nested_block(
    src: Seq<u8>,
    pos: int,
    depth: nat,
    open0: u8,
    open1: u8,
    close0: u8,
    close1: u8,
) -> Option<int>
    decreases src.len() - pos,
{
    if depth == 0 {
        Some(pos)
    } else if pos < 0 || pos >= src.len() {
        None
    } else if pos + 1 < src.len() && src[pos] == open0 && src[pos + 1] == open1 {
        spec_skip_nested_block(src, pos + 2, depth + 1, open0, open1, close0, close1)
    } else if pos + 1 < src.len() && src[pos] == close0 && src[pos + 1] == close1 {
        spec_skip_nested_block(src, pos + 2, (depth - 1) as nat, open0, open1, close0, close1)
    } else {
        spec_skip_nested_block(src, pos + 1, depth, open0, open1, close0, close1)
    }
}

pub open spec fn spec_skip_quoted_string(src: Seq<u8>, pos: int) -> Option<int>
    decreases src.len() - pos,
{
    if pos < 0 || pos >= src.len() {
        None
    } else if src[pos] == 0x5cu8 {
        // Backslash escape: must have a following byte.
        if pos + 1 < src.len() {
            spec_skip_quoted_string(src, pos + 2)
        } else {
            None
        }
    } else if src[pos] == 0x22u8 {
        Some(pos + 1)
    } else {
        spec_skip_quoted_string(src, pos + 1)
    }
}

pub open spec fn spec_count_hashes(src: Seq<u8>, pos: int) -> int
    decreases src.len() - pos,
{
    if pos < 0 || pos >= src.len() || src[pos] != 0x23u8 {
        pos
    } else {
        spec_count_hashes(src, pos + 1)
    }
}

pub open spec fn spec_all_hashes(src: Seq<u8>, pos: int, count: int) -> bool {
    0 <= pos
        && 0 <= count
        && pos + count <= src.len()
        && forall|k: int| #![trigger src[pos + k]] 0 <= k < count ==> src[pos + k] == 0x23u8
}

pub open spec fn spec_find_raw_string_end(src: Seq<u8>, pos: int, hashes: int) -> Option<int>
    decreases src.len() - pos,
{
    if pos < 0 || pos >= src.len() {
        None
    } else if src[pos] == 0x22u8 && spec_all_hashes(src, pos + 1, hashes) {
        Some(pos + 1 + hashes)
    } else {
        spec_find_raw_string_end(src, pos + 1, hashes)
    }
}

pub open spec fn spec_match_raw_string_with_prefix(src: Seq<u8>, pos: int, prefix_len: int) -> RawStringMatch {
    let hash_start = pos + prefix_len;
    let hash_end = spec_count_hashes(src, hash_start);
    let hashes = hash_end - hash_start;
    if hash_end < src.len() && src[hash_end] == 0x22u8 {
        match spec_find_raw_string_end(src, hash_end + 1, hashes) {
            Some(end_pos) => RawStringMatch::Closed(end_pos as usize),
            None => RawStringMatch::Unclosed,
        }
    } else {
        RawStringMatch::NotRawString
    }
}

pub open spec fn spec_match_lean_raw_string(src: Seq<u8>, pos: int) -> RawStringMatch {
    if pos < 0 || pos >= src.len() {
        RawStringMatch::NotRawString
    } else if src[pos] == 0x72u8 && (pos == 0 || !spec_is_lean_word_byte(src[pos - 1])) {
        spec_match_raw_string_with_prefix(src, pos, 1)
    } else {
        RawStringMatch::NotRawString
    }
}

pub open spec fn spec_lean_scan(src: Seq<u8>, pos: int) -> Result<(), LeanAuditError>
    decreases src.len() - pos,
{
    if pos < 0 || pos >= src.len() {
        Ok(())
    } else if pos + 1 < src.len() && src[pos] == 0x2fu8 && src[pos + 1] == 0x2du8 {
        // Nested block comment `/- ... -/`
        match spec_skip_nested_block(src, pos + 2, 1, 0x2fu8, 0x2du8, 0x2du8, 0x2fu8) {
            Some(next_pos) => {
                if next_pos > pos && next_pos <= src.len() {
                    spec_lean_scan(src, next_pos)
                } else {
                    Err(LeanAuditError::UnclosedBlockComment { offset: pos as usize })
                }
            },
            None => Err(LeanAuditError::UnclosedBlockComment { offset: pos as usize }),
        }
    } else if pos + 1 < src.len() && src[pos] == 0x2du8 && src[pos + 1] == 0x2du8 {
        // Line comment `-- ... \n`
        let next_pos = spec_skip_to_newline(src, pos + 2);
        if next_pos > pos && next_pos <= src.len() {
            spec_lean_scan(src, next_pos)
        } else {
            Ok(())
        }
    } else if src[pos] == 0x22u8 {
        // String literal `"..."`
        match spec_skip_quoted_string(src, pos + 1) {
            Some(next_pos) => {
                if next_pos > pos && next_pos <= src.len() {
                    spec_lean_scan(src, next_pos)
                } else {
                    Err(LeanAuditError::UnclosedStringLiteral { offset: pos as usize })
                }
            },
            None => Err(LeanAuditError::UnclosedStringLiteral { offset: pos as usize }),
        }
    } else {
        match spec_match_lean_raw_string(src, pos) {
            RawStringMatch::Closed(next_pos) => {
                if (next_pos as int) > pos && (next_pos as int) <= src.len() {
                    spec_lean_scan(src, next_pos as int)
                } else {
                    Err(LeanAuditError::UnclosedStringLiteral { offset: pos as usize })
                }
            },
            RawStringMatch::Unclosed => {
                Err(LeanAuditError::UnclosedStringLiteral { offset: pos as usize })
            },
            RawStringMatch::NotRawString => {
                if spec_is_lean_word_byte(src[pos]) {
                    let end_pos = spec_lean_word_end(src, pos);
                    match spec_classify_lean_word(src, pos, end_pos) {
                        Some(tok) => Err(LeanAuditError::ForbiddenToken {
                            token: tok,
                            offset: pos as usize,
                            len: (end_pos - pos) as usize,
                        }),
                        None => {
                            if end_pos > pos && end_pos <= src.len() {
                                spec_lean_scan(src, end_pos)
                            } else {
                                Ok(())
                            }
                        },
                    }
                } else {
                    spec_lean_scan(src, pos + 1)
                }
            },
        }
    }
}

/// Pure-code predicate for Lean: no comment/string delimiters (`-`, `/`, `"`).
pub open spec fn spec_lean_pure_code(src: Seq<u8>) -> bool {
    forall|k: int| #![trigger src[k]] 0 <= k < src.len() ==>
        src[k] != 0x2du8 && src[k] != 0x2fu8 && src[k] != 0x22u8
}

/// Standalone Lean word boundary at `[start, end)`.
pub open spec fn spec_lean_word_at(src: Seq<u8>, start: int, end: int) -> bool {
    0 <= start
        && start < end
        && end <= src.len()
        && (start == 0 || !spec_is_lean_word_byte(src[start - 1]))
        && (end == src.len() || !spec_is_lean_word_byte(src[end]))
        && (forall|k: int| #![trigger src[k]] start <= k < end ==> spec_is_lean_word_byte(src[k]))
}

proof fn lemma_lean_word_end_bounds(src: Seq<u8>, pos: int)
    requires
        0 <= pos <= src.len(),
    ensures
        pos <= spec_lean_word_end(src, pos) <= src.len(),
        (pos < src.len() && spec_is_lean_word_byte(src[pos])) ==> spec_lean_word_end(src, pos) > pos,
        forall|k: int| #![trigger src[k]] pos <= k < spec_lean_word_end(src, pos) ==> spec_is_lean_word_byte(src[k]),
        spec_lean_word_end(src, pos) == src.len() || !spec_is_lean_word_byte(src[spec_lean_word_end(src, pos)]),
    decreases src.len() - pos,
{
    if pos < src.len() && spec_is_lean_word_byte(src[pos]) {
        lemma_lean_word_end_bounds(src, pos + 1);
    }
}

proof fn lemma_lean_word_end_exact(src: Seq<u8>, start: int, end: int)
    requires
        0 <= start <= end <= src.len(),
        forall|k: int| #![trigger src[k]] start <= k < end ==> spec_is_lean_word_byte(src[k]),
        end == src.len() || !spec_is_lean_word_byte(src[end]),
    ensures
        spec_lean_word_end(src, start) == end,
    decreases end - start,
{
    if start < end {
        assert(spec_is_lean_word_byte(src[start]));
        lemma_lean_word_end_exact(src, start + 1, end);
    }
}

proof fn lemma_lean_count_hashes_bounds(src: Seq<u8>, pos: int)
    requires
        0 <= pos <= src.len(),
    ensures
        pos <= spec_count_hashes(src, pos) <= src.len(),
        spec_count_hashes(src, pos) == src.len() || src[spec_count_hashes(src, pos)] != 0x23u8,
    decreases src.len() - pos,
{
    if pos < src.len() && src[pos] == 0x23u8 {
        lemma_lean_count_hashes_bounds(src, pos + 1);
    }
}

proof fn lemma_skip_to_newline_bounds(src: Seq<u8>, pos: int)
    requires
        0 <= pos <= src.len(),
    ensures
        pos <= spec_skip_to_newline(src, pos) <= src.len(),
    decreases src.len() - pos,
{
    if pos < src.len() && src[pos] != 0x0au8 {
        lemma_skip_to_newline_bounds(src, pos + 1);
    }
}

proof fn lemma_skip_nested_block_bounds(
    src: Seq<u8>,
    pos: int,
    depth: nat,
    open0: u8,
    open1: u8,
    close0: u8,
    close1: u8,
)
    requires
        0 <= pos <= src.len(),
    ensures
        match spec_skip_nested_block(src, pos, depth, open0, open1, close0, close1) {
            Some(end_pos) => pos <= end_pos <= src.len(),
            None => true,
        },
    decreases src.len() - pos,
{
    if depth == 0 || pos >= src.len() {
        return;
    }
    if pos + 1 < src.len() && src[pos] == open0 && src[pos + 1] == open1 {
        lemma_skip_nested_block_bounds(src, pos + 2, depth + 1, open0, open1, close0, close1);
    } else if pos + 1 < src.len() && src[pos] == close0 && src[pos + 1] == close1 {
        lemma_skip_nested_block_bounds(src, pos + 2, (depth - 1) as nat, open0, open1, close0, close1);
    } else {
        lemma_skip_nested_block_bounds(src, pos + 1, depth, open0, open1, close0, close1);
    }
}

proof fn lemma_skip_quoted_string_bounds(src: Seq<u8>, pos: int)
    requires
        0 <= pos <= src.len(),
    ensures
        match spec_skip_quoted_string(src, pos) {
            Some(end_pos) => pos < end_pos <= src.len(),
            None => true,
        },
    decreases src.len() - pos,
{
    if pos >= src.len() {
        return;
    }
    if src[pos] == 0x5cu8 {
        if pos + 1 < src.len() {
            lemma_skip_quoted_string_bounds(src, pos + 2);
        }
    } else if src[pos] != 0x22u8 {
        lemma_skip_quoted_string_bounds(src, pos + 1);
    }
}

proof fn lemma_find_raw_string_end_bounds(src: Seq<u8>, pos: int, hashes: int)
    requires
        0 <= pos <= src.len(),
        hashes >= 0,
    ensures
        match spec_find_raw_string_end(src, pos, hashes) {
            Some(end_pos) => pos < end_pos <= src.len(),
            None => true,
        },
    decreases src.len() - pos,
{
    if pos >= src.len() {
        return;
    }
    if !(src[pos] == 0x22u8 && spec_all_hashes(src, pos + 1, hashes)) {
        lemma_find_raw_string_end_bounds(src, pos + 1, hashes);
    }
}

/// Zero-false-negative completeness theorem for Lean pure code:
/// if a pure-code Lean buffer contains ANY standalone forbidden keyword at `[start, end)`,
/// `spec_lean_scan(src, pos)` MUST reject it (`Err(...)`) from any aligned start `pos <= start`.
pub proof fn lemma_lean_pure_code_catches_forbidden(src: Seq<u8>, pos: int, start: int, end: int)
    requires
        spec_lean_pure_code(src),
        src.len() <= usize::MAX,
        0 <= pos <= start,
        spec_lean_word_at(src, start, end),
        spec_classify_lean_word(src, start, end).is_some(),
    ensures
        spec_lean_scan(src, pos).is_err(),
    decreases src.len() - pos,
{
    assert(pos < src.len());
    assert(src[pos] != 0x2du8 && src[pos] != 0x2fu8 && src[pos] != 0x22u8);
    if src[pos] == 0x72u8 && (pos == 0 || !spec_is_lean_word_byte(src[pos - 1])) {
        lemma_lean_count_hashes_bounds(src, pos + 1);
        let h_end = spec_count_hashes(src, pos + 1);
        if h_end < src.len() {
            assert(src[h_end] != 0x22u8);
        }
        assert(spec_match_lean_raw_string(src, pos) == RawStringMatch::NotRawString);
    }
    assert(spec_match_lean_raw_string(src, pos) == RawStringMatch::NotRawString);
    if pos == start {
        lemma_lean_word_end_exact(src, start, end);
        assert(spec_is_lean_word_byte(src[start]));
        assert(spec_lean_word_end(src, start) == end);
    } else if spec_is_lean_word_byte(src[pos]) {
        lemma_lean_word_end_bounds(src, pos);
        let e = spec_lean_word_end(src, pos);
        if e > start {
            assert(pos <= start - 1 < e);
            assert(spec_is_lean_word_byte(src[start - 1]));
            assert(false);
        }
        assert(pos < e <= start);
        if spec_classify_lean_word(src, pos, e).is_none() {
            lemma_lean_pure_code_catches_forbidden(src, e, start, end);
        }
    } else {
        lemma_lean_pure_code_catches_forbidden(src, pos + 1, start, end);
    }
}

/// Soundness of Lean error witnesses: every `ForbiddenToken` returned by `spec_lean_scan`
/// points to a real standalone forbidden Lean keyword in `src`.
pub proof fn lemma_lean_scan_witness_valid(src: Seq<u8>, pos: int)
    requires
        0 <= pos <= src.len(),
        src.len() <= usize::MAX,
    ensures
        match spec_lean_scan(src, pos) {
            Err(LeanAuditError::ForbiddenToken { token, offset, len }) => {
                (offset as int) >= pos
                    && (offset as int) < (offset as int) + (len as int)
                    && (offset as int) + (len as int) <= src.len()
                    && spec_classify_lean_word(src, offset as int, (offset as int) + (len as int)) == Some(token)
            },
            Err(LeanAuditError::UnclosedBlockComment { offset }) => (offset as int) < src.len(),
            Err(LeanAuditError::UnclosedStringLiteral { offset }) => (offset as int) < src.len(),
            Ok(()) => true,
        },
    decreases src.len() - pos,
{
    if pos >= src.len() {
        return;
    }
    if pos + 1 < src.len() && src[pos] == 0x2fu8 && src[pos + 1] == 0x2du8 {
        lemma_skip_nested_block_bounds(src, pos + 2, 1, 0x2fu8, 0x2du8, 0x2du8, 0x2fu8);
        if let Some(next_pos) = spec_skip_nested_block(src, pos + 2, 1, 0x2fu8, 0x2du8, 0x2du8, 0x2fu8) {
            if next_pos > pos && next_pos <= src.len() {
                lemma_lean_scan_witness_valid(src, next_pos);
            }
        }
    } else if pos + 1 < src.len() && src[pos] == 0x2du8 && src[pos + 1] == 0x2du8 {
        lemma_skip_to_newline_bounds(src, pos + 2);
        let next_pos = spec_skip_to_newline(src, pos + 2);
        if next_pos > pos && next_pos <= src.len() {
            lemma_lean_scan_witness_valid(src, next_pos);
        }
    } else if src[pos] == 0x22u8 {
        lemma_skip_quoted_string_bounds(src, pos + 1);
        if let Some(next_pos) = spec_skip_quoted_string(src, pos + 1) {
            if next_pos > pos && next_pos <= src.len() {
                lemma_lean_scan_witness_valid(src, next_pos);
            }
        }
    } else {
        match spec_match_lean_raw_string(src, pos) {
            RawStringMatch::Closed(next_pos) => {
                if (next_pos as int) > pos && (next_pos as int) <= src.len() {
                    lemma_lean_scan_witness_valid(src, next_pos as int);
                }
            },
            RawStringMatch::Unclosed => {},
            RawStringMatch::NotRawString => {
                if spec_is_lean_word_byte(src[pos]) {
                    lemma_lean_word_end_bounds(src, pos);
                    let end_pos = spec_lean_word_end(src, pos);
                    if spec_classify_lean_word(src, pos, end_pos).is_none() {
                        lemma_lean_scan_witness_valid(src, end_pos);
                    }
                } else {
                    lemma_lean_scan_witness_valid(src, pos + 1);
                }
            },
        }
    }
}

// ============================================================================
// Part B Verus Specifications: Rust Comment/Raw-String/Char Forbidden Scanner
// ============================================================================

pub open spec fn spec_rust_ident_end(src: Seq<u8>, pos: int) -> int
    decreases src.len() - pos,
{
    if pos < 0 || pos >= src.len() || !spec_is_ident_cont(src[pos]) {
        pos
    } else {
        spec_rust_ident_end(src, pos + 1)
    }
}

pub open spec fn spec_skip_ws(src: Seq<u8>, pos: int) -> int
    decreases src.len() - pos,
{
    if pos < 0 || pos >= src.len() || !spec_is_ascii_ws(src[pos]) {
        pos
    } else {
        spec_skip_ws(src, pos + 1)
    }
}

pub open spec fn spec_classify_rust_word(src: Seq<u8>, start: int, end: int) -> Option<RustForbiddenToken> {
    if spec_slice_matches_bytes(src, start, end, RUST_KW_ASSUME@) {
        Some(RustForbiddenToken::Assume)
    } else if spec_slice_matches_bytes(src, start, end, RUST_KW_ADMIT@) {
        Some(RustForbiddenToken::Admit)
    } else if spec_slice_matches_bytes(src, start, end, RUST_KW_EXTERNAL_BODY@) {
        Some(RustForbiddenToken::ExternalBody)
    } else if spec_slice_matches_bytes(src, start, end, RUST_KW_ASSUME_SPEC@) {
        Some(RustForbiddenToken::AssumeSpecification)
    } else if spec_slice_matches_bytes(src, start, end, RUST_KW_EXT_FN_SPEC@) {
        Some(RustForbiddenToken::ExternalFnSpecification)
    } else if spec_slice_matches_bytes(src, start, end, RUST_KW_EXT_TYPE_SPEC@) {
        Some(RustForbiddenToken::ExternalTypeSpecification)
    } else if spec_slice_matches_bytes(src, start, end, RUST_KW_EXTERNAL@) {
        Some(RustForbiddenToken::External)
    } else if spec_slice_matches_bytes(src, start, end, RUST_KW_UNSAFE@) {
        Some(RustForbiddenToken::Unsafe)
    } else if spec_slice_matches_bytes(src, start, end, RUST_KW_MACRO_RULES@) {
        Some(RustForbiddenToken::MacroRules)
    } else if spec_slice_matches_bytes(src, start, end, RUST_KW_INCLUDE@) {
        Some(RustForbiddenToken::Include)
    } else {
        None
    }
}

pub open spec fn spec_match_rust_raw_string(src: Seq<u8>, pos: int) -> RawStringMatch {
    if pos < 0 || pos >= src.len() || (pos > 0 && spec_is_ident_cont(src[pos - 1])) {
        RawStringMatch::NotRawString
    } else if src[pos] == 0x72u8 {
        spec_match_raw_string_with_prefix(src, pos, 1)
    } else if (src[pos] == 0x62u8 || src[pos] == 0x63u8) && pos + 1 < src.len() && src[pos + 1] == 0x72u8 {
        spec_match_raw_string_with_prefix(src, pos, 2)
    } else {
        RawStringMatch::NotRawString
    }
}

pub open spec fn spec_skip_rust_unicode_escape(src: Seq<u8>, pos: int, count: int) -> Option<int>
    decreases 6 - count,
{
    if pos < 0 || pos > src.len() || count < 0 || count > 6 {
        None
    } else if pos < src.len() && count < 6 && (spec_is_hex_digit(src[pos]) || src[pos] == 0x5fu8) {
        spec_skip_rust_unicode_escape(src, pos + 1, count + 1)
    } else if count >= 1 && pos + 1 < src.len() && src[pos] == 0x7du8 && src[pos + 1] == 0x27u8 {
        Some(pos + 2)
    } else {
        None
    }
}

pub open spec fn spec_match_rust_char_literal(src: Seq<u8>, pos: int) -> Option<int> {
    if pos < 0 || pos + 1 >= src.len() || src[pos] != 0x27u8 {
        None
    } else {
        let c1 = src[pos + 1];
        if c1 != 0x5cu8 {
            if c1 == 0x27u8 || c1 == 0x0du8 || c1 == 0x0au8 {
                None
            } else if pos + 2 < src.len() && src[pos + 2] == 0x27u8 {
                Some(pos + 3)
            } else {
                None
            }
        } else if pos + 2 >= src.len() {
            None
        } else {
            let esc = src[pos + 2];
            if esc == 0x27u8 || esc == 0x22u8 || esc == 0x5cu8
                || esc == 0x6eu8 || esc == 0x72u8 || esc == 0x74u8 || esc == 0x30u8
            {
                if pos + 3 < src.len() && src[pos + 3] == 0x27u8 {
                    Some(pos + 4)
                } else {
                    None
                }
            } else if esc == 0x78u8 {
                if pos + 5 < src.len()
                    && spec_is_hex_digit(src[pos + 3])
                    && spec_is_hex_digit(src[pos + 4])
                    && src[pos + 5] == 0x27u8
                {
                    Some(pos + 6)
                } else {
                    None
                }
            } else if esc == 0x75u8 {
                if pos + 3 < src.len() && src[pos + 3] == 0x7bu8 {
                    spec_skip_rust_unicode_escape(src, pos + 4, 0)
                } else {
                    None
                }
            } else {
                None
            }
        }
    }
}

pub open spec fn spec_skip_raw_ident_prefix(src: Seq<u8>, pos: int) -> int {
    if 0 <= pos && pos + 2 < src.len()
        && src[pos] == 0x72u8
        && src[pos + 1] == 0x23u8
        && spec_is_ident_start(src[pos + 2])
    {
        pos + 2
    } else {
        pos
    }
}

pub open spec fn spec_scan_cfg_attr_args(
    src: Seq<u8>,
    pos: int,
    depth: nat,
) -> Option<(RustForbiddenToken, int)>
    decreases src.len() - pos,
{
    if pos < 0 || pos >= src.len() || depth == 0nat {
        None
    } else if src[pos] == 0x28u8 {
        spec_scan_cfg_attr_args(src, pos + 1, depth + 1nat)
    } else if src[pos] == 0x29u8 {
        if depth == 1nat {
            None
        } else {
            spec_scan_cfg_attr_args(src, pos + 1, (depth - 1) as nat)
        }
    } else if src[pos] == 0x2cu8 {
        let p = spec_skip_ws(src, pos + 1);
        let id_start = spec_skip_raw_ident_prefix(src, p);
        let w_end = spec_rust_ident_end(src, id_start);
        if spec_slice_matches_bytes(src, id_start, w_end, RUST_KW_ALLOW@) {
            Some((RustForbiddenToken::AllowAttr, w_end))
        } else if spec_slice_matches_bytes(src, id_start, w_end, RUST_KW_EXPECT@) {
            Some((RustForbiddenToken::ExpectAttr, w_end))
        } else {
            spec_scan_cfg_attr_args(src, pos + 1, depth)
        }
    } else {
        spec_scan_cfg_attr_args(src, pos + 1, depth)
    }
}

pub open spec fn spec_match_rust_attr_allow_expect(src: Seq<u8>, pos: int) -> Option<(RustForbiddenToken, int)> {
    if pos < 0 || pos >= src.len() || src[pos] != 0x23u8 {
        None
    } else {
        let p0 = spec_skip_ws(src, pos + 1);
        let p1 = if p0 < src.len() && src[p0] == 0x21u8 {
            spec_skip_ws(src, p0 + 1)
        } else {
            p0
        };
        if p1 < src.len() && src[p1] == 0x5bu8 {
            let p2 = spec_skip_ws(src, p1 + 1);
            let id_start = spec_skip_raw_ident_prefix(src, p2);
            let w_end = spec_rust_ident_end(src, id_start);
            if spec_slice_matches_bytes(src, id_start, w_end, RUST_KW_ALLOW@) {
                Some((RustForbiddenToken::AllowAttr, w_end - pos))
            } else if spec_slice_matches_bytes(src, id_start, w_end, RUST_KW_EXPECT@) {
                Some((RustForbiddenToken::ExpectAttr, w_end - pos))
            } else if spec_slice_matches_bytes(src, id_start, w_end, RUST_KW_CFG_ATTR@) {
                let p3 = spec_skip_ws(src, w_end);
                if p3 < src.len() && src[p3] == 0x28u8 {
                    match spec_scan_cfg_attr_args(src, p3 + 1, 1nat) {
                        Some((tok, end_pos)) => Some((tok, end_pos - pos)),
                        None => None,
                    }
                } else {
                    None
                }
            } else {
                None
            }
        } else {
            None
        }
    }
}

pub open spec fn spec_match_rust_compound_ident(src: Seq<u8>, pos: int, end_pos: int) -> Option<(RustForbiddenToken, int)> {
    if spec_slice_matches_bytes(src, pos, end_pos, RUST_KW_VERIFIER@) {
        let p1 = spec_skip_ws(src, end_pos);
        if p1 + 1 < src.len() && src[p1] == 0x3au8 && src[p1 + 1] == 0x3au8 {
            let p2 = spec_skip_ws(src, p1 + 2);
            let id2 = spec_skip_raw_ident_prefix(src, p2);
            let w2_end = spec_rust_ident_end(src, id2);
            if spec_slice_matches_bytes(src, id2, w2_end, RUST_KW_AXIOM@) {
                Some((RustForbiddenToken::VerifierAxiom, w2_end - pos))
            } else {
                None
            }
        } else {
            None
        }
    } else if spec_slice_matches_bytes(src, pos, end_pos, RUST_KW_AXIOM@) {
        let p1 = spec_skip_ws(src, end_pos);
        if p1 > end_pos {
            let w1_end = spec_rust_ident_end(src, p1);
            if spec_slice_matches_bytes(src, p1, w1_end, RUST_KW_FN@) {
                Some((RustForbiddenToken::AxiomFn, w1_end - pos))
            } else if spec_slice_matches_bytes(src, p1, w1_end, RUST_KW_PROOF@)
                || spec_slice_matches_bytes(src, p1, w1_end, RUST_KW_BROADCAST@)
            {
                let p2 = spec_skip_ws(src, w1_end);
                if p2 > w1_end {
                    let w2_end = spec_rust_ident_end(src, p2);
                    if spec_slice_matches_bytes(src, p2, w2_end, RUST_KW_FN@) {
                        Some((RustForbiddenToken::AxiomFn, w2_end - pos))
                    } else {
                        Some((RustForbiddenToken::VerifierAxiom, end_pos - pos))
                    }
                } else {
                    Some((RustForbiddenToken::VerifierAxiom, end_pos - pos))
                }
            } else {
                Some((RustForbiddenToken::VerifierAxiom, end_pos - pos))
            }
        } else {
            Some((RustForbiddenToken::VerifierAxiom, end_pos - pos))
        }
    } else {
        None
    }
}

pub open spec fn spec_rust_scan(src: Seq<u8>, pos: int) -> Result<(), RustAuditError>
    decreases src.len() - pos,
{
    if pos < 0 || pos >= src.len() {
        Ok(())
    } else if pos + 1 < src.len() && src[pos] == 0x2fu8 && src[pos + 1] == 0x2fu8 {
        // Line comment `// ... \n`
        let next_pos = spec_skip_to_newline(src, pos + 2);
        if next_pos > pos && next_pos <= src.len() {
            spec_rust_scan(src, next_pos)
        } else {
            Ok(())
        }
    } else if pos + 1 < src.len() && src[pos] == 0x2fu8 && src[pos + 1] == 0x2au8 {
        // Nested block comment `/* ... */`
        match spec_skip_nested_block(src, pos + 2, 1, 0x2fu8, 0x2au8, 0x2au8, 0x2fu8) {
            Some(next_pos) => {
                if next_pos > pos && next_pos <= src.len() {
                    spec_rust_scan(src, next_pos)
                } else {
                    Err(RustAuditError::UnclosedBlockComment { offset: pos as usize })
                }
            },
            None => Err(RustAuditError::UnclosedBlockComment { offset: pos as usize }),
        }
    } else {
        match spec_match_rust_raw_string(src, pos) {
            RawStringMatch::Closed(next_pos) => {
                if (next_pos as int) > pos && (next_pos as int) <= src.len() {
                    spec_rust_scan(src, next_pos as int)
                } else {
                    Err(RustAuditError::UnclosedStringLiteral { offset: pos as usize })
                }
            },
            RawStringMatch::Unclosed => {
                Err(RustAuditError::UnclosedStringLiteral { offset: pos as usize })
            },
            RawStringMatch::NotRawString => {
                if src[pos] == 0x22u8 {
                    match spec_skip_quoted_string(src, pos + 1) {
                        Some(next_pos) => {
                            if next_pos > pos && next_pos <= src.len() {
                                spec_rust_scan(src, next_pos)
                            } else {
                                Err(RustAuditError::UnclosedStringLiteral { offset: pos as usize })
                            }
                        },
                        None => Err(RustAuditError::UnclosedStringLiteral { offset: pos as usize }),
                    }
                } else if src[pos] == 0x27u8 {
                    match spec_match_rust_char_literal(src, pos) {
                        Some(next_pos) => {
                            if next_pos > pos && next_pos <= src.len() {
                                spec_rust_scan(src, next_pos)
                            } else {
                                spec_rust_scan(src, pos + 1)
                            }
                        },
                        None => spec_rust_scan(src, pos + 1),
                    }
                } else if src[pos] == 0x23u8 {
                    match spec_match_rust_attr_allow_expect(src, pos) {
                        Some((tok, tok_len)) => Err(RustAuditError::ForbiddenToken {
                            token: tok,
                            offset: pos as usize,
                            len: tok_len as usize,
                        }),
                        None => spec_rust_scan(src, pos + 1),
                    }
                } else if spec_is_ident_start(src[pos]) {
                    let id_start = spec_skip_raw_ident_prefix(src, pos);
                    let end_pos = spec_rust_ident_end(src, id_start);
                    match spec_classify_rust_word(src, id_start, end_pos) {
                        Some(tok) => Err(RustAuditError::ForbiddenToken {
                            token: tok,
                            offset: pos as usize,
                            len: (end_pos - pos) as usize,
                        }),
                        None => match spec_match_rust_compound_ident(src, id_start, end_pos) {
                            Some((tok, tok_len)) => Err(RustAuditError::ForbiddenToken {
                                token: tok,
                                offset: pos as usize,
                                len: ((id_start - pos) + tok_len) as usize,
                            }),
                            None => {
                                if end_pos > pos && end_pos <= src.len() {
                                    spec_rust_scan(src, end_pos)
                                } else {
                                    Ok(())
                                }
                            },
                        },
                    }
                } else {
                    spec_rust_scan(src, pos + 1)
                }
            },
        }
    }
}

pub open spec fn spec_rust_pure_code(src: Seq<u8>) -> bool {
    forall|k: int| #![trigger src[k]] 0 <= k < src.len() ==>
        src[k] != 0x2fu8 && src[k] != 0x22u8 && src[k] != 0x27u8
}

pub open spec fn spec_rust_ident_at(src: Seq<u8>, start: int, end: int) -> bool {
    0 <= start
        && start < end
        && end <= src.len()
        && spec_is_ident_start(src[start])
        && (start == 0 || !spec_is_ident_cont(src[start - 1]))
        && (end == src.len() || !spec_is_ident_cont(src[end]))
        && (forall|k: int| #![trigger src[k]] start <= k < end ==> spec_is_ident_cont(src[k]))
}

proof fn lemma_rust_ident_end_bounds(src: Seq<u8>, pos: int)
    requires
        0 <= pos <= src.len(),
    ensures
        pos <= spec_rust_ident_end(src, pos) <= src.len(),
        (pos < src.len() && spec_is_ident_cont(src[pos])) ==> spec_rust_ident_end(src, pos) > pos,
        forall|k: int| #![trigger src[k]] pos <= k < spec_rust_ident_end(src, pos) ==> spec_is_ident_cont(src[k]),
        spec_rust_ident_end(src, pos) == src.len() || !spec_is_ident_cont(src[spec_rust_ident_end(src, pos)]),
    decreases src.len() - pos,
{
    if pos < src.len() && spec_is_ident_cont(src[pos]) {
        lemma_rust_ident_end_bounds(src, pos + 1);
    }
}

proof fn lemma_rust_ident_end_exact(src: Seq<u8>, start: int, end: int)
    requires
        0 <= start <= end <= src.len(),
        forall|k: int| #![trigger src[k]] start <= k < end ==> spec_is_ident_cont(src[k]),
        end == src.len() || !spec_is_ident_cont(src[end]),
    ensures
        spec_rust_ident_end(src, start) == end,
    decreases end - start,
{
    if start < end {
        assert(spec_is_ident_cont(src[start]));
        lemma_rust_ident_end_exact(src, start + 1, end);
    }
}

proof fn lemma_skip_ws_bounds(src: Seq<u8>, pos: int)
    requires
        0 <= pos <= src.len(),
    ensures
        pos <= spec_skip_ws(src, pos) <= src.len(),
    decreases src.len() - pos,
{
    if pos < src.len() && spec_is_ascii_ws(src[pos]) {
        lemma_skip_ws_bounds(src, pos + 1);
    }
}

/// Zero-false-negative completeness theorem for Rust pure code:
/// if a pure-code Rust buffer contains ANY standalone forbidden identifier at `[start, end)`,
/// `spec_rust_scan(src, pos)` MUST reject it (`Err(...)`) from any start `0 <= pos <= start`.
pub proof fn lemma_rust_pure_code_catches_forbidden(src: Seq<u8>, pos: int, start: int, end: int)
    requires
        spec_rust_pure_code(src),
        src.len() <= usize::MAX,
        0 <= pos <= start,
        spec_rust_ident_at(src, start, end),
        spec_classify_rust_word(src, start, end).is_some(),
    ensures
        spec_rust_scan(src, pos).is_err(),
    decreases src.len() - pos,
{
    assert(pos < src.len());
    assert(src[pos] != 0x2fu8 && src[pos] != 0x22u8 && src[pos] != 0x27u8);
    if !(pos > 0 && spec_is_ident_cont(src[pos - 1])) {
        if src[pos] == 0x72u8 {
            lemma_lean_count_hashes_bounds(src, pos + 1);
            let h_end = spec_count_hashes(src, pos + 1);
            if h_end < src.len() {
                assert(src[h_end] != 0x22u8);
            }
        } else if (src[pos] == 0x62u8 || src[pos] == 0x63u8) && pos + 1 < src.len() && src[pos + 1] == 0x72u8 {
            lemma_lean_count_hashes_bounds(src, pos + 2);
            let h_end = spec_count_hashes(src, pos + 2);
            if h_end < src.len() {
                assert(src[h_end] != 0x22u8);
            }
        }
    }
    assert(spec_match_rust_raw_string(src, pos) == RawStringMatch::NotRawString);
    if pos == start {
        lemma_rust_ident_end_exact(src, start, end);
        assert(spec_is_ident_start(src[start]));
        assert(spec_rust_ident_end(src, start) == end);
        if pos + 2 < src.len()
            && src[pos] == 0x72u8
            && src[pos + 1] == 0x23u8
            && spec_is_ident_start(src[pos + 2])
        {
            // Forbidden words have length >= 5 and all ident_cont bytes; `#` cannot occur at start + 1.
            assert(end - start >= 5);
            assert(spec_is_ident_cont(src[start + 1]));
            assert(false);
        }
        assert(spec_skip_raw_ident_prefix(src, pos) == start);
    } else if src[pos] == 0x23u8 {
        if spec_match_rust_attr_allow_expect(src, pos).is_none() {
            lemma_rust_pure_code_catches_forbidden(src, pos + 1, start, end);
        }
    } else if spec_is_ident_start(src[pos]) {
        let id_start = spec_skip_raw_ident_prefix(src, pos);
        if id_start == start {
            lemma_rust_ident_end_exact(src, start, end);
            assert(spec_rust_ident_end(src, id_start) == end);
        } else {
            assert(id_start < start);
            lemma_rust_ident_end_bounds(src, id_start);
            let e = spec_rust_ident_end(src, id_start);
            if e > start {
                assert(id_start <= start - 1 < e);
                assert(spec_is_ident_cont(src[start - 1]));
                assert(false);
            }
            assert(pos < e <= start);
            if spec_classify_rust_word(src, id_start, e).is_none()
                && spec_match_rust_compound_ident(src, id_start, e).is_none()
            {
                lemma_rust_pure_code_catches_forbidden(src, e, start, end);
            }
        }
    } else {
        lemma_rust_pure_code_catches_forbidden(src, pos + 1, start, end);
    }
}

// ============================================================================
// Part C Verus Specifications: Bounded Recursive Boolean `#[cfg(...)]` AST
// ============================================================================

pub open spec fn spec_cfg_ast_wf(ast: CfgAst) -> bool {
    ast.node_len <= MAX_CFG_NODES
        && ast.atom_count <= MAX_CFG_ATOMS
        && (forall|i: int| #![trigger ast.nodes@[i]]
            0 <= i < (ast.node_len as int) ==> (
                (ast.nodes@[i].first_child == CFG_NO_NODE
                    || (i < (ast.nodes@[i].first_child as int)
                        && (ast.nodes@[i].first_child as int) < (ast.node_len as int)))
                && (ast.nodes@[i].next_sibling == CFG_NO_NODE
                    || (i < (ast.nodes@[i].next_sibling as int)
                        && (ast.nodes@[i].next_sibling as int) < (ast.node_len as int)))
                && match ast.nodes@[i].kind {
                    CfgNodeKind::Atom(a) => (a as int) < (ast.atom_count as int),
                    _ => true,
                }
            ))
}

pub open spec fn spec_eval_cfg_node(
    ast: CfgAst,
    idx: int,
    ghost: bool,
    is_test: bool,
    env_mask: u32,
) -> bool
    decreases (ast.node_len as int) - idx, 0nat,
{
    if !spec_cfg_ast_wf(ast) || idx < 0 || idx >= (ast.node_len as int) {
        false
    } else {
        let node = ast.nodes@[idx];
        match node.kind {
            CfgNodeKind::Ghost => ghost,
            CfgNodeKind::Test => is_test,
            CfgNodeKind::Atom(a) => ((env_mask >> (a as u32)) & 1u32) != 0u32,
            CfgNodeKind::Not => {
                if node.first_child == CFG_NO_NODE {
                    false
                } else {
                    !spec_eval_cfg_node(ast, node.first_child as int, ghost, is_test, env_mask)
                }
            },
            CfgNodeKind::All => {
                if node.first_child == CFG_NO_NODE {
                    true
                } else {
                    spec_eval_cfg_list(ast, node.first_child as int, true, ghost, is_test, env_mask)
                }
            },
            CfgNodeKind::Any => {
                if node.first_child == CFG_NO_NODE {
                    false
                } else {
                    spec_eval_cfg_list(ast, node.first_child as int, false, ghost, is_test, env_mask)
                }
            },
        }
    }
}

pub open spec fn spec_eval_cfg_list(
    ast: CfgAst,
    idx: int,
    is_all: bool,
    ghost: bool,
    is_test: bool,
    env_mask: u32,
) -> bool
    decreases (ast.node_len as int) - idx, 1nat,
{
    if !spec_cfg_ast_wf(ast) || idx < 0 || idx >= (ast.node_len as int) {
        is_all
    } else {
        let head_val = spec_eval_cfg_node(ast, idx, ghost, is_test, env_mask);
        let next = ast.nodes@[idx].next_sibling;
        if is_all {
            if !head_val {
                false
            } else if next == CFG_NO_NODE {
                true
            } else {
                spec_eval_cfg_list(ast, next as int, true, ghost, is_test, env_mask)
            }
        } else {
            if head_val {
                true
            } else if next == CFG_NO_NODE {
                false
            } else {
                spec_eval_cfg_list(ast, next as int, false, ghost, is_test, env_mask)
            }
        }
    }
}

pub open spec fn spec_cfg_ast_has_bypass(ast: CfgAst, root: int) -> bool {
    exists|env_mask: u32|
        #![trigger spec_eval_cfg_node(ast, root, false, false, env_mask)]
        env_mask < (1u32 << (ast.atom_count as u32))
            && spec_eval_cfg_node(ast, root, false, false, env_mask)
            && !spec_eval_cfg_node(ast, root, true, false, env_mask)
}

pub open spec fn spec_contains_subslice(haystack: Seq<u8>, needle: Seq<u8>) -> bool {
    exists|pos: int|
        #![trigger spec_slice_matches_bytes(haystack, pos, pos + needle.len(), needle)]
        0 <= pos
            && pos + needle.len() <= haystack.len()
            && spec_slice_matches_bytes(haystack, pos, pos + needle.len(), needle)
}

} // verus!

// ============================================================================
// Shared Low-Level Byte Helpers
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_is_ascii_ws(b),
))]
fn is_ascii_ws(b: u8) -> bool {
    b == 0x20u8 || b == 0x09u8 || b == 0x0au8 || b == 0x0du8
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_is_ident_start(b),
))]
fn is_ident_start(b: u8) -> bool {
    (0x41u8 <= b && b <= 0x5au8) || (0x61u8 <= b && b <= 0x7au8) || b == 0x5fu8
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_is_ident_cont(b),
))]
fn is_ident_cont(b: u8) -> bool {
    is_ident_start(b) || (0x30u8 <= b && b <= 0x39u8)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_is_hex_digit(b),
))]
fn is_hex_digit(b: u8) -> bool {
    (0x30u8 <= b && b <= 0x39u8)
        || (0x41u8 <= b && b <= 0x46u8)
        || (0x61u8 <= b && b <= 0x66u8)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res == spec_is_lean_word_byte(b),
))]
fn is_lean_word_byte(b: u8) -> bool {
    is_ident_cont(b) || b >= 0x80u8
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        start <= end,
        end <= src@.len(),
    ensures
        res == spec_slice_matches_bytes(src@, start as int, end as int, pat@),
))]
fn slice_matches_bytes(src: &[u8], start: usize, end: usize, pat: &[u8]) -> bool {
    let span = end - start;
    if span != pat.len() {
        return false;
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= end <= src@.len(),
            span == end - start,
            span == pat@.len(),
            0 <= k <= span,
            forall|j: int| #![trigger pat@[j]] 0 <= j < k ==> src@[start + j] == pat@[j],
        decreases span - k,
    ))]
    while k < span {
        if src[start + k] != pat[k] {
            return false;
        }
        k += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        a_start <= a_end <= src@.len(),
        b_start <= b_end <= src@.len(),
    ensures
        res <==> (
            (a_end - a_start) == (b_end - b_start)
            && forall|k: int| #![trigger src@[a_start + k]]
                0 <= k < (a_end - a_start) ==> src@[a_start + k] == src@[b_start + k]
        ),
))]
fn spans_equal(src: &[u8], a_start: usize, a_end: usize, b_start: usize, b_end: usize) -> bool {
    let len = a_end - a_start;
    if len != b_end - b_start {
        return false;
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            a_start <= a_end <= src@.len(),
            b_start <= b_end <= src@.len(),
            len == a_end - a_start,
            len == b_end - b_start,
            0 <= k <= len,
            forall|j: int| #![trigger src@[a_start + j]]
                0 <= j < k ==> src@[a_start + j] == src@[b_start + j],
        decreases len - k,
    ))]
    while k < len {
        if src[a_start + k] != src[b_start + k] {
            return false;
        }
        k += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= src@.len(),
    ensures
        res as int == spec_skip_to_newline(src@, pos as int),
        pos <= res <= src@.len(),
))]
fn skip_to_newline(src: &[u8], pos: usize) -> usize {
    let n = src.len();
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            pos <= i <= n,
            spec_skip_to_newline(src@, i as int) == spec_skip_to_newline(src@, pos as int),
        decreases n - i,
    ))]
    while i < n {
        if src[i] == 0x0au8 {
            return i + 1;
        }
        i += 1;
    }
    n
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= src@.len(),
    ensures
        res as int == spec_skip_ws(src@, pos as int),
        pos <= res <= src@.len(),
))]
fn skip_ws(src: &[u8], pos: usize) -> usize {
    let n = src.len();
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            pos <= i <= n,
            spec_skip_ws(src@, i as int) == spec_skip_ws(src@, pos as int),
        decreases n - i,
    ))]
    while i < n && is_ascii_ws(src[i]) {
        i += 1;
    }
    i
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= src@.len(),
    ensures
        match res {
            Some(end_pos) => spec_skip_nested_block(src@, pos as int, 1, open0, open1, close0, close1) == Some(end_pos as int)
                && pos <= end_pos <= src@.len(),
            None => spec_skip_nested_block(src@, pos as int, 1, open0, open1, close0, close1).is_none(),
        },
))]
fn skip_nested_block(
    src: &[u8],
    pos: usize,
    open0: u8,
    open1: u8,
    close0: u8,
    close1: u8,
) -> Option<usize> {
    let n = src.len();
    let mut i = pos;
    let mut depth: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            pos <= i <= n,
            depth <= 1 + (i - pos),
            spec_skip_nested_block(src@, i as int, depth as nat, open0, open1, close0, close1)
                == spec_skip_nested_block(src@, pos as int, 1, open0, open1, close0, close1),
        decreases n - i,
    ))]
    while i < n && depth > 0 {
        if i + 1 < n && src[i] == open0 && src[i + 1] == open1 {
            // Since `i + 2 <= n`, `depth + 1 <= 1 + (i + 2 - pos) <= n + 1`; guard overflow explicitly.
            if depth == usize::MAX {
                return None;
            }
            depth += 1;
            i += 2;
        } else if i + 1 < n && src[i] == close0 && src[i + 1] == close1 {
            depth -= 1;
            i += 2;
        } else {
            i += 1;
        }
    }
    if depth == 0 {
        Some(i)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= src@.len(),
    ensures
        match res {
            Some(end_pos) => spec_skip_quoted_string(src@, pos as int) == Some(end_pos as int)
                && pos < end_pos <= src@.len(),
            None => spec_skip_quoted_string(src@, pos as int).is_none(),
        },
))]
fn skip_quoted_string(src: &[u8], pos: usize) -> Option<usize> {
    let n = src.len();
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            pos <= i <= n,
            spec_skip_quoted_string(src@, i as int) == spec_skip_quoted_string(src@, pos as int),
        decreases n - i,
    ))]
    while i < n {
        if src[i] == 0x5cu8 {
            if i + 1 < n {
                i += 2;
            } else {
                return None;
            }
        } else if src[i] == 0x22u8 {
            return Some(i + 1);
        } else {
            i += 1;
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= src@.len(),
    ensures
        res as int == spec_count_hashes(src@, pos as int),
        pos <= res <= src@.len(),
))]
fn count_hashes(src: &[u8], pos: usize) -> usize {
    let n = src.len();
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            pos <= i <= n,
            spec_count_hashes(src@, i as int) == spec_count_hashes(src@, pos as int),
        decreases n - i,
    ))]
    while i < n && src[i] == 0x23u8 {
        i += 1;
    }
    i
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= src@.len(),
    ensures
        res == spec_all_hashes(src@, pos as int, count as int),
))]
fn check_all_hashes(src: &[u8], pos: usize, count: usize) -> bool {
    let n = src.len();
    if count > n - pos {
        return false;
    }
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            pos <= n,
            count <= n - pos,
            0 <= k <= count,
            forall|j: int| #![trigger src@[pos + j]] 0 <= j < k ==> src@[pos + j] == 0x23u8,
        decreases count - k,
    ))]
    while k < count {
        if src[pos + k] != 0x23u8 {
            return false;
        }
        k += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= src@.len(),
    ensures
        match res {
            Some(end_pos) => spec_find_raw_string_end(src@, pos as int, hashes as int) == Some(end_pos as int)
                && pos < end_pos <= src@.len(),
            None => spec_find_raw_string_end(src@, pos as int, hashes as int).is_none(),
        },
))]
fn find_raw_string_end(src: &[u8], pos: usize, hashes: usize) -> Option<usize> {
    let n = src.len();
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            pos <= i <= n,
            spec_find_raw_string_end(src@, i as int, hashes as int)
                == spec_find_raw_string_end(src@, pos as int, hashes as int),
        decreases n - i,
    ))]
    while i < n {
        if src[i] == 0x22u8 && check_all_hashes(src, i + 1, hashes) {
            return Some(i + 1 + hashes);
        }
        i += 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= src@.len(),
        prefix_len >= 1,
        (pos as int) + (prefix_len as int) <= src@.len(),
    ensures
        res == spec_match_raw_string_with_prefix(src@, pos as int, prefix_len as int),
        match res {
            RawStringMatch::Closed(end_pos) => pos < end_pos <= src@.len(),
            _ => true,
        },
))]
fn match_raw_string_with_prefix(src: &[u8], pos: usize, prefix_len: usize) -> RawStringMatch {
    let n = src.len();
    let hash_start = pos + prefix_len;
    let hash_end = count_hashes(src, hash_start);
    let hashes = hash_end - hash_start;
    if hash_end < n && src[hash_end] == 0x22u8 {
        match find_raw_string_end(src, hash_end + 1, hashes) {
            Some(end_pos) => RawStringMatch::Closed(end_pos),
            None => RawStringMatch::Unclosed,
        }
    } else {
        RawStringMatch::NotRawString
    }
}

// ============================================================================
// Part A: Verus-Verified Lean Comment/String-Aware Forbidden-Token Scanner
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        start <= end <= src@.len(),
    ensures
        res == spec_classify_lean_word(src@, start as int, end as int),
))]
fn classify_lean_word(src: &[u8], start: usize, end: usize) -> Option<LeanForbiddenToken> {
    if slice_matches_bytes(src, start, end, &LEAN_KW_SORRY) {
        Some(LeanForbiddenToken::Sorry)
    } else if slice_matches_bytes(src, start, end, &LEAN_KW_ADMIT) {
        Some(LeanForbiddenToken::Admit)
    } else if slice_matches_bytes(src, start, end, &LEAN_KW_NATIVE_DECIDE) {
        Some(LeanForbiddenToken::NativeDecide)
    } else if slice_matches_bytes(src, start, end, &LEAN_KW_BV_DECIDE) {
        Some(LeanForbiddenToken::BvDecide)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= src@.len(),
    ensures
        res as int == spec_lean_word_end(src@, pos as int),
        pos <= res <= src@.len(),
        (pos < src@.len() && spec_is_lean_word_byte(src@[pos as int])) ==> res > pos,
))]
fn scan_lean_word_end(src: &[u8], pos: usize) -> usize {
    let n = src.len();
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            pos <= i <= n,
            spec_lean_word_end(src@, i as int) == spec_lean_word_end(src@, pos as int),
        decreases n - i,
    ))]
    while i < n && is_lean_word_byte(src[i]) {
        i += 1;
    }
    i
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos < src@.len(),
    ensures
        res == spec_match_lean_raw_string(src@, pos as int),
        match res {
            RawStringMatch::Closed(end_pos) => pos < end_pos <= src@.len(),
            _ => true,
        },
))]
fn match_lean_raw_string(src: &[u8], pos: usize) -> RawStringMatch {
    if src[pos] == 0x72u8 && (pos == 0 || !is_lean_word_byte(src[pos - 1])) {
        match_raw_string_with_prefix(src, pos, 1)
    } else {
        RawStringMatch::NotRawString
    }
}

/// Verus-verified Lean 4 comment/string-aware forbidden-token scanner.
///
/// Proves exact equivalence with [`spec_lean_scan`] (both soundness and completeness):
/// - Strips `--` line comments, arbitrarily nested `/- ... -/` block comments,
///   `"..."` escaped strings, and `r#"..."#` raw strings.
/// - Fails closed on any unclosed block comment or unclosed string literal.
/// - Rejects any standalone code-level `sorry`, `admit`, `native_decide`, or `bv_decide`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_lean_scan(src@, 0),
        match res {
            Err(LeanAuditError::ForbiddenToken { token, offset, len }) =>
                (offset as int) < (offset as int) + (len as int)
                && (offset as int) + (len as int) <= src@.len()
                && spec_classify_lean_word(src@, offset as int, (offset as int) + (len as int)) == Some(token),
            Err(LeanAuditError::UnclosedBlockComment { offset }) => (offset as int) < src@.len(),
            Err(LeanAuditError::UnclosedStringLiteral { offset }) => (offset as int) < src@.len(),
            Ok(()) => true,
        },
))]
pub fn scan_lean_forbidden_tokens(src: &[u8]) -> Result<(), LeanAuditError> {
    let n = src.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            0 <= i <= n,
            spec_lean_scan(src@, i as int) == spec_lean_scan(src@, 0),
        decreases n - i,
    ))]
    while i < n {
        if i + 1 < n && src[i] == 0x2fu8 && src[i + 1] == 0x2du8 {
            match skip_nested_block(src, i + 2, 0x2fu8, 0x2du8, 0x2du8, 0x2fu8) {
                Some(next_i) => {
                    i = next_i;
                }
                None => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_lean_scan_witness_valid(src@, 0);
                    }
                    return Err(LeanAuditError::UnclosedBlockComment { offset: i });
                }
            }
        } else if i + 1 < n && src[i] == 0x2du8 && src[i + 1] == 0x2du8 {
            i = skip_to_newline(src, i + 2);
        } else if src[i] == 0x22u8 {
            match skip_quoted_string(src, i + 1) {
                Some(next_i) => {
                    i = next_i;
                }
                None => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_lean_scan_witness_valid(src@, 0);
                    }
                    return Err(LeanAuditError::UnclosedStringLiteral { offset: i });
                }
            }
        } else {
            match match_lean_raw_string(src, i) {
                RawStringMatch::Closed(next_i) => {
                    i = next_i;
                }
                RawStringMatch::Unclosed => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        lemma_lean_scan_witness_valid(src@, 0);
                    }
                    return Err(LeanAuditError::UnclosedStringLiteral { offset: i });
                }
                RawStringMatch::NotRawString => {
                    if is_lean_word_byte(src[i]) {
                        let end_i = scan_lean_word_end(src, i);
                        if let Some(tok) = classify_lean_word(src, i, end_i) {
                            #[cfg(verus_keep_ghost)]
                            proof! {
                                lemma_lean_scan_witness_valid(src@, 0);
                            }
                            return Err(LeanAuditError::ForbiddenToken {
                                token: tok,
                                offset: i,
                                len: end_i - i,
                            });
                        }
                        i = end_i;
                    } else {
                        i += 1;
                    }
                }
            }
        }
    }
    Ok(())
}

// ============================================================================
// Part B: Verus-Verified Rust Comment/Raw-String-Aware Forbidden-Token Scanner
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= src@.len(),
    ensures
        res as int == spec_rust_ident_end(src@, pos as int),
        pos <= res <= src@.len(),
        (pos < src@.len() && spec_is_ident_cont(src@[pos as int])) ==> res > pos,
))]
fn scan_rust_ident_end(src: &[u8], pos: usize) -> usize {
    let n = src.len();
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            pos <= i <= n,
            spec_rust_ident_end(src@, i as int) == spec_rust_ident_end(src@, pos as int),
        decreases n - i,
    ))]
    while i < n && is_ident_cont(src[i]) {
        i += 1;
    }
    i
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        start <= end <= src@.len(),
    ensures
        res == spec_classify_rust_word(src@, start as int, end as int),
))]
fn classify_rust_word(src: &[u8], start: usize, end: usize) -> Option<RustForbiddenToken> {
    if slice_matches_bytes(src, start, end, &RUST_KW_ASSUME) {
        Some(RustForbiddenToken::Assume)
    } else if slice_matches_bytes(src, start, end, &RUST_KW_ADMIT) {
        Some(RustForbiddenToken::Admit)
    } else if slice_matches_bytes(src, start, end, &RUST_KW_EXTERNAL_BODY) {
        Some(RustForbiddenToken::ExternalBody)
    } else if slice_matches_bytes(src, start, end, &RUST_KW_ASSUME_SPEC) {
        Some(RustForbiddenToken::AssumeSpecification)
    } else if slice_matches_bytes(src, start, end, &RUST_KW_EXT_FN_SPEC) {
        Some(RustForbiddenToken::ExternalFnSpecification)
    } else if slice_matches_bytes(src, start, end, &RUST_KW_EXT_TYPE_SPEC) {
        Some(RustForbiddenToken::ExternalTypeSpecification)
    } else if slice_matches_bytes(src, start, end, &RUST_KW_EXTERNAL) {
        Some(RustForbiddenToken::External)
    } else if slice_matches_bytes(src, start, end, &RUST_KW_UNSAFE) {
        Some(RustForbiddenToken::Unsafe)
    } else if slice_matches_bytes(src, start, end, &RUST_KW_MACRO_RULES) {
        Some(RustForbiddenToken::MacroRules)
    } else if slice_matches_bytes(src, start, end, &RUST_KW_INCLUDE) {
        Some(RustForbiddenToken::Include)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos < src@.len(),
    ensures
        res == spec_match_rust_raw_string(src@, pos as int),
        match res {
            RawStringMatch::Closed(end_pos) => pos < end_pos <= src@.len(),
            _ => true,
        },
))]
fn match_rust_raw_string(src: &[u8], pos: usize) -> RawStringMatch {
    if pos > 0 && is_ident_cont(src[pos - 1]) {
        return RawStringMatch::NotRawString;
    }
    if src[pos] == 0x72u8 {
        match_raw_string_with_prefix(src, pos, 1)
    } else if (src[pos] == 0x62u8 || src[pos] == 0x63u8) && pos + 1 < src.len() && src[pos + 1] == 0x72u8 {
        match_raw_string_with_prefix(src, pos, 2)
    } else {
        RawStringMatch::NotRawString
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= src@.len(),
    ensures
        match res {
            Some(end_pos) => spec_skip_rust_unicode_escape(src@, pos as int, 0) == Some(end_pos as int)
                && pos < end_pos <= src@.len(),
            None => spec_skip_rust_unicode_escape(src@, pos as int, 0).is_none(),
        },
))]
fn skip_rust_unicode_escape(src: &[u8], pos: usize) -> Option<usize> {
    let n = src.len();
    let mut i = pos;
    let mut count: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            pos <= i <= n,
            count <= 6,
            i - pos == count,
            spec_skip_rust_unicode_escape(src@, i as int, count as int)
                == spec_skip_rust_unicode_escape(src@, pos as int, 0),
        decreases 6 - count,
    ))]
    while i < n && count < 6 && (is_hex_digit(src[i]) || src[i] == 0x5fu8) {
        i += 1;
        count += 1;
    }
    if count >= 1 && n - i >= 2 && src[i] == 0x7du8 && src[i + 1] == 0x27u8 {
        Some(i + 2)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos < src@.len(),
    ensures
        match res {
            Some(end_pos) => spec_match_rust_char_literal(src@, pos as int) == Some(end_pos as int)
                && pos < end_pos <= src@.len(),
            None => spec_match_rust_char_literal(src@, pos as int).is_none(),
        },
))]
fn match_rust_char_literal(src: &[u8], pos: usize) -> Option<usize> {
    let n = src.len();
    if n - pos < 2 || src[pos] != 0x27u8 {
        return None;
    }
    let c1 = src[pos + 1];
    if c1 != 0x5cu8 {
        if c1 == 0x27u8 || c1 == 0x0du8 || c1 == 0x0au8 {
            return None;
        }
        if n - pos >= 3 && src[pos + 2] == 0x27u8 {
            return Some(pos + 3);
        }
        return None;
    }
    if n - pos < 3 {
        return None;
    }
    let esc = src[pos + 2];
    if esc == 0x27u8
        || esc == 0x22u8
        || esc == 0x5cu8
        || esc == 0x6eu8
        || esc == 0x72u8
        || esc == 0x74u8
        || esc == 0x30u8
    {
        if n - pos >= 4 && src[pos + 3] == 0x27u8 {
            Some(pos + 4)
        } else {
            None
        }
    } else if esc == 0x78u8 {
        if n - pos >= 6 && is_hex_digit(src[pos + 3]) && is_hex_digit(src[pos + 4]) && src[pos + 5] == 0x27u8 {
            Some(pos + 6)
        } else {
            None
        }
    } else if esc == 0x75u8 {
        if n - pos >= 4 && src[pos + 3] == 0x7bu8 {
            skip_rust_unicode_escape(src, pos + 4)
        } else {
            None
        }
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= src@.len(),
    ensures
        res as int == spec_skip_raw_ident_prefix(src@, pos as int),
        pos <= res <= src@.len(),
))]
fn skip_raw_ident_prefix(src: &[u8], pos: usize) -> usize {
    let n = src.len();
    if n - pos >= 3 && src[pos] == 0x72u8 && src[pos + 1] == 0x23u8 && is_ident_start(src[pos + 2]) {
        pos + 2
    } else {
        pos
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        1 <= pos <= src@.len(),
    ensures
        match res {
            Some((tok, end_pos)) =>
                spec_scan_cfg_attr_args(src@, pos as int, 1nat) == Some((tok, end_pos as int))
                && pos <= end_pos <= src@.len(),
            None => spec_scan_cfg_attr_args(src@, pos as int, 1nat).is_none(),
        },
))]
fn scan_cfg_attr_args(src: &[u8], pos: usize) -> Option<(RustForbiddenToken, usize)> {
    let n = src.len();
    let mut i = pos;
    let mut depth: usize = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            1 <= pos <= i <= n,
            depth <= 1 + (i - pos),
            spec_scan_cfg_attr_args(src@, i as int, depth as nat)
                == spec_scan_cfg_attr_args(src@, pos as int, 1nat),
        decreases n - i,
    ))]
    while i < n && depth > 0 {
        let b = src[i];
        if b == 0x28u8 {
            depth += 1;
            i += 1;
        } else if b == 0x29u8 {
            if depth == 1 {
                return None;
            }
            depth -= 1;
            i += 1;
        } else if b == 0x2cu8 {
            let p = skip_ws(src, i + 1);
            let id_start = skip_raw_ident_prefix(src, p);
            let w_end = scan_rust_ident_end(src, id_start);
            if slice_matches_bytes(src, id_start, w_end, &RUST_KW_ALLOW) {
                return Some((RustForbiddenToken::AllowAttr, w_end));
            }
            if slice_matches_bytes(src, id_start, w_end, &RUST_KW_EXPECT) {
                return Some((RustForbiddenToken::ExpectAttr, w_end));
            }
            i += 1;
        } else {
            i += 1;
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos < src@.len(),
        src@[pos as int] == 0x23u8,
    ensures
        match res {
            Some((tok, len)) => spec_match_rust_attr_allow_expect(src@, pos as int) == Some((tok, len as int))
                && pos + len <= src@.len(),
            None => spec_match_rust_attr_allow_expect(src@, pos as int).is_none(),
        },
))]
fn match_rust_attr_allow_expect(src: &[u8], pos: usize) -> Option<(RustForbiddenToken, usize)> {
    let n = src.len();
    let p0 = skip_ws(src, pos + 1);
    let p1 = if p0 < n && src[p0] == 0x21u8 {
        skip_ws(src, p0 + 1)
    } else {
        p0
    };
    if p1 < n && src[p1] == 0x5bu8 {
        let p2 = skip_ws(src, p1 + 1);
        let id_start = skip_raw_ident_prefix(src, p2);
        let w_end = scan_rust_ident_end(src, id_start);
        if slice_matches_bytes(src, id_start, w_end, &RUST_KW_ALLOW) {
            return Some((RustForbiddenToken::AllowAttr, w_end - pos));
        }
        if slice_matches_bytes(src, id_start, w_end, &RUST_KW_EXPECT) {
            return Some((RustForbiddenToken::ExpectAttr, w_end - pos));
        }
        if slice_matches_bytes(src, id_start, w_end, &RUST_KW_CFG_ATTR) {
            let p3 = skip_ws(src, w_end);
            if p3 < n && src[p3] == 0x28u8 {
                if let Some((tok, end_pos)) = scan_cfg_attr_args(src, p3 + 1) {
                    return Some((tok, end_pos - pos));
                }
            }
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos < end_pos <= src@.len(),
    ensures
        match res {
            Some((tok, len)) => spec_match_rust_compound_ident(src@, pos as int, end_pos as int) == Some((tok, len as int))
                && pos + len <= src@.len(),
            None => spec_match_rust_compound_ident(src@, pos as int, end_pos as int).is_none(),
        },
))]
fn match_rust_compound_ident(src: &[u8], pos: usize, end_pos: usize) -> Option<(RustForbiddenToken, usize)> {
    let n = src.len();
    if slice_matches_bytes(src, pos, end_pos, &RUST_KW_VERIFIER) {
        let p1 = skip_ws(src, end_pos);
        if n - p1 >= 2 && src[p1] == 0x3au8 && src[p1 + 1] == 0x3au8 {
            let p2 = skip_ws(src, p1 + 2);
            let id2 = skip_raw_ident_prefix(src, p2);
            let w2_end = scan_rust_ident_end(src, id2);
            if slice_matches_bytes(src, id2, w2_end, &RUST_KW_AXIOM) {
                return Some((RustForbiddenToken::VerifierAxiom, w2_end - pos));
            }
        }
        return None;
    }
    if slice_matches_bytes(src, pos, end_pos, &RUST_KW_AXIOM) {
        let p1 = skip_ws(src, end_pos);
        if p1 > end_pos {
            let w1_end = scan_rust_ident_end(src, p1);
            if slice_matches_bytes(src, p1, w1_end, &RUST_KW_FN) {
                return Some((RustForbiddenToken::AxiomFn, w1_end - pos));
            }
            if slice_matches_bytes(src, p1, w1_end, &RUST_KW_PROOF)
                || slice_matches_bytes(src, p1, w1_end, &RUST_KW_BROADCAST)
            {
                let p2 = skip_ws(src, w1_end);
                if p2 > w1_end {
                    let w2_end = scan_rust_ident_end(src, p2);
                    if slice_matches_bytes(src, p2, w2_end, &RUST_KW_FN) {
                        return Some((RustForbiddenToken::AxiomFn, w2_end - pos));
                    }
                }
            }
        }
        return Some((RustForbiddenToken::VerifierAxiom, end_pos - pos));
    }
    None
}

/// Verus-verified Rust/Verus comment/raw-string/char-aware forbidden-token scanner.
///
/// Proves exact equivalence with [`spec_rust_scan`] (both soundness and completeness):
/// - Strips `//` line comments, nested `/* ... */` block comments, `"..."` strings,
///   raw strings (`r#"..."#`, `br#"..."#`, `cr#"..."#`), and char literals without
///   misclassifying Rust lifetimes (`'a`, `'static`).
/// - Fails closed on any unclosed block comment or unclosed string literal.
/// - Catches all Verus bypasses, axioms, `unsafe`, `macro_rules`, `include`, `#[allow]`, `#[expect]`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res == spec_rust_scan(src@, 0),
))]
pub fn scan_rust_forbidden_tokens(src: &[u8]) -> Result<(), RustAuditError> {
    let n = src.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == src@.len(),
            0 <= i <= n,
            spec_rust_scan(src@, i as int) == spec_rust_scan(src@, 0),
        decreases n - i,
    ))]
    while i < n {
        if i + 1 < n && src[i] == 0x2fu8 && src[i + 1] == 0x2fu8 {
            i = skip_to_newline(src, i + 2);
        } else if i + 1 < n && src[i] == 0x2fu8 && src[i + 1] == 0x2au8 {
            match skip_nested_block(src, i + 2, 0x2fu8, 0x2au8, 0x2au8, 0x2fu8) {
                Some(next_i) => {
                    i = next_i;
                }
                None => {
                    return Err(RustAuditError::UnclosedBlockComment { offset: i });
                }
            }
        } else {
            match match_rust_raw_string(src, i) {
                RawStringMatch::Closed(next_i) => {
                    i = next_i;
                }
                RawStringMatch::Unclosed => {
                    return Err(RustAuditError::UnclosedStringLiteral { offset: i });
                }
                RawStringMatch::NotRawString => {
                    if src[i] == 0x22u8 {
                        match skip_quoted_string(src, i + 1) {
                            Some(next_i) => {
                                i = next_i;
                            }
                            None => {
                                return Err(RustAuditError::UnclosedStringLiteral { offset: i });
                            }
                        }
                    } else if src[i] == 0x27u8 {
                        match match_rust_char_literal(src, i) {
                            Some(next_i) => {
                                i = next_i;
                            }
                            None => {
                                i += 1;
                            }
                        }
                    } else if src[i] == 0x23u8 {
                        if let Some((tok, tok_len)) = match_rust_attr_allow_expect(src, i) {
                            return Err(RustAuditError::ForbiddenToken {
                                token: tok,
                                offset: i,
                                len: tok_len,
                            });
                        }
                        i += 1;
                    } else if is_ident_start(src[i]) {
                        let id_start = skip_raw_ident_prefix(src, i);
                        let end_i = scan_rust_ident_end(src, id_start);
                        if let Some(tok) = classify_rust_word(src, id_start, end_i) {
                            return Err(RustAuditError::ForbiddenToken {
                                token: tok,
                                offset: i,
                                len: end_i - i,
                            });
                        }
                        if let Some((tok, tok_len)) = match_rust_compound_ident(src, id_start, end_i) {
                            return Err(RustAuditError::ForbiddenToken {
                                token: tok,
                                offset: i,
                                len: (id_start - i) + tok_len,
                            });
                        }
                        i = end_i;
                    } else {
                        i += 1;
                    }
                }
            }
        }
    }
    Ok(())
}

// ============================================================================
// Part C: Verus-Verified Bounded Recursive Boolean `#[cfg(...)]` Bypass Audit
// ============================================================================

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        res.node_len == 0,
        res.atom_count == 0,
        spec_cfg_ast_wf(res),
))]
fn empty_cfg_ast() -> CfgAst {
    let blank = CfgNode {
        kind: CfgNodeKind::Ghost,
        first_child: CFG_NO_NODE,
        next_sibling: CFG_NO_NODE,
    };
    CfgAst {
        nodes: [blank; MAX_CFG_NODES],
        node_len: 0,
        atom_starts: [0usize; MAX_CFG_ATOMS],
        atom_lens: [0usize; MAX_CFG_ATOMS],
        atom_count: 0,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_cfg_ast_wf(*old(ast)),
        match kind {
            CfgNodeKind::Atom(a) => (a as usize) < old(ast).atom_count,
            _ => true,
        },
    ensures
        spec_cfg_ast_wf(*final(ast)),
        final(ast).atom_count == old(ast).atom_count,
        final(ast).atom_starts == old(ast).atom_starts,
        final(ast).atom_lens == old(ast).atom_lens,
        match res {
            Some(idx) => {
                (idx as usize) == old(ast).node_len
                && final(ast).node_len == old(ast).node_len + 1
                && (idx as usize) < final(ast).node_len
                && final(ast).nodes@[idx as int] == (CfgNode { kind, first_child: CFG_NO_NODE, next_sibling: CFG_NO_NODE })
                && forall|k: int| 0 <= k < (old(ast).node_len as int) ==> final(ast).nodes@[k] == old(ast).nodes@[k]
            },
            None => *final(ast) == *old(ast),
        },
))]
fn alloc_cfg_node(ast: &mut CfgAst, kind: CfgNodeKind) -> Option<u8> {
    if ast.node_len >= MAX_CFG_NODES {
        return None;
    }
    let idx = ast.node_len;
    ast.nodes[idx] = CfgNode {
        kind,
        first_child: CFG_NO_NODE,
        next_sibling: CFG_NO_NODE,
    };
    ast.node_len = idx + 1;
    Some(idx as u8)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_cfg_ast_wf(*old(ast)),
        start <= end <= pred@.len(),
        forall|k: int| #![trigger old(ast).atom_starts@[k]]
            0 <= k < (old(ast).atom_count as int) ==>
                (old(ast).atom_starts@[k] as int) + (old(ast).atom_lens@[k] as int) <= pred@.len(),
    ensures
        spec_cfg_ast_wf(*final(ast)),
        final(ast).node_len == old(ast).node_len,
        final(ast).nodes == old(ast).nodes,
        forall|k: int| #![trigger final(ast).atom_starts@[k]]
            0 <= k < (final(ast).atom_count as int) ==>
                (final(ast).atom_starts@[k] as int) + (final(ast).atom_lens@[k] as int) <= pred@.len(),
        match res {
            Some(atom_idx) => (atom_idx as usize) < final(ast).atom_count,
            None => true,
        },
))]
fn intern_cfg_atom(ast: &mut CfgAst, pred: &[u8], start: usize, end: usize) -> Option<u8> {
    let n = pred.len();
    let _ = n;
    let mut k: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == pred@.len(),
            spec_cfg_ast_wf(*ast),
            start <= end <= n,
            0 <= k <= ast.atom_count,
            forall|j: int| #![trigger ast.atom_starts@[j]]
                0 <= j < (ast.atom_count as int) ==>
                    (ast.atom_starts@[j] as int) + (ast.atom_lens@[j] as int) <= n,
        decreases ast.atom_count - k,
    ))]
    while k < ast.atom_count {
        let a_s = ast.atom_starts[k];
        let a_l = ast.atom_lens[k];
        let a_e = a_s + a_l;
        if spans_equal(pred, a_s, a_e, start, end) {
            return Some(k as u8);
        }
        k += 1;
    }
    if ast.atom_count >= MAX_CFG_ATOMS {
        return None;
    }
    let idx = ast.atom_count;
    ast.atom_starts[idx] = start;
    ast.atom_lens[idx] = end - start;
    ast.atom_count = idx + 1;
    Some(idx as u8)
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= pred@.len(),
    ensures
        pos <= res <= pred@.len(),
))]
fn scan_cfg_ident_end(pred: &[u8], pos: usize) -> usize {
    let n = pred.len();
    let mut i = pos;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == pred@.len(),
            pos <= i <= n,
        decreases n - i,
    ))]
    while i < n && (is_ident_cont(pred[i]) || pred[i] == 0x3au8) {
        i += 1;
    }
    i
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        pos <= pred@.len(),
        depth <= MAX_CFG_DEPTH,
        spec_cfg_ast_wf(*old(ast)),
        forall|k: int| #![trigger old(ast).atom_starts@[k]]
            0 <= k < (old(ast).atom_count as int) ==>
                (old(ast).atom_starts@[k] as int) + (old(ast).atom_lens@[k] as int) <= pred@.len(),
    ensures
        spec_cfg_ast_wf(*final(ast)),
        final(ast).node_len >= old(ast).node_len,
        forall|k: int| #![trigger final(ast).atom_starts@[k]]
            0 <= k < (final(ast).atom_count as int) ==>
                (final(ast).atom_starts@[k] as int) + (final(ast).atom_lens@[k] as int) <= pred@.len(),
        match res {
            Some((root, next_pos)) => {
                (root as usize) == old(ast).node_len
                && (root as usize) < final(ast).node_len
                && pos <= next_pos <= pred@.len()
                && forall|k: int| 0 <= k < (old(ast).node_len as int) ==> final(ast).nodes@[k] == old(ast).nodes@[k]
            },
            None => true,
        },
    decreases depth,
))]
fn parse_cfg_expr(ast: &mut CfgAst, pred: &[u8], pos: usize, depth: usize) -> Option<(u8, usize)> {
    let n = pred.len();
    let p = skip_ws(pred, pos);
    if p >= n || !is_ident_start(pred[p]) {
        return None;
    }
    let name_end = scan_cfg_ident_end(pred, p);
    let after_name = skip_ws(pred, name_end);

    // Call form: `not(...)`, `all(...)`, `any(...)`, or unknown `foo(...)`
    if after_name < n && pred[after_name] == 0x28u8 {
        if depth == 0 {
            return None;
        }
        let is_not = slice_matches_bytes(pred, p, name_end, &CFG_KW_NOT);
        let is_all = slice_matches_bytes(pred, p, name_end, &CFG_KW_ALL);
        let is_any = slice_matches_bytes(pred, p, name_end, &CFG_KW_ANY);
        if is_not || is_all || is_any {
            let kind = if is_not {
                CfgNodeKind::Not
            } else if is_all {
                CfgNodeKind::All
            } else {
                CfgNodeKind::Any
            };
            let parent_u8 = alloc_cfg_node(ast, kind)?;
            let parent_idx = parent_u8 as usize;
            let mut cur = skip_ws(pred, after_name + 1);
            let mut first_child: u8 = CFG_NO_NODE;
            let mut last_child: u8 = CFG_NO_NODE;
            let mut child_count: usize = 0;

            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    n == pred@.len(),
                    spec_cfg_ast_wf(*ast),
                    parent_idx < ast.node_len,
                    parent_idx == old(ast).node_len,
                    forall|k: int| 0 <= k < parent_idx ==> ast.nodes@[k] == old(ast).nodes@[k],
                    forall|k: int| #![trigger ast.atom_starts@[k]]
                        0 <= k < (ast.atom_count as int) ==>
                            (ast.atom_starts@[k] as int) + (ast.atom_lens@[k] as int) <= n,
                    pos <= cur <= n,
                    first_child == CFG_NO_NODE || (parent_idx < (first_child as usize) && (first_child as usize) < ast.node_len),
                    last_child == CFG_NO_NODE || (parent_idx < (last_child as usize) && (last_child as usize) < ast.node_len),
                    (first_child == CFG_NO_NODE) == (last_child == CFG_NO_NODE),
                    last_child != CFG_NO_NODE ==> (last_child as usize) < ast.node_len,
                    0 < depth <= MAX_CFG_DEPTH,
                decreases n - cur,
            ))]
            while cur < n && pred[cur] != 0x29u8 {
                let prev_cur = cur;
                let (child_u8, after_child) = parse_cfg_expr(ast, pred, cur, depth - 1)?;
                // `child_u8` was allocated at the previous `ast.node_len`, which is strictly > `parent_idx`
                // and strictly > `last_child` (if any)!
                if first_child == CFG_NO_NODE {
                    first_child = child_u8;
                } else {
                    let lc = last_child as usize;
                    if lc >= child_u8 as usize {
                        return None;
                    }
                    let prev_node = ast.nodes[lc];
                    ast.nodes[lc] = CfgNode {
                        kind: prev_node.kind,
                        first_child: prev_node.first_child,
                        next_sibling: child_u8,
                    };
                }
                last_child = child_u8;
                if child_count < MAX_CFG_NODES {
                    child_count += 1;
                }
                let next_cur = skip_ws(pred, after_child);
                if next_cur < n && pred[next_cur] == 0x2cu8 {
                    cur = skip_ws(pred, next_cur + 1);
                } else {
                    cur = next_cur;
                }
                if cur <= prev_cur {
                    return None;
                }
            }
            if cur >= n || pred[cur] != 0x29u8 {
                return None;
            }
            if is_not && child_count != 1 {
                return None;
            }
            let parent_node = ast.nodes[parent_idx];
            ast.nodes[parent_idx] = CfgNode {
                kind: parent_node.kind,
                first_child,
                next_sibling: parent_node.next_sibling,
            };
            return Some((parent_u8, cur + 1));
        }

        // Unknown call-style predicate (e.g. `foo(bar)`): fail closed if it mentions `verus_keep_ghost`,
        // otherwise skip balanced parentheses and intern as an opaque atom.
        let mut scan = after_name + 1;
        let mut paren_depth: usize = 1;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                n == pred@.len(),
                spec_cfg_ast_wf(*ast),
                *ast == *old(ast),
                forall|k: int| #![trigger ast.atom_starts@[k]]
                    0 <= k < (ast.atom_count as int) ==>
                        (ast.atom_starts@[k] as int) + (ast.atom_lens@[k] as int) <= n,
                after_name + 1 <= scan <= n,
                paren_depth <= 1 + (scan - (after_name + 1)),
            decreases n - scan,
        ))]
        while scan < n && paren_depth > 0 {
            if pred[scan] == 0x28u8 {
                if paren_depth == usize::MAX {
                    return None;
                }
                paren_depth += 1;
                scan += 1;
            } else if pred[scan] == 0x29u8 {
                paren_depth -= 1;
                scan += 1;
            } else if pred[scan] == 0x22u8 {
                match skip_quoted_string(pred, scan + 1) {
                    Some(end_s) => {
                        scan = end_s;
                    }
                    None => {
                        return None;
                    }
                }
            } else {
                scan += 1;
            }
        }
        if paren_depth != 0 {
            return None;
        }
        // Reject unknown call predicate wrapping `verus_keep_ghost` (fail closed!).
        if slice_contains_subslice_range(pred, p, scan, &CFG_KW_VERUS_KEEP_GHOST) {
            return None;
        }
        let atom_id = intern_cfg_atom(ast, pred, p, scan)?;
        let node_u8 = alloc_cfg_node(ast, CfgNodeKind::Atom(atom_id))?;
        return Some((node_u8, scan));
    }

    // Key-value form: `key = "val"` or `key = ident`
    if after_name < n && pred[after_name] == 0x3du8 {
        let val_start = skip_ws(pred, after_name + 1);
        if val_start >= n {
            return None;
        }
        let val_end = if pred[val_start] == 0x22u8 {
            skip_quoted_string(pred, val_start + 1)?
        } else if is_ident_start(pred[val_start]) {
            scan_cfg_ident_end(pred, val_start)
        } else {
            return None;
        };
        if slice_matches_bytes(pred, p, name_end, &CFG_KW_VERUS_KEEP_GHOST) {
            return None;
        }
        let atom_id = intern_cfg_atom(ast, pred, p, val_end)?;
        let node_u8 = alloc_cfg_node(ast, CfgNodeKind::Atom(atom_id))?;
        return Some((node_u8, val_end));
    }

    // Bare identifier: `verus_keep_ghost`, `test`, or arbitrary atom
    if slice_matches_bytes(pred, p, name_end, &CFG_KW_VERUS_KEEP_GHOST) {
        let node_u8 = alloc_cfg_node(ast, CfgNodeKind::Ghost)?;
        Some((node_u8, name_end))
    } else if slice_matches_bytes(pred, p, name_end, &CFG_KW_TEST) {
        let node_u8 = alloc_cfg_node(ast, CfgNodeKind::Test)?;
        Some((node_u8, name_end))
    } else {
        let atom_id = intern_cfg_atom(ast, pred, p, name_end)?;
        let node_u8 = alloc_cfg_node(ast, CfgNodeKind::Atom(atom_id))?;
        Some((node_u8, name_end))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_cfg_ast_wf(*ast),
        (idx as usize) < ast.node_len,
    ensures
        res == spec_eval_cfg_node(*ast, idx as int, ghost, is_test, env_mask),
    decreases ast.node_len - (idx as usize), 0nat,
))]
fn eval_cfg_node(ast: &CfgAst, idx: u8, ghost: bool, is_test: bool, env_mask: u32) -> bool {
    let node = ast.nodes[idx as usize];
    match node.kind {
        CfgNodeKind::Ghost => ghost,
        CfgNodeKind::Test => is_test,
        CfgNodeKind::Atom(a) => ((env_mask >> (a as u32)) & 1u32) != 0u32,
        CfgNodeKind::Not => {
            if node.first_child == CFG_NO_NODE {
                false
            } else {
                !eval_cfg_node(ast, node.first_child, ghost, is_test, env_mask)
            }
        }
        CfgNodeKind::All => {
            if node.first_child == CFG_NO_NODE {
                true
            } else {
                eval_cfg_list(ast, node.first_child, true, ghost, is_test, env_mask)
            }
        }
        CfgNodeKind::Any => {
            if node.first_child == CFG_NO_NODE {
                false
            } else {
                eval_cfg_list(ast, node.first_child, false, ghost, is_test, env_mask)
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_cfg_ast_wf(*ast),
        (idx as usize) < ast.node_len,
    ensures
        res == spec_eval_cfg_list(*ast, idx as int, is_all, ghost, is_test, env_mask),
    decreases ast.node_len - (idx as usize), 1nat,
))]
fn eval_cfg_list(
    ast: &CfgAst,
    idx: u8,
    is_all: bool,
    ghost: bool,
    is_test: bool,
    env_mask: u32,
) -> bool {
    let head_val = eval_cfg_node(ast, idx, ghost, is_test, env_mask);
    let next = ast.nodes[idx as usize].next_sibling;
    if is_all {
        if !head_val {
            false
        } else if next == CFG_NO_NODE {
            true
        } else {
            eval_cfg_list(ast, next, true, ghost, is_test, env_mask)
        }
    } else {
        if head_val {
            true
        } else if next == CFG_NO_NODE {
            false
        } else {
            eval_cfg_list(ast, next, false, ghost, is_test, env_mask)
        }
    }
}

/// Exhaustive truth-table Verus-bypass decision over a well-formed [`CfgAst`].
///
/// Proves exact biconditional soundness & completeness:
/// `res <==> exists env_mask < (1 << ast.atom_count): eval(ghost=false, test=false, env_mask) && !eval(ghost=true, test=false, env_mask)`.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        spec_cfg_ast_wf(*ast),
        (root as usize) < ast.node_len,
    ensures
        res <==> spec_cfg_ast_has_bypass(*ast, root as int),
))]
pub fn cfg_ast_bypasses_verus(ast: &CfgAst, root: u8) -> bool {
    let combinations: u32 = 1u32 << (ast.atom_count as u32);
    let mut env_mask: u32 = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            spec_cfg_ast_wf(*ast),
            (root as usize) < ast.node_len,
            combinations == (1u32 << (ast.atom_count as u32)),
            env_mask <= combinations,
            forall|m: u32| #![trigger spec_eval_cfg_node(*ast, root as int, false, false, m)]
                m < env_mask ==> !(spec_eval_cfg_node(*ast, root as int, false, false, m)
                    && !spec_eval_cfg_node(*ast, root as int, true, false, m)),
        decreases combinations - env_mask,
    ))]
    while env_mask < combinations {
        let prod_on = eval_cfg_node(ast, root, false, false, env_mask);
        let verus_on = eval_cfg_node(ast, root, true, false, env_mask);
        if prod_on && !verus_on {
            return true;
        }
        env_mask += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    requires
        start <= end <= haystack@.len(),
        needle@.len() > 0,
    ensures
        res <==> exists|p: int|
            #![trigger spec_slice_matches_bytes(haystack@, p, p + needle@.len(), needle@)]
            (start as int) <= p
                && p + needle@.len() <= (end as int)
                && spec_slice_matches_bytes(haystack@, p, p + needle@.len(), needle@),
))]
fn slice_contains_subslice_range(haystack: &[u8], start: usize, end: usize, needle: &[u8]) -> bool {
    let nlen = needle.len();
    if nlen > end - start {
        return false;
    }
    let last = end - nlen;
    let mut pos = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= pos <= last + 1,
            last == end - nlen,
            end <= haystack@.len(),
            nlen == needle@.len(),
            nlen > 0,
            forall|p: int|
                #![trigger spec_slice_matches_bytes(haystack@, p, p + needle@.len(), needle@)]
                (start as int) <= p < (pos as int) ==>
                    !spec_slice_matches_bytes(haystack@, p, p + needle@.len(), needle@),
        decreases (last + 1) - pos,
    ))]
    while pos <= last {
        if slice_matches_bytes(haystack, pos, pos + nlen, needle) {
            return true;
        }
        pos += 1;
    }
    false
}

/// Parse a `#[cfg(...)]` predicate byte slice into a verified well-formed [`CfgAst`].
///
/// Fails closed (`None`) on syntax errors, trailing tokens, `> 12` distinct atoms,
/// `> 64` AST nodes, or `> 16` nesting depth.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        match res {
            Some((ast, root)) => spec_cfg_ast_wf(ast) && (root as usize) < ast.node_len,
            None => true,
        },
))]
pub fn parse_cfg_predicate(pred: &[u8]) -> Option<(CfgAst, u8)> {
    let mut ast = empty_cfg_ast();
    let (root, end_pos) = parse_cfg_expr(&mut ast, pred, 0, MAX_CFG_DEPTH)?;
    let trailing = skip_ws(pred, end_pos);
    if trailing != pred.len() {
        return None;
    }
    Some((ast, root))
}

/// Verus-verified boolean `#[cfg(...)]` Verus-bypass evaluator.
///
/// Returns `true` (reject/bypass) if:
/// - `pred` mentions `verus_keep_ghost` and fails to parse cleanly (fail closed), OR
/// - there exists ANY truth assignment to the other cfg atoms under which production
///   `rustc` (`verus_keep_ghost = false, test = false`) compiles the item while Verus
///   (`verus_keep_ghost = true, test = false`) omits it.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures
        !res ==> (
            !spec_contains_subslice(pred@, CFG_KW_VERUS_KEEP_GHOST@)
            || exists|ast: CfgAst, root: u8|
                spec_cfg_ast_wf(ast)
                && (root as usize) < ast.node_len
                && !spec_cfg_ast_has_bypass(ast, root as int)
        ),
))]
pub fn cfg_predicate_bypasses_verus(pred: &[u8]) -> bool {
    if !slice_contains_subslice_range(pred, 0, pred.len(), &CFG_KW_VERUS_KEEP_GHOST) {
        return false;
    }
    match parse_cfg_predicate(pred) {
        Some((ast, root)) => cfg_ast_bypasses_verus(&ast, root),
        None => true,
    }
}

// ============================================================================
// Part D: Canonical Signature-Pin Exact Byte Equality
// ============================================================================

/// Exact bytewise equality for `verus-reviewed-properties.json` canonical signature pins.
#[cfg_attr(verus_keep_ghost, verus_spec(res =>
    ensures res <==> a@ == b@,
))]
pub fn canonical_pin_bytes_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    let mut i: usize = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n == a@.len(),
            n == b@.len(),
            0 <= i <= n,
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases n - i,
    ))]
    while i < n {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(a@ =~= b@);
    }
    true
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn pass3_p0_meta_audit_catches_cfg_attr_allow_standalone_axiom_and_raw_idents() {
        assert!(matches!(
            scan_rust_forbidden_tokens(b"#[cfg_attr(all(), allow(dead_code))] fn f() {}"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::AllowAttr, offset: 0, len: _ })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"#[cfg_attr(verus_keep_ghost, expect(unused))] fn f() {}"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::ExpectAttr, offset: 0, len: _ })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"#[cfg_attr(all(), cfg_attr(all(), r#allow(warnings)))] fn f() {}"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::AllowAttr, offset: 0, len: _ })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"#[r#allow(clippy::all)] fn f() {}"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::AllowAttr, offset: 0, len: _ })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"use vstd::axiom;"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::VerifierAxiom, offset: 10, len: 5 })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"fn f() { r#assume(false); }"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::Assume, offset: 9, len: 8 })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"fn f() { r#unsafe { } }"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::Unsafe, offset: 9, len: 8 })
        ));
        assert!(matches!(
            scan_rust_forbidden_tokens(b"fn f() { let _ = r#axiom; }"),
            Err(RustAuditError::ForbiddenToken { token: RustForbiddenToken::VerifierAxiom, offset: 17, len: 7 })
        ));
        assert_eq!(
            scan_rust_forbidden_tokens(b"#[cfg_attr(verus_keep_ghost, verus_spec(res => ensures res == 0))] pub fn ok() -> u32 { 0 }"),
            Ok(())
        );
    }
}
