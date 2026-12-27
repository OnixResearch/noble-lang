#![forbid(unsafe_code)]
//! Standalone Read-Only Audit View (`noble-witness-check show-export` / `--show <root> [--hashes]`).
//!
//! Strictly read-only inspection of Option B NDJSON (`ExportDag`) and `NLD1` binary Merkle-delta
//! exports (`BinaryDeltaExport`, optionally layered over a `--base-ndjson` export).
//!
//! Security & TCB Invariants:
//! - ALWAYS emits `admitted: false`, `spec_verified: false`, `independent_kernel_verified: false`,
//!   and `read_only_audit: true` using zero-sized marker types (compile-time unrepresentable to
//!   imply admission or consumer statement binding — Inv #1, #15, #16).
//! - Defense (a): Strict ASCII-escaped JSON output escaping ALL control chars (`< 0x20`, `0x7F`),
//!   invisible/format/bidi Unicode (`U+1D173`–`U+1D17A`, `U+200B`–`U+200F`, `U+202A`–`U+202E`,
//!   `U+2060`–`U+206F`, `U+FEFF`, tags, variation selectors), and every non-ASCII codepoint as
//!   `\u{...}` (with `\` escaped as `\\` for injectivity), plus explicit spoofing telemetry.
//! - Defense (b): Fully-qualified canonical hierarchical declaration names ONLY (zero shadowed
//!   short names, exact dotted root lookup only).
//! - Defense (c): Domain-separated BLAKE3-256 digests of every transitive definition, inductive,
//!   constructor, recursor, quotient, theorem signature (explicitly omitting theorem proof bodies),
//!   and axiom in the root's transitive cone, plus an explicit axiom & forbidden-axiom list.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Read as _;

use noble_pcc::cli::{cli_arg_val_checked, cli_has_flag, parse_opt_u64_checked};
use noble_pcc::pqc_lms::encode_hex;
use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export_with_limit, BinaryDeltaExport, DeltaDecl, DeltaDeclDetail,
    DeltaExpr, DeltaLevel, DeltaNameEntry, DeltaRecRule, MAX_DELTA_RECURSION_DEPTH,
    MAX_DELTA_WIRE_BYTES,
};
use noble_verify_core::option_b_dag::{
    BinderInfo, ExportDag, ExportDecl, ExportDeclDetail, ExportDeclKind, ExportExpr, ExportLevel,
    ExportLit, ExportRecRule, QuotKind, ReducibilityHint, MAX_NOSTD_EXPR_DEPTH,
    NOSTD_PERMITTED_AXIOMS,
};
use noble_witness_check::WitnessCheckError;
use serde::Serialize;

fn werr(code: &'static str, msg: impl Into<String>) -> WitnessCheckError {
    WitnessCheckError::new(code, msg)
}

/// Schema identifier for `noble-witness-check show-export` / `--show` read-only audit reports.
pub const SHOW_EXPORT_SCHEMA: &str = "noble-witness-check-show-export/v1";

/// Status string ALWAYS emitted by read-only `show-export` audit views.
pub const SHOW_EXPORT_READ_ONLY_STATUS: &str = "read_only_audit_unadmitted";

/// Domain separation tag for per-declaration structural audit BLAKE3 digests.
pub const SHOW_DECL_DIGEST_DOMAIN: &str = "noble-witness-show-decl/v1";

/// Domain separation tag for full transitive cone audit BLAKE3 digests.
pub const SHOW_CONE_DIGEST_DOMAIN: &str = "noble-witness-show-cone/v1";

/// Default maximum input file size (32 MiB) for Option B NDJSON audit inspection.
pub const DEFAULT_SHOW_MAX_EXPORT_BYTES: usize = 32 * 1024 * 1024;

/// Hard upper bound on expression AST nodes rendered into text before truncating to hash-only.
pub const MAX_SHOW_PRINT_NODES: usize = 2_048;

/// Hard upper bound on transitive declarations walked by a single `show-export` invocation.
pub const MAX_SHOW_CONE_DECLS: usize = 100_000;

/// Denial code: requested `--show <root>` declaration was not found by exact canonical name.
pub const E_SHOW_ROOT_NOT_FOUND: &str = "E_SHOW_ROOT_NOT_FOUND";

/// Denial code: reachable declaration references a constant absent from the export DAG.
pub const E_SHOW_DANGLING_CONST: &str = "E_SHOW_DANGLING_CONST";

/// Denial code: `NLD1` delta declaration shadows a declaration present in `--base-ndjson`.
pub const E_SHOW_SHADOWED_DECL: &str = "E_SHOW_SHADOWED_DECL";

/// Denial code: expression depth, cone size, or table index cap exceeded.
pub const E_SHOW_LIMIT_EXCEEDED: &str = "E_SHOW_LIMIT_EXCEEDED";

/// Denial code: serialized audit JSON contained a non-ASCII or disallowed control byte.
pub const E_SHOW_NON_ASCII_OUTPUT: &str = "E_SHOW_NON_ASCII_OUTPUT";

/// Zero-sized compile-time witness making boolean `true` UNREPRESENTABLE (Inv #1, #15, #16).
///
/// Always serializes as JSON `false` and implements ZERO `Deserialize`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AlwaysFalseFlag;

impl AlwaysFalseFlag {
    pub const fn as_bool(self) -> bool {
        false
    }
}

impl Serialize for AlwaysFalseFlag {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        serializer.serialize_bool(false)
    }
}

/// Zero-sized compile-time witness making boolean `false` UNREPRESENTABLE (Inv #1, #15, #16).
///
/// Always serializes as JSON `true` and implements ZERO `Deserialize`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AlwaysTrueFlag;

impl AlwaysTrueFlag {
    pub const fn as_bool(self) -> bool {
        true
    }
}

impl Serialize for AlwaysTrueFlag {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: serde::Serializer,
    {
        serializer.serialize_bool(true)
    }
}

/// Explicit input format inspected by `show-export`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ShowExportInputFormat {
    OptionBNdjson,
    Nld1DeltaOnly,
    Nld1WithBaseNdjson,
}

/// Classification of potentially deceptive/control/invisible Unicode codepoints in an identifier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IdentifierAuditFlags {
    pub contains_invisible_or_bidi: bool,
    pub contains_non_ascii_or_control: bool,
}

/// Return `true` iff `c` is a control character, invisible format character, bidi override/isolate,
/// musical symbol format char (`U+1D173`–`U+1D17A`), BOM, tag, or variation selector.
pub const fn is_invisible_or_bidi_or_control(c: char) -> bool {
    let cp = c as u32;
    cp < 0x20
        || cp == 0x7F
        || (cp >= 0x80 && cp <= 0x9F)
        || cp == 0x00AD
        || (cp >= 0x200B && cp <= 0x200F)
        || cp == 0x2028
        || cp == 0x2029
        || (cp >= 0x202A && cp <= 0x202E)
        || (cp >= 0x2060 && cp <= 0x206F)
        || (cp >= 0xFE00 && cp <= 0xFE0F)
        || cp == 0xFEFF
        || (cp >= 0x1D173 && cp <= 0x1D17A)
        || (cp >= 0xE0000 && cp <= 0xE007F)
        || (cp >= 0xE0100 && cp <= 0xE01EF)
}

/// Inspect a raw identifier/text string for invisible/bidi/control/non-ASCII spoofing codepoints.
pub fn classify_audit_text(raw: &str) -> IdentifierAuditFlags {
    let mut contains_invisible_or_bidi = false;
    let mut contains_non_ascii_or_control = false;
    for c in raw.chars() {
        let cp = c as u32;
        if is_invisible_or_bidi_or_control(c) {
            contains_invisible_or_bidi = true;
            contains_non_ascii_or_control = true;
        } else if cp < 0x20 || cp >= 0x7F {
            contains_non_ascii_or_control = true;
        }
    }
    IdentifierAuditFlags {
        contains_invisible_or_bidi,
        contains_non_ascii_or_control,
    }
}

/// Deterministically and injectively escape `raw` into strictly printable ASCII (`0x20..=0x7E`).
///
/// - Backslash `\` is escaped as `\\` so raw `\u{1D173}` can NEVER collide with escaped `U+1D173`.
/// - All control chars (`< 0x20`, `0x7F`), invisible/format/bidi Unicode (`U+1D173`–`U+1D17A`,
///   `U+200B`–`U+200F`, `U+202A`–`U+202E`, `U+2060`–`U+206F`, `U+FEFF`, etc.), and ALL non-ASCII
///   codepoints (`> 0x7F`) are rendered as `\u{XXXX}` (uppercase hex, minimum 4 hex digits).
pub fn escape_audit_text(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for c in raw.chars() {
        let cp = c as u32;
        if c == '\\' {
            out.push_str("\\\\");
        } else if (0x20..=0x7E).contains(&cp) {
            out.push(c);
        } else {
            out.push_str(&format!("\\u{{{cp:04X}}}"));
        }
    }
    out
}

/// Verify that a serialized JSON string consists exclusively of newline (`0x0A`) and printable
/// ASCII bytes (`0x20..=0x7E`), rejecting any raw control byte, DEL, or non-ASCII byte.
pub fn assert_strict_ascii_json(json: &str) -> Result<(), WitnessCheckError> {
    for (idx, &b) in json.as_bytes().iter().enumerate() {
        let ok = b == b'\n' || (0x20..=0x7E).contains(&b);
        if !ok {
            return Err(werr(
                E_SHOW_NON_ASCII_OUTPUT,
                format!("serialized audit JSON contains disallowed byte 0x{b:02X} at offset {idx}"),
            ));
        }
    }
    Ok(())
}

/// Sealed axiom entry inside [`ShowExportAuditReport`] (`Serialize` ONLY, ZERO `Deserialize`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ShowAuditAxiomEntry {
    canonical_name: String,
    type_blake3: String,
    content_blake3: String,
    permitted: bool,
    contains_invisible_or_bidi: bool,
}

impl ShowAuditAxiomEntry {
    pub fn canonical_name(&self) -> &str {
        &self.canonical_name
    }
    pub fn type_blake3(&self) -> &str {
        &self.type_blake3
    }
    pub fn content_blake3(&self) -> &str {
        &self.content_blake3
    }
    pub const fn permitted(&self) -> bool {
        self.permitted
    }
    pub const fn contains_invisible_or_bidi(&self) -> bool {
        self.contains_invisible_or_bidi
    }
}

/// Sealed per-declaration audit entry inside [`ShowExportAuditReport`] (`Serialize` ONLY).
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ShowAuditDeclEntry {
    canonical_name: String,
    kind: &'static str,
    level_params: Vec<String>,
    proof_body_omitted: bool,
    type_blake3: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    value_blake3: Option<String>,
    content_blake3: String,
    direct_dependencies: Vec<String>,
    contains_invisible_or_bidi: bool,
    contains_non_ascii_or_control: bool,
    text_truncated_to_hash: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    type_text: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    value_text: Option<String>,
}

impl ShowAuditDeclEntry {
    pub fn canonical_name(&self) -> &str {
        &self.canonical_name
    }
    pub const fn kind(&self) -> &'static str {
        self.kind
    }
    pub fn level_params(&self) -> &[String] {
        &self.level_params
    }
    pub const fn proof_body_omitted(&self) -> bool {
        self.proof_body_omitted
    }
    pub fn type_blake3(&self) -> &str {
        &self.type_blake3
    }
    pub fn value_blake3(&self) -> Option<&str> {
        self.value_blake3.as_deref()
    }
    pub fn content_blake3(&self) -> &str {
        &self.content_blake3
    }
    pub fn direct_dependencies(&self) -> &[String] {
        &self.direct_dependencies
    }
    pub const fn contains_invisible_or_bidi(&self) -> bool {
        self.contains_invisible_or_bidi
    }
    pub const fn contains_non_ascii_or_control(&self) -> bool {
        self.contains_non_ascii_or_control
    }
    pub const fn text_truncated_to_hash(&self) -> bool {
        self.text_truncated_to_hash
    }
    pub fn type_text(&self) -> Option<&str> {
        self.type_text.as_deref()
    }
    pub fn value_text(&self) -> Option<&str> {
        self.value_text.as_deref()
    }
}

/// Sealed strictly read-only audit report minted SOLELY by [`show_ndjson_export`] or
/// [`show_nld1_export`] (`Serialize` ONLY — ZERO `Deserialize`, ZERO `Default`).
///
/// `admitted`, `spec_verified`, and `independent_kernel_verified` are compile-time ZST
/// [`AlwaysFalseFlag`]s and `read_only_audit` is [`AlwaysTrueFlag`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct ShowExportAuditReport {
    schema: &'static str,
    status: &'static str,
    admitted: AlwaysFalseFlag,
    spec_verified: AlwaysFalseFlag,
    independent_kernel_verified: AlwaysFalseFlag,
    read_only_audit: AlwaysTrueFlag,
    input_format: ShowExportInputFormat,
    hashes_only: bool,
    root_name: String,
    root_kind: &'static str,
    root_statement_blake3: String,
    export_blake3: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    base_closure_blake3: Option<String>,
    cone_blake3: String,
    declaration_count: usize,
    axiom_count: usize,
    forbidden_axiom_count: usize,
    suspicious_identifier_count: usize,
    suspicious_identifiers: Vec<String>,
    axioms: Vec<ShowAuditAxiomEntry>,
    forbidden_axioms: Vec<String>,
    unresolved_base_refs: Vec<String>,
    declarations: Vec<ShowAuditDeclEntry>,
}

impl ShowExportAuditReport {
    pub const fn schema(&self) -> &'static str {
        self.schema
    }
    pub const fn status(&self) -> &'static str {
        self.status
    }
    pub const fn admitted(&self) -> bool {
        self.admitted.as_bool()
    }
    pub const fn spec_verified(&self) -> bool {
        self.spec_verified.as_bool()
    }
    pub const fn independent_kernel_verified(&self) -> bool {
        self.independent_kernel_verified.as_bool()
    }
    pub const fn read_only_audit(&self) -> bool {
        self.read_only_audit.as_bool()
    }
    pub const fn input_format(&self) -> ShowExportInputFormat {
        self.input_format
    }
    pub const fn hashes_only(&self) -> bool {
        self.hashes_only
    }
    pub fn root_name(&self) -> &str {
        &self.root_name
    }
    pub const fn root_kind(&self) -> &'static str {
        self.root_kind
    }
    pub fn root_statement_blake3(&self) -> &str {
        &self.root_statement_blake3
    }
    pub fn export_blake3(&self) -> &str {
        &self.export_blake3
    }
    pub fn base_closure_blake3(&self) -> Option<&str> {
        self.base_closure_blake3.as_deref()
    }
    pub fn cone_blake3(&self) -> &str {
        &self.cone_blake3
    }
    pub const fn declaration_count(&self) -> usize {
        self.declaration_count
    }
    pub const fn axiom_count(&self) -> usize {
        self.axiom_count
    }
    pub const fn forbidden_axiom_count(&self) -> usize {
        self.forbidden_axiom_count
    }
    pub const fn suspicious_identifier_count(&self) -> usize {
        self.suspicious_identifier_count
    }
    pub fn suspicious_identifiers(&self) -> &[String] {
        &self.suspicious_identifiers
    }
    pub fn axioms(&self) -> &[ShowAuditAxiomEntry] {
        &self.axioms
    }
    pub fn forbidden_axioms(&self) -> &[String] {
        &self.forbidden_axioms
    }
    pub fn unresolved_base_refs(&self) -> &[String] {
        &self.unresolved_base_refs
    }
    pub fn declarations(&self) -> &[ShowAuditDeclEntry] {
        &self.declarations
    }

    /// Render the report as pretty-printed JSON and verify every single byte is strictly
    /// printable ASCII (`0x20..=0x7E`) or newline (`0x0A`).
    pub fn to_strict_ascii_json(&self) -> Result<String, WitnessCheckError> {
        let rendered = serde_json::to_string_pretty(self).map_err(|e| {
            werr(
                E_SHOW_NON_ASCII_OUTPUT,
                format!("failed serializing audit report JSON: {e}"),
            )
        })?;
        assert_strict_ascii_json(&rendered)?;
        Ok(rendered)
    }
}

// ============================================================================
// Canonical Hashing Helpers (Bit-Exact Parity Between ExportDag & BinaryDeltaExport)
// ============================================================================

const HINT_TAG_OPAQUE: u8 = 0;
const HINT_TAG_ABBREV: u8 = 1;
const HINT_TAG_REGULAR: u8 = 2;

const QUOT_TAG_TYPE: u8 = 0;
const QUOT_TAG_CTOR: u8 = 1;
const QUOT_TAG_LIFT: u8 = 2;
const QUOT_TAG_IND: u8 = 3;

fn hash_reducibility_hint(hints: ReducibilityHint, hasher: &mut blake3::Hasher) {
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

fn hash_quot_kind(quot_kind: QuotKind, hasher: &mut blake3::Hasher) {
    let tag = match quot_kind {
        QuotKind::Type => QUOT_TAG_TYPE,
        QuotKind::Ctor => QUOT_TAG_CTOR,
        QuotKind::Lift => QUOT_TAG_LIFT,
        QuotKind::Ind => QUOT_TAG_IND,
    };
    hasher.update(&[tag]);
}

/// Hash a 1-based `BinaryDeltaExport` name index into `hasher` with exact `ExportNameArena::hash_into`
/// byte-level parity.
fn hash_delta_name_into(
    delta: &BinaryDeltaExport,
    mut name_idx: u32,
    hasher: &mut blake3::Hasher,
) -> Result<(), WitnessCheckError> {
    let mut chain: Vec<DeltaNameEntry> = Vec::with_capacity(8);
    let mut guard: usize = 0;
    while name_idx != 0 {
        if guard > MAX_DELTA_RECURSION_DEPTH {
            return Err(werr(
                E_SHOW_LIMIT_EXCEEDED,
                "NLD1 name chain exceeded MAX_DELTA_RECURSION_DEPTH",
            ));
        }
        let entry = delta
            .names()
            .get((name_idx.saturating_sub(1)) as usize)
            .copied()
            .ok_or_else(|| {
                werr(
                    E_SHOW_LIMIT_EXCEEDED,
                    format!("NLD1 name index {name_idx} out of bounds"),
                )
            })?;
        chain.push(entry);
        name_idx = match entry {
            DeltaNameEntry::Str { parent, str_idx: _ } => parent,
            DeltaNameEntry::Num { parent, val: _ } => parent,
        };
        guard = guard.saturating_add(1);
    }
    chain.reverse();
    hasher.update(&(chain.len() as u64).to_le_bytes());
    for entry in chain {
        match entry {
            DeltaNameEntry::Str { parent: _, str_idx } => {
                let s = delta.strings().get(str_idx as usize).ok_or_else(|| {
                    werr(
                        E_SHOW_LIMIT_EXCEEDED,
                        format!("NLD1 string index {str_idx} out of bounds"),
                    )
                })?;
                hasher.update(&[1u8]);
                hasher.update(&(s.len() as u64).to_le_bytes());
                hasher.update(s.as_bytes());
            }
            DeltaNameEntry::Num { parent: _, val } => {
                hasher.update(&[2u8]);
                hasher.update(&val.to_le_bytes());
            }
        }
    }
    Ok(())
}

/// Precompute level and expression Merkle digests for a `BinaryDeltaExport` with bit-exact
/// parity against `ExportDag::expr_merkle_digest` (`noble-pcc-optb-level/v1` + `noble-pcc-optb-expr/v2`).
struct DeltaMerkleTables {
    level_digests: Vec<[u8; 32]>,
    expr_digests: Vec<[u8; 32]>,
}

impl DeltaMerkleTables {
    fn build(delta: &BinaryDeltaExport) -> Result<Self, WitnessCheckError> {
        let mut level_digests: Vec<[u8; 32]> = Vec::with_capacity(delta.levels().len().saturating_add(1));
        {
            let mut h = blake3::Hasher::new();
            h.update(b"noble-pcc-optb-level/v1\0zero");
            level_digests.push(*h.finalize().as_bytes());
        }
        for (i, lvl) in delta.levels().iter().enumerate() {
            let cur_1based = i.saturating_add(1);
            let digest = match *lvl {
                DeltaLevel::Succ(a) => {
                    let ad = level_digests.get(a as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 level {cur_1based} succ references out-of-order level {a}"),
                        )
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-level/v1\0succ:");
                    h.update(&ad);
                    *h.finalize().as_bytes()
                }
                DeltaLevel::Max(a, b) => {
                    let ad = level_digests.get(a as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 level {cur_1based} max references out-of-order level {a}"),
                        )
                    })?;
                    let bd = level_digests.get(b as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 level {cur_1based} max references out-of-order level {b}"),
                        )
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-level/v1\0max:");
                    h.update(&ad);
                    h.update(&bd);
                    *h.finalize().as_bytes()
                }
                DeltaLevel::IMax(a, b) => {
                    let ad = level_digests.get(a as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 level {cur_1based} imax references out-of-order level {a}"),
                        )
                    })?;
                    let bd = level_digests.get(b as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 level {cur_1based} imax references out-of-order level {b}"),
                        )
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-level/v1\0imax:");
                    h.update(&ad);
                    h.update(&bd);
                    *h.finalize().as_bytes()
                }
                DeltaLevel::Param(p) => {
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-level/v1\0param:");
                    hash_delta_name_into(delta, p, &mut h)?;
                    *h.finalize().as_bytes()
                }
            };
            level_digests.push(digest);
        }

        let mut expr_digests: Vec<[u8; 32]> = Vec::with_capacity(delta.exprs().len());
        for (i, expr) in delta.exprs().iter().enumerate() {
            let digest = match *expr {
                DeltaExpr::BVar(v) => {
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0bvar:");
                    h.update(&v.to_le_bytes());
                    *h.finalize().as_bytes()
                }
                DeltaExpr::Sort(lid) => {
                    let lh = level_digests.get(lid as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 expr {i} sort references invalid level {lid}"),
                        )
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0sort:");
                    h.update(&lh);
                    *h.finalize().as_bytes()
                }
                DeltaExpr::Const { name, ref us } => {
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0const:");
                    hash_delta_name_into(delta, name, &mut h)?;
                    h.update(&(us.len() as u64).to_le_bytes());
                    for &u in us {
                        let ld = level_digests.get(u as usize).copied().ok_or_else(|| {
                            werr(
                                E_SHOW_LIMIT_EXCEEDED,
                                format!("NLD1 expr {i} const references invalid level {u}"),
                            )
                        })?;
                        h.update(&ld);
                    }
                    *h.finalize().as_bytes()
                }
                DeltaExpr::App { fn_expr, arg_expr } => {
                    let fh = expr_digests.get(fn_expr as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 expr {i} app references invalid fn expr {fn_expr}"),
                        )
                    })?;
                    let ah = expr_digests.get(arg_expr as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 expr {i} app references invalid arg expr {arg_expr}"),
                        )
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0app:");
                    h.update(&fh);
                    h.update(&ah);
                    *h.finalize().as_bytes()
                }
                DeltaExpr::Lam {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                } => {
                    let th = expr_digests.get(ty as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 expr {i} lam references invalid ty expr {ty}"),
                        )
                    })?;
                    let bh = expr_digests.get(body as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 expr {i} lam references invalid body expr {body}"),
                        )
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0lam:");
                    h.update(&th);
                    h.update(&bh);
                    *h.finalize().as_bytes()
                }
                DeltaExpr::ForallE {
                    binder_name: _,
                    binder_info: _,
                    ty,
                    body,
                } => {
                    let th = expr_digests.get(ty as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 expr {i} forallE references invalid ty expr {ty}"),
                        )
                    })?;
                    let bh = expr_digests.get(body as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 expr {i} forallE references invalid body expr {body}"),
                        )
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0forall:");
                    h.update(&th);
                    h.update(&bh);
                    *h.finalize().as_bytes()
                }
                DeltaExpr::LetE {
                    decl_name: _,
                    ty,
                    val,
                    body,
                    nondep: _,
                } => {
                    let th = expr_digests.get(ty as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 expr {i} letE references invalid ty expr {ty}"),
                        )
                    })?;
                    let vh = expr_digests.get(val as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 expr {i} letE references invalid val expr {val}"),
                        )
                    })?;
                    let bh = expr_digests.get(body as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 expr {i} letE references invalid body expr {body}"),
                        )
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0let:");
                    h.update(&th);
                    h.update(&vh);
                    h.update(&bh);
                    *h.finalize().as_bytes()
                }
                DeltaExpr::NatLit(str_idx) => {
                    let s = delta.strings().get(str_idx as usize).ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 expr {i} natLit references invalid string {str_idx}"),
                        )
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0nat:");
                    h.update(&(s.len() as u64).to_le_bytes());
                    h.update(s.as_bytes());
                    *h.finalize().as_bytes()
                }
                DeltaExpr::StrLit(str_idx) => {
                    let s = delta.strings().get(str_idx as usize).ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 expr {i} strLit references invalid string {str_idx}"),
                        )
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0str:");
                    h.update(&(s.len() as u64).to_le_bytes());
                    h.update(s.as_bytes());
                    *h.finalize().as_bytes()
                }
                DeltaExpr::Proj {
                    type_name,
                    idx,
                    struct_expr,
                } => {
                    let sh = expr_digests.get(struct_expr as usize).copied().ok_or_else(|| {
                        werr(
                            E_SHOW_LIMIT_EXCEEDED,
                            format!("NLD1 expr {i} proj references invalid struct expr {struct_expr}"),
                        )
                    })?;
                    let mut h = blake3::Hasher::new();
                    h.update(b"noble-pcc-optb-expr/v2\0proj:");
                    hash_delta_name_into(delta, type_name, &mut h)?;
                    h.update(&idx.to_le_bytes());
                    h.update(&sh);
                    *h.finalize().as_bytes()
                }
            };
            expr_digests.push(digest);
        }

        Ok(Self {
            level_digests,
            expr_digests,
        })
    }

    fn expr_digest(&self, idx: u32) -> Result<[u8; 32], WitnessCheckError> {
        self.expr_digests.get(idx as usize).copied().ok_or_else(|| {
            werr(
                E_SHOW_LIMIT_EXCEEDED,
                format!("NLD1 expression index {idx} out of bounds"),
            )
        })
    }

    fn level_count(&self) -> usize {
        self.level_digests.len()
    }
}

/// Compute the canonical audit `content_blake3` for an `ExportDecl` inside `ExportDag`.
///
/// Explicitly omits `value_expr` for `ExportDeclKind::Thm` (theorem proof body omitted) while
/// hashing every structural field of `ExportDecl` and `ExportDeclDetail` with ZERO `..` wildcards.
fn compute_export_decl_audit_hashes(
    dag: &ExportDag,
    decl: &ExportDecl,
) -> Result<([u8; 32], Option<[u8; 32]>, [u8; 32]), WitnessCheckError> {
    let ExportDecl {
        name,
        kind,
        ref level_params,
        type_expr,
        value_expr,
        ref detail,
    } = *decl;

    let type_digest = dag
        .expr_merkle_digest(type_expr)
        .map_err(|e| werr(e.code, e.message))?;

    let value_digest = match (kind, value_expr) {
        (ExportDeclKind::Thm, _) => None,
        (
            ExportDeclKind::Axiom
            | ExportDeclKind::Def
            | ExportDeclKind::Opaque
            | ExportDeclKind::Quot
            | ExportDeclKind::Ind
            | ExportDeclKind::Ctor
            | ExportDeclKind::Rec,
            Some(v),
        ) => Some(
            dag.expr_merkle_digest(v)
                .map_err(|e| werr(e.code, e.message))?,
        ),
        (
            ExportDeclKind::Axiom
            | ExportDeclKind::Def
            | ExportDeclKind::Opaque
            | ExportDeclKind::Quot
            | ExportDeclKind::Ind
            | ExportDeclKind::Ctor
            | ExportDeclKind::Rec,
            None,
        ) => None,
    };

    let mut hasher = blake3::Hasher::new();
    hasher.update(SHOW_DECL_DIGEST_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(kind.as_str().as_bytes());
    hasher.update(&[0u8]);
    hasher.update(&dag.names().wire_bytes(name));
    hasher.update(&(level_params.len() as u64).to_le_bytes());
    for &lp in level_params {
        hasher.update(&dag.names().wire_bytes(lp));
    }
    hasher.update(&type_digest);
    match value_digest {
        Some(vd) => {
            hasher.update(&[1u8]);
            hasher.update(&vd);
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
            hash_reducibility_hint(hints, &mut hasher);
        }
        ExportDeclDetail::Thm => {
            hasher.update(b"detail:thm\0");
        }
        ExportDeclDetail::Opaque => {
            hasher.update(b"detail:opaque\0");
        }
        ExportDeclDetail::Quot { quot_kind } => {
            hasher.update(b"detail:quot\0");
            hash_quot_kind(quot_kind, &mut hasher);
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
                hasher.update(&dag.names().wire_bytes(a));
            }
            hasher.update(&(ctors.len() as u64).to_le_bytes());
            for &c in ctors {
                hasher.update(&dag.names().wire_bytes(c));
            }
        }
        ExportDeclDetail::Ctor {
            induct,
            cidx,
            num_params,
            num_fields,
        } => {
            hasher.update(b"detail:ctor\0");
            hasher.update(&dag.names().wire_bytes(induct));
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
                hasher.update(&dag.names().wire_bytes(a));
            }
            hasher.update(&(rules.len() as u64).to_le_bytes());
            for rule in rules {
                let ExportRecRule { ctor, nfields, rhs } = *rule;
                hasher.update(&dag.names().wire_bytes(ctor));
                hasher.update(&nfields.to_le_bytes());
                let rhs_d = dag
                    .expr_merkle_digest(rhs)
                    .map_err(|e| werr(e.code, e.message))?;
                hasher.update(&rhs_d);
            }
        }
    }

    Ok((type_digest, value_digest, *hasher.finalize().as_bytes()))
}

/// Compute the canonical audit `content_blake3` for a `DeltaDecl` inside `BinaryDeltaExport`,
/// bit-for-bit identical to [`compute_export_decl_audit_hashes`].
fn compute_delta_decl_audit_hashes(
    delta: &BinaryDeltaExport,
    tables: &DeltaMerkleTables,
    decl: &DeltaDecl,
) -> Result<([u8; 32], Option<[u8; 32]>, [u8; 32]), WitnessCheckError> {
    let DeltaDecl {
        name,
        kind,
        ref level_params,
        type_expr,
        value_expr,
        ref detail,
    } = *decl;

    let type_digest = tables.expr_digest(type_expr)?;
    let value_digest = match (kind, value_expr) {
        (ExportDeclKind::Thm, _) => None,
        (
            ExportDeclKind::Axiom
            | ExportDeclKind::Def
            | ExportDeclKind::Opaque
            | ExportDeclKind::Quot
            | ExportDeclKind::Ind
            | ExportDeclKind::Ctor
            | ExportDeclKind::Rec,
            Some(v),
        ) => Some(tables.expr_digest(v)?),
        (
            ExportDeclKind::Axiom
            | ExportDeclKind::Def
            | ExportDeclKind::Opaque
            | ExportDeclKind::Quot
            | ExportDeclKind::Ind
            | ExportDeclKind::Ctor
            | ExportDeclKind::Rec,
            None,
        ) => None,
    };

    let mut hasher = blake3::Hasher::new();
    hasher.update(SHOW_DECL_DIGEST_DOMAIN.as_bytes());
    hasher.update(&[0u8]);
    hasher.update(kind.as_str().as_bytes());
    hasher.update(&[0u8]);
    hash_delta_name_into(delta, name, &mut hasher)?;
    hasher.update(&(level_params.len() as u64).to_le_bytes());
    for &lp in level_params {
        hash_delta_name_into(delta, lp, &mut hasher)?;
    }
    hasher.update(&type_digest);
    match value_digest {
        Some(vd) => {
            hasher.update(&[1u8]);
            hasher.update(&vd);
        }
        None => {
            hasher.update(&[0u8]);
        }
    }

    match *detail {
        DeltaDeclDetail::Axiom => {
            hasher.update(b"detail:axiom\0");
        }
        DeltaDeclDetail::Def { hints } => {
            hasher.update(b"detail:def\0");
            hash_reducibility_hint(hints, &mut hasher);
        }
        DeltaDeclDetail::Thm => {
            hasher.update(b"detail:thm\0");
        }
        DeltaDeclDetail::Opaque => {
            hasher.update(b"detail:opaque\0");
        }
        DeltaDeclDetail::Quot { quot_kind } => {
            hasher.update(b"detail:quot\0");
            hash_quot_kind(quot_kind, &mut hasher);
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
            hasher.update(b"detail:ind\0");
            hasher.update(&num_params.to_le_bytes());
            hasher.update(&num_indices.to_le_bytes());
            hasher.update(&[u8::from(is_rec), u8::from(is_reflexive)]);
            hasher.update(&num_nested.to_le_bytes());
            hasher.update(&(all.len() as u64).to_le_bytes());
            for &a in all {
                hash_delta_name_into(delta, a, &mut hasher)?;
            }
            hasher.update(&(ctors.len() as u64).to_le_bytes());
            for &c in ctors {
                hash_delta_name_into(delta, c, &mut hasher)?;
            }
        }
        DeltaDeclDetail::Ctor {
            induct,
            cidx,
            num_params,
            num_fields,
        } => {
            hasher.update(b"detail:ctor\0");
            hash_delta_name_into(delta, induct, &mut hasher)?;
            hasher.update(&cidx.to_le_bytes());
            hasher.update(&num_params.to_le_bytes());
            hasher.update(&num_fields.to_le_bytes());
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
            hasher.update(b"detail:rec\0");
            hasher.update(&num_params.to_le_bytes());
            hasher.update(&num_indices.to_le_bytes());
            hasher.update(&num_motives.to_le_bytes());
            hasher.update(&num_minors.to_le_bytes());
            hasher.update(&[u8::from(k)]);
            hasher.update(&(all.len() as u64).to_le_bytes());
            for &a in all {
                hash_delta_name_into(delta, a, &mut hasher)?;
            }
            hasher.update(&(rules.len() as u64).to_le_bytes());
            for rule in rules {
                let DeltaRecRule { ctor, nfields, rhs } = *rule;
                hash_delta_name_into(delta, ctor, &mut hasher)?;
                hasher.update(&nfields.to_le_bytes());
                let rhs_d = tables.expr_digest(rhs)?;
                hasher.update(&rhs_d);
            }
        }
    }

    Ok((type_digest, value_digest, *hasher.finalize().as_bytes()))
}

// ============================================================================
// Dependency Collection (Iterative, Zero Native Recursion)
// ============================================================================

fn collect_export_expr_deps(
    dag: &ExportDag,
    root_expr: u64,
    out: &mut BTreeSet<String>,
) -> Result<(), WitnessCheckError> {
    let mut stack: Vec<u64> = vec![root_expr];
    let mut visited: BTreeSet<u64> = BTreeSet::new();
    while let Some(eid) = stack.pop() {
        if !visited.insert(eid) {
            continue;
        }
        let expr = dag.get_expr(eid).ok_or_else(|| {
            werr(
                E_SHOW_LIMIT_EXCEEDED,
                format!("dangling expression reference id {eid}"),
            )
        })?;
        match *expr {
            ExportExpr::BVar(_) | ExportExpr::Sort(_) | ExportExpr::Lit(_) => {}
            ExportExpr::Const { name, us: _ } => {
                out.insert(dag.names().display(name));
            }
            ExportExpr::App { fn_expr, arg_expr } => {
                stack.push(fn_expr);
                stack.push(arg_expr);
            }
            ExportExpr::Lam {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            }
            | ExportExpr::ForallE {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            } => {
                stack.push(ty);
                stack.push(body);
            }
            ExportExpr::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            } => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            ExportExpr::Proj {
                type_name,
                idx: _,
                struct_expr,
            } => {
                out.insert(dag.names().display(type_name));
                stack.push(struct_expr);
            }
            ExportExpr::MData { inner } => {
                stack.push(inner);
            }
        }
    }
    Ok(())
}

fn collect_export_decl_deps(
    dag: &ExportDag,
    decl: &ExportDecl,
) -> Result<BTreeSet<String>, WitnessCheckError> {
    let ExportDecl {
        name,
        kind: _,
        level_params: _,
        type_expr,
        value_expr,
        ref detail,
    } = *decl;
    let self_name = dag.names().display(name);
    let mut deps = BTreeSet::new();
    collect_export_expr_deps(dag, type_expr, &mut deps)?;
    if let Some(v) = value_expr {
        collect_export_expr_deps(dag, v, &mut deps)?;
    }
    match *detail {
        ExportDeclDetail::Axiom
        | ExportDeclDetail::Def { hints: _ }
        | ExportDeclDetail::Thm
        | ExportDeclDetail::Opaque
        | ExportDeclDetail::Quot { quot_kind: _ } => {}
        ExportDeclDetail::Ind {
            num_params: _,
            num_indices: _,
            ref all,
            ref ctors,
            is_rec: _,
            is_reflexive: _,
            num_nested: _,
        } => {
            for &a in all {
                deps.insert(dag.names().display(a));
            }
            for &c in ctors {
                deps.insert(dag.names().display(c));
            }
        }
        ExportDeclDetail::Ctor {
            induct,
            cidx: _,
            num_params: _,
            num_fields: _,
        } => {
            deps.insert(dag.names().display(induct));
        }
        ExportDeclDetail::Rec {
            ref all,
            num_params: _,
            num_indices: _,
            num_motives: _,
            num_minors: _,
            ref rules,
            k: _,
        } => {
            for &a in all {
                deps.insert(dag.names().display(a));
            }
            for rule in rules {
                let ExportRecRule {
                    ctor,
                    nfields: _,
                    rhs,
                } = *rule;
                deps.insert(dag.names().display(ctor));
                collect_export_expr_deps(dag, rhs, &mut deps)?;
            }
        }
    }
    deps.remove(&self_name);
    Ok(deps)
}

fn collect_delta_expr_deps(
    delta: &BinaryDeltaExport,
    root_expr: u32,
    out: &mut BTreeSet<String>,
) -> Result<(), WitnessCheckError> {
    let mut stack: Vec<u32> = vec![root_expr];
    let mut visited: BTreeSet<u32> = BTreeSet::new();
    while let Some(eid) = stack.pop() {
        if !visited.insert(eid) {
            continue;
        }
        let expr = delta.exprs().get(eid as usize).ok_or_else(|| {
            werr(
                E_SHOW_LIMIT_EXCEEDED,
                format!("NLD1 dangling expression index {eid}"),
            )
        })?;
        match *expr {
            DeltaExpr::BVar(_)
            | DeltaExpr::Sort(_)
            | DeltaExpr::NatLit(_)
            | DeltaExpr::StrLit(_) => {}
            DeltaExpr::Const { name, us: _ } => {
                out.insert(delta.display_name(name));
            }
            DeltaExpr::App { fn_expr, arg_expr } => {
                stack.push(fn_expr);
                stack.push(arg_expr);
            }
            DeltaExpr::Lam {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            }
            | DeltaExpr::ForallE {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            } => {
                stack.push(ty);
                stack.push(body);
            }
            DeltaExpr::LetE {
                decl_name: _,
                ty,
                val,
                body,
                nondep: _,
            } => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            DeltaExpr::Proj {
                type_name,
                idx: _,
                struct_expr,
            } => {
                out.insert(delta.display_name(type_name));
                stack.push(struct_expr);
            }
        }
    }
    Ok(())
}

fn collect_delta_decl_deps(
    delta: &BinaryDeltaExport,
    decl: &DeltaDecl,
) -> Result<BTreeSet<String>, WitnessCheckError> {
    let DeltaDecl {
        name,
        kind: _,
        level_params: _,
        type_expr,
        value_expr,
        ref detail,
    } = *decl;
    let self_name = delta.display_name(name);
    let mut deps = BTreeSet::new();
    collect_delta_expr_deps(delta, type_expr, &mut deps)?;
    if let Some(v) = value_expr {
        collect_delta_expr_deps(delta, v, &mut deps)?;
    }
    match *detail {
        DeltaDeclDetail::Axiom
        | DeltaDeclDetail::Def { hints: _ }
        | DeltaDeclDetail::Thm
        | DeltaDeclDetail::Opaque
        | DeltaDeclDetail::Quot { quot_kind: _ } => {}
        DeltaDeclDetail::Ind {
            num_params: _,
            num_indices: _,
            ref all,
            ref ctors,
            is_rec: _,
            is_reflexive: _,
            num_nested: _,
        } => {
            for &a in all {
                deps.insert(delta.display_name(a));
            }
            for &c in ctors {
                deps.insert(delta.display_name(c));
            }
        }
        DeltaDeclDetail::Ctor {
            induct,
            cidx: _,
            num_params: _,
            num_fields: _,
        } => {
            deps.insert(delta.display_name(induct));
        }
        DeltaDeclDetail::Rec {
            ref all,
            num_params: _,
            num_indices: _,
            num_motives: _,
            num_minors: _,
            ref rules,
            k: _,
        } => {
            for &a in all {
                deps.insert(delta.display_name(a));
            }
            for rule in rules {
                let DeltaRecRule {
                    ctor,
                    nfields: _,
                    rhs,
                } = *rule;
                deps.insert(delta.display_name(ctor));
                collect_delta_expr_deps(delta, rhs, &mut deps)?;
            }
        }
    }
    deps.remove(&self_name);
    Ok(deps)
}

// ============================================================================
// Bounded Iterative ASCII-Escaped Canonical Expression Formatter
// ============================================================================

enum PrintFrame {
    Emit(&'static str),
    EmitOwned(String),
    Expr(u64, usize),
}

fn format_export_level(dag: &ExportDag, lid: u64, budget: &mut usize) -> Option<String> {
    enum LFrame {
        Lit(&'static str),
        Lvl(u64, usize),
    }
    let mut stack = vec![LFrame::Lvl(lid, 0)];
    let mut out = String::new();
    while let Some(frame) = stack.pop() {
        match frame {
            LFrame::Lit(s) => out.push_str(s),
            LFrame::Lvl(id, depth) => {
                if depth > MAX_NOSTD_EXPR_DEPTH || *budget == 0 {
                    return None;
                }
                *budget = budget.saturating_sub(1);
                let lvl = dag.get_level(id)?;
                match lvl {
                    ExportLevel::Zero => out.push('0'),
                    ExportLevel::Succ(a) => {
                        stack.push(LFrame::Lit(")"));
                        stack.push(LFrame::Lvl(a, depth.saturating_add(1)));
                        out.push_str("(succ ");
                    }
                    ExportLevel::Max(a, b) => {
                        stack.push(LFrame::Lit(")"));
                        stack.push(LFrame::Lvl(b, depth.saturating_add(1)));
                        stack.push(LFrame::Lit(" "));
                        stack.push(LFrame::Lvl(a, depth.saturating_add(1)));
                        out.push_str("(max ");
                    }
                    ExportLevel::IMax(a, b) => {
                        stack.push(LFrame::Lit(")"));
                        stack.push(LFrame::Lvl(b, depth.saturating_add(1)));
                        stack.push(LFrame::Lit(" "));
                        stack.push(LFrame::Lvl(a, depth.saturating_add(1)));
                        out.push_str("(imax ");
                    }
                    ExportLevel::Param(p) => {
                        out.push_str(&escape_audit_text(&dag.names().display(p)));
                    }
                }
            }
        }
    }
    Some(out)
}

fn format_delta_level(delta: &BinaryDeltaExport, lid: u32, budget: &mut usize) -> Option<String> {
    enum LFrame {
        Lit(&'static str),
        Lvl(u32, usize),
    }
    let mut stack = vec![LFrame::Lvl(lid, 0)];
    let mut out = String::new();
    while let Some(frame) = stack.pop() {
        match frame {
            LFrame::Lit(s) => out.push_str(s),
            LFrame::Lvl(id, depth) => {
                if depth > MAX_DELTA_RECURSION_DEPTH || *budget == 0 {
                    return None;
                }
                *budget = budget.saturating_sub(1);
                if id == 0 {
                    out.push('0');
                    continue;
                }
                let lvl = delta.levels().get((id.saturating_sub(1)) as usize).copied()?;
                match lvl {
                    DeltaLevel::Succ(a) => {
                        stack.push(LFrame::Lit(")"));
                        stack.push(LFrame::Lvl(a, depth.saturating_add(1)));
                        out.push_str("(succ ");
                    }
                    DeltaLevel::Max(a, b) => {
                        stack.push(LFrame::Lit(")"));
                        stack.push(LFrame::Lvl(b, depth.saturating_add(1)));
                        stack.push(LFrame::Lit(" "));
                        stack.push(LFrame::Lvl(a, depth.saturating_add(1)));
                        out.push_str("(max ");
                    }
                    DeltaLevel::IMax(a, b) => {
                        stack.push(LFrame::Lit(")"));
                        stack.push(LFrame::Lvl(b, depth.saturating_add(1)));
                        stack.push(LFrame::Lit(" "));
                        stack.push(LFrame::Lvl(a, depth.saturating_add(1)));
                        out.push_str("(imax ");
                    }
                    DeltaLevel::Param(p) => {
                        out.push_str(&escape_audit_text(&delta.display_name(p)));
                    }
                }
            }
        }
    }
    Some(out)
}

fn binder_delimiters(bi: BinderInfo) -> (&'static str, &'static str) {
    match bi {
        BinderInfo::Default => ("(", ")"),
        BinderInfo::Implicit => ("{", "}"),
        BinderInfo::StrictImplicit => ("{{", "}}"),
        BinderInfo::InstImplicit => ("[", "]"),
    }
}

fn binder_delimiters_u8(bi: u8) -> (&'static str, &'static str) {
    match bi {
        1 => ("{", "}"),
        2 => ("{{", "}}"),
        3 => ("[", "]"),
        _ => ("(", ")"),
    }
}

fn format_export_expr_bounded(dag: &ExportDag, root: u64) -> Option<String> {
    let mut budget = MAX_SHOW_PRINT_NODES;
    let mut stack = vec![PrintFrame::Expr(root, 0)];
    let mut out = String::new();
    while let Some(frame) = stack.pop() {
        match frame {
            PrintFrame::Emit(s) => out.push_str(s),
            PrintFrame::EmitOwned(s) => out.push_str(&s),
            PrintFrame::Expr(eid, depth) => {
                if depth > MAX_NOSTD_EXPR_DEPTH || budget == 0 {
                    return None;
                }
                budget = budget.saturating_sub(1);
                let expr = dag.get_expr(eid)?;
                match *expr {
                    ExportExpr::BVar(v) => out.push_str(&format!("#{v}")),
                    ExportExpr::Sort(lid) => {
                        let lvl = format_export_level(dag, lid, &mut budget)?;
                        out.push_str(&format!("(Sort {lvl})"));
                    }
                    ExportExpr::Const { name, ref us } => {
                        let fq = escape_audit_text(&dag.names().display(name));
                        out.push_str(&fq);
                        if !us.is_empty() {
                            out.push_str(".{");
                            for (idx, &u) in us.iter().enumerate() {
                                if idx > 0 {
                                    out.push_str(", ");
                                }
                                let ls = format_export_level(dag, u, &mut budget)?;
                                out.push_str(&ls);
                            }
                            out.push('}');
                        }
                    }
                    ExportExpr::App { fn_expr, arg_expr } => {
                        let next_d = depth.saturating_add(1);
                        stack.push(PrintFrame::Emit(")"));
                        stack.push(PrintFrame::Expr(arg_expr, next_d));
                        stack.push(PrintFrame::Emit(" "));
                        stack.push(PrintFrame::Expr(fn_expr, next_d));
                        out.push('(');
                    }
                    ExportExpr::Lam {
                        binder_name,
                        binder_info,
                        ty,
                        body,
                    } => {
                        let next_d = depth.saturating_add(1);
                        let (l, r) = binder_delimiters(binder_info);
                        let bname = escape_audit_text(&dag.names().display(binder_name));
                        let bname_disp = if bname.is_empty() { "_".to_string() } else { bname };
                        stack.push(PrintFrame::Emit(")"));
                        stack.push(PrintFrame::Expr(body, next_d));
                        stack.push(PrintFrame::Emit(" => "));
                        stack.push(PrintFrame::Emit(r));
                        stack.push(PrintFrame::Expr(ty, next_d));
                        stack.push(PrintFrame::Emit(" : "));
                        stack.push(PrintFrame::EmitOwned(bname_disp));
                        stack.push(PrintFrame::Emit(l));
                        out.push_str("(fun ");
                    }
                    ExportExpr::ForallE {
                        binder_name,
                        binder_info,
                        ty,
                        body,
                    } => {
                        let next_d = depth.saturating_add(1);
                        let (l, r) = binder_delimiters(binder_info);
                        let bname = escape_audit_text(&dag.names().display(binder_name));
                        let bname_disp = if bname.is_empty() { "_".to_string() } else { bname };
                        stack.push(PrintFrame::Emit(")"));
                        stack.push(PrintFrame::Expr(body, next_d));
                        stack.push(PrintFrame::Emit(", "));
                        stack.push(PrintFrame::Emit(r));
                        stack.push(PrintFrame::Expr(ty, next_d));
                        stack.push(PrintFrame::Emit(" : "));
                        stack.push(PrintFrame::EmitOwned(bname_disp));
                        stack.push(PrintFrame::Emit(l));
                        out.push_str("(forall ");
                    }
                    ExportExpr::LetE {
                        decl_name,
                        ty,
                        val,
                        body,
                        nondep: _,
                    } => {
                        let next_d = depth.saturating_add(1);
                        let dname = escape_audit_text(&dag.names().display(decl_name));
                        let dname_disp = if dname.is_empty() { "_".to_string() } else { dname };
                        stack.push(PrintFrame::Emit(")"));
                        stack.push(PrintFrame::Expr(body, next_d));
                        stack.push(PrintFrame::Emit(" in "));
                        stack.push(PrintFrame::Expr(val, next_d));
                        stack.push(PrintFrame::Emit(" := "));
                        stack.push(PrintFrame::Expr(ty, next_d));
                        stack.push(PrintFrame::Emit(" : "));
                        stack.push(PrintFrame::EmitOwned(dname_disp));
                        out.push_str("(let ");
                    }
                    ExportExpr::Lit(ExportLit::NatVal(ref s)) => {
                        out.push_str(&escape_audit_text(s));
                    }
                    ExportExpr::Lit(ExportLit::StrVal(ref s)) => {
                        out.push('"');
                        out.push_str(&escape_audit_text(s));
                        out.push('"');
                    }
                    ExportExpr::Proj {
                        type_name,
                        idx,
                        struct_expr,
                    } => {
                        let next_d = depth.saturating_add(1);
                        let fq = escape_audit_text(&dag.names().display(type_name));
                        stack.push(PrintFrame::Emit(")"));
                        stack.push(PrintFrame::Expr(struct_expr, next_d));
                        out.push_str(&format!("(proj {fq}.{idx} "));
                    }
                    ExportExpr::MData { inner } => {
                        stack.push(PrintFrame::Expr(inner, depth.saturating_add(1)));
                    }
                }
            }
        }
    }
    Some(out)
}

fn format_delta_expr_bounded(delta: &BinaryDeltaExport, root: u32) -> Option<String> {
    let mut budget = MAX_SHOW_PRINT_NODES;
    let mut stack = vec![PrintFrame::Expr(u64::from(root), 0)];
    let mut out = String::new();
    while let Some(frame) = stack.pop() {
        match frame {
            PrintFrame::Emit(s) => out.push_str(s),
            PrintFrame::EmitOwned(s) => out.push_str(&s),
            PrintFrame::Expr(eid, depth) => {
                if depth > MAX_DELTA_RECURSION_DEPTH || budget == 0 {
                    return None;
                }
                budget = budget.saturating_sub(1);
                let expr = delta.exprs().get(eid as usize)?;
                match *expr {
                    DeltaExpr::BVar(v) => out.push_str(&format!("#{v}")),
                    DeltaExpr::Sort(lid) => {
                        let lvl = format_delta_level(delta, lid, &mut budget)?;
                        out.push_str(&format!("(Sort {lvl})"));
                    }
                    DeltaExpr::Const { name, ref us } => {
                        let fq = escape_audit_text(&delta.display_name(name));
                        out.push_str(&fq);
                        if !us.is_empty() {
                            out.push_str(".{");
                            for (idx, &u) in us.iter().enumerate() {
                                if idx > 0 {
                                    out.push_str(", ");
                                }
                                let ls = format_delta_level(delta, u, &mut budget)?;
                                out.push_str(&ls);
                            }
                            out.push('}');
                        }
                    }
                    DeltaExpr::App { fn_expr, arg_expr } => {
                        let next_d = depth.saturating_add(1);
                        stack.push(PrintFrame::Emit(")"));
                        stack.push(PrintFrame::Expr(u64::from(arg_expr), next_d));
                        stack.push(PrintFrame::Emit(" "));
                        stack.push(PrintFrame::Expr(u64::from(fn_expr), next_d));
                        out.push('(');
                    }
                    DeltaExpr::Lam {
                        binder_name,
                        binder_info,
                        ty,
                        body,
                    } => {
                        let next_d = depth.saturating_add(1);
                        let (l, r) = binder_delimiters_u8(binder_info);
                        let bname = escape_audit_text(&delta.display_name(binder_name));
                        let bname_disp = if bname.is_empty() { "_".to_string() } else { bname };
                        stack.push(PrintFrame::Emit(")"));
                        stack.push(PrintFrame::Expr(u64::from(body), next_d));
                        stack.push(PrintFrame::Emit(" => "));
                        stack.push(PrintFrame::Emit(r));
                        stack.push(PrintFrame::Expr(u64::from(ty), next_d));
                        stack.push(PrintFrame::Emit(" : "));
                        stack.push(PrintFrame::EmitOwned(bname_disp));
                        stack.push(PrintFrame::Emit(l));
                        out.push_str("(fun ");
                    }
                    DeltaExpr::ForallE {
                        binder_name,
                        binder_info,
                        ty,
                        body,
                    } => {
                        let next_d = depth.saturating_add(1);
                        let (l, r) = binder_delimiters_u8(binder_info);
                        let bname = escape_audit_text(&delta.display_name(binder_name));
                        let bname_disp = if bname.is_empty() { "_".to_string() } else { bname };
                        stack.push(PrintFrame::Emit(")"));
                        stack.push(PrintFrame::Expr(u64::from(body), next_d));
                        stack.push(PrintFrame::Emit(", "));
                        stack.push(PrintFrame::Emit(r));
                        stack.push(PrintFrame::Expr(u64::from(ty), next_d));
                        stack.push(PrintFrame::Emit(" : "));
                        stack.push(PrintFrame::EmitOwned(bname_disp));
                        stack.push(PrintFrame::Emit(l));
                        out.push_str("(forall ");
                    }
                    DeltaExpr::LetE {
                        decl_name,
                        ty,
                        val,
                        body,
                        nondep: _,
                    } => {
                        let next_d = depth.saturating_add(1);
                        let dname = escape_audit_text(&delta.display_name(decl_name));
                        let dname_disp = if dname.is_empty() { "_".to_string() } else { dname };
                        stack.push(PrintFrame::Emit(")"));
                        stack.push(PrintFrame::Expr(u64::from(body), next_d));
                        stack.push(PrintFrame::Emit(" in "));
                        stack.push(PrintFrame::Expr(u64::from(val), next_d));
                        stack.push(PrintFrame::Emit(" := "));
                        stack.push(PrintFrame::Expr(u64::from(ty), next_d));
                        stack.push(PrintFrame::Emit(" : "));
                        stack.push(PrintFrame::EmitOwned(dname_disp));
                        out.push_str("(let ");
                    }
                    DeltaExpr::NatLit(str_idx) => {
                        let s = delta.strings().get(str_idx as usize)?;
                        out.push_str(&escape_audit_text(s));
                    }
                    DeltaExpr::StrLit(str_idx) => {
                        let s = delta.strings().get(str_idx as usize)?;
                        out.push('"');
                        out.push_str(&escape_audit_text(s));
                        out.push('"');
                    }
                    DeltaExpr::Proj {
                        type_name,
                        idx,
                        struct_expr,
                    } => {
                        let next_d = depth.saturating_add(1);
                        let fq = escape_audit_text(&delta.display_name(type_name));
                        stack.push(PrintFrame::Emit(")"));
                        stack.push(PrintFrame::Expr(u64::from(struct_expr), next_d));
                        out.push_str(&format!("(proj {fq}.{idx} "));
                    }
                }
            }
        }
    }
    Some(out)
}

// ============================================================================
// Unified Transitive Cone Builder (NDJSON + NLD1)
// ============================================================================

struct RawDeclNode {
    raw_name: String,
    kind: ExportDeclKind,
    raw_level_params: Vec<String>,
    type_digest: [u8; 32],
    value_digest: Option<[u8; 32]>,
    content_digest: [u8; 32],
    direct_deps: BTreeSet<String>,
    type_text: Option<String>,
    value_text: Option<String>,
    text_truncated_to_hash: bool,
}

fn build_export_decl_node(
    dag: &ExportDag,
    decl: &ExportDecl,
    hashes_only: bool,
) -> Result<RawDeclNode, WitnessCheckError> {
    let raw_name = dag.names().display(decl.name);
    let raw_level_params = decl
        .level_params
        .iter()
        .map(|&lp| dag.names().display(lp))
        .collect();
    let (type_digest, value_digest, content_digest) = compute_export_decl_audit_hashes(dag, decl)?;
    let direct_deps = collect_export_decl_deps(dag, decl)?;
    let (type_text, value_text, text_truncated_to_hash) = if hashes_only {
        (None, None, false)
    } else {
        let t_txt = format_export_expr_bounded(dag, decl.type_expr);
        let mut truncated = t_txt.is_none();
        let v_txt = match (decl.kind, decl.value_expr) {
            (ExportDeclKind::Thm, _) => None,
            (
                ExportDeclKind::Axiom
                | ExportDeclKind::Def
                | ExportDeclKind::Opaque
                | ExportDeclKind::Quot
                | ExportDeclKind::Ind
                | ExportDeclKind::Ctor
                | ExportDeclKind::Rec,
                Some(v),
            ) => {
                let rendered = format_export_expr_bounded(dag, v);
                if rendered.is_none() {
                    truncated = true;
                }
                rendered
            }
            (
                ExportDeclKind::Axiom
                | ExportDeclKind::Def
                | ExportDeclKind::Opaque
                | ExportDeclKind::Quot
                | ExportDeclKind::Ind
                | ExportDeclKind::Ctor
                | ExportDeclKind::Rec,
                None,
            ) => None,
        };
        (t_txt, v_txt, truncated)
    };
    Ok(RawDeclNode {
        raw_name,
        kind: decl.kind,
        raw_level_params,
        type_digest,
        value_digest,
        content_digest,
        direct_deps,
        type_text,
        value_text,
        text_truncated_to_hash,
    })
}

fn build_delta_decl_node(
    delta: &BinaryDeltaExport,
    tables: &DeltaMerkleTables,
    decl: &DeltaDecl,
    hashes_only: bool,
) -> Result<RawDeclNode, WitnessCheckError> {
    let raw_name = delta.display_name(decl.name);
    let raw_level_params = decl
        .level_params
        .iter()
        .map(|&lp| delta.display_name(lp))
        .collect();
    let (type_digest, value_digest, content_digest) =
        compute_delta_decl_audit_hashes(delta, tables, decl)?;
    let direct_deps = collect_delta_decl_deps(delta, decl)?;
    let (type_text, value_text, text_truncated_to_hash) = if hashes_only {
        (None, None, false)
    } else {
        let t_txt = format_delta_expr_bounded(delta, decl.type_expr);
        let mut truncated = t_txt.is_none();
        let v_txt = match (decl.kind, decl.value_expr) {
            (ExportDeclKind::Thm, _) => None,
            (
                ExportDeclKind::Axiom
                | ExportDeclKind::Def
                | ExportDeclKind::Opaque
                | ExportDeclKind::Quot
                | ExportDeclKind::Ind
                | ExportDeclKind::Ctor
                | ExportDeclKind::Rec,
                Some(v),
            ) => {
                let rendered = format_delta_expr_bounded(delta, v);
                if rendered.is_none() {
                    truncated = true;
                }
                rendered
            }
            (
                ExportDeclKind::Axiom
                | ExportDeclKind::Def
                | ExportDeclKind::Opaque
                | ExportDeclKind::Quot
                | ExportDeclKind::Ind
                | ExportDeclKind::Ctor
                | ExportDeclKind::Rec,
                None,
            ) => None,
        };
        (t_txt, v_txt, truncated)
    };
    Ok(RawDeclNode {
        raw_name,
        kind: decl.kind,
        raw_level_params,
        type_digest,
        value_digest,
        content_digest,
        direct_deps,
        type_text,
        value_text,
        text_truncated_to_hash,
    })
}

#[derive(Clone, Copy)]
enum DeclSourceRef {
    BaseExport(u32),
    DeltaIdx(usize),
}

fn assemble_audit_report(
    input_format: ShowExportInputFormat,
    hashes_only: bool,
    export_blake3: [u8; 32],
    base_closure_blake3: Option<[u8; 32]>,
    root: &str,
    base_dag: Option<&ExportDag>,
    delta: Option<(&BinaryDeltaExport, &DeltaMerkleTables)>,
    allow_unresolved_base_refs: bool,
) -> Result<ShowExportAuditReport, WitnessCheckError> {
    // Build exact canonical-name lookup table, rejecting any shadowed declaration names.
    let mut decl_index: BTreeMap<String, DeclSourceRef> = BTreeMap::new();
    if let Some(dag) = base_dag {
        for &nm in dag.decl_order() {
            let fq = dag.names().display(nm);
            if decl_index.insert(fq.clone(), DeclSourceRef::BaseExport(nm)).is_some() {
                return Err(werr(
                    E_SHOW_SHADOWED_DECL,
                    format!(
                        "duplicate canonical declaration `{}` in export DAG",
                        escape_audit_text(&fq)
                    ),
                ));
            }
        }
    }
    if let Some((d, _)) = delta {
        for (idx, decl) in d.decls().iter().enumerate() {
            let fq = d.display_name(decl.name);
            if decl_index.insert(fq.clone(), DeclSourceRef::DeltaIdx(idx)).is_some() {
                return Err(werr(
                    E_SHOW_SHADOWED_DECL,
                    format!(
                        "NLD1 delta declaration `{}` shadows an existing declaration",
                        escape_audit_text(&fq)
                    ),
                ));
            }
        }
    }

    if !decl_index.contains_key(root) {
        return Err(werr(
            E_SHOW_ROOT_NOT_FOUND,
            format!(
                "requested --show root `{}` absent from export (exact fully-qualified canonical name required)",
                escape_audit_text(root)
            ),
        ));
    }

    // Iterative post-order DFS: dependencies appear before dependents, ties broken by canonical name.
    let mut built_nodes: BTreeMap<String, RawDeclNode> = BTreeMap::new();
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut ordered_names: Vec<String> = Vec::new();
    let mut unresolved_base_raw: BTreeSet<String> = BTreeSet::new();
    let mut work: Vec<(String, bool)> = vec![(root.to_string(), false)];

    while let Some((cur_name, after_deps)) = work.pop() {
        if after_deps {
            ordered_names.push(cur_name);
            continue;
        }
        if !visited.insert(cur_name.clone()) {
            continue;
        }
        if visited.len() > MAX_SHOW_CONE_DECLS {
            return Err(werr(
                E_SHOW_LIMIT_EXCEEDED,
                format!("transitive cone exceeded {MAX_SHOW_CONE_DECLS} declarations"),
            ));
        }

        let src = match decl_index.get(&cur_name).copied() {
            Some(s) => s,
            None => {
                if allow_unresolved_base_refs {
                    unresolved_base_raw.insert(cur_name);
                    continue;
                }
                return Err(werr(
                    E_SHOW_DANGLING_CONST,
                    format!(
                        "reachable constant `{}` absent from export",
                        escape_audit_text(&cur_name)
                    ),
                ));
            }
        };

        let node = match src {
            DeclSourceRef::BaseExport(nm) => {
                let dag = base_dag.ok_or_else(|| {
                    werr(E_SHOW_DANGLING_CONST, "internal error: missing base ExportDag")
                })?;
                let decl = dag.get_decl(nm).ok_or_else(|| {
                    werr(
                        E_SHOW_DANGLING_CONST,
                        format!("declaration `{}` missing in ExportDag", escape_audit_text(&cur_name)),
                    )
                })?;
                build_export_decl_node(dag, decl, hashes_only)?
            }
            DeclSourceRef::DeltaIdx(idx) => {
                let (d, tables) = delta.ok_or_else(|| {
                    werr(E_SHOW_DANGLING_CONST, "internal error: missing BinaryDeltaExport")
                })?;
                let decl = d.decls().get(idx).ok_or_else(|| {
                    werr(
                        E_SHOW_DANGLING_CONST,
                        format!("delta declaration index {idx} out of bounds"),
                    )
                })?;
                build_delta_decl_node(d, tables, decl, hashes_only)?
            }
        };

        let deps_rev: Vec<String> = node.direct_deps.iter().rev().cloned().collect();
        built_nodes.insert(cur_name.clone(), node);
        work.push((cur_name, true));
        for dep in deps_rev {
            if !visited.contains(&dep) {
                work.push((dep, false));
            }
        }
    }

    let mut declarations: Vec<ShowAuditDeclEntry> = Vec::with_capacity(ordered_names.len());
    let mut axioms: Vec<ShowAuditAxiomEntry> = Vec::new();
    let mut forbidden_axioms: Vec<String> = Vec::new();
    let mut suspicious_identifiers: BTreeSet<String> = BTreeSet::new();

    let mut cone_hasher = blake3::Hasher::new();
    cone_hasher.update(SHOW_CONE_DIGEST_DOMAIN.as_bytes());
    cone_hasher.update(&[0u8]);
    cone_hasher.update(&(ordered_names.len() as u64).to_le_bytes());

    let mut root_kind: Option<&'static str> = None;
    let mut root_statement_blake3: Option<String> = None;

    for raw_name in &ordered_names {
        let node = built_nodes.get(raw_name).ok_or_else(|| {
            werr(
                E_SHOW_DANGLING_CONST,
                format!("internal error: missing built node `{}`", escape_audit_text(raw_name)),
            )
        })?;
        let flags = classify_audit_text(&node.raw_name);
        let escaped_name = escape_audit_text(&node.raw_name);
        if flags.contains_invisible_or_bidi || flags.contains_non_ascii_or_control {
            suspicious_identifiers.insert(escaped_name.clone());
        }

        let mut escaped_lps = Vec::with_capacity(node.raw_level_params.len());
        for lp in &node.raw_level_params {
            let lp_flags = classify_audit_text(lp);
            let esc_lp = escape_audit_text(lp);
            if lp_flags.contains_invisible_or_bidi || lp_flags.contains_non_ascii_or_control {
                suspicious_identifiers.insert(format!("{escaped_name}::<level:{esc_lp}>"));
            }
            escaped_lps.push(esc_lp);
        }

        let escaped_deps: Vec<String> = node
            .direct_deps
            .iter()
            .map(|d| escape_audit_text(d))
            .collect();

        let type_hex = encode_hex(&node.type_digest);
        let value_hex = node.value_digest.map(|d| encode_hex(&d));
        let content_hex = encode_hex(&node.content_digest);
        let proof_body_omitted = node.kind == ExportDeclKind::Thm;

        cone_hasher.update(node.kind.as_str().as_bytes());
        cone_hasher.update(&[0u8]);
        cone_hasher.update(&(node.raw_name.len() as u64).to_le_bytes());
        cone_hasher.update(node.raw_name.as_bytes());
        cone_hasher.update(&node.content_digest);

        if raw_name == root {
            root_kind = Some(node.kind.as_str());
            root_statement_blake3 = Some(content_hex.clone());
        }

        if node.kind == ExportDeclKind::Axiom {
            let permitted = NOSTD_PERMITTED_AXIOMS.contains(&node.raw_name.as_str());
            if !permitted {
                forbidden_axioms.push(escaped_name.clone());
            }
            axioms.push(ShowAuditAxiomEntry {
                canonical_name: escaped_name.clone(),
                type_blake3: type_hex.clone(),
                content_blake3: content_hex.clone(),
                permitted,
                contains_invisible_or_bidi: flags.contains_invisible_or_bidi,
            });
        }

        declarations.push(ShowAuditDeclEntry {
            canonical_name: escaped_name,
            kind: node.kind.as_str(),
            level_params: escaped_lps,
            proof_body_omitted,
            type_blake3: type_hex,
            value_blake3: value_hex,
            content_blake3: content_hex,
            direct_dependencies: escaped_deps,
            contains_invisible_or_bidi: flags.contains_invisible_or_bidi,
            contains_non_ascii_or_control: flags.contains_non_ascii_or_control,
            text_truncated_to_hash: node.text_truncated_to_hash,
            type_text: node.type_text.clone(),
            value_text: node.value_text.clone(),
        });
    }

    // Sort axioms and forbidden_axioms deterministically by canonical name.
    axioms.sort_by(|a, b| a.canonical_name.cmp(&b.canonical_name));
    forbidden_axioms.sort();

    let mut unresolved_base_refs = Vec::with_capacity(unresolved_base_raw.len());
    for raw_ref in &unresolved_base_raw {
        let ref_flags = classify_audit_text(raw_ref);
        let esc = escape_audit_text(raw_ref);
        if ref_flags.contains_invisible_or_bidi || ref_flags.contains_non_ascii_or_control {
            suspicious_identifiers.insert(esc.clone());
        }
        unresolved_base_refs.push(esc);
    }

    cone_hasher.update(&(unresolved_base_raw.len() as u64).to_le_bytes());
    for raw_ref in &unresolved_base_raw {
        cone_hasher.update(&(raw_ref.len() as u64).to_le_bytes());
        cone_hasher.update(raw_ref.as_bytes());
    }

    let cone_blake3 = encode_hex(cone_hasher.finalize().as_bytes());
    let root_kind = root_kind.ok_or_else(|| {
        werr(
            E_SHOW_ROOT_NOT_FOUND,
            format!("root `{}` missing from assembled cone", escape_audit_text(root)),
        )
    })?;
    let root_statement_blake3 = root_statement_blake3.ok_or_else(|| {
        werr(
            E_SHOW_ROOT_NOT_FOUND,
            format!("root `{}` digest missing", escape_audit_text(root)),
        )
    })?;

    let suspicious_list: Vec<String> = suspicious_identifiers.into_iter().collect();

    Ok(ShowExportAuditReport {
        schema: SHOW_EXPORT_SCHEMA,
        status: SHOW_EXPORT_READ_ONLY_STATUS,
        admitted: AlwaysFalseFlag,
        spec_verified: AlwaysFalseFlag,
        independent_kernel_verified: AlwaysFalseFlag,
        read_only_audit: AlwaysTrueFlag,
        input_format,
        hashes_only,
        root_name: escape_audit_text(root),
        root_kind,
        root_statement_blake3,
        export_blake3: encode_hex(&export_blake3),
        base_closure_blake3: base_closure_blake3.map(|b| encode_hex(&b)),
        cone_blake3,
        declaration_count: declarations.len(),
        axiom_count: axioms.len(),
        forbidden_axiom_count: forbidden_axioms.len(),
        suspicious_identifier_count: suspicious_list.len(),
        suspicious_identifiers: suspicious_list,
        axioms,
        forbidden_axioms,
        unresolved_base_refs,
        declarations,
    })
}

/// Strictly read-only standalone audit of an Option B NDJSON export rooted at exact canonical
/// declaration name `root`.
pub fn show_ndjson_export(
    raw_ndjson: &[u8],
    root: &str,
    hashes_only: bool,
    max_bytes: usize,
) -> Result<ShowExportAuditReport, WitnessCheckError> {
    let dag = ExportDag::parse_ndjson(raw_ndjson, max_bytes).map_err(|e| werr(e.code, e.message))?;
    assemble_audit_report(
        ShowExportInputFormat::OptionBNdjson,
        hashes_only,
        dag.raw_blake3(),
        None,
        root,
        Some(&dag),
        None,
        false,
    )
}

/// Strictly read-only standalone audit of an `NLD1` binary Merkle-delta export rooted at exact
/// canonical declaration name `root`, optionally layered over a `--base-ndjson` export.
pub fn show_nld1_export(
    raw_nld1: &[u8],
    base_ndjson: Option<&[u8]>,
    root: &str,
    hashes_only: bool,
    max_bytes: usize,
) -> Result<ShowExportAuditReport, WitnessCheckError> {
    let nld1_cap = max_bytes.min(MAX_DELTA_WIRE_BYTES);
    let delta = decode_binary_delta_export_with_limit(raw_nld1, nld1_cap)
        .map_err(|e| werr(e.code, e.message))?;
    let tables = DeltaMerkleTables::build(&delta)?;
    let _ = tables.level_count();
    let raw_blake3 = *blake3::hash(raw_nld1).as_bytes();

    match base_ndjson {
        Some(base_bytes) => {
            let base_dag = ExportDag::parse_ndjson(base_bytes, max_bytes)
                .map_err(|e| werr(e.code, e.message))?;
            assemble_audit_report(
                ShowExportInputFormat::Nld1WithBaseNdjson,
                hashes_only,
                raw_blake3,
                Some(delta.base_closure_blake3()),
                root,
                Some(&base_dag),
                Some((&delta, &tables)),
                false,
            )
        }
        None => assemble_audit_report(
            ShowExportInputFormat::Nld1DeltaOnly,
            hashes_only,
            raw_blake3,
            Some(delta.base_closure_blake3()),
            root,
            None,
            Some((&delta, &tables)),
            true,
        ),
    }
}

fn read_file_bounded(
    path: &str,
    max_bytes: usize,
    flag_label: &str,
) -> Result<Vec<u8>, WitnessCheckError> {
    let file = fs::File::open(path)
        .map_err(|e| werr("E_IO", format!("failed opening {flag_label} `{path}`: {e}")))?;
    let meta = file
        .metadata()
        .map_err(|e| werr("E_IO", format!("fstat failed for {flag_label} `{path}`: {e}")))?;
    if !meta.is_file() {
        return Err(werr(
            "E_IO",
            format!("{flag_label} `{path}` must be a regular file"),
        ));
    }
    let mut buf = Vec::new();
    let limit = (max_bytes as u64).saturating_add(1);
    file.take(limit)
        .read_to_end(&mut buf)
        .map_err(|e| werr("E_IO", format!("failed reading {flag_label} `{path}`: {e}")))?;
    if buf.len() > max_bytes {
        return Err(werr(
            "E_IO",
            format!("{flag_label} `{path}` exceeds {max_bytes}-byte cap"),
        ));
    }
    Ok(buf)
}

fn check_show_flags(rest: &[String]) -> Result<(), WitnessCheckError> {
    const VALUE_FLAGS: &[&str] = &["--show", "--ndjson", "--nld1", "--base-ndjson", "--max-export-bytes"];
    const BOOL_FLAGS: &[&str] = &["--hashes"];
    let mut seen_bool = BTreeSet::new();
    let mut seen_val = BTreeSet::new();
    let mut idx = 0usize;
    while idx < rest.len() {
        let tok = rest[idx].as_str();
        if VALUE_FLAGS.contains(&tok) {
            if !seen_val.insert(tok) {
                return Err(werr("E_USAGE", format!("show-export: duplicate flag `{tok}`")));
            }
            if idx + 1 >= rest.len() {
                return Err(werr(
                    "E_USAGE",
                    format!("show-export: flag `{tok}` requires a value"),
                ));
            }
            idx += 2;
        } else if BOOL_FLAGS.contains(&tok) {
            if !seen_bool.insert(tok) {
                return Err(werr("E_USAGE", format!("show-export: duplicate flag `{tok}`")));
            }
            idx += 1;
        } else {
            return Err(werr("E_USAGE", format!("show-export: unknown argument `{tok}`")));
        }
    }
    Ok(())
}

/// CLI handler for `noble-witness-check show-export` and top-level `noble-witness-check --show <root>`.
pub fn run_show_export_cli(rest: &[String]) -> Result<ShowExportAuditReport, WitnessCheckError> {
    check_show_flags(rest)?;
    let root = cli_arg_val_checked(rest, "--show")
        .map_err(|e| werr("E_USAGE", e.message))?
        .ok_or_else(|| werr("E_USAGE", "show-export requires --show <ROOT>"))?;
    let ndjson_path = cli_arg_val_checked(rest, "--ndjson")
        .map_err(|e| werr("E_USAGE", e.message))?;
    let nld1_path = cli_arg_val_checked(rest, "--nld1")
        .map_err(|e| werr("E_USAGE", e.message))?;
    let base_ndjson_path = cli_arg_val_checked(rest, "--base-ndjson")
        .map_err(|e| werr("E_USAGE", e.message))?;
    let hashes_only = cli_has_flag(rest, "--hashes");
    let max_bytes_u64 = parse_opt_u64_checked(rest, "--max-export-bytes")
        .map_err(|e| werr("E_USAGE", e.message))?
        .unwrap_or(DEFAULT_SHOW_MAX_EXPORT_BYTES as u64);
    let max_bytes = usize::try_from(max_bytes_u64)
        .map_err(|_| werr("E_USAGE", "--max-export-bytes exceeds usize"))?;
    if max_bytes == 0 || max_bytes > DEFAULT_SHOW_MAX_EXPORT_BYTES {
        return Err(werr(
            "E_USAGE",
            format!(
                "--max-export-bytes must be in 1..={DEFAULT_SHOW_MAX_EXPORT_BYTES}, got {max_bytes}"
            ),
        ));
    }

    match (ndjson_path, nld1_path) {
        (Some(path), None) => {
            if base_ndjson_path.is_some() {
                return Err(werr(
                    "E_USAGE",
                    "show-export: --base-ndjson is only valid with --nld1",
                ));
            }
            let raw = read_file_bounded(&path, max_bytes, "--ndjson")?;
            show_ndjson_export(&raw, &root, hashes_only, max_bytes)
        }
        (None, Some(path)) => {
            let raw_nld1 = read_file_bounded(&path, max_bytes.min(MAX_DELTA_WIRE_BYTES), "--nld1")?;
            let raw_base = match base_ndjson_path {
                Some(bp) => Some(read_file_bounded(&bp, max_bytes, "--base-ndjson")?),
                None => None,
            };
            show_nld1_export(&raw_nld1, raw_base.as_deref(), &root, hashes_only, max_bytes)
        }
        (Some(_), Some(_)) => Err(werr(
            "E_USAGE",
            "show-export: pass exactly one of --ndjson or --nld1, not both",
        )),
        (None, None) => Err(werr(
            "E_USAGE",
            "show-export requires either --ndjson <FILE> or --nld1 <FILE>",
        )),
    }
}
