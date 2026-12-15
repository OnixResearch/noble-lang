#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` `.npkg` Proof-Carrying Derivation Provenance
//! (`NpkgRecipeProvenanceV1`), Compact `.npkg` Witness Payloads (`NpkgCompactWitnessV1`),
//! and Semantic `.npkg` Diff & Fail-Closed Upgrade Gate (`noble-verify-core::npkg_recipe`).
//!
//! Security & TCB Trust Boundary:
//! - Both [`NpkgRecipeProvenanceV1`] and [`NpkgCompactWitnessV1`] derive ZERO `Deserialize`
//!   and ZERO `Default` traits. Every wire decode flows through the zero-dependency `#![no_std]`
//!   strict JSON parser (`crate::witness_envelope::mini_json`), rejecting duplicate keys,
//!   unknown fields, invalid 64-hex digests, out-of-range counts/lengths, and tampered
//!   domain-separated BLAKE3 commitments fail-closed.
//! - [`NpkgCompactWitnessV1`] is strictly a **compact transport pointer or proved rewrite trace**
//!   (`NpkgCompactWitnessTrustRole::TransportPointerOrTraceOnly`) — **NEVER** standalone
//!   execution admission! Execution admission still requires live replay / verified
//!   `AdmissionReceipt` + `ProvenBound` (`AdmissionCapability`).
//! - ZERO `#[allow(...)]`, ZERO `..` struct wildcards, ZERO `unwrap()`/`expect()`/`panic!()`
//!   in production code, ZERO POSIX / `std` dependencies, and ZERO changes to `NPKG\x01`/`NPKG\x02`
//!   binary container headers.

use alloc::{
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

use crate::npkg_core::{
    NpkgContainerFormat, NpkgContainerView, NpkgCoreIsaProfile, NPKG_HEADER_HASH_COVERED,
    NPKG_HEADER_SIZE, NPKG_MAX_FILE_BYTES, NPKG_MAX_ISA_SLICES, NPKG_SYM_ISA_MAX,
};
use crate::pqc_lms::encode_hex;
use crate::recipe::{
    evaluate_semantic_early_cutoff, validate_blake3_hex64, verify_caller_import_compatibility,
    NobleRecipeV1, RecipeError, RecipeTransformKind, SemanticCutoffDecision,
    E_RECIPE_DIGEST_MISMATCH, E_RECIPE_DUPLICATE_KEY, E_RECIPE_INVALID_DIGEST,
    E_RECIPE_JSON_SYNTAX, E_RECIPE_MISSING_FIELD, E_RECIPE_STALE_CALLER_CONTRACT,
    E_RECIPE_UNKNOWN_FIELD, E_RECIPE_UNSUPPORTED_SCHEMA, E_RECIPE_UTF8, MAX_RECIPE_RULE_HASHES,
};
use crate::witness_envelope::mini_json::{
    escape_json_string, parse_strict_json, JsonValue, MiniJsonError,
};

/// Canonical schema identifier for embedded `.npkg` recipe provenance (`NpkgRecipeProvenanceV1`).
pub const NPKG_RECIPE_PROVENANCE_SCHEMA_V1: &str = "noble-npkg-recipe-provenance/v1";

/// Domain separator for canonical BLAKE3 digest over ALL fields of [`NpkgRecipeProvenanceV1`].
pub const NPKG_RECIPE_PROVENANCE_DIGEST_DOMAIN_V1: &str = "noble-npkg-recipe-provenance-digest/v1";

/// Canonical schema identifier for compact `.npkg` witness transport payloads (`NpkgCompactWitnessV1`).
pub const NPKG_COMPACT_WITNESS_SCHEMA_V1: &str = "noble-npkg-compact-witness/v1";

/// Domain separator for canonical BLAKE3 digest over ALL fields of [`NpkgCompactWitnessV1`].
pub const NPKG_COMPACT_WITNESS_DIGEST_DOMAIN_V1: &str = "noble-npkg-compact-witness-digest/v1";

/// Canonical Mantle content-addressed store root prefix for chunked witness manifests.
pub const MANTLE_CASTORE_ROOT_PREFIX: &str = "mantle/castore/";

/// Hard upper bound on per-ISA slice provenance entries (`<= 16`, matching `NPKG_MAX_ISA_SLICES`).
pub const MAX_NPKG_PROVENANCE_SLICES: usize = NPKG_MAX_ISA_SLICES;

/// Hard upper bound on serialized `NpkgRecipeProvenanceV1` JSON bytes (1 MiB).
pub const MAX_NPKG_PROVENANCE_JSON_BYTES: usize = 1024 * 1024;

/// Hard upper bound on `.npkg` metadata JSON bytes scanned by `extract_from_npkg_metadata` (16 MiB).
pub const MAX_NPKG_METADATA_JSON_BYTES: usize = 16 * 1024 * 1024;

/// Hard upper bound on serialized `NpkgCompactWitnessV1` JSON bytes (64 KiB).
pub const MAX_NPKG_COMPACT_WITNESS_JSON_BYTES: usize = 65_536;

/// Hard upper bound on chunk count in `ChunkedCastoreManifestRef` (`1..=512`).
pub const MAX_NPKG_COMPACT_WITNESS_CHUNKS: u32 = 512;

/// Hard upper bound on rewrite rule entries in `ProvedRewriteTraceWitness` (`1..=128`).
pub const MAX_NPKG_COMPACT_REWRITE_RULES: usize = MAX_RECIPE_RULE_HASHES;

/// Denial code: wire bytes are not valid UTF-8.
pub const E_NPKG_RECIPE_UTF8: &str = "E_NPKG_RECIPE_UTF8";
/// Denial code: malformed JSON syntax, nesting depth exceeded, or oversized wire payload.
pub const E_NPKG_RECIPE_JSON_SYNTAX: &str = "E_NPKG_RECIPE_JSON_SYNTAX";
/// Denial code: duplicate JSON object key rejected fail-closed.
pub const E_NPKG_RECIPE_DUPLICATE_KEY: &str = "E_NPKG_RECIPE_DUPLICATE_KEY";
/// Denial code: unknown JSON object field rejected fail-closed.
pub const E_NPKG_RECIPE_UNKNOWN_FIELD: &str = "E_NPKG_RECIPE_UNKNOWN_FIELD";
/// Denial code: required JSON object field omitted.
pub const E_NPKG_RECIPE_MISSING_FIELD: &str = "E_NPKG_RECIPE_MISSING_FIELD";
/// Denial code: invalid field value, type, or numeric bound.
pub const E_NPKG_RECIPE_INVALID_VALUE: &str = "E_NPKG_RECIPE_INVALID_VALUE";
/// Denial code: unsupported provenance schema version.
pub const E_NPKG_RECIPE_UNSUPPORTED_SCHEMA: &str = "E_NPKG_RECIPE_UNSUPPORTED_SCHEMA";
/// Denial code: invalid lowercase 64-hex BLAKE3 digest.
pub const E_NPKG_RECIPE_INVALID_DIGEST: &str = "E_NPKG_RECIPE_INVALID_DIGEST";
/// Denial code: declared `provenance_blake3` (or nested `recipe_blake3`) mismatches recomputed digest.
pub const E_NPKG_RECIPE_DIGEST_MISMATCH: &str = "E_NPKG_RECIPE_DIGEST_MISMATCH";
/// Denial code: `slice_recipes.len()` exceeds `MAX_NPKG_PROVENANCE_SLICES` (16).
pub const E_NPKG_RECIPE_TOO_MANY_SLICES: &str = "E_NPKG_RECIPE_TOO_MANY_SLICES";
/// Denial code: duplicate `isa_profile` in `slice_recipes`.
pub const E_NPKG_RECIPE_DUPLICATE_ISA: &str = "E_NPKG_RECIPE_DUPLICATE_ISA";
/// Denial code: invalid `isa_profile` label (empty, > 48 B, or disallowed characters).
pub const E_NPKG_RECIPE_INVALID_ISA: &str = "E_NPKG_RECIPE_INVALID_ISA";
/// Denial code: provenance slice digest/length disagrees with `.npkg` container bytes or view.
pub const E_NPKG_RECIPE_SLICE_MISMATCH: &str = "E_NPKG_RECIPE_SLICE_MISMATCH";
/// Denial code: fat `.npkg` container contains an `NFAT` slice with no provenance entry.
pub const E_NPKG_RECIPE_MISSING_SLICE: &str = "E_NPKG_RECIPE_MISSING_SLICE";
/// Denial code: provenance contains an unbacked `slice_recipes` entry not present in the container.
pub const E_NPKG_RECIPE_EXTRA_SLICE: &str = "E_NPKG_RECIPE_EXTRA_SLICE";
/// Denial code: nested `NobleRecipeV1` failed validation.
pub const E_NPKG_RECIPE_NESTED_INVALID: &str = "E_NPKG_RECIPE_NESTED_INVALID";
/// Denial code: unsupported compact witness schema version.
pub const E_NPKG_WITNESS_UNSUPPORTED_SCHEMA: &str = "E_NPKG_WITNESS_UNSUPPORTED_SCHEMA";
/// Denial code: declared `witness_blake3` disagrees with recomputed digest.
pub const E_NPKG_WITNESS_DIGEST_MISMATCH: &str = "E_NPKG_WITNESS_DIGEST_MISMATCH";
/// Denial code: `manifest_castore_root` is not `"mantle/castore/<64-lowercase-hex>"`.
pub const E_NPKG_WITNESS_INVALID_CASTORE_ROOT: &str = "E_NPKG_WITNESS_INVALID_CASTORE_ROOT";
/// Denial code: invalid `chunk_count`, `shared_base_chunks`, or `total_logical_bytes`.
pub const E_NPKG_WITNESS_INVALID_CHUNKS: &str = "E_NPKG_WITNESS_INVALID_CHUNKS";
/// Denial code: malformed rewrite trace (`rule_hashes`/`rule_offsets` length, count, or bounds).
pub const E_NPKG_WITNESS_INVALID_TRACE: &str = "E_NPKG_WITNESS_INVALID_TRACE";
/// Denial code: `ProvedRewriteTraceWitness` missing required `ct_checked_final_program == true`.
pub const E_NPKG_WITNESS_CT_REQUIRED: &str = "E_NPKG_WITNESS_CT_REQUIRED";
/// Denial code: `ProvedRewriteTraceWitness` missing required `step_bound_non_increasing == true`.
pub const E_NPKG_WITNESS_STEP_BOUND_INCREASED: &str = "E_NPKG_WITNESS_STEP_BOUND_INCREASED";
/// Denial code: `ProvedRewriteTraceWitness` has `byte_len_after > byte_len_before`.
pub const E_NPKG_WITNESS_SIZE_GREW: &str = "E_NPKG_WITNESS_SIZE_GREW";
/// Denial code: compact witness slice digest disagrees with actual slice BLAKE3 digest.
pub const E_NPKG_WITNESS_SLICE_MISMATCH: &str = "E_NPKG_WITNESS_SLICE_MISMATCH";
/// Denial code: `.npkg` upgrade broke contract compatibility with caller or old package.
pub const E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE: &str = "E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE";

/// Fail-closed error returned by `.npkg` recipe provenance, compact witness, diff, and upgrade gate APIs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgRecipeError {
    pub code: &'static str,
    pub message: String,
}

impl NpkgRecipeError {
    #[must_use]
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for NpkgRecipeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for NpkgRecipeError {}

fn map_mini_json_err(err: MiniJsonError) -> NpkgRecipeError {
    match err {
        MiniJsonError::DuplicateKey(k) => NpkgRecipeError::new(
            E_NPKG_RECIPE_DUPLICATE_KEY,
            format!("duplicate JSON key `{k}`"),
        ),
        MiniJsonError::DepthExceeded => NpkgRecipeError::new(
            E_NPKG_RECIPE_JSON_SYNTAX,
            "JSON exceeded maximum nesting depth",
        ),
        MiniJsonError::IntegerOverflow(msg) => {
            NpkgRecipeError::new(E_NPKG_RECIPE_INVALID_VALUE, msg)
        }
        MiniJsonError::Syntax(msg) => NpkgRecipeError::new(E_NPKG_RECIPE_JSON_SYNTAX, msg),
    }
}

fn map_recipe_err(err: RecipeError) -> NpkgRecipeError {
    let code = match err.code {
        E_RECIPE_UTF8 => E_NPKG_RECIPE_UTF8,
        E_RECIPE_JSON_SYNTAX => E_NPKG_RECIPE_JSON_SYNTAX,
        E_RECIPE_DUPLICATE_KEY => E_NPKG_RECIPE_DUPLICATE_KEY,
        E_RECIPE_UNKNOWN_FIELD => E_NPKG_RECIPE_UNKNOWN_FIELD,
        E_RECIPE_MISSING_FIELD => E_NPKG_RECIPE_MISSING_FIELD,
        E_RECIPE_INVALID_DIGEST => E_NPKG_RECIPE_INVALID_DIGEST,
        E_RECIPE_DIGEST_MISMATCH => E_NPKG_RECIPE_DIGEST_MISMATCH,
        E_RECIPE_UNSUPPORTED_SCHEMA => E_NPKG_RECIPE_UNSUPPORTED_SCHEMA,
        E_RECIPE_STALE_CALLER_CONTRACT => E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
        _ => E_NPKG_RECIPE_NESTED_INVALID,
    };
    NpkgRecipeError::new(code, format!("[{}] {}", err.code, err.message))
}

fn validate_hex64(value: &str, field_name: &str) -> Result<(), NpkgRecipeError> {
    validate_blake3_hex64(value, field_name)
        .map_err(|err| NpkgRecipeError::new(E_NPKG_RECIPE_INVALID_DIGEST, err.message))
}

fn validate_isa_profile_label(raw: &str) -> Result<(), NpkgRecipeError> {
    if NpkgCoreIsaProfile::parse_strict(raw).is_some() {
        return Ok(());
    }
    if raw.is_empty() || raw.len() > NPKG_SYM_ISA_MAX {
        return Err(NpkgRecipeError::new(
            E_NPKG_RECIPE_INVALID_ISA,
            format!(
                "isa_profile length {} must be in 1..={NPKG_SYM_ISA_MAX}",
                raw.len()
            ),
        ));
    }
    let bytes = raw.as_bytes();
    if !bytes[0].is_ascii_alphanumeric() {
        return Err(NpkgRecipeError::new(
            E_NPKG_RECIPE_INVALID_ISA,
            format!("isa_profile `{raw}` must start with an ASCII alphanumeric character"),
        ));
    }
    if !bytes
        .iter()
        .all(|b| b.is_ascii_alphanumeric() || *b == b'-' || *b == b'_' || *b == b'.')
    {
        return Err(NpkgRecipeError::new(
            E_NPKG_RECIPE_INVALID_ISA,
            format!("isa_profile `{raw}` contains disallowed characters"),
        ));
    }
    Ok(())
}

fn hash_len_prefixed_str(h: &mut blake3::Hasher, s: &str) {
    let len = u64::try_from(s.len()).unwrap_or(u64::MAX);
    h.update(&len.to_le_bytes());
    h.update(s.as_bytes());
    h.update(&[0u8]);
}

fn serialize_json_value(val: &JsonValue, out: &mut String) {
    match val {
        JsonValue::Null => out.push_str("null"),
        JsonValue::Bool(true) => out.push_str("true"),
        JsonValue::Bool(false) => out.push_str("false"),
        JsonValue::IntRaw(raw) => out.push_str(raw),
        JsonValue::Str(s) => out.push_str(&escape_json_string(s)),
        JsonValue::Array(items) => {
            out.push('[');
            for (idx, item) in items.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                serialize_json_value(item, out);
            }
            out.push(']');
        }
        JsonValue::Object(map) => {
            out.push('{');
            for (idx, (k, v)) in map.iter().enumerate() {
                if idx > 0 {
                    out.push(',');
                }
                out.push_str(&escape_json_string(k));
                out.push(':');
                serialize_json_value(v, out);
            }
            out.push('}');
        }
    }
}

fn parse_nested_recipe(val: &JsonValue, field_name: &str) -> Result<NobleRecipeV1, NpkgRecipeError> {
    if val.as_object().is_err() {
        return Err(NpkgRecipeError::new(
            E_NPKG_RECIPE_INVALID_VALUE,
            format!("field `{field_name}` must be a JSON object"),
        ));
    }
    let mut buf = String::new();
    serialize_json_value(val, &mut buf);
    NobleRecipeV1::from_json_bytes(buf.as_bytes()).map_err(map_recipe_err)
}

fn require_str_field(
    obj: &BTreeMap<String, JsonValue>,
    field: &str,
) -> Result<String, NpkgRecipeError> {
    let val = obj.get(field).ok_or_else(|| {
        NpkgRecipeError::new(
            E_NPKG_RECIPE_MISSING_FIELD,
            format!("missing required field `{field}`"),
        )
    })?;
    let s = val.as_str().map_err(|_| {
        NpkgRecipeError::new(
            E_NPKG_RECIPE_INVALID_VALUE,
            format!("field `{field}` must be a JSON string"),
        )
    })?;
    Ok(s.to_string())
}

fn require_u64_field(
    obj: &BTreeMap<String, JsonValue>,
    field: &str,
) -> Result<u64, NpkgRecipeError> {
    let val = obj.get(field).ok_or_else(|| {
        NpkgRecipeError::new(
            E_NPKG_RECIPE_MISSING_FIELD,
            format!("missing required field `{field}`"),
        )
    })?;
    val.as_u64_strict().map_err(|err| {
        NpkgRecipeError::new(
            E_NPKG_RECIPE_INVALID_VALUE,
            format!("field `{field}` invalid u64: {err:?}"),
        )
    })
}

fn require_u32_field(
    obj: &BTreeMap<String, JsonValue>,
    field: &str,
) -> Result<u32, NpkgRecipeError> {
    let val = obj.get(field).ok_or_else(|| {
        NpkgRecipeError::new(
            E_NPKG_RECIPE_MISSING_FIELD,
            format!("missing required field `{field}`"),
        )
    })?;
    val.as_u32_strict().map_err(|err| {
        NpkgRecipeError::new(
            E_NPKG_RECIPE_INVALID_VALUE,
            format!("field `{field}` invalid u32: {err:?}"),
        )
    })
}

fn require_bool_field(
    obj: &BTreeMap<String, JsonValue>,
    field: &str,
) -> Result<bool, NpkgRecipeError> {
    let val = obj.get(field).ok_or_else(|| {
        NpkgRecipeError::new(
            E_NPKG_RECIPE_MISSING_FIELD,
            format!("missing required field `{field}`"),
        )
    })?;
    match val {
        JsonValue::Bool(b) => Ok(*b),
        _ => Err(NpkgRecipeError::new(
            E_NPKG_RECIPE_INVALID_VALUE,
            format!("field `{field}` must be a JSON boolean"),
        )),
    }
}

fn reject_unknown_fields(
    obj: &BTreeMap<String, JsonValue>,
    allowed: &[&str],
    context: &str,
) -> Result<(), NpkgRecipeError> {
    for key in obj.keys() {
        if !allowed.contains(&key.as_str()) {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_UNKNOWN_FIELD,
                format!("unknown field `{key}` in {context}"),
            ));
        }
    }
    Ok(())
}

// ============================================================================
// 1. Embedded `.npkg` Recipe Provenance (`NpkgRecipeProvenanceV1`)
// ============================================================================

/// Per-ISA executable slice provenance record inside [`NpkgRecipeProvenanceV1`].
///
/// Strictly ZERO `Deserialize` and ZERO `Default`: construct via [`NpkgSliceRecipeEntry::new`]
/// or parse strictly through [`NpkgRecipeProvenanceV1::from_json_bytes`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgSliceRecipeEntry {
    pub isa_profile: String,
    pub slice_exec_blake3: String,
    pub slice_len_bytes: u64,
    pub recipe: NobleRecipeV1,
}

const SLICE_ENTRY_ALLOWED_FIELDS: &[&str] = &[
    "isa_profile",
    "slice_exec_blake3",
    "slice_len_bytes",
    "recipe",
];

impl NpkgSliceRecipeEntry {
    /// Construct and strictly validate a per-ISA slice provenance entry.
    pub fn new(
        isa_profile: impl Into<String>,
        slice_exec_blake3: impl Into<String>,
        slice_len_bytes: u64,
        recipe: NobleRecipeV1,
    ) -> Result<Self, NpkgRecipeError> {
        let entry = Self {
            isa_profile: isa_profile.into(),
            slice_exec_blake3: slice_exec_blake3.into(),
            slice_len_bytes,
            recipe,
        };
        entry.validate()?;
        Ok(entry)
    }

    /// Validate all slice provenance fields and recompute the nested [`NobleRecipeV1`] digest.
    pub fn validate(&self) -> Result<(), NpkgRecipeError> {
        let Self {
            isa_profile,
            slice_exec_blake3,
            slice_len_bytes,
            recipe,
        } = self;

        validate_isa_profile_label(isa_profile)?;
        validate_hex64(slice_exec_blake3, "slice_exec_blake3")?;
        if *slice_len_bytes == 0 || *slice_len_bytes > NPKG_MAX_FILE_BYTES {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_INVALID_VALUE,
                format!(
                    "slice_len_bytes {} must be in 1..={NPKG_MAX_FILE_BYTES}",
                    slice_len_bytes
                ),
            ));
        }
        recipe.validate().map_err(map_recipe_err)?;
        if recipe.expected_output_blake3 != *slice_exec_blake3 {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_SLICE_MISMATCH,
                format!(
                    "slice `{isa_profile}` recipe.expected_output_blake3 `{}` disagrees with slice_exec_blake3 `{slice_exec_blake3}`",
                    recipe.expected_output_blake3
                ),
            ));
        }
        Ok(())
    }

    fn hash_into(&self, h: &mut blake3::Hasher) {
        let Self {
            isa_profile,
            slice_exec_blake3,
            slice_len_bytes,
            recipe,
        } = self;
        hash_len_prefixed_str(h, isa_profile);
        hash_len_prefixed_str(h, slice_exec_blake3);
        h.update(&slice_len_bytes.to_le_bytes());
        hash_len_prefixed_str(h, &recipe.to_canonical_json());
    }

    #[must_use]
    pub fn to_canonical_json(&self) -> String {
        let Self {
            isa_profile,
            slice_exec_blake3,
            slice_len_bytes,
            recipe,
        } = self;
        format!(
            "{{\"isa_profile\":{},\"slice_exec_blake3\":{},\"slice_len_bytes\":{},\"recipe\":{}}}",
            escape_json_string(isa_profile),
            escape_json_string(slice_exec_blake3),
            slice_len_bytes,
            recipe.to_canonical_json(),
        )
    }

    fn from_json_value(val: &JsonValue, idx: usize) -> Result<Self, NpkgRecipeError> {
        let obj = val.as_object().map_err(|_| {
            NpkgRecipeError::new(
                E_NPKG_RECIPE_INVALID_VALUE,
                format!("slice_recipes[{idx}] must be a JSON object"),
            )
        })?;
        reject_unknown_fields(
            obj,
            SLICE_ENTRY_ALLOWED_FIELDS,
            &format!("slice_recipes[{idx}]"),
        )?;
        let isa_profile = require_str_field(obj, "isa_profile")?;
        let slice_exec_blake3 = require_str_field(obj, "slice_exec_blake3")?;
        let slice_len_bytes = require_u64_field(obj, "slice_len_bytes")?;
        let recipe_val = obj.get("recipe").ok_or_else(|| {
            NpkgRecipeError::new(
                E_NPKG_RECIPE_MISSING_FIELD,
                format!("missing required field `recipe` in slice_recipes[{idx}]"),
            )
        })?;
        let recipe = parse_nested_recipe(recipe_val, "recipe")?;
        Self::new(isa_profile, slice_exec_blake3, slice_len_bytes, recipe)
    }
}

/// Embedded `.npkg` Proof-Carrying Derivation provenance (`noble-npkg-recipe-provenance/v1`).
///
/// Stored optionally under `"recipe_provenance"` in the `.npkg` JSON `metadata` section
/// without changing `NPKG\x01`/`NPKG\x02` binary headers. Derives ZERO `Deserialize` and
/// ZERO `Default` traits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgRecipeProvenanceV1 {
    pub schema: String,
    pub package_recipe: NobleRecipeV1,
    pub slice_recipes: Vec<NpkgSliceRecipeEntry>,
    pub provenance_blake3: String,
}

const PROVENANCE_V1_ALLOWED_FIELDS: &[&str] = &[
    "schema",
    "package_recipe",
    "slice_recipes",
    "provenance_blake3",
];

impl NpkgRecipeProvenanceV1 {
    /// Build a validated [`NpkgRecipeProvenanceV1`] and compute its canonical `provenance_blake3`.
    pub fn build(
        package_recipe: NobleRecipeV1,
        slice_recipes: Vec<NpkgSliceRecipeEntry>,
    ) -> Result<Self, NpkgRecipeError> {
        let mut prov = Self {
            schema: NPKG_RECIPE_PROVENANCE_SCHEMA_V1.to_string(),
            package_recipe,
            slice_recipes,
            provenance_blake3: String::new(),
        };
        prov.validate_payload_fields()?;
        prov.provenance_blake3 = prov.recompute_provenance_blake3();
        prov.validate()?;
        Ok(prov)
    }

    /// Recompute the domain-separated BLAKE3 digest over ALL fields (ZERO `..` wildcards).
    #[must_use]
    pub fn recompute_provenance_blake3(&self) -> String {
        let Self {
            schema,
            package_recipe,
            slice_recipes,
            provenance_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(NPKG_RECIPE_PROVENANCE_DIGEST_DOMAIN_V1.as_bytes());
        h.update(&[0u8]);
        hash_len_prefixed_str(&mut h, schema);
        hash_len_prefixed_str(&mut h, &package_recipe.to_canonical_json());
        let count = u64::try_from(slice_recipes.len()).unwrap_or(u64::MAX);
        h.update(&count.to_le_bytes());
        for entry in slice_recipes {
            entry.hash_into(&mut h);
        }
        h.finalize().to_hex().to_string()
    }

    fn validate_payload_fields(&self) -> Result<(), NpkgRecipeError> {
        let Self {
            schema,
            package_recipe,
            slice_recipes,
            provenance_blake3: _,
        } = self;

        if schema != NPKG_RECIPE_PROVENANCE_SCHEMA_V1 {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_UNSUPPORTED_SCHEMA,
                format!(
                    "unsupported provenance schema `{schema}` (expected `{NPKG_RECIPE_PROVENANCE_SCHEMA_V1}`)"
                ),
            ));
        }

        package_recipe.validate().map_err(map_recipe_err)?;

        if slice_recipes.len() > MAX_NPKG_PROVENANCE_SLICES {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_TOO_MANY_SLICES,
                format!(
                    "slice_recipes count {} exceeds maximum {MAX_NPKG_PROVENANCE_SLICES}",
                    slice_recipes.len()
                ),
            ));
        }

        let mut seen_isa: BTreeSet<&str> = BTreeSet::new();
        for entry in slice_recipes {
            entry.validate()?;
            if entry.recipe.expected_contract_id != package_recipe.expected_contract_id {
                return Err(NpkgRecipeError::new(
                    E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
                    format!(
                        "slice `{}` expected_contract_id `{}` disagrees with package_recipe.expected_contract_id `{}`",
                        entry.isa_profile,
                        entry.recipe.expected_contract_id,
                        package_recipe.expected_contract_id
                    ),
                ));
            }
            if !seen_isa.insert(entry.isa_profile.as_str()) {
                return Err(NpkgRecipeError::new(
                    E_NPKG_RECIPE_DUPLICATE_ISA,
                    format!("duplicate isa_profile `{}` in slice_recipes", entry.isa_profile),
                ));
            }
        }
        Ok(())
    }

    /// Strictly validate every field, nested recipe digest, unique ISA profile, and `provenance_blake3`.
    pub fn validate(&self) -> Result<(), NpkgRecipeError> {
        self.validate_payload_fields()?;
        validate_hex64(&self.provenance_blake3, "provenance_blake3")?;
        let computed = self.recompute_provenance_blake3();
        if computed != self.provenance_blake3 {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_DIGEST_MISMATCH,
                format!(
                    "provenance_blake3 mismatch: declared `{}`, recomputed `{computed}`",
                    self.provenance_blake3
                ),
            ));
        }
        Ok(())
    }

    /// Encode canonically as deterministic compact JSON (exhaustive destructuring, ZERO `..`).
    #[must_use]
    pub fn to_canonical_json(&self) -> String {
        let Self {
            schema,
            package_recipe,
            slice_recipes,
            provenance_blake3,
        } = self;

        let mut slices_buf = String::from("[");
        for (idx, entry) in slice_recipes.iter().enumerate() {
            if idx > 0 {
                slices_buf.push(',');
            }
            slices_buf.push_str(&entry.to_canonical_json());
        }
        slices_buf.push(']');

        format!(
            "{{\"schema\":{},\"package_recipe\":{},\"slice_recipes\":{},\"provenance_blake3\":{}}}",
            escape_json_string(schema),
            package_recipe.to_canonical_json(),
            slices_buf,
            escape_json_string(provenance_blake3),
        )
    }

    fn from_json_value(val: &JsonValue) -> Result<Self, NpkgRecipeError> {
        let obj = val.as_object().map_err(|_| {
            NpkgRecipeError::new(
                E_NPKG_RECIPE_INVALID_VALUE,
                "noble-npkg-recipe-provenance/v1 root must be a JSON object",
            )
        })?;
        reject_unknown_fields(
            obj,
            PROVENANCE_V1_ALLOWED_FIELDS,
            NPKG_RECIPE_PROVENANCE_SCHEMA_V1,
        )?;

        let schema = require_str_field(obj, "schema")?;
        let pkg_val = obj.get("package_recipe").ok_or_else(|| {
            NpkgRecipeError::new(
                E_NPKG_RECIPE_MISSING_FIELD,
                "missing required field `package_recipe`",
            )
        })?;
        let package_recipe = parse_nested_recipe(pkg_val, "package_recipe")?;

        let slices_val = obj.get("slice_recipes").ok_or_else(|| {
            NpkgRecipeError::new(
                E_NPKG_RECIPE_MISSING_FIELD,
                "missing required field `slice_recipes`",
            )
        })?;
        let slices_arr = slices_val.as_array().map_err(|_| {
            NpkgRecipeError::new(
                E_NPKG_RECIPE_INVALID_VALUE,
                "field `slice_recipes` must be a JSON array",
            )
        })?;
        if slices_arr.len() > MAX_NPKG_PROVENANCE_SLICES {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_TOO_MANY_SLICES,
                format!(
                    "slice_recipes count {} exceeds maximum {MAX_NPKG_PROVENANCE_SLICES}",
                    slices_arr.len()
                ),
            ));
        }
        let mut slice_recipes = Vec::with_capacity(slices_arr.len());
        for (idx, item) in slices_arr.iter().enumerate() {
            slice_recipes.push(NpkgSliceRecipeEntry::from_json_value(item, idx)?);
        }

        let provenance_blake3 = require_str_field(obj, "provenance_blake3")?;

        let prov = Self {
            schema,
            package_recipe,
            slice_recipes,
            provenance_blake3,
        };
        prov.validate()?;
        Ok(prov)
    }

    /// Strictly parse [`NpkgRecipeProvenanceV1`] from UTF-8 JSON bytes via `mini_json`,
    /// rejecting duplicate keys, unknown fields, `slice_recipes.len() > 16`, duplicate
    /// `isa_profile`, invalid hex, or tampered `provenance_blake3` fail-closed.
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, NpkgRecipeError> {
        if bytes.len() > MAX_NPKG_PROVENANCE_JSON_BYTES {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_JSON_SYNTAX,
                format!(
                    "provenance JSON size {} exceeds maximum {MAX_NPKG_PROVENANCE_JSON_BYTES}",
                    bytes.len()
                ),
            ));
        }
        let text = core::str::from_utf8(bytes)
            .map_err(|err| NpkgRecipeError::new(E_NPKG_RECIPE_UTF8, format!("invalid UTF-8: {err}")))?;
        let root = parse_strict_json(text).map_err(map_mini_json_err)?;
        Self::from_json_value(&root)
    }

    /// Extract optional embedded `"recipe_provenance"` from `.npkg` JSON `metadata` bytes.
    ///
    /// - Returns `Ok(None)` if the metadata JSON object does NOT contain `"recipe_provenance"`
    ///   (100% backward-compatible with existing `.npkg` v1/v2 containers).
    /// - If `"recipe_provenance"` IS present, strictly parses and verifies `provenance_blake3`
    ///   and all nested recipe digests fail-closed.
    pub fn extract_from_npkg_metadata(
        metadata_bytes: &[u8],
    ) -> Result<Option<Self>, NpkgRecipeError> {
        if metadata_bytes.len() > MAX_NPKG_METADATA_JSON_BYTES {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_JSON_SYNTAX,
                format!(
                    "metadata JSON size {} exceeds maximum {MAX_NPKG_METADATA_JSON_BYTES}",
                    metadata_bytes.len()
                ),
            ));
        }
        let text = core::str::from_utf8(metadata_bytes)
            .map_err(|err| NpkgRecipeError::new(E_NPKG_RECIPE_UTF8, format!("invalid UTF-8: {err}")))?;
        let root = parse_strict_json(text).map_err(map_mini_json_err)?;
        let obj = root.as_object().map_err(|_| {
            NpkgRecipeError::new(
                E_NPKG_RECIPE_INVALID_VALUE,
                ".npkg metadata root must be a JSON object",
            )
        })?;
        match obj.get("recipe_provenance") {
            None => Ok(None),
            Some(val) => Self::from_json_value(val).map(Some),
        }
    }

    /// Verify this provenance record against an authenticated [`NpkgContainerView`] and the
    /// exact `raw_npkg` container bytes:
    /// - Recomputes `provenance_blake3` and every nested `NobleRecipeV1::recompute_recipe_blake3`.
    /// - Verifies `raw_npkg` matches `view`'s total length, header BLAKE3, `exec_text`, and `payload`.
    /// - Unconditionally binds container header `contract_id`, `abi_id`, and `artifact_blake3`
    ///   against `self.package_recipe`.
    /// - For v1 single-ISA containers: requires `slice_recipes.len() == 1`,
    ///   `slice_exec_blake3 == hex(view.exec_text_blake3())`,
    ///   `entry.recipe.expected_output_blake3 == entry.slice_exec_blake3`,
    ///   `slice_len_bytes == view.exec_text_len()`, and
    ///   `entry.recipe.expected_contract_id == hex(view.contract_id())`.
    /// - For v1/v2 fat multi-ISA (`NFAT`) containers: requires a 1-to-1 bijection between
    ///   `view.fat_slices()` and `self.slice_recipes` matching `isa_profile`, live slice BLAKE3
    ///   (`hex(slice.artifact_blake3())`), `entry.recipe.expected_output_blake3`,
    ///   `entry.recipe.expected_contract_id == hex(view.contract_id())`, and
    ///   `slice_len_bytes == slice.payload_size_bytes()` — failing closed on missing slices,
    ///   extra unbacked slices, split-brain contracts, or 1-bit slice substitution.
    pub fn verify_against_npkg_view(
        &self,
        view: &NpkgContainerView<'_>,
        raw_npkg: &[u8],
    ) -> Result<(), NpkgRecipeError> {
        // 1. Recompute provenance_blake3 and every nested NobleRecipeV1 digest.
        self.validate()?;

        // 2. Bind `raw_npkg` to `view` to defeat stale-view / raw-buffer substitution.
        let raw_len_u64 = u64::try_from(raw_npkg.len()).map_err(|_| {
            NpkgRecipeError::new(E_NPKG_RECIPE_SLICE_MISMATCH, "raw_npkg length overflows u64")
        })?;
        if raw_len_u64 != view.structure().total_file_len() || raw_npkg.len() < NPKG_HEADER_SIZE {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_SLICE_MISMATCH,
                format!(
                    "raw_npkg length {} disagrees with verified container total_file_len {}",
                    raw_len_u64,
                    view.structure().total_file_len()
                ),
            ));
        }
        let raw_hdr_hash = *blake3::hash(&raw_npkg[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
        if raw_hdr_hash != *view.header_blake3() {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_SLICE_MISMATCH,
                "raw_npkg header BLAKE3 disagrees with authenticated NpkgContainerView",
            ));
        }

        let raw_exec = checked_subslice(
            raw_npkg,
            view.exec_text_off(),
            view.exec_text_len(),
            "exec_text",
        )?;
        let raw_exec_b3 = *blake3::hash(raw_exec).as_bytes();
        if raw_exec_b3 != *view.exec_text_blake3() {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_SLICE_MISMATCH,
                "raw_npkg exec_text BLAKE3 disagrees with authenticated NpkgContainerView",
            ));
        }

        let raw_payload = checked_subslice(
            raw_npkg,
            view.payload_off(),
            view.payload_len(),
            "payload",
        )?;
        let raw_payload_b3 = *blake3::hash(raw_payload).as_bytes();
        if raw_payload_b3 != *view.artifact_blake3() {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_SLICE_MISMATCH,
                "raw_npkg payload BLAKE3 disagrees with authenticated NpkgContainerView",
            ));
        }

        // 2b. Unconditionally bind container header identities to `package_recipe`.
        let view_contract_hex = encode_hex(view.contract_id());
        if view_contract_hex != self.package_recipe.expected_contract_id {
            return Err(NpkgRecipeError::new(
                E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
                format!(
                    "container header contract_id `{view_contract_hex}` disagrees with package_recipe.expected_contract_id `{}`",
                    self.package_recipe.expected_contract_id
                ),
            ));
        }
        let view_abi_hex = encode_hex(view.abi_id());
        if view_abi_hex != self.package_recipe.expected_abi_id {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_SLICE_MISMATCH,
                format!(
                    "container header abi_id `{view_abi_hex}` disagrees with package_recipe.expected_abi_id `{}`",
                    self.package_recipe.expected_abi_id
                ),
            ));
        }
        let view_artifact_hex = encode_hex(view.artifact_blake3());
        if view_artifact_hex != self.package_recipe.expected_output_blake3 {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_SLICE_MISMATCH,
                format!(
                    "container header artifact_blake3 `{view_artifact_hex}` disagrees with package_recipe.expected_output_blake3 `{}`",
                    self.package_recipe.expected_output_blake3
                ),
            ));
        }

        // 3. Enforce format-specific slice bindings exhaustively.
        match view.format() {
            NpkgContainerFormat::SingleIsaV1 => {
                if self.slice_recipes.is_empty() {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_RECIPE_MISSING_SLICE,
                        "single-ISA v1 container requires exactly 1 slice_recipes entry (got 0)",
                    ));
                }
                if self.slice_recipes.len() != 1 {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_RECIPE_EXTRA_SLICE,
                        format!(
                            "single-ISA v1 container cannot bind {} slice_recipes (expected exactly 1)",
                            self.slice_recipes.len()
                        ),
                    ));
                }
                let entry = &self.slice_recipes[0];
                let expected_exec_hex = encode_hex(&raw_exec_b3);
                if entry.slice_exec_blake3 != expected_exec_hex {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_RECIPE_SLICE_MISMATCH,
                        format!(
                            "v1 slice `{}` exec BLAKE3 mismatch: provenance `{}`, container `{expected_exec_hex}`",
                            entry.isa_profile, entry.slice_exec_blake3
                        ),
                    ));
                }
                if entry.recipe.expected_output_blake3 != entry.slice_exec_blake3 {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_RECIPE_SLICE_MISMATCH,
                        format!(
                            "v1 slice `{}` recipe.expected_output_blake3 `{}` disagrees with slice_exec_blake3 `{}`",
                            entry.isa_profile,
                            entry.recipe.expected_output_blake3,
                            entry.slice_exec_blake3
                        ),
                    ));
                }
                if entry.slice_len_bytes != view.exec_text_len() {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_RECIPE_SLICE_MISMATCH,
                        format!(
                            "v1 slice `{}` length mismatch: provenance {} B, container {} B",
                            entry.isa_profile,
                            entry.slice_len_bytes,
                            view.exec_text_len()
                        ),
                    ));
                }
                if entry.recipe.expected_contract_id != view_contract_hex {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
                        format!(
                            "v1 slice `{}` expected_contract_id `{}` disagrees with container header contract_id `{view_contract_hex}`",
                            entry.isa_profile, entry.recipe.expected_contract_id
                        ),
                    ));
                }
                Ok(())
            }
            NpkgContainerFormat::FatMultiIsaV1 | NpkgContainerFormat::FatMultiIsaV2 => {
                let fat_slices = view.fat_slices();
                let mut by_isa: BTreeMap<&str, &NpkgSliceRecipeEntry> = BTreeMap::new();
                for entry in &self.slice_recipes {
                    by_isa.insert(entry.isa_profile.as_str(), entry);
                }

                for fat_slice in fat_slices {
                    let isa_str = fat_slice.isa_profile().as_str();
                    let Some(entry) = by_isa.get(isa_str).copied() else {
                        return Err(NpkgRecipeError::new(
                            E_NPKG_RECIPE_MISSING_SLICE,
                            format!("missing slice_recipes provenance entry for NFAT slice `{isa_str}`"),
                        ));
                    };
                    if entry.recipe.expected_contract_id != view_contract_hex {
                        return Err(NpkgRecipeError::new(
                            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
                            format!(
                                "NFAT slice `{isa_str}` expected_contract_id `{}` disagrees with container header contract_id `{view_contract_hex}`",
                                entry.recipe.expected_contract_id
                            ),
                        ));
                    }
                    let raw_slice_off = view
                        .payload_off()
                        .checked_add(fat_slice.payload_offset())
                        .ok_or_else(|| {
                            NpkgRecipeError::new(
                                E_NPKG_RECIPE_SLICE_MISMATCH,
                                format!("NFAT slice `{isa_str}` offset overflow"),
                            )
                        })?;
                    let raw_slice = checked_subslice(
                        raw_npkg,
                        raw_slice_off,
                        fat_slice.payload_size_bytes(),
                        isa_str,
                    )?;
                    let raw_slice_b3 = *blake3::hash(raw_slice).as_bytes();
                    if raw_slice_b3 != *fat_slice.artifact_blake3() {
                        return Err(NpkgRecipeError::new(
                            E_NPKG_RECIPE_SLICE_MISMATCH,
                            format!(
                                "NFAT slice `{isa_str}` raw bytes disagree with authenticated slice digest"
                            ),
                        ));
                    }
                    let expected_slice_hex = encode_hex(&raw_slice_b3);
                    if entry.slice_exec_blake3 != expected_slice_hex {
                        return Err(NpkgRecipeError::new(
                            E_NPKG_RECIPE_SLICE_MISMATCH,
                            format!(
                                "NFAT slice `{isa_str}` digest mismatch: provenance `{}`, container `{expected_slice_hex}`",
                                entry.slice_exec_blake3
                            ),
                        ));
                    }
                    if entry.recipe.expected_output_blake3 != entry.slice_exec_blake3 {
                        return Err(NpkgRecipeError::new(
                            E_NPKG_RECIPE_SLICE_MISMATCH,
                            format!(
                                "NFAT slice `{isa_str}` recipe.expected_output_blake3 `{}` disagrees with slice_exec_blake3 `{}`",
                                entry.recipe.expected_output_blake3,
                                entry.slice_exec_blake3
                            ),
                        ));
                    }
                    if entry.slice_len_bytes != fat_slice.payload_size_bytes() {
                        return Err(NpkgRecipeError::new(
                            E_NPKG_RECIPE_SLICE_MISMATCH,
                            format!(
                                "NFAT slice `{isa_str}` length mismatch: provenance {} B, container {} B",
                                entry.slice_len_bytes,
                                fat_slice.payload_size_bytes()
                            ),
                        ));
                    }
                }

                if self.slice_recipes.len() != fat_slices.len() {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_RECIPE_EXTRA_SLICE,
                        format!(
                            "provenance declares {} slice_recipes but NFAT container has {} slices",
                            self.slice_recipes.len(),
                            fat_slices.len()
                        ),
                    ));
                }
                Ok(())
            }
        }
    }
}

fn checked_subslice<'a>(
    buf: &'a [u8],
    offset: u64,
    len: u64,
    label: &str,
) -> Result<&'a [u8], NpkgRecipeError> {
    let start = usize::try_from(offset).map_err(|_| {
        NpkgRecipeError::new(
            E_NPKG_RECIPE_SLICE_MISMATCH,
            format!("{label} offset overflows usize"),
        )
    })?;
    let sz = usize::try_from(len).map_err(|_| {
        NpkgRecipeError::new(
            E_NPKG_RECIPE_SLICE_MISMATCH,
            format!("{label} length overflows usize"),
        )
    })?;
    let end = start.checked_add(sz).ok_or_else(|| {
        NpkgRecipeError::new(
            E_NPKG_RECIPE_SLICE_MISMATCH,
            format!("{label} range overflows usize"),
        )
    })?;
    buf.get(start..end).ok_or_else(|| {
        NpkgRecipeError::new(
            E_NPKG_RECIPE_SLICE_MISMATCH,
            format!("{label} range {start}..{end} out of bounds for {} B", buf.len()),
        )
    })
}

// ============================================================================
// 2. Compact `.npkg` Witness Payloads (`NpkgCompactWitnessV1`)
// ============================================================================

/// Explicit compile-time trust-role marker proving [`NpkgCompactWitnessV1`] is NEVER standalone
/// execution admission.
///
/// A compact witness is strictly a content-addressed transport pointer (chunked castore manifest)
/// or a replayable proved rewrite trace. Actual execution admission MUST still obtain a live
/// verified `AdmissionReceipt` + `ProvenBound` (`AdmissionCapability`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NpkgCompactWitnessTrustRole {
    /// Compact transport pointer / replayable trace only — NEVER standalone execution admission.
    TransportPointerOrTraceOnly,
}

/// Closed enumeration of compact `.npkg` witness payload kinds (~200 B – ~2 KiB vs multi-MiB raw exports).
///
/// NOTE: Both variants are strictly **transport pointers or traces** — NEVER standalone
/// execution admission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgCompactWitnessKind {
    /// ~2 KiB pointer to deduplicated `mantle/castore/<64-hex>` proof chunks.
    ChunkedCastoreManifestRef {
        full_proof_blake3: String,
        manifest_castore_root: String,
        chunk_count: u32,
        total_logical_bytes: u64,
        shared_base_chunks: u32,
    },
    /// ~200 B replayable trace citing `NobleRewriteTraceSem` proved peephole rules.
    ProvedRewriteTraceWitness {
        base_slice_blake3: String,
        optimized_slice_blake3: String,
        base_receipt_blake3: String,
        rule_hashes: Vec<String>,
        rule_offsets: Vec<u32>,
        ct_checked_final_program: bool,
        step_bound_non_increasing: bool,
        byte_len_before: u32,
        byte_len_after: u32,
    },
}

const COMPACT_KIND_CHUNKED_TAG: &str = "chunked_castore_manifest_ref";
const COMPACT_KIND_REWRITE_TAG: &str = "proved_rewrite_trace_witness";

const CHUNKED_MANIFEST_ALLOWED_FIELDS: &[&str] = &[
    "kind",
    "full_proof_blake3",
    "manifest_castore_root",
    "chunk_count",
    "total_logical_bytes",
    "shared_base_chunks",
];

const REWRITE_TRACE_ALLOWED_FIELDS: &[&str] = &[
    "kind",
    "base_slice_blake3",
    "optimized_slice_blake3",
    "base_receipt_blake3",
    "rule_hashes",
    "rule_offsets",
    "ct_checked_final_program",
    "step_bound_non_increasing",
    "byte_len_before",
    "byte_len_after",
];

fn validate_castore_root(root: &str) -> Result<(), NpkgRecipeError> {
    let Some(hex_part) = root.strip_prefix(MANTLE_CASTORE_ROOT_PREFIX) else {
        return Err(NpkgRecipeError::new(
            E_NPKG_WITNESS_INVALID_CASTORE_ROOT,
            format!(
                "manifest_castore_root `{root}` must start with `{MANTLE_CASTORE_ROOT_PREFIX}`"
            ),
        ));
    };
    if hex_part.len() != 64
        || !hex_part
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return Err(NpkgRecipeError::new(
            E_NPKG_WITNESS_INVALID_CASTORE_ROOT,
            format!(
                "manifest_castore_root `{root}` must have exactly 64 lowercase hex chars after `{MANTLE_CASTORE_ROOT_PREFIX}`"
            ),
        ));
    }
    Ok(())
}

impl NpkgCompactWitnessKind {
    /// Validate every variant invariant fail-closed (exhaustive match, ZERO `..` wildcards).
    pub fn validate(&self) -> Result<(), NpkgRecipeError> {
        match self {
            Self::ChunkedCastoreManifestRef {
                full_proof_blake3,
                manifest_castore_root,
                chunk_count,
                total_logical_bytes,
                shared_base_chunks,
            } => {
                validate_hex64(full_proof_blake3, "full_proof_blake3")?;
                validate_castore_root(manifest_castore_root)?;
                if *chunk_count == 0 || *chunk_count > MAX_NPKG_COMPACT_WITNESS_CHUNKS {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_WITNESS_INVALID_CHUNKS,
                        format!(
                            "chunk_count {chunk_count} must be in 1..={MAX_NPKG_COMPACT_WITNESS_CHUNKS}"
                        ),
                    ));
                }
                if *shared_base_chunks > *chunk_count {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_WITNESS_INVALID_CHUNKS,
                        format!(
                            "shared_base_chunks {shared_base_chunks} exceeds chunk_count {chunk_count}"
                        ),
                    ));
                }
                if *total_logical_bytes == 0 || *total_logical_bytes == u64::MAX {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_WITNESS_INVALID_CHUNKS,
                        format!(
                            "total_logical_bytes {total_logical_bytes} must be non-zero and < u64::MAX"
                        ),
                    ));
                }
                Ok(())
            }
            Self::ProvedRewriteTraceWitness {
                base_slice_blake3,
                optimized_slice_blake3,
                base_receipt_blake3,
                rule_hashes,
                rule_offsets,
                ct_checked_final_program,
                step_bound_non_increasing,
                byte_len_before,
                byte_len_after,
            } => {
                validate_hex64(base_slice_blake3, "base_slice_blake3")?;
                validate_hex64(optimized_slice_blake3, "optimized_slice_blake3")?;
                validate_hex64(base_receipt_blake3, "base_receipt_blake3")?;

                if rule_hashes.is_empty() || rule_hashes.len() > MAX_NPKG_COMPACT_REWRITE_RULES {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_WITNESS_INVALID_TRACE,
                        format!(
                            "rule_hashes length {} must be in 1..={MAX_NPKG_COMPACT_REWRITE_RULES}",
                            rule_hashes.len()
                        ),
                    ));
                }
                if rule_hashes.len() != rule_offsets.len() {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_WITNESS_INVALID_TRACE,
                        format!(
                            "rule_hashes length {} != rule_offsets length {}",
                            rule_hashes.len(),
                            rule_offsets.len()
                        ),
                    ));
                }
                for (idx, rule_hash) in rule_hashes.iter().enumerate() {
                    validate_hex64(rule_hash, &format!("rule_hashes[{idx}]"))?;
                }
                if *byte_len_before == 0 || *byte_len_after == 0 {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_WITNESS_INVALID_TRACE,
                        "byte_len_before and byte_len_after must be > 0",
                    ));
                }
                if *byte_len_after > *byte_len_before {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_WITNESS_SIZE_GREW,
                        format!(
                            "rewrite grew executable slice size: byte_len_after ({byte_len_after}) > byte_len_before ({byte_len_before})"
                        ),
                    ));
                }
                for (idx, off) in rule_offsets.iter().enumerate() {
                    if *off >= *byte_len_before {
                        return Err(NpkgRecipeError::new(
                            E_NPKG_WITNESS_INVALID_TRACE,
                            format!(
                                "rule_offsets[{idx}] ({off}) out of bounds for byte_len_before ({byte_len_before})"
                            ),
                        ));
                    }
                }
                if !*ct_checked_final_program {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_WITNESS_CT_REQUIRED,
                        "ProvedRewriteTraceWitness requires ct_checked_final_program == true",
                    ));
                }
                if !*step_bound_non_increasing {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_WITNESS_STEP_BOUND_INCREASED,
                        "ProvedRewriteTraceWitness requires step_bound_non_increasing == true",
                    ));
                }
                Ok(())
            }
        }
    }

    fn hash_into(&self, h: &mut blake3::Hasher) {
        match self {
            Self::ChunkedCastoreManifestRef {
                full_proof_blake3,
                manifest_castore_root,
                chunk_count,
                total_logical_bytes,
                shared_base_chunks,
            } => {
                hash_len_prefixed_str(h, COMPACT_KIND_CHUNKED_TAG);
                hash_len_prefixed_str(h, full_proof_blake3);
                hash_len_prefixed_str(h, manifest_castore_root);
                h.update(&chunk_count.to_le_bytes());
                h.update(&total_logical_bytes.to_le_bytes());
                h.update(&shared_base_chunks.to_le_bytes());
            }
            Self::ProvedRewriteTraceWitness {
                base_slice_blake3,
                optimized_slice_blake3,
                base_receipt_blake3,
                rule_hashes,
                rule_offsets,
                ct_checked_final_program,
                step_bound_non_increasing,
                byte_len_before,
                byte_len_after,
            } => {
                hash_len_prefixed_str(h, COMPACT_KIND_REWRITE_TAG);
                hash_len_prefixed_str(h, base_slice_blake3);
                hash_len_prefixed_str(h, optimized_slice_blake3);
                hash_len_prefixed_str(h, base_receipt_blake3);
                let rules_len = u64::try_from(rule_hashes.len()).unwrap_or(u64::MAX);
                h.update(&rules_len.to_le_bytes());
                for rule in rule_hashes {
                    hash_len_prefixed_str(h, rule);
                }
                let offsets_len = u64::try_from(rule_offsets.len()).unwrap_or(u64::MAX);
                h.update(&offsets_len.to_le_bytes());
                for off in rule_offsets {
                    h.update(&off.to_le_bytes());
                }
                h.update(&[u8::from(*ct_checked_final_program)]);
                h.update(&[u8::from(*step_bound_non_increasing)]);
                h.update(&byte_len_before.to_le_bytes());
                h.update(&byte_len_after.to_le_bytes());
            }
        }
    }

    #[must_use]
    pub fn to_canonical_json(&self) -> String {
        match self {
            Self::ChunkedCastoreManifestRef {
                full_proof_blake3,
                manifest_castore_root,
                chunk_count,
                total_logical_bytes,
                shared_base_chunks,
            } => format!(
                "{{\"kind\":{},\"full_proof_blake3\":{},\"manifest_castore_root\":{},\"chunk_count\":{},\"total_logical_bytes\":{},\"shared_base_chunks\":{}}}",
                escape_json_string(COMPACT_KIND_CHUNKED_TAG),
                escape_json_string(full_proof_blake3),
                escape_json_string(manifest_castore_root),
                chunk_count,
                total_logical_bytes,
                shared_base_chunks,
            ),
            Self::ProvedRewriteTraceWitness {
                base_slice_blake3,
                optimized_slice_blake3,
                base_receipt_blake3,
                rule_hashes,
                rule_offsets,
                ct_checked_final_program,
                step_bound_non_increasing,
                byte_len_before,
                byte_len_after,
            } => {
                let mut hashes_buf = String::from("[");
                for (idx, rh) in rule_hashes.iter().enumerate() {
                    if idx > 0 {
                        hashes_buf.push(',');
                    }
                    hashes_buf.push_str(&escape_json_string(rh));
                }
                hashes_buf.push(']');

                let mut offsets_buf = String::from("[");
                for (idx, off) in rule_offsets.iter().enumerate() {
                    if idx > 0 {
                        offsets_buf.push(',');
                    }
                    offsets_buf.push_str(&format!("{off}"));
                }
                offsets_buf.push(']');

                format!(
                    "{{\"kind\":{},\"base_slice_blake3\":{},\"optimized_slice_blake3\":{},\"base_receipt_blake3\":{},\"rule_hashes\":{},\"rule_offsets\":{},\"ct_checked_final_program\":{},\"step_bound_non_increasing\":{},\"byte_len_before\":{},\"byte_len_after\":{}}}",
                    escape_json_string(COMPACT_KIND_REWRITE_TAG),
                    escape_json_string(base_slice_blake3),
                    escape_json_string(optimized_slice_blake3),
                    escape_json_string(base_receipt_blake3),
                    hashes_buf,
                    offsets_buf,
                    ct_checked_final_program,
                    step_bound_non_increasing,
                    byte_len_before,
                    byte_len_after,
                )
            }
        }
    }

    fn from_json_value(val: &JsonValue) -> Result<Self, NpkgRecipeError> {
        let obj = val.as_object().map_err(|_| {
            NpkgRecipeError::new(
                E_NPKG_RECIPE_INVALID_VALUE,
                "field `witness_kind` must be a JSON object",
            )
        })?;
        let kind_str = require_str_field(obj, "kind")?;
        match kind_str.as_str() {
            COMPACT_KIND_CHUNKED_TAG => {
                reject_unknown_fields(obj, CHUNKED_MANIFEST_ALLOWED_FIELDS, COMPACT_KIND_CHUNKED_TAG)?;
                let full_proof_blake3 = require_str_field(obj, "full_proof_blake3")?;
                let manifest_castore_root = require_str_field(obj, "manifest_castore_root")?;
                let chunk_count = require_u32_field(obj, "chunk_count")?;
                let total_logical_bytes = require_u64_field(obj, "total_logical_bytes")?;
                let shared_base_chunks = require_u32_field(obj, "shared_base_chunks")?;
                let kind = Self::ChunkedCastoreManifestRef {
                    full_proof_blake3,
                    manifest_castore_root,
                    chunk_count,
                    total_logical_bytes,
                    shared_base_chunks,
                };
                kind.validate()?;
                Ok(kind)
            }
            COMPACT_KIND_REWRITE_TAG => {
                reject_unknown_fields(obj, REWRITE_TRACE_ALLOWED_FIELDS, COMPACT_KIND_REWRITE_TAG)?;
                let base_slice_blake3 = require_str_field(obj, "base_slice_blake3")?;
                let optimized_slice_blake3 = require_str_field(obj, "optimized_slice_blake3")?;
                let base_receipt_blake3 = require_str_field(obj, "base_receipt_blake3")?;

                let hashes_val = obj.get("rule_hashes").ok_or_else(|| {
                    NpkgRecipeError::new(
                        E_NPKG_RECIPE_MISSING_FIELD,
                        "missing required field `rule_hashes`",
                    )
                })?;
                let hashes_arr = hashes_val.as_array().map_err(|_| {
                    NpkgRecipeError::new(
                        E_NPKG_RECIPE_INVALID_VALUE,
                        "field `rule_hashes` must be a JSON array",
                    )
                })?;
                if hashes_arr.is_empty() || hashes_arr.len() > MAX_NPKG_COMPACT_REWRITE_RULES {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_WITNESS_INVALID_TRACE,
                        format!(
                            "rule_hashes length {} must be in 1..={MAX_NPKG_COMPACT_REWRITE_RULES}",
                            hashes_arr.len()
                        ),
                    ));
                }
                let mut rule_hashes = Vec::with_capacity(hashes_arr.len());
                for (idx, item) in hashes_arr.iter().enumerate() {
                    let s = item.as_str().map_err(|_| {
                        NpkgRecipeError::new(
                            E_NPKG_RECIPE_INVALID_VALUE,
                            format!("rule_hashes[{idx}] must be a JSON string"),
                        )
                    })?;
                    rule_hashes.push(s.to_string());
                }

                let offsets_val = obj.get("rule_offsets").ok_or_else(|| {
                    NpkgRecipeError::new(
                        E_NPKG_RECIPE_MISSING_FIELD,
                        "missing required field `rule_offsets`",
                    )
                })?;
                let offsets_arr = offsets_val.as_array().map_err(|_| {
                    NpkgRecipeError::new(
                        E_NPKG_RECIPE_INVALID_VALUE,
                        "field `rule_offsets` must be a JSON array",
                    )
                })?;
                if offsets_arr.len() != rule_hashes.len() {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_WITNESS_INVALID_TRACE,
                        format!(
                            "rule_hashes length {} != rule_offsets length {}",
                            rule_hashes.len(),
                            offsets_arr.len()
                        ),
                    ));
                }
                let mut rule_offsets = Vec::with_capacity(offsets_arr.len());
                for (idx, item) in offsets_arr.iter().enumerate() {
                    let off = item.as_u32_strict().map_err(|err| {
                        NpkgRecipeError::new(
                            E_NPKG_RECIPE_INVALID_VALUE,
                            format!("rule_offsets[{idx}] invalid u32: {err:?}"),
                        )
                    })?;
                    rule_offsets.push(off);
                }

                let ct_checked_final_program = require_bool_field(obj, "ct_checked_final_program")?;
                let step_bound_non_increasing =
                    require_bool_field(obj, "step_bound_non_increasing")?;
                let byte_len_before = require_u32_field(obj, "byte_len_before")?;
                let byte_len_after = require_u32_field(obj, "byte_len_after")?;

                let kind = Self::ProvedRewriteTraceWitness {
                    base_slice_blake3,
                    optimized_slice_blake3,
                    base_receipt_blake3,
                    rule_hashes,
                    rule_offsets,
                    ct_checked_final_program,
                    step_bound_non_increasing,
                    byte_len_before,
                    byte_len_after,
                };
                kind.validate()?;
                Ok(kind)
            }
            other => Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_INVALID_VALUE,
                format!("unknown NpkgCompactWitnessKind `{other}`"),
            )),
        }
    }
}

/// Compact `.npkg` witness payload (`noble-npkg-compact-witness/v1`).
///
/// **TRUST BOUNDARY:** `NpkgCompactWitnessV1` is strictly a compact **transport pointer or
/// proved rewrite trace** (`NpkgCompactWitnessTrustRole::TransportPointerOrTraceOnly`) —
/// **NEVER** standalone execution admission! Execution admission still requires live replay
/// against consumer-owned statements / verified `AdmissionReceipt` + `ProvenBound`
/// (`AdmissionCapability`). Derives ZERO `Deserialize` and ZERO `Default`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgCompactWitnessV1 {
    pub schema: String,
    pub witness_kind: NpkgCompactWitnessKind,
    pub witness_blake3: String,
}

const COMPACT_WITNESS_V1_ALLOWED_FIELDS: &[&str] = &["schema", "witness_kind", "witness_blake3"];

impl NpkgCompactWitnessV1 {
    /// Construct a validated [`NpkgCompactWitnessV1`] and compute its canonical `witness_blake3`.
    pub fn build(witness_kind: NpkgCompactWitnessKind) -> Result<Self, NpkgRecipeError> {
        let mut witness = Self {
            schema: NPKG_COMPACT_WITNESS_SCHEMA_V1.to_string(),
            witness_kind,
            witness_blake3: String::new(),
        };
        witness.validate_payload_fields()?;
        witness.witness_blake3 = witness.recompute_witness_blake3();
        witness.validate()?;
        Ok(witness)
    }

    /// Compile-time trust role reminder: strictly transport pointer / trace, never standalone admission.
    #[must_use]
    pub const fn trust_role(&self) -> NpkgCompactWitnessTrustRole {
        NpkgCompactWitnessTrustRole::TransportPointerOrTraceOnly
    }

    /// Recompute the canonical domain-separated BLAKE3 digest over EVERY field (ZERO `..` wildcards).
    #[must_use]
    pub fn recompute_witness_blake3(&self) -> String {
        let Self {
            schema,
            witness_kind,
            witness_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(NPKG_COMPACT_WITNESS_DIGEST_DOMAIN_V1.as_bytes());
        h.update(&[0u8]);
        hash_len_prefixed_str(&mut h, schema);
        witness_kind.hash_into(&mut h);
        h.finalize().to_hex().to_string()
    }

    fn validate_payload_fields(&self) -> Result<(), NpkgRecipeError> {
        let Self {
            schema,
            witness_kind,
            witness_blake3: _,
        } = self;

        if schema != NPKG_COMPACT_WITNESS_SCHEMA_V1 {
            return Err(NpkgRecipeError::new(
                E_NPKG_WITNESS_UNSUPPORTED_SCHEMA,
                format!(
                    "unsupported compact witness schema `{schema}` (expected `{NPKG_COMPACT_WITNESS_SCHEMA_V1}`)"
                ),
            ));
        }
        witness_kind.validate()?;
        Ok(())
    }

    /// Strictly validate every field and recompute & verify `witness_blake3` fail-closed.
    pub fn validate(&self) -> Result<(), NpkgRecipeError> {
        self.validate_payload_fields()?;
        validate_hex64(&self.witness_blake3, "witness_blake3")?;
        let computed = self.recompute_witness_blake3();
        if computed != self.witness_blake3 {
            return Err(NpkgRecipeError::new(
                E_NPKG_WITNESS_DIGEST_MISMATCH,
                format!(
                    "witness_blake3 mismatch: declared `{}`, recomputed `{computed}`",
                    self.witness_blake3
                ),
            ));
        }
        Ok(())
    }

    /// Encode canonically as deterministic compact JSON (exhaustive destructuring, ZERO `..`).
    #[must_use]
    pub fn to_canonical_json(&self) -> String {
        let Self {
            schema,
            witness_kind,
            witness_blake3,
        } = self;
        format!(
            "{{\"schema\":{},\"witness_kind\":{},\"witness_blake3\":{}}}",
            escape_json_string(schema),
            witness_kind.to_canonical_json(),
            escape_json_string(witness_blake3),
        )
    }

    /// Strictly parse [`NpkgCompactWitnessV1`] from UTF-8 JSON bytes via `mini_json`,
    /// rejecting duplicate keys, unknown fields, invalid casts/bounds, and tampered `witness_blake3`.
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, NpkgRecipeError> {
        if bytes.len() > MAX_NPKG_COMPACT_WITNESS_JSON_BYTES {
            return Err(NpkgRecipeError::new(
                E_NPKG_RECIPE_JSON_SYNTAX,
                format!(
                    "compact witness JSON size {} exceeds maximum {MAX_NPKG_COMPACT_WITNESS_JSON_BYTES}",
                    bytes.len()
                ),
            ));
        }
        let text = core::str::from_utf8(bytes)
            .map_err(|err| NpkgRecipeError::new(E_NPKG_RECIPE_UTF8, format!("invalid UTF-8: {err}")))?;
        let root = parse_strict_json(text).map_err(map_mini_json_err)?;
        let obj = root.as_object().map_err(|_| {
            NpkgRecipeError::new(
                E_NPKG_RECIPE_INVALID_VALUE,
                "noble-npkg-compact-witness/v1 root must be a JSON object",
            )
        })?;
        reject_unknown_fields(
            obj,
            COMPACT_WITNESS_V1_ALLOWED_FIELDS,
            NPKG_COMPACT_WITNESS_SCHEMA_V1,
        )?;

        let schema = require_str_field(obj, "schema")?;
        let kind_val = obj.get("witness_kind").ok_or_else(|| {
            NpkgRecipeError::new(
                E_NPKG_RECIPE_MISSING_FIELD,
                "missing required field `witness_kind`",
            )
        })?;
        let witness_kind = NpkgCompactWitnessKind::from_json_value(kind_val)?;
        let witness_blake3 = require_str_field(obj, "witness_blake3")?;

        let witness = Self {
            schema,
            witness_kind,
            witness_blake3,
        };
        witness.validate()?;
        Ok(witness)
    }

    /// Verify compact witness consistency against an executable slice's BLAKE3 digest.
    ///
    /// - Re-validates `self` (including `witness_blake3` and all CT/step/size/chunk invariants).
    /// - Validates `actual_slice_blake3` is strict 64 lowercase hex.
    /// - For `ProvedRewriteTraceWitness`: enforces `optimized_slice_blake3 == actual_slice_blake3`
    ///   fail-closed (`E_NPKG_WITNESS_SLICE_MISMATCH`).
    /// - For `ChunkedCastoreManifestRef`: verifies manifest pointer integrity; slice-to-proof
    ///   binding is discharged when hydrating and replaying the full proof at `manifest_castore_root`
    ///   (this compact pointer is NEVER standalone execution admission).
    pub fn verify_against_slice_digest(
        &self,
        actual_slice_blake3: &str,
    ) -> Result<(), NpkgRecipeError> {
        self.validate()?;
        validate_hex64(actual_slice_blake3, "actual_slice_blake3")?;
        match &self.witness_kind {
            NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
                full_proof_blake3: _,
                manifest_castore_root: _,
                chunk_count: _,
                total_logical_bytes: _,
                shared_base_chunks: _,
            } => Ok(()),
            NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
                base_slice_blake3: _,
                optimized_slice_blake3,
                base_receipt_blake3: _,
                rule_hashes: _,
                rule_offsets: _,
                ct_checked_final_program: _,
                step_bound_non_increasing: _,
                byte_len_before: _,
                byte_len_after: _,
            } => {
                if optimized_slice_blake3 != actual_slice_blake3 {
                    return Err(NpkgRecipeError::new(
                        E_NPKG_WITNESS_SLICE_MISMATCH,
                        format!(
                            "rewrite trace optimized_slice_blake3 `{optimized_slice_blake3}` != actual slice `{actual_slice_blake3}`"
                        ),
                    ));
                }
                Ok(())
            }
        }
    }
}

// ============================================================================
// 3. Semantic `.npkg` Diff & Fail-Closed Upgrade Gate
// ============================================================================

/// Semantic diff for a single ISA slice present in both old and new `.npkg` provenance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgSliceSemanticDiff {
    pub isa_profile: String,
    pub old_slice_blake3: String,
    pub new_slice_blake3: String,
    pub byte_len_delta: i64,
    pub transform_kind: RecipeTransformKind,
    pub rule_hashes: Vec<String>,
    pub cutoff: SemanticCutoffDecision,
}

/// Package-wide semantic diff across two validated [`NpkgRecipeProvenanceV1`] records.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NpkgSemanticDiff {
    pub package_cutoff: SemanticCutoffDecision,
    pub package_transform: RecipeTransformKind,
    pub callers_affected: bool,
    pub slice_diffs: Vec<NpkgSliceSemanticDiff>,
    pub added_isa_profiles: Vec<String>,
    pub removed_isa_profiles: Vec<String>,
}

/// Closed upgrade gate verdict returned by [`evaluate_npkg_upgrade_gate`] before any `mmap(PROT_EXEC)`.
///
/// Contract-breaking upgrades (`FullReverifyRequired` or stale `caller_expected_contract_id`)
/// are NOT representable here: [`evaluate_npkg_upgrade_gate`] fails closed with
/// [`E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NpkgUpgradeDecision {
    /// Package & all slices are alpha-identical with unchanged slice bytes: skip re-proving & reuse cache.
    ReuseCachedNoReprove { canonical_ssa_blake3: String },
    /// Portable `contract_id` and target `abi_id` preserved: hot-swap callee while callers stay unaffected.
    HotSwapCallersUnaffected { contract_id: String, abi_id: String },
    /// Portable `contract_id` preserved across an `abi_id` change: reuse source/spec proofs, re-verify target ABI only.
    ReverifyTargetAbiOnly {
        contract_id: String,
        old_abi_id: String,
        new_abi_id: String,
    },
}

fn cutoff_affects_callers(decision: &SemanticCutoffDecision) -> bool {
    match decision {
        SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
            canonical_ssa_blake3: _,
        }
        | SemanticCutoffDecision::ContractPreservedReuseCallers {
            contract_id: _,
            abi_id: _,
        } => false,
        SemanticCutoffDecision::ContractPreservedNewAbi {
            contract_id: _,
            old_abi_id: _,
            new_abi_id: _,
        }
        | SemanticCutoffDecision::FullReverifyRequired { reason: _ } => true,
    }
}

/// Compute a deterministic semantic diff between two validated [`NpkgRecipeProvenanceV1`] records.
pub fn diff_npkg_provenance(
    old: &NpkgRecipeProvenanceV1,
    new: &NpkgRecipeProvenanceV1,
) -> Result<NpkgSemanticDiff, NpkgRecipeError> {
    old.validate()?;
    new.validate()?;

    let old_pkg_id = old.package_recipe.expected_layer_identity();
    let new_pkg_id = new.package_recipe.expected_layer_identity();
    let package_cutoff =
        evaluate_semantic_early_cutoff(&old_pkg_id, &new_pkg_id).map_err(map_recipe_err)?;
    let package_transform = new.package_recipe.transform;

    let mut old_slices: BTreeMap<&str, &NpkgSliceRecipeEntry> = BTreeMap::new();
    for entry in &old.slice_recipes {
        old_slices.insert(entry.isa_profile.as_str(), entry);
    }
    let mut new_slices: BTreeMap<&str, &NpkgSliceRecipeEntry> = BTreeMap::new();
    for entry in &new.slice_recipes {
        new_slices.insert(entry.isa_profile.as_str(), entry);
    }

    let mut slice_diffs: Vec<NpkgSliceSemanticDiff> = Vec::new();
    let mut removed_isa_profiles: Vec<String> = Vec::new();
    let mut added_isa_profiles: Vec<String> = Vec::new();
    let mut callers_affected = cutoff_affects_callers(&package_cutoff);

    for (isa, old_entry) in &old_slices {
        match new_slices.get(isa) {
            None => {
                removed_isa_profiles.push((*isa).to_string());
                callers_affected = true;
            }
            Some(new_entry) => {
                let old_slice_id = old_entry.recipe.expected_layer_identity();
                let new_slice_id = new_entry.recipe.expected_layer_identity();
                let cutoff = evaluate_semantic_early_cutoff(&old_slice_id, &new_slice_id)
                    .map_err(map_recipe_err)?;
                if cutoff_affects_callers(&cutoff) {
                    callers_affected = true;
                }
                let delta_i128 =
                    i128::from(new_entry.slice_len_bytes) - i128::from(old_entry.slice_len_bytes);
                let byte_len_delta = i64::try_from(delta_i128).map_err(|_| {
                    NpkgRecipeError::new(
                        E_NPKG_RECIPE_INVALID_VALUE,
                        format!("slice `{isa}` byte_len_delta overflows i64"),
                    )
                })?;
                slice_diffs.push(NpkgSliceSemanticDiff {
                    isa_profile: (*isa).to_string(),
                    old_slice_blake3: old_entry.slice_exec_blake3.clone(),
                    new_slice_blake3: new_entry.slice_exec_blake3.clone(),
                    byte_len_delta,
                    transform_kind: new_entry.recipe.transform,
                    rule_hashes: new_entry.recipe.rule_hashes.clone(),
                    cutoff,
                });
            }
        }
    }

    for isa in new_slices.keys() {
        if !old_slices.contains_key(isa) {
            added_isa_profiles.push((*isa).to_string());
        }
    }

    Ok(NpkgSemanticDiff {
        package_cutoff,
        package_transform,
        callers_affected,
        slice_diffs,
        added_isa_profiles,
        removed_isa_profiles,
    })
}

/// Fail-closed `.npkg` upgrade gate enforced BEFORE any `mmap(PROT_EXEC)`.
///
/// - Validates `caller_expected_contract_id`, `old`, and `new`.
/// - Enforces [`verify_caller_import_compatibility`] against `new`'s `contract_id`.
/// - Rejects `FullReverifyRequired` on either the package OR any common ISA slice fail-closed
///   with [`E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE`].
/// - Computes the conservative upgrade decision across package and slice diffs so altered slice
///   bytes can never bypass callee verification via `ReuseCachedNoReprove`.
pub fn evaluate_npkg_upgrade_gate(
    caller_expected_contract_id: &str,
    old: &NpkgRecipeProvenanceV1,
    new: &NpkgRecipeProvenanceV1,
) -> Result<NpkgUpgradeDecision, NpkgRecipeError> {
    validate_hex64(caller_expected_contract_id, "caller_expected_contract_id")?;
    let diff = diff_npkg_provenance(old, new)?;
    let old_id = old.package_recipe.expected_layer_identity();
    let new_id = new.package_recipe.expected_layer_identity();

    verify_caller_import_compatibility(caller_expected_contract_id, &new_id)
        .map_err(map_recipe_err)?;
    for entry in &new.slice_recipes {
        let entry_id = entry.recipe.expected_layer_identity();
        verify_caller_import_compatibility(caller_expected_contract_id, &entry_id)
            .map_err(map_recipe_err)?;
    }

    let mut slice_new_abi: Option<(String, String, String)> = None;
    let package_output_changed =
        old.package_recipe.expected_output_blake3 != new.package_recipe.expected_output_blake3;
    let removed_isa_requires_reverify = !diff.removed_isa_profiles.is_empty();
    let mut slice_requires_hotswap = !diff.added_isa_profiles.is_empty() || package_output_changed;
    for sd in &diff.slice_diffs {
        match &sd.cutoff {
            SemanticCutoffDecision::FullReverifyRequired { reason } => {
                return Err(NpkgRecipeError::new(
                    E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
                    format!(
                        "slice `{}` contract incompatible during upgrade: {reason}",
                        sd.isa_profile
                    ),
                ));
            }
            SemanticCutoffDecision::ContractPreservedNewAbi {
                contract_id,
                old_abi_id,
                new_abi_id,
            } => {
                if slice_new_abi.is_none() {
                    slice_new_abi =
                        Some((contract_id.clone(), old_abi_id.clone(), new_abi_id.clone()));
                }
            }
            SemanticCutoffDecision::ContractPreservedReuseCallers {
                contract_id: _,
                abi_id: _,
            } => {
                slice_requires_hotswap = true;
            }
            SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
                canonical_ssa_blake3: _,
            } => {
                if sd.old_slice_blake3 != sd.new_slice_blake3 {
                    slice_requires_hotswap = true;
                }
            }
        }
    }

    match diff.package_cutoff {
        SemanticCutoffDecision::FullReverifyRequired { reason } => Err(NpkgRecipeError::new(
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE,
            reason,
        )),
        SemanticCutoffDecision::ContractPreservedNewAbi {
            contract_id,
            old_abi_id,
            new_abi_id,
        } => Ok(NpkgUpgradeDecision::ReverifyTargetAbiOnly {
            contract_id,
            old_abi_id,
            new_abi_id,
        }),
        SemanticCutoffDecision::ContractPreservedReuseCallers {
            contract_id,
            abi_id,
        } => {
            if let Some((s_contract, old_abi_id, new_abi_id)) = slice_new_abi {
                return Ok(NpkgUpgradeDecision::ReverifyTargetAbiOnly {
                    contract_id: s_contract,
                    old_abi_id,
                    new_abi_id,
                });
            }
            if removed_isa_requires_reverify {
                return Ok(NpkgUpgradeDecision::ReverifyTargetAbiOnly {
                    contract_id,
                    old_abi_id: old_id.abi_id,
                    new_abi_id: abi_id,
                });
            }
            Ok(NpkgUpgradeDecision::HotSwapCallersUnaffected {
                contract_id,
                abi_id,
            })
        }
        SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
            canonical_ssa_blake3,
        } => {
            if let Some((s_contract, old_abi_id, new_abi_id)) = slice_new_abi {
                return Ok(NpkgUpgradeDecision::ReverifyTargetAbiOnly {
                    contract_id: s_contract,
                    old_abi_id,
                    new_abi_id,
                });
            }
            if removed_isa_requires_reverify {
                return Ok(NpkgUpgradeDecision::ReverifyTargetAbiOnly {
                    contract_id: new_id.contract_id,
                    old_abi_id: old_id.abi_id,
                    new_abi_id: new_id.abi_id,
                });
            }
            if slice_requires_hotswap {
                return Ok(NpkgUpgradeDecision::HotSwapCallersUnaffected {
                    contract_id: new_id.contract_id,
                    abi_id: new_id.abi_id,
                });
            }
            Ok(NpkgUpgradeDecision::ReuseCachedNoReprove {
                canonical_ssa_blake3,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    use crate::npkg_core::{
        verify_npkg_container_bytes, NpkgCoreAuth, NFAT_PAYLOAD_HEADER_SIZE, NFAT_PAYLOAD_MAGIC,
        NFAT_SLICE_RECORD_SIZE, NPKG_FLAG_ELF_DYN, NPKG_FLAG_FAT_MULTI_ISA,
        NPKG_FLAG_HAS_EXEC_TEXT, NPKG_MAGIC, NPKG_MAGIC_V2, NPKG_PAGE_SIZE,
        NPKG_SYMTAB_ENTRY_SIZE, NPKG_VERSION, NPKG_VERSION_V2,
    };
    use crate::recipe::NobleRecipeV1Params;

    fn h(label: &[u8]) -> String {
        blake3::hash(label).to_hex().to_string()
    }

    fn mk_recipe(
        ssa: &str,
        contract: &str,
        abi: &str,
        transform: RecipeTransformKind,
        rules: Vec<String>,
        output: &[u8],
    ) -> NobleRecipeV1 {
        NobleRecipeV1::build(NobleRecipeV1Params {
            parent_blake3: h(b"parent-raw"),
            parent_canonical_ssa_blake3: ssa.to_string(),
            parent_contract_id: contract.to_string(),
            parent_abi_id: abi.to_string(),
            pinned_toolchain_blake3: h(b"noble-toolchain-4.35.0"),
            transform,
            rule_hashes: rules,
            params_canonical_json: "{\"opt_level\":2}".to_string(),
            expected_output_blake3: blake3::hash(output).to_hex().to_string(),
            expected_canonical_ssa_blake3: ssa.to_string(),
            expected_contract_id: contract.to_string(),
            expected_abi_id: abi.to_string(),
        })
        .expect("build recipe")
    }

    fn align_up(v: usize, align: usize) -> usize {
        let rem = v % align;
        if rem == 0 {
            v
        } else {
            v + (align - rem)
        }
    }

    fn make_symtab_entry(name: &str, off: u32, size: u32, stack: u32, isa: &str) -> [u8; 128] {
        let mut e = [0u8; 128];
        e[..name.len()].copy_from_slice(name.as_bytes());
        e[64..68].copy_from_slice(&off.to_le_bytes());
        e[68..72].copy_from_slice(&size.to_le_bytes());
        e[72..76].copy_from_slice(&stack.to_le_bytes());
        e[80..80 + isa.len()].copy_from_slice(isa.as_bytes());
        e
    }

    fn build_npkg_fixture(
        magic: [u8; 8],
        version: u32,
        extra_flags: u32,
        spec_id: [u8; 32],
        contract_id: [u8; 32],
        abi_id: [u8; 32],
        symtab: &[u8],
        symtab_count: u32,
        metadata: &[u8],
        exec_text: &[u8],
        payload: &[u8],
    ) -> Vec<u8> {
        let mut out = vec![0u8; NPKG_HEADER_SIZE];
        let symtab_off = out.len() as u64;
        out.extend_from_slice(symtab);
        let metadata_off = align_up(out.len(), 8);
        out.resize(metadata_off, 0);
        out.extend_from_slice(metadata);
        let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
        out.resize(exec_text_off, 0);
        out.extend_from_slice(exec_text);
        let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize);
        out.resize(payload_off, 0);
        out.extend_from_slice(payload);

        let total_len = out.len() as u64;
        let flags = NPKG_FLAG_HAS_EXEC_TEXT | NPKG_FLAG_ELF_DYN | extra_flags;
        let payload_b3 = *blake3::hash(payload).as_bytes();
        let symtab_b3 = *blake3::hash(symtab).as_bytes();
        let meta_b3 = *blake3::hash(metadata).as_bytes();
        let exec_b3 = *blake3::hash(exec_text).as_bytes();
        let empty_b3 = *blake3::hash(&[]).as_bytes();

        out[0..8].copy_from_slice(&magic);
        out[8..12].copy_from_slice(&version.to_le_bytes());
        out[12..16].copy_from_slice(&flags.to_le_bytes());
        out[16..48].copy_from_slice(&spec_id);
        out[48..80].copy_from_slice(&contract_id);
        out[80..112].copy_from_slice(&abi_id);
        out[112..144].copy_from_slice(&payload_b3);
        out[144..152].copy_from_slice(&symtab_off.to_le_bytes());
        out[152..156].copy_from_slice(&symtab_count.to_le_bytes());
        out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
        out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
        out[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
        out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
        out[184..192].copy_from_slice(&(payload.len() as u64).to_le_bytes());
        out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
        out[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
        out[240..248].copy_from_slice(&total_len.to_le_bytes());
        out[256..288].copy_from_slice(&symtab_b3);
        out[288..320].copy_from_slice(&meta_b3);
        out[320..352].copy_from_slice(&payload_b3);
        out[352..384].copy_from_slice(&exec_b3);
        out[384..416].copy_from_slice(&empty_b3);
        out[416..448].copy_from_slice(&empty_b3);
        let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
        out[480..512].copy_from_slice(&hdr_b3);
        out
    }

    fn build_nfat_payload(slices: &[(NpkgCoreIsaProfile, &[u8])]) -> Vec<u8> {
        let dir_end = NFAT_PAYLOAD_HEADER_SIZE + slices.len() * NFAT_SLICE_RECORD_SIZE;
        let mut out = vec![0u8; dir_end];
        out[0..8].copy_from_slice(&NFAT_PAYLOAD_MAGIC);
        out[8..12].copy_from_slice(&(slices.len() as u32).to_le_bytes());
        for (idx, &(profile, bytes)) in slices.iter().enumerate() {
            let off = align_up(out.len(), 16);
            out.resize(off, 0);
            out.extend_from_slice(bytes);
            let rec = NFAT_PAYLOAD_HEADER_SIZE + idx * NFAT_SLICE_RECORD_SIZE;
            out[rec..rec + 4].copy_from_slice(&profile.wire_id().to_le_bytes());
            out[rec + 8..rec + 16].copy_from_slice(&(off as u64).to_le_bytes());
            out[rec + 16..rec + 24].copy_from_slice(&(bytes.len() as u64).to_le_bytes());
            let b3 = *blake3::hash(bytes).as_bytes();
            out[rec + 32..rec + 64].copy_from_slice(&b3);
        }
        out
    }

    #[test]
    fn provenance_v1_roundtrip_metadata_extract_and_v1_v2_container_verification() {
        // 1. Backward compatibility: legacy metadata without `recipe_provenance` returns Ok(None).
        let legacy_meta = br#"{"schema":"npkg-metadata/v1","name":"legacy_pkg"}"#;
        assert_eq!(
            NpkgRecipeProvenanceV1::extract_from_npkg_metadata(legacy_meta)
                .expect("legacy metadata ok"),
            None
        );

        // 2. v1 single-ISA container binding & tamper controls.
        let spec = [0x11u8; 32];
        let contract = [0x22u8; 32];
        let abi = [0x33u8; 32];
        let exec_v1 = [0x48u8, 0x89, 0xf8, 0xc3];
        let payload_v1 = b"\x7fELF-npkg-recipe-v1";
        let sym_v1 = make_symtab_entry("noble_fn", 0, 4, 8, "x86_64-baseline");

        let pkg_recipe = mk_recipe(
            &h(b"ssa-v1"),
            &encode_hex(&contract),
            &encode_hex(&abi),
            RecipeTransformKind::LowerX86Regalloc,
            Vec::new(),
            payload_v1,
        );
        let slice_entry = NpkgSliceRecipeEntry::new(
            "x86_64-baseline",
            blake3::hash(&exec_v1).to_hex().to_string(),
            exec_v1.len() as u64,
            mk_recipe(
                &h(b"ssa-v1"),
                &encode_hex(&contract),
                &encode_hex(&abi),
                RecipeTransformKind::LowerX86Regalloc,
                Vec::new(),
                &exec_v1,
            ),
        )
        .expect("slice entry");

        let prov_v1 =
            NpkgRecipeProvenanceV1::build(pkg_recipe.clone(), vec![slice_entry.clone()])
                .expect("build prov_v1");
        let meta_with_prov = format!(
            "{{\"schema\":\"npkg-metadata/v1\",\"recipe_provenance\":{}}}",
            prov_v1.to_canonical_json()
        );
        let extracted = NpkgRecipeProvenanceV1::extract_from_npkg_metadata(meta_with_prov.as_bytes())
            .expect("extract")
            .expect("present");
        assert_eq!(extracted, prov_v1);

        let npkg_v1 = build_npkg_fixture(
            NPKG_MAGIC,
            NPKG_VERSION,
            0,
            spec,
            contract,
            abi,
            &sym_v1,
            1,
            meta_with_prov.as_bytes(),
            &exec_v1,
            payload_v1,
        );
        let view_v1 = verify_npkg_container_bytes(
            &npkg_v1,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec,
                expected_exec_text_blake3: *blake3::hash(&exec_v1).as_bytes(),
                expected_artifact_blake3: Some(*blake3::hash(payload_v1).as_bytes()),
            },
        )
        .expect("verify v1");
        prov_v1
            .verify_against_npkg_view(&view_v1, &npkg_v1)
            .expect("v1 provenance verifies");

        // 1-bit tamper in raw_npkg exec_text fails closed!
        let mut tampered_raw_v1 = npkg_v1.clone();
        tampered_raw_v1[view_v1.exec_text_off() as usize] ^= 0x01;
        assert_eq!(
            prov_v1
                .verify_against_npkg_view(&view_v1, &tampered_raw_v1)
                .unwrap_err()
                .code,
            E_NPKG_RECIPE_SLICE_MISMATCH
        );

        // 3. v2 fat multi-ISA container binding & missing/extra/substituted slice rejection.
        let x86_slice = b"\x7fELF-x86-64-avx512vl-slice";
        let arm_slice = b"\x7fELF-aarch64-neon-slice-bytes";
        let nfat = build_nfat_payload(&[
            (NpkgCoreIsaProfile::X86_64Avx512Vl, x86_slice),
            (NpkgCoreIsaProfile::Aarch64Neon, arm_slice),
        ]);
        let mut exec_v2 = vec![0u8; 4096 + 8];
        exec_v2[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xc3]);
        exec_v2[4096..4104].copy_from_slice(&[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]);
        let mut symtab_v2 = Vec::new();
        symtab_v2.extend_from_slice(&make_symtab_entry("noble_fn", 0, 4, 8, "x86_64-avx512vl"));
        symtab_v2.extend_from_slice(&make_symtab_entry("noble_fn", 4096, 8, 8, "aarch64-neon"));

        let s_x86 = NpkgSliceRecipeEntry::new(
            "x86_64-avx512vl",
            blake3::hash(x86_slice).to_hex().to_string(),
            x86_slice.len() as u64,
            mk_recipe(
                &h(b"ssa-v2"),
                &encode_hex(&contract),
                &encode_hex(&abi),
                RecipeTransformKind::LowerX86Regalloc,
                Vec::new(),
                x86_slice,
            ),
        )
        .expect("x86 slice");
        let s_arm = NpkgSliceRecipeEntry::new(
            "aarch64-neon",
            blake3::hash(arm_slice).to_hex().to_string(),
            arm_slice.len() as u64,
            mk_recipe(
                &h(b"ssa-v2"),
                &encode_hex(&contract),
                &h(b"abi-aarch64"),
                RecipeTransformKind::LowerAarch64Lap,
                Vec::new(),
                arm_slice,
            ),
        )
        .expect("arm slice");
        let fat_pkg_recipe = mk_recipe(
            &h(b"ssa-v2"),
            &encode_hex(&contract),
            &encode_hex(&abi),
            RecipeTransformKind::PackFatNpkgV2,
            Vec::new(),
            &nfat,
        );
        let prov_v2 = NpkgRecipeProvenanceV1::build(
            fat_pkg_recipe.clone(),
            vec![s_x86.clone(), s_arm.clone()],
        )
        .expect("prov_v2");
        let meta_v2 = format!(
            "{{\"schema\":\"npkg-fat-metadata/v1\",\"recipe_provenance\":{}}}",
            prov_v2.to_canonical_json()
        );
        let npkg_v2 = build_npkg_fixture(
            NPKG_MAGIC_V2,
            NPKG_VERSION_V2,
            NPKG_FLAG_FAT_MULTI_ISA,
            spec,
            contract,
            abi,
            &symtab_v2,
            2,
            meta_v2.as_bytes(),
            &exec_v2,
            &nfat,
        );
        let view_v2 = verify_npkg_container_bytes(
            &npkg_v2,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec,
                expected_exec_text_blake3: *blake3::hash(&exec_v2).as_bytes(),
                expected_artifact_blake3: Some(*blake3::hash(&nfat).as_bytes()),
            },
        )
        .expect("verify v2");
        prov_v2
            .verify_against_npkg_view(&view_v2, &npkg_v2)
            .expect("v2 fat provenance verifies");

        // Missing NFAT slice provenance fails closed!
        let missing_arm = NpkgRecipeProvenanceV1::build(fat_pkg_recipe.clone(), vec![s_x86.clone()])
            .expect("missing arm prov");
        assert_eq!(
            missing_arm
                .verify_against_npkg_view(&view_v2, &npkg_v2)
                .unwrap_err()
                .code,
            E_NPKG_RECIPE_MISSING_SLICE
        );

        // Extra unbacked slice provenance fails closed!
        let s_extra = NpkgSliceRecipeEntry::new(
            "x86_64-avx2",
            h(b"unbacked-avx2"),
            16,
            mk_recipe(
                &h(b"ssa-v2"),
                &encode_hex(&contract),
                &encode_hex(&abi),
                RecipeTransformKind::LowerX86Regalloc,
                Vec::new(),
                b"unbacked-avx2",
            ),
        )
        .expect("extra slice");
        let extra_prov = NpkgRecipeProvenanceV1::build(
            fat_pkg_recipe.clone(),
            vec![s_x86.clone(), s_arm.clone(), s_extra],
        )
        .expect("extra prov");
        assert_eq!(
            extra_prov
                .verify_against_npkg_view(&view_v2, &npkg_v2)
                .unwrap_err()
                .code,
            E_NPKG_RECIPE_EXTRA_SLICE
        );

        // 1-bit slice substitution fails closed!
        let swapped_arm = NpkgSliceRecipeEntry::new(
            "aarch64-neon",
            h(b"substituted-arm-slice"),
            s_arm.slice_len_bytes,
            mk_recipe(
                &h(b"ssa-v2"),
                &encode_hex(&contract),
                &h(b"abi-aarch64"),
                RecipeTransformKind::LowerAarch64Lap,
                Vec::new(),
                b"substituted-arm-slice",
            ),
        )
        .expect("swapped arm entry");
        let subst_prov = NpkgRecipeProvenanceV1::build(fat_pkg_recipe, vec![s_x86, swapped_arm])
            .expect("subst prov");
        assert_eq!(
            subst_prov
                .verify_against_npkg_view(&view_v2, &npkg_v2)
                .unwrap_err()
                .code,
            E_NPKG_RECIPE_SLICE_MISMATCH
        );
    }

    #[test]
    fn provenance_parser_rejects_dup_key_unknown_field_too_many_slices_dup_isa_and_tamper() {
        let pkg = mk_recipe(
            &h(b"ssa"),
            &h(b"c"),
            &h(b"a"),
            RecipeTransformKind::PackFatNpkgV2,
            Vec::new(),
            b"pkg",
        );
        let s1_recipe = mk_recipe(
            &h(b"ssa"),
            &h(b"c"),
            &h(b"a"),
            RecipeTransformKind::LowerX86Regalloc,
            Vec::new(),
            b"s1",
        );
        let s1 = NpkgSliceRecipeEntry::new("x86_64-baseline", h(b"s1"), 32, s1_recipe)
            .expect("s1");
        let prov = NpkgRecipeProvenanceV1::build(pkg.clone(), vec![s1.clone()]).expect("prov");
        let json = prov.to_canonical_json();

        // Duplicate key
        let dup = json.replacen(
            "\"schema\":\"noble-npkg-recipe-provenance/v1\"",
            "\"schema\":\"noble-npkg-recipe-provenance/v1\",\"schema\":\"noble-npkg-recipe-provenance/v1\"",
            1,
        );
        assert_eq!(
            NpkgRecipeProvenanceV1::from_json_bytes(dup.as_bytes())
                .unwrap_err()
                .code,
            E_NPKG_RECIPE_DUPLICATE_KEY
        );

        // Unknown field
        let unk = json.replacen(
            "\"schema\":\"noble-npkg-recipe-provenance/v1\"",
            "\"schema\":\"noble-npkg-recipe-provenance/v1\",\"bypass\":true",
            1,
        );
        assert_eq!(
            NpkgRecipeProvenanceV1::from_json_bytes(unk.as_bytes())
                .unwrap_err()
                .code,
            E_NPKG_RECIPE_UNKNOWN_FIELD
        );

        // Tampered provenance_blake3
        let tampered = json.replace(&prov.provenance_blake3, &h(b"forged-prov-b3"));
        assert_eq!(
            NpkgRecipeProvenanceV1::from_json_bytes(tampered.as_bytes())
                .unwrap_err()
                .code,
            E_NPKG_RECIPE_DIGEST_MISMATCH
        );

        // Duplicate isa_profile
        assert_eq!(
            NpkgRecipeProvenanceV1::build(pkg.clone(), vec![s1.clone(), s1])
                .unwrap_err()
                .code,
            E_NPKG_RECIPE_DUPLICATE_ISA
        );

        // > 16 slices
        let mut too_many = Vec::with_capacity(MAX_NPKG_PROVENANCE_SLICES + 1);
        for i in 0..=MAX_NPKG_PROVENANCE_SLICES {
            let label = format!("slice-{i}");
            let r_i = mk_recipe(
                &h(b"ssa"),
                &h(b"c"),
                &h(b"a"),
                RecipeTransformKind::LowerX86Regalloc,
                Vec::new(),
                label.as_bytes(),
            );
            too_many.push(
                NpkgSliceRecipeEntry::new(
                    format!("isa-profile-{i}"),
                    h(label.as_bytes()),
                    16,
                    r_i,
                )
                .expect("entry"),
            );
        }
        assert_eq!(
            NpkgRecipeProvenanceV1::build(pkg, too_many)
                .unwrap_err()
                .code,
            E_NPKG_RECIPE_TOO_MANY_SLICES
        );
    }

    #[test]
    fn compact_witness_v1_both_variants_roundtrip_and_fail_closed_controls() {
        // 1. ChunkedCastoreManifestRef
        let castore_root = format!("{MANTLE_CASTORE_ROOT_PREFIX}{}", h(b"manifest-root"));
        let chunked = NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
            full_proof_blake3: h(b"full-proof-export"),
            manifest_castore_root: castore_root.clone(),
            chunk_count: 16,
            total_logical_bytes: 2_097_152,
            shared_base_chunks: 14,
        })
        .expect("chunked witness");
        assert_eq!(
            chunked.trust_role(),
            NpkgCompactWitnessTrustRole::TransportPointerOrTraceOnly
        );
        let chunked_json = chunked.to_canonical_json();
        assert!(chunked_json.len() < 2048);
        assert_eq!(
            NpkgCompactWitnessV1::from_json_bytes(chunked_json.as_bytes()).expect("parse"),
            chunked
        );
        chunked
            .verify_against_slice_digest(&h(b"actual-slice"))
            .expect("chunked digest check");

        // Bad castore prefix & chunks > 512 & shared > total
        assert_eq!(
            NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
                full_proof_blake3: h(b"fp"),
                manifest_castore_root: format!("mantle/outputs/{}", h(b"wrong-prefix")),
                chunk_count: 4,
                total_logical_bytes: 4096,
                shared_base_chunks: 2,
            })
            .unwrap_err()
            .code,
            E_NPKG_WITNESS_INVALID_CASTORE_ROOT
        );
        assert_eq!(
            NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
                full_proof_blake3: h(b"fp"),
                manifest_castore_root: castore_root.clone(),
                chunk_count: 513,
                total_logical_bytes: 4096,
                shared_base_chunks: 2,
            })
            .unwrap_err()
            .code,
            E_NPKG_WITNESS_INVALID_CHUNKS
        );
        assert_eq!(
            NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ChunkedCastoreManifestRef {
                full_proof_blake3: h(b"fp"),
                manifest_castore_root: castore_root,
                chunk_count: 4,
                total_logical_bytes: 4096,
                shared_base_chunks: 5,
            })
            .unwrap_err()
            .code,
            E_NPKG_WITNESS_INVALID_CHUNKS
        );

        // 2. ProvedRewriteTraceWitness
        let opt_slice = h(b"opt-slice");
        let trace = NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
            base_slice_blake3: h(b"base-slice"),
            optimized_slice_blake3: opt_slice.clone(),
            base_receipt_blake3: h(b"base-receipt"),
            rule_hashes: vec![h(b"rule-shift-or-to-rol"), h(b"rule-add-zero-elim")],
            rule_offsets: vec![4, 24],
            ct_checked_final_program: true,
            step_bound_non_increasing: true,
            byte_len_before: 64,
            byte_len_after: 50,
        })
        .expect("trace witness");
        let trace_json = trace.to_canonical_json();
        assert_eq!(
            NpkgCompactWitnessV1::from_json_bytes(trace_json.as_bytes()).expect("parse trace"),
            trace
        );
        trace
            .verify_against_slice_digest(&opt_slice)
            .expect("matching slice digest passes");
        assert_eq!(
            trace
                .verify_against_slice_digest(&h(b"wrong-slice"))
                .unwrap_err()
                .code,
            E_NPKG_WITNESS_SLICE_MISMATCH
        );

        // Fail-closed: ct_checked == false, step_bound == false, byte_len grew, mismatched vec len
        assert_eq!(
            NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
                base_slice_blake3: h(b"b"),
                optimized_slice_blake3: h(b"o"),
                base_receipt_blake3: h(b"r"),
                rule_hashes: vec![h(b"rule")],
                rule_offsets: vec![0],
                ct_checked_final_program: false,
                step_bound_non_increasing: true,
                byte_len_before: 32,
                byte_len_after: 28,
            })
            .unwrap_err()
            .code,
            E_NPKG_WITNESS_CT_REQUIRED
        );
        assert_eq!(
            NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
                base_slice_blake3: h(b"b"),
                optimized_slice_blake3: h(b"o"),
                base_receipt_blake3: h(b"r"),
                rule_hashes: vec![h(b"rule")],
                rule_offsets: vec![0],
                ct_checked_final_program: true,
                step_bound_non_increasing: false,
                byte_len_before: 32,
                byte_len_after: 28,
            })
            .unwrap_err()
            .code,
            E_NPKG_WITNESS_STEP_BOUND_INCREASED
        );
        assert_eq!(
            NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
                base_slice_blake3: h(b"b"),
                optimized_slice_blake3: h(b"o"),
                base_receipt_blake3: h(b"r"),
                rule_hashes: vec![h(b"rule")],
                rule_offsets: vec![0],
                ct_checked_final_program: true,
                step_bound_non_increasing: true,
                byte_len_before: 32,
                byte_len_after: 36,
            })
            .unwrap_err()
            .code,
            E_NPKG_WITNESS_SIZE_GREW
        );
        assert_eq!(
            NpkgCompactWitnessV1::build(NpkgCompactWitnessKind::ProvedRewriteTraceWitness {
                base_slice_blake3: h(b"b"),
                optimized_slice_blake3: h(b"o"),
                base_receipt_blake3: h(b"r"),
                rule_hashes: vec![h(b"r1"), h(b"r2")],
                rule_offsets: vec![0],
                ct_checked_final_program: true,
                step_bound_non_increasing: true,
                byte_len_before: 32,
                byte_len_after: 28,
            })
            .unwrap_err()
            .code,
            E_NPKG_WITNESS_INVALID_TRACE
        );
    }

    #[test]
    fn semantic_diff_and_fail_closed_upgrade_gate_cover_all_cutoffs() {
        let c1 = h(b"contract-v1");
        let c2 = h(b"contract-v2-breaking");
        let abi1 = h(b"abi-x86-sysv");
        let abi2 = h(b"abi-aarch64-aapcs");
        let ssa1 = h(b"ssa-canon-1");
        let ssa2 = h(b"ssa-canon-2-optimized");

        let mk_prov = |ssa: &str,
                       contract: &str,
                       abi: &str,
                       transform: RecipeTransformKind,
                       slice_bytes: &[u8],
                       rules: Vec<String>| {
            let pkg = mk_recipe(ssa, contract, abi, transform, rules.clone(), slice_bytes);
            let slice = NpkgSliceRecipeEntry::new(
                "x86_64-avx2",
                blake3::hash(slice_bytes).to_hex().to_string(),
                slice_bytes.len() as u64,
                mk_recipe(ssa, contract, abi, transform, rules, slice_bytes),
            )
            .expect("slice");
            NpkgRecipeProvenanceV1::build(pkg, vec![slice]).expect("prov")
        };

        let base = mk_prov(
            &ssa1,
            &c1,
            &abi1,
            RecipeTransformKind::LowerX86Regalloc,
            b"0123456789abcdef",
            Vec::new(),
        );

        // 1. Alpha-identical with unchanged bytes -> ReuseCachedNoReprove
        let alpha_same = mk_prov(
            &ssa1,
            &c1,
            &abi1,
            RecipeTransformKind::AstAlphaRefactor,
            b"0123456789abcdef",
            Vec::new(),
        );
        let diff1 = diff_npkg_provenance(&base, &alpha_same).expect("diff1");
        assert!(!diff1.callers_affected);
        assert_eq!(diff1.slice_diffs.len(), 1);
        assert_eq!(diff1.slice_diffs[0].byte_len_delta, 0);
        assert_eq!(
            evaluate_npkg_upgrade_gate(&c1, &base, &alpha_same).expect("gate 1"),
            NpkgUpgradeDecision::ReuseCachedNoReprove {
                canonical_ssa_blake3: ssa1.clone(),
            }
        );

        // 2. Peephole optimization shrinking slice bytes (contract & ABI preserved) -> HotSwapCallersUnaffected
        let rule_rol = h(b"rule-shift-or-to-rol");
        let optimized = mk_prov(
            &ssa2,
            &c1,
            &abi1,
            RecipeTransformKind::PeepholeRewriteTrace,
            b"0123456789",
            vec![rule_rol.clone()],
        );
        let diff2 = diff_npkg_provenance(&base, &optimized).expect("diff2");
        assert!(!diff2.callers_affected);
        assert_eq!(diff2.slice_diffs[0].byte_len_delta, -6);
        assert_eq!(diff2.slice_diffs[0].rule_hashes, vec![rule_rol]);
        assert_eq!(
            evaluate_npkg_upgrade_gate(&c1, &base, &optimized).expect("gate 2"),
            NpkgUpgradeDecision::HotSwapCallersUnaffected {
                contract_id: c1.clone(),
                abi_id: abi1.clone(),
            }
        );

        // 3. New ABI preserving contract -> ReverifyTargetAbiOnly
        let new_abi = mk_prov(
            &ssa1,
            &c1,
            &abi2,
            RecipeTransformKind::LowerAarch64Lap,
            b"0123456789abcdef0123",
            Vec::new(),
        );
        let diff3 = diff_npkg_provenance(&base, &new_abi).expect("diff3");
        assert!(diff3.callers_affected);
        assert_eq!(diff3.slice_diffs[0].byte_len_delta, 4);
        assert_eq!(
            evaluate_npkg_upgrade_gate(&c1, &base, &new_abi).expect("gate 3"),
            NpkgUpgradeDecision::ReverifyTargetAbiOnly {
                contract_id: c1.clone(),
                old_abi_id: abi1.clone(),
                new_abi_id: abi2,
            }
        );

        // 4. Breaking contract change -> fail closed with E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE!
        let breaking = mk_prov(
            &ssa2,
            &c2,
            &abi1,
            RecipeTransformKind::AstContractRefactor,
            b"0123456789abcdef",
            Vec::new(),
        );
        let diff4 = diff_npkg_provenance(&base, &breaking).expect("diff4");
        assert!(diff4.callers_affected);
        assert_eq!(
            evaluate_npkg_upgrade_gate(&c1, &base, &breaking)
                .unwrap_err()
                .code,
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE
        );
        // Even if caller claims c2, old->new contract broke so upgrade gate STILL rejects fail-closed!
        assert_eq!(
            evaluate_npkg_upgrade_gate(&c2, &base, &breaking)
                .unwrap_err()
                .code,
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE
        );
        // Stale caller holding c2 against an unchanged c1 package ALSO fails closed!
        assert_eq!(
            evaluate_npkg_upgrade_gate(&c2, &base, &alpha_same)
                .unwrap_err()
                .code,
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE
        );
    }

    #[test]
    fn gate_p0_and_p1_regressions_split_brain_header_binding_empty_v1_removed_isa_and_output_drift()
    {
        let spec = [0x11u8; 32];
        let contract_a = [0x22u8; 32];
        let contract_b = [0x29u8; 32];
        let contract_a_hex = encode_hex(&contract_a);
        let contract_b_hex = encode_hex(&contract_b);
        let abi_a = [0x33u8; 32];
        let abi_b = [0x39u8; 32];
        let abi_a_hex = encode_hex(&abi_a);
        let abi_arm_hex = h(b"abi-aarch64-neon");
        let ssa1 = h(b"ssa-reg-1");

        let x86_slice = b"\x7fELF-reg-x86-baseline";
        let arm_slice = b"\x7fELF-reg-aarch64-neon";
        let nfat = build_nfat_payload(&[
            (NpkgCoreIsaProfile::X86_64Baseline, x86_slice),
            (NpkgCoreIsaProfile::Aarch64Neon, arm_slice),
        ]);
        let mut exec_v2 = vec![0u8; 4096 + 8];
        exec_v2[0..4].copy_from_slice(&[0x90, 0x90, 0x90, 0xc3]);
        exec_v2[4096..4104].copy_from_slice(&[0x1f, 0x20, 0x03, 0xd5, 0xc0, 0x03, 0x5f, 0xd6]);
        let mut symtab_v2 = Vec::new();
        symtab_v2.extend_from_slice(&make_symtab_entry("noble_fn", 0, 4, 8, "x86_64-baseline"));
        symtab_v2.extend_from_slice(&make_symtab_entry("noble_fn", 4096, 8, 8, "aarch64-neon"));

        let s_x86_a = NpkgSliceRecipeEntry::new(
            "x86_64-baseline",
            blake3::hash(x86_slice).to_hex().to_string(),
            x86_slice.len() as u64,
            mk_recipe(
                &ssa1,
                &contract_a_hex,
                &abi_a_hex,
                RecipeTransformKind::LowerX86Regalloc,
                Vec::new(),
                x86_slice,
            ),
        )
        .expect("x86 slice a");
        let s_arm_a = NpkgSliceRecipeEntry::new(
            "aarch64-neon",
            blake3::hash(arm_slice).to_hex().to_string(),
            arm_slice.len() as u64,
            mk_recipe(
                &ssa1,
                &contract_a_hex,
                &abi_arm_hex,
                RecipeTransformKind::LowerAarch64Lap,
                Vec::new(),
                arm_slice,
            ),
        )
        .expect("arm slice a");
        let s_arm_b = NpkgSliceRecipeEntry::new(
            "aarch64-neon",
            blake3::hash(arm_slice).to_hex().to_string(),
            arm_slice.len() as u64,
            mk_recipe(
                &ssa1,
                &contract_b_hex,
                &abi_arm_hex,
                RecipeTransformKind::LowerAarch64Lap,
                Vec::new(),
                arm_slice,
            ),
        )
        .expect("arm slice b");

        let pkg_a = mk_recipe(
            &ssa1,
            &contract_a_hex,
            &abi_a_hex,
            RecipeTransformKind::PackFatNpkgV2,
            Vec::new(),
            &nfat,
        );

        // P1-1: entry.recipe.expected_output_blake3 != entry.slice_exec_blake3 rejected on construction & JSON parse!
        let bad_slice_err = NpkgSliceRecipeEntry::new(
            "x86_64-baseline",
            h(b"different-slice-digest"),
            x86_slice.len() as u64,
            s_x86_a.recipe.clone(),
        )
        .unwrap_err();
        assert_eq!(bad_slice_err.code, E_NPKG_RECIPE_SLICE_MISMATCH);

        let mut forged_slice_mismatch = NpkgRecipeProvenanceV1 {
            schema: NPKG_RECIPE_PROVENANCE_SCHEMA_V1.to_string(),
            package_recipe: pkg_a.clone(),
            slice_recipes: vec![
                NpkgSliceRecipeEntry {
                    isa_profile: "x86_64-baseline".to_string(),
                    slice_exec_blake3: h(b"different-slice-digest"),
                    slice_len_bytes: x86_slice.len() as u64,
                    recipe: s_x86_a.recipe.clone(),
                },
                s_arm_a.clone(),
            ],
            provenance_blake3: String::new(),
        };
        forged_slice_mismatch.provenance_blake3 =
            forged_slice_mismatch.recompute_provenance_blake3();
        assert_eq!(
            NpkgRecipeProvenanceV1::from_json_bytes(
                forged_slice_mismatch.to_canonical_json().as_bytes()
            )
            .unwrap_err()
            .code,
            E_NPKG_RECIPE_SLICE_MISMATCH
        );

        // P0-1: Split-brain multi-ISA contract_id rejected at build, JSON parse, verify_against_npkg_view, and upgrade gate!
        assert_eq!(
            NpkgRecipeProvenanceV1::build(pkg_a.clone(), vec![s_x86_a.clone(), s_arm_b.clone()])
                .unwrap_err()
                .code,
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE
        );
        let mut forged_split_brain = NpkgRecipeProvenanceV1 {
            schema: NPKG_RECIPE_PROVENANCE_SCHEMA_V1.to_string(),
            package_recipe: pkg_a.clone(),
            slice_recipes: vec![s_x86_a.clone(), s_arm_b],
            provenance_blake3: String::new(),
        };
        forged_split_brain.provenance_blake3 = forged_split_brain.recompute_provenance_blake3();
        assert_eq!(
            NpkgRecipeProvenanceV1::from_json_bytes(
                forged_split_brain.to_canonical_json().as_bytes()
            )
            .unwrap_err()
            .code,
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE
        );

        let prov_clean = NpkgRecipeProvenanceV1::build(
            pkg_a.clone(),
            vec![s_x86_a.clone(), s_arm_a.clone()],
        )
        .expect("clean fat prov");
        let meta_clean = format!(
            "{{\"schema\":\"npkg-fat-metadata/v1\",\"recipe_provenance\":{}}}",
            prov_clean.to_canonical_json()
        );
        let npkg_clean = build_npkg_fixture(
            NPKG_MAGIC_V2,
            NPKG_VERSION_V2,
            NPKG_FLAG_FAT_MULTI_ISA,
            spec,
            contract_a,
            abi_a,
            &symtab_v2,
            2,
            meta_clean.as_bytes(),
            &exec_v2,
            &nfat,
        );
        let view_clean = verify_npkg_container_bytes(
            &npkg_clean,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec,
                expected_exec_text_blake3: *blake3::hash(&exec_v2).as_bytes(),
                expected_artifact_blake3: Some(*blake3::hash(&nfat).as_bytes()),
            },
        )
        .expect("view clean");
        assert_eq!(
            forged_split_brain
                .verify_against_npkg_view(&view_clean, &npkg_clean)
                .unwrap_err()
                .code,
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE
        );
        assert_eq!(
            evaluate_npkg_upgrade_gate(&contract_a_hex, &prov_clean, &forged_split_brain)
                .unwrap_err()
                .code,
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE
        );

        // P0-2: Mutated container header abi_id / contract_id / artifact_blake3 with stale provenance fails closed!
        let npkg_mut_abi = build_npkg_fixture(
            NPKG_MAGIC_V2,
            NPKG_VERSION_V2,
            NPKG_FLAG_FAT_MULTI_ISA,
            spec,
            contract_a,
            abi_b,
            &symtab_v2,
            2,
            meta_clean.as_bytes(),
            &exec_v2,
            &nfat,
        );
        let view_mut_abi = verify_npkg_container_bytes(
            &npkg_mut_abi,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec,
                expected_exec_text_blake3: *blake3::hash(&exec_v2).as_bytes(),
                expected_artifact_blake3: Some(*blake3::hash(&nfat).as_bytes()),
            },
        )
        .expect("view mut abi");
        assert_eq!(
            prov_clean
                .verify_against_npkg_view(&view_mut_abi, &npkg_mut_abi)
                .unwrap_err()
                .code,
            E_NPKG_RECIPE_SLICE_MISMATCH
        );

        let npkg_mut_contract = build_npkg_fixture(
            NPKG_MAGIC_V2,
            NPKG_VERSION_V2,
            NPKG_FLAG_FAT_MULTI_ISA,
            spec,
            contract_b,
            abi_a,
            &symtab_v2,
            2,
            meta_clean.as_bytes(),
            &exec_v2,
            &nfat,
        );
        let view_mut_contract = verify_npkg_container_bytes(
            &npkg_mut_contract,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec,
                expected_exec_text_blake3: *blake3::hash(&exec_v2).as_bytes(),
                expected_artifact_blake3: Some(*blake3::hash(&nfat).as_bytes()),
            },
        )
        .expect("view mut contract");
        assert_eq!(
            prov_clean
                .verify_against_npkg_view(&view_mut_contract, &npkg_mut_contract)
                .unwrap_err()
                .code,
            E_NPKG_UPGRADE_CONTRACT_INCOMPATIBLE
        );

        // Mutated payload (artifact_blake3) on SingleIsaV1 while keeping stale package_recipe.expected_output_blake3
        let exec_v1 = [0x48u8, 0x89, 0xf8, 0xc3];
        let payload_v1 = b"\x7fELF-reg-v1-payload";
        let payload_v1_mut = b"\x7fELF-reg-v1-payload-MUTATED";
        let sym_v1 = make_symtab_entry("noble_fn", 0, 4, 8, "x86_64-baseline");
        let pkg_v1 = mk_recipe(
            &ssa1,
            &contract_a_hex,
            &abi_a_hex,
            RecipeTransformKind::LowerX86Regalloc,
            Vec::new(),
            payload_v1,
        );
        let slice_v1 = NpkgSliceRecipeEntry::new(
            "x86_64-baseline",
            blake3::hash(&exec_v1).to_hex().to_string(),
            exec_v1.len() as u64,
            mk_recipe(
                &ssa1,
                &contract_a_hex,
                &abi_a_hex,
                RecipeTransformKind::LowerX86Regalloc,
                Vec::new(),
                &exec_v1,
            ),
        )
        .expect("v1 slice");
        let prov_v1_ok =
            NpkgRecipeProvenanceV1::build(pkg_v1.clone(), vec![slice_v1]).expect("prov v1 ok");
        let meta_v1_ok = format!(
            "{{\"schema\":\"npkg-metadata/v1\",\"recipe_provenance\":{}}}",
            prov_v1_ok.to_canonical_json()
        );
        let npkg_v1_mut_payload = build_npkg_fixture(
            NPKG_MAGIC,
            NPKG_VERSION,
            0,
            spec,
            contract_a,
            abi_a,
            &sym_v1,
            1,
            meta_v1_ok.as_bytes(),
            &exec_v1,
            payload_v1_mut,
        );
        let view_v1_mut_payload = verify_npkg_container_bytes(
            &npkg_v1_mut_payload,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec,
                expected_exec_text_blake3: *blake3::hash(&exec_v1).as_bytes(),
                expected_artifact_blake3: Some(*blake3::hash(payload_v1_mut).as_bytes()),
            },
        )
        .expect("view v1 mut payload");
        assert_eq!(
            prov_v1_ok
                .verify_against_npkg_view(&view_v1_mut_payload, &npkg_v1_mut_payload)
                .unwrap_err()
                .code,
            E_NPKG_RECIPE_SLICE_MISMATCH
        );

        // P0-2: SingleIsaV1 with empty slice_recipes rejected with E_NPKG_RECIPE_MISSING_SLICE!
        let prov_v1_empty =
            NpkgRecipeProvenanceV1::build(pkg_v1, Vec::new()).expect("prov v1 empty");
        let meta_v1_empty = format!(
            "{{\"schema\":\"npkg-metadata/v1\",\"recipe_provenance\":{}}}",
            prov_v1_empty.to_canonical_json()
        );
        let npkg_v1_empty = build_npkg_fixture(
            NPKG_MAGIC,
            NPKG_VERSION,
            0,
            spec,
            contract_a,
            abi_a,
            &sym_v1,
            1,
            meta_v1_empty.as_bytes(),
            &exec_v1,
            payload_v1,
        );
        let view_v1_empty = verify_npkg_container_bytes(
            &npkg_v1_empty,
            &NpkgCoreAuth::KeylessBlake3Pin {
                expected_spec_id: spec,
                expected_exec_text_blake3: *blake3::hash(&exec_v1).as_bytes(),
                expected_artifact_blake3: Some(*blake3::hash(payload_v1).as_bytes()),
            },
        )
        .expect("view v1 empty");
        assert_eq!(
            prov_v1_empty
                .verify_against_npkg_view(&view_v1_empty, &npkg_v1_empty)
                .unwrap_err()
                .code,
            E_NPKG_RECIPE_MISSING_SLICE
        );

        // P0-3a: Dropping an ISA slice (`removed_isa_profiles` non-empty) MUST return ReverifyTargetAbiOnly!
        let prov_dropped_arm =
            NpkgRecipeProvenanceV1::build(pkg_a.clone(), vec![s_x86_a.clone()]).expect("drop arm");
        assert_eq!(
            evaluate_npkg_upgrade_gate(&contract_a_hex, &prov_clean, &prov_dropped_arm)
                .expect("dropped arm returns ReverifyTargetAbiOnly"),
            NpkgUpgradeDecision::ReverifyTargetAbiOnly {
                contract_id: contract_a_hex.clone(),
                old_abi_id: abi_a_hex.clone(),
                new_abi_id: abi_a_hex.clone(),
            }
        );

        // P0-3b: package_recipe.expected_output_blake3 drift with identical (ssa, contract_id, abi_id)
        //        and identical slices MUST NEVER return ReuseCachedNoReprove!
        let pkg_a_drifted_output = mk_recipe(
            &ssa1,
            &contract_a_hex,
            &abi_a_hex,
            RecipeTransformKind::PackFatNpkgV2,
            Vec::new(),
            b"drifted-package-payload",
        );
        let prov_output_drift =
            NpkgRecipeProvenanceV1::build(pkg_a_drifted_output, vec![s_x86_a, s_arm_a])
                .expect("drifted output prov");
        assert_eq!(
            evaluate_npkg_upgrade_gate(&contract_a_hex, &prov_clean, &prov_output_drift)
                .expect("output drift returns HotSwapCallersUnaffected"),
            NpkgUpgradeDecision::HotSwapCallersUnaffected {
                contract_id: contract_a_hex,
                abi_id: abi_a_hex,
            }
        );
    }
}
