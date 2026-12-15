#![forbid(unsafe_code)]
//! Pure `#![no_std]` + `alloc` Proof-Carrying Derivation (`NobleRecipeV1`),
//! 4-Layer Semantic Early Cutoff Engine, and Typed `.nssa` Alpha-Rename &
//! Rewrite-Trace Helpers (`noble-verify-core::recipe`).
//!
//! Security & TCB Trust Boundary:
//! - [`NobleRecipeV1`] is strictly a deterministic, content-addressed **derivation recipe**
//!   and reproducible artifact identity record. It derives ZERO `Deserialize` traits and NEVER
//!   constructs `AdmissionCapability`, `AdmissionReceipt`, `ReleaseReceipt`, or `VerifiedImplSlot`.
//! - Every wire parse runs through the zero-dependency `#![no_std]` strict JSON parser
//!   (`crate::witness_envelope::mini_json`), rejecting duplicate keys, unknown fields,
//!   non-64-hex BLAKE3 digests, `rule_hashes.len() > 128`, `params_canonical_json.len() > 16_384`,
//!   and mismatched `recipe_blake3` fail-closed.
//! - ZERO `#[allow(...)]`, ZERO `..` struct wildcards, ZERO POSIX / `std` dependencies.

use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec::Vec,
};
use core::fmt;

use crate::witness_envelope::mini_json::{
    escape_json_string, parse_strict_json, JsonValue, MiniJsonError,
};

/// Canonical schema identifier for v1 Proof-Carrying Derivations (`NobleRecipeV1`).
pub const NOBLE_RECIPE_SCHEMA_V1: &str = "noble-recipe/v1";

/// Domain separator for canonical BLAKE3 digest over ALL fields of [`NobleRecipeV1`].
pub const NOBLE_RECIPE_DIGEST_DOMAIN_V1: &str = "noble-recipe-digest/v1";

/// Domain separator for alpha-normalized `.nssa` canonical source BLAKE3 hashing.
pub const NSSA_ALPHA_CANON_DIGEST_DOMAIN_V1: &str = "noble-nssa-alpha-canon/v1";

/// Hard upper bound on Lean-proved rewrite `rule_hashes` per recipe.
pub const MAX_RECIPE_RULE_HASHES: usize = 128;

/// Hard upper bound on `params_canonical_json` byte length (16 KiB).
pub const MAX_RECIPE_PARAMS_JSON_BYTES: usize = 16_384;

/// Hard upper bound on serialized `NobleRecipeV1` JSON bytes accepted by `from_json_bytes` (64 KiB).
pub const MAX_RECIPE_JSON_BYTES: usize = 65_536;

/// Denial code: recipe wire bytes are not valid UTF-8.
pub const E_RECIPE_UTF8: &str = "E_RECIPE_UTF8";
/// Denial code: malformed JSON syntax, nesting depth exceeded, or oversized wire payload.
pub const E_RECIPE_JSON_SYNTAX: &str = "E_RECIPE_JSON_SYNTAX";
/// Denial code: duplicate JSON object key rejected fail-closed.
pub const E_RECIPE_DUPLICATE_KEY: &str = "E_RECIPE_DUPLICATE_KEY";
/// Denial code: unknown JSON object field rejected fail-closed.
pub const E_RECIPE_UNKNOWN_FIELD: &str = "E_RECIPE_UNKNOWN_FIELD";
/// Denial code: required JSON object field omitted.
pub const E_RECIPE_MISSING_FIELD: &str = "E_RECIPE_MISSING_FIELD";
/// Denial code: invalid field value or type.
pub const E_RECIPE_INVALID_VALUE: &str = "E_RECIPE_INVALID_VALUE";
/// Denial code: unsupported recipe schema version.
pub const E_RECIPE_UNSUPPORTED_SCHEMA: &str = "E_RECIPE_UNSUPPORTED_SCHEMA";
/// Denial code: invalid lowercase 64-hex BLAKE3 digest.
pub const E_RECIPE_INVALID_DIGEST: &str = "E_RECIPE_INVALID_DIGEST";
/// Denial code: `rule_hashes` exceeds `MAX_RECIPE_RULE_HASHES` (128).
pub const E_RECIPE_TOO_MANY_RULES: &str = "E_RECIPE_TOO_MANY_RULES";
/// Denial code: `params_canonical_json` exceeds `MAX_RECIPE_PARAMS_JSON_BYTES` (16_384).
pub const E_RECIPE_PARAMS_TOO_LARGE: &str = "E_RECIPE_PARAMS_TOO_LARGE";
/// Denial code: declared `recipe_blake3` disagrees with canonical recomputed digest.
pub const E_RECIPE_DIGEST_MISMATCH: &str = "E_RECIPE_DIGEST_MISMATCH";
/// Denial code: replayed output bytes do not match `expected_output_blake3`.
pub const E_RECIPE_OUTPUT_MISMATCH: &str = "E_RECIPE_OUTPUT_MISMATCH";
/// Denial code: replayed toolchain digest does not match `pinned_toolchain_blake3`.
pub const E_RECIPE_TOOLCHAIN_MISMATCH: &str = "E_RECIPE_TOOLCHAIN_MISMATCH";
/// Denial code: caller expects a stale `contract_id` incompatible with updated callee.
pub const E_RECIPE_STALE_CALLER_CONTRACT: &str = "E_RECIPE_STALE_CALLER_CONTRACT";
/// Denial code: invalid `.nssa` identifier syntax, kind mismatch, or missing source target.
pub const E_RECIPE_INVALID_IDENT: &str = "E_RECIPE_INVALID_IDENT";
/// Denial code: alpha-rename destination identifier already exists in `.nssa` source.
pub const E_RECIPE_IDENT_COLLISION: &str = "E_RECIPE_IDENT_COLLISION";
/// Denial code: alpha-rename identifier collides with a reserved `.nssa` keyword.
pub const E_RECIPE_RESERVED_KEYWORD: &str = "E_RECIPE_RESERVED_KEYWORD";
/// Denial code: rewrite trace references an unproved or unauthorized rule hash.
pub const E_RECIPE_UNPROVED_RULE: &str = "E_RECIPE_UNPROVED_RULE";

/// Reserved `.nssa` keywords that cannot be used as alpha-rename targets.
const NSSA_RESERVED_KEYWORDS: &[&str] = &[
    "fn",
    "ret",
    "for",
    "in",
    "if",
    "else",
    "let",
    "mut",
    "set",
    "const",
    "copy",
    "call",
    "call_sw",
    "break_if",
    "buf",
    "volatile",
    "i64",
    "u64",
    "u32",
    "u16",
    "u8",
    "bool",
    "true",
    "false",
    "while",
    "loop",
    "break",
    "continue",
    "struct",
    "enum",
    "pub",
    "spec",
    "contract",
    "abi",
    "region",
];

/// Fail-closed error returned by recipe parsing, validation, early-cutoff, or `.nssa` rename APIs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecipeError {
    pub code: &'static str,
    pub message: String,
}

impl RecipeError {
    #[must_use]
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for RecipeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

impl core::error::Error for RecipeError {}

/// Closed enumeration of deterministic Noble derivation transform kinds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RecipeTransformKind {
    /// Proof-preserving `.nssa` variable/label alpha-rename.
    AstAlphaRefactor,
    /// Typed `.nssa` signature/slot refactor updating `contract_id`.
    AstContractRefactor,
    /// Replayable sequence of Lean-proved peephole rewrite `rule_hashes`.
    PeepholeRewriteTrace,
    /// x86_64 register-allocated StoreWorld lowering.
    LowerX86Regalloc,
    /// AArch64 LAP lowering.
    LowerAarch64Lap,
    /// Policy-driven specialization.
    SpecializePolicy,
    /// Multi-ISA fat `.npkg` v2 container packing.
    PackFatNpkgV2,
    /// Deterministic word-table generation.
    GenerateWordTable,
}

impl RecipeTransformKind {
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AstAlphaRefactor => "ast_alpha_refactor",
            Self::AstContractRefactor => "ast_contract_refactor",
            Self::PeepholeRewriteTrace => "peephole_rewrite_trace",
            Self::LowerX86Regalloc => "lower_x86_regalloc",
            Self::LowerAarch64Lap => "lower_aarch64_lap",
            Self::SpecializePolicy => "specialize_policy",
            Self::PackFatNpkgV2 => "pack_fat_npkg_v2",
            Self::GenerateWordTable => "generate_word_table",
        }
    }

    pub fn parse_strict(raw: &str) -> Result<Self, RecipeError> {
        match raw {
            "ast_alpha_refactor" => Ok(Self::AstAlphaRefactor),
            "ast_contract_refactor" => Ok(Self::AstContractRefactor),
            "peephole_rewrite_trace" => Ok(Self::PeepholeRewriteTrace),
            "lower_x86_regalloc" => Ok(Self::LowerX86Regalloc),
            "lower_aarch64_lap" => Ok(Self::LowerAarch64Lap),
            "specialize_policy" => Ok(Self::SpecializePolicy),
            "pack_fat_npkg_v2" => Ok(Self::PackFatNpkgV2),
            "generate_word_table" => Ok(Self::GenerateWordTable),
            other => Err(RecipeError::new(
                E_RECIPE_INVALID_VALUE,
                format!("unknown RecipeTransformKind `{other}`"),
            )),
        }
    }
}

impl fmt::Display for RecipeTransformKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Strict lowercase 64-hex BLAKE3 digest validator (`[0-9a-f]{64}`).
pub fn validate_blake3_hex64(value: &str, field_name: &str) -> Result<(), RecipeError> {
    if value.len() != 64 {
        return Err(RecipeError::new(
            E_RECIPE_INVALID_DIGEST,
            format!(
                "field `{field_name}` must be exactly 64 lowercase hex chars, got {}",
                value.len()
            ),
        ));
    }
    if !value
        .bytes()
        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return Err(RecipeError::new(
            E_RECIPE_INVALID_DIGEST,
            format!("field `{field_name}` contains non-lowercase-hex character"),
        ));
    }
    Ok(())
}

/// Typed 4-layer semantic identity projection for early-cutoff evaluation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecipeLayerIdentity {
    pub canonical_ssa_blake3: String,
    pub contract_id: String,
    pub abi_id: String,
}

impl RecipeLayerIdentity {
    pub fn new(
        canonical_ssa_blake3: impl Into<String>,
        contract_id: impl Into<String>,
        abi_id: impl Into<String>,
    ) -> Result<Self, RecipeError> {
        let id = Self {
            canonical_ssa_blake3: canonical_ssa_blake3.into(),
            contract_id: contract_id.into(),
            abi_id: abi_id.into(),
        };
        id.validate()?;
        Ok(id)
    }

    pub fn validate(&self) -> Result<(), RecipeError> {
        let Self {
            canonical_ssa_blake3,
            contract_id,
            abi_id,
        } = self;
        validate_blake3_hex64(canonical_ssa_blake3, "canonical_ssa_blake3")?;
        validate_blake3_hex64(contract_id, "contract_id")?;
        validate_blake3_hex64(abi_id, "abi_id")?;
        Ok(())
    }
}

/// Named input record for [`NobleRecipeV1::build`] (prevents swapped digest arguments).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NobleRecipeV1Params {
    pub parent_blake3: String,
    pub parent_canonical_ssa_blake3: String,
    pub parent_contract_id: String,
    pub parent_abi_id: String,
    pub pinned_toolchain_blake3: String,
    pub transform: RecipeTransformKind,
    pub rule_hashes: Vec<String>,
    pub params_canonical_json: String,
    pub expected_output_blake3: String,
    pub expected_canonical_ssa_blake3: String,
    pub expected_contract_id: String,
    pub expected_abi_id: String,
}

/// Pure `#![no_std]` Proof-Carrying Derivation (`noble-recipe/v1`).
///
/// Intentionally derives ZERO `Deserialize` traits: all wire decoding MUST flow through
/// [`NobleRecipeV1::from_json_bytes`], which parses strictly via `mini_json` and verifies
/// `recompute_recipe_blake3() == recipe_blake3` fail-closed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NobleRecipeV1 {
    pub schema: String,
    pub parent_blake3: String,
    pub parent_canonical_ssa_blake3: String,
    pub parent_contract_id: String,
    pub parent_abi_id: String,
    pub pinned_toolchain_blake3: String,
    pub transform: RecipeTransformKind,
    pub rule_hashes: Vec<String>,
    pub params_canonical_json: String,
    pub expected_output_blake3: String,
    pub expected_canonical_ssa_blake3: String,
    pub expected_contract_id: String,
    pub expected_abi_id: String,
    pub recipe_blake3: String,
}

const RECIPE_V1_ALLOWED_FIELDS: &[&str] = &[
    "schema",
    "parent_blake3",
    "parent_canonical_ssa_blake3",
    "parent_contract_id",
    "parent_abi_id",
    "pinned_toolchain_blake3",
    "transform",
    "rule_hashes",
    "params_canonical_json",
    "expected_output_blake3",
    "expected_canonical_ssa_blake3",
    "expected_contract_id",
    "expected_abi_id",
    "recipe_blake3",
];

fn hash_len_prefixed_str(h: &mut blake3::Hasher, s: &str) {
    let len = u64::try_from(s.len()).unwrap_or(u64::MAX);
    h.update(&len.to_le_bytes());
    h.update(s.as_bytes());
    h.update(&[0u8]);
}

impl NobleRecipeV1 {
    /// Construct a validated [`NobleRecipeV1`] and compute its canonical `recipe_blake3`.
    pub fn build(params: NobleRecipeV1Params) -> Result<Self, RecipeError> {
        let NobleRecipeV1Params {
            parent_blake3,
            parent_canonical_ssa_blake3,
            parent_contract_id,
            parent_abi_id,
            pinned_toolchain_blake3,
            transform,
            rule_hashes,
            params_canonical_json,
            expected_output_blake3,
            expected_canonical_ssa_blake3,
            expected_contract_id,
            expected_abi_id,
        } = params;

        let mut recipe = Self {
            schema: NOBLE_RECIPE_SCHEMA_V1.to_string(),
            parent_blake3,
            parent_canonical_ssa_blake3,
            parent_contract_id,
            parent_abi_id,
            pinned_toolchain_blake3,
            transform,
            rule_hashes,
            params_canonical_json,
            expected_output_blake3,
            expected_canonical_ssa_blake3,
            expected_contract_id,
            expected_abi_id,
            recipe_blake3: String::new(),
        };
        recipe.validate_payload_fields()?;
        recipe.recipe_blake3 = recipe.recompute_recipe_blake3();
        recipe.validate()?;
        Ok(recipe)
    }

    /// Recompute the canonical domain-separated BLAKE3 digest over EVERY field (ZERO `..` wildcards).
    #[must_use]
    pub fn recompute_recipe_blake3(&self) -> String {
        let Self {
            schema,
            parent_blake3,
            parent_canonical_ssa_blake3,
            parent_contract_id,
            parent_abi_id,
            pinned_toolchain_blake3,
            transform,
            rule_hashes,
            params_canonical_json,
            expected_output_blake3,
            expected_canonical_ssa_blake3,
            expected_contract_id,
            expected_abi_id,
            recipe_blake3: _,
        } = self;

        let mut h = blake3::Hasher::new();
        h.update(NOBLE_RECIPE_DIGEST_DOMAIN_V1.as_bytes());
        h.update(&[0u8]);
        hash_len_prefixed_str(&mut h, schema);
        hash_len_prefixed_str(&mut h, parent_blake3);
        hash_len_prefixed_str(&mut h, parent_canonical_ssa_blake3);
        hash_len_prefixed_str(&mut h, parent_contract_id);
        hash_len_prefixed_str(&mut h, parent_abi_id);
        hash_len_prefixed_str(&mut h, pinned_toolchain_blake3);
        hash_len_prefixed_str(&mut h, transform.as_str());

        let rules_len = u64::try_from(rule_hashes.len()).unwrap_or(u64::MAX);
        h.update(&rules_len.to_le_bytes());
        for rule in rule_hashes {
            hash_len_prefixed_str(&mut h, rule);
        }

        hash_len_prefixed_str(&mut h, params_canonical_json);
        hash_len_prefixed_str(&mut h, expected_output_blake3);
        hash_len_prefixed_str(&mut h, expected_canonical_ssa_blake3);
        hash_len_prefixed_str(&mut h, expected_contract_id);
        hash_len_prefixed_str(&mut h, expected_abi_id);

        h.finalize().to_hex().to_string()
    }

    fn validate_payload_fields(&self) -> Result<(), RecipeError> {
        let Self {
            schema,
            parent_blake3,
            parent_canonical_ssa_blake3,
            parent_contract_id,
            parent_abi_id,
            pinned_toolchain_blake3,
            transform: _,
            rule_hashes,
            params_canonical_json,
            expected_output_blake3,
            expected_canonical_ssa_blake3,
            expected_contract_id,
            expected_abi_id,
            recipe_blake3: _,
        } = self;

        if schema != NOBLE_RECIPE_SCHEMA_V1 {
            return Err(RecipeError::new(
                E_RECIPE_UNSUPPORTED_SCHEMA,
                format!(
                    "unsupported recipe schema `{schema}` (expected `{NOBLE_RECIPE_SCHEMA_V1}`)"
                ),
            ));
        }

        validate_blake3_hex64(parent_blake3, "parent_blake3")?;
        validate_blake3_hex64(parent_canonical_ssa_blake3, "parent_canonical_ssa_blake3")?;
        validate_blake3_hex64(parent_contract_id, "parent_contract_id")?;
        validate_blake3_hex64(parent_abi_id, "parent_abi_id")?;
        validate_blake3_hex64(pinned_toolchain_blake3, "pinned_toolchain_blake3")?;
        validate_blake3_hex64(expected_output_blake3, "expected_output_blake3")?;
        validate_blake3_hex64(
            expected_canonical_ssa_blake3,
            "expected_canonical_ssa_blake3",
        )?;
        validate_blake3_hex64(expected_contract_id, "expected_contract_id")?;
        validate_blake3_hex64(expected_abi_id, "expected_abi_id")?;

        if rule_hashes.len() > MAX_RECIPE_RULE_HASHES {
            return Err(RecipeError::new(
                E_RECIPE_TOO_MANY_RULES,
                format!(
                    "rule_hashes count {} exceeds maximum {MAX_RECIPE_RULE_HASHES}",
                    rule_hashes.len()
                ),
            ));
        }
        for (idx, rule_hash) in rule_hashes.iter().enumerate() {
            validate_blake3_hex64(rule_hash, &format!("rule_hashes[{idx}]"))?;
        }

        if params_canonical_json.len() > MAX_RECIPE_PARAMS_JSON_BYTES {
            return Err(RecipeError::new(
                E_RECIPE_PARAMS_TOO_LARGE,
                format!(
                    "params_canonical_json length {} exceeds maximum {MAX_RECIPE_PARAMS_JSON_BYTES}",
                    params_canonical_json.len()
                ),
            ));
        }
        // Ensure `params_canonical_json` is syntactically valid strict JSON without duplicate keys.
        parse_strict_json(params_canonical_json).map_err(map_mini_json_err)?;

        Ok(())
    }

    /// Strictly validate every field AND recompute & verify `recipe_blake3` fail-closed.
    pub fn validate(&self) -> Result<(), RecipeError> {
        self.validate_payload_fields()?;
        validate_blake3_hex64(&self.recipe_blake3, "recipe_blake3")?;
        let computed = self.recompute_recipe_blake3();
        if computed != self.recipe_blake3 {
            return Err(RecipeError::new(
                E_RECIPE_DIGEST_MISMATCH,
                format!(
                    "recipe_blake3 mismatch: declared `{}`, recomputed `{computed}`",
                    self.recipe_blake3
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
            parent_blake3,
            parent_canonical_ssa_blake3,
            parent_contract_id,
            parent_abi_id,
            pinned_toolchain_blake3,
            transform,
            rule_hashes,
            params_canonical_json,
            expected_output_blake3,
            expected_canonical_ssa_blake3,
            expected_contract_id,
            expected_abi_id,
            recipe_blake3,
        } = self;

        let mut rules_buf = String::from("[");
        for (idx, rule) in rule_hashes.iter().enumerate() {
            if idx > 0 {
                rules_buf.push(',');
            }
            rules_buf.push_str(&escape_json_string(rule));
        }
        rules_buf.push(']');

        format!(
            "{{\"schema\":{},\"parent_blake3\":{},\"parent_canonical_ssa_blake3\":{},\"parent_contract_id\":{},\"parent_abi_id\":{},\"pinned_toolchain_blake3\":{},\"transform\":{},\"rule_hashes\":{},\"params_canonical_json\":{},\"expected_output_blake3\":{},\"expected_canonical_ssa_blake3\":{},\"expected_contract_id\":{},\"expected_abi_id\":{},\"recipe_blake3\":{}}}",
            escape_json_string(schema),
            escape_json_string(parent_blake3),
            escape_json_string(parent_canonical_ssa_blake3),
            escape_json_string(parent_contract_id),
            escape_json_string(parent_abi_id),
            escape_json_string(pinned_toolchain_blake3),
            escape_json_string(transform.as_str()),
            rules_buf,
            escape_json_string(params_canonical_json),
            escape_json_string(expected_output_blake3),
            escape_json_string(expected_canonical_ssa_blake3),
            escape_json_string(expected_contract_id),
            escape_json_string(expected_abi_id),
            escape_json_string(recipe_blake3),
        )
    }

    /// Strictly parse a [`NobleRecipeV1`] from UTF-8 JSON bytes using `mini_json`,
    /// rejecting duplicate keys, unknown fields, non-64-hex digests, out-of-range
    /// `rule_hashes` / `params_canonical_json`, and mismatched `recipe_blake3` fail-closed.
    pub fn from_json_bytes(bytes: &[u8]) -> Result<Self, RecipeError> {
        if bytes.len() > MAX_RECIPE_JSON_BYTES {
            return Err(RecipeError::new(
                E_RECIPE_JSON_SYNTAX,
                format!(
                    "recipe JSON size {} exceeds maximum {MAX_RECIPE_JSON_BYTES}",
                    bytes.len()
                ),
            ));
        }
        let text = core::str::from_utf8(bytes)
            .map_err(|err| RecipeError::new(E_RECIPE_UTF8, format!("invalid UTF-8: {err}")))?;
        let root = parse_strict_json(text).map_err(map_mini_json_err)?;
        let obj = root.as_object().map_err(map_mini_json_err)?;

        for key in obj.keys() {
            if !RECIPE_V1_ALLOWED_FIELDS.contains(&key.as_str()) {
                return Err(RecipeError::new(
                    E_RECIPE_UNKNOWN_FIELD,
                    format!("unknown field `{key}` in noble-recipe/v1"),
                ));
            }
        }

        let schema = require_str_field(obj, "schema")?;
        let parent_blake3 = require_str_field(obj, "parent_blake3")?;
        let parent_canonical_ssa_blake3 = require_str_field(obj, "parent_canonical_ssa_blake3")?;
        let parent_contract_id = require_str_field(obj, "parent_contract_id")?;
        let parent_abi_id = require_str_field(obj, "parent_abi_id")?;
        let pinned_toolchain_blake3 = require_str_field(obj, "pinned_toolchain_blake3")?;
        let transform_raw = require_str_field(obj, "transform")?;
        let transform = RecipeTransformKind::parse_strict(&transform_raw)?;

        let rules_val = obj.get("rule_hashes").ok_or_else(|| {
            RecipeError::new(
                E_RECIPE_MISSING_FIELD,
                "missing required field `rule_hashes`",
            )
        })?;
        let rules_arr = rules_val.as_array().map_err(|_| {
            RecipeError::new(E_RECIPE_INVALID_VALUE, "field `rule_hashes` must be array")
        })?;
        if rules_arr.len() > MAX_RECIPE_RULE_HASHES {
            return Err(RecipeError::new(
                E_RECIPE_TOO_MANY_RULES,
                format!(
                    "rule_hashes count {} exceeds maximum {MAX_RECIPE_RULE_HASHES}",
                    rules_arr.len()
                ),
            ));
        }
        let mut rule_hashes = Vec::with_capacity(rules_arr.len());
        for (idx, item) in rules_arr.iter().enumerate() {
            let s = item.as_str().map_err(|_| {
                RecipeError::new(
                    E_RECIPE_INVALID_VALUE,
                    format!("rule_hashes[{idx}] must be a string"),
                )
            })?;
            rule_hashes.push(s.to_string());
        }

        let params_canonical_json = require_str_field(obj, "params_canonical_json")?;
        let expected_output_blake3 = require_str_field(obj, "expected_output_blake3")?;
        let expected_canonical_ssa_blake3 =
            require_str_field(obj, "expected_canonical_ssa_blake3")?;
        let expected_contract_id = require_str_field(obj, "expected_contract_id")?;
        let expected_abi_id = require_str_field(obj, "expected_abi_id")?;
        let recipe_blake3 = require_str_field(obj, "recipe_blake3")?;

        let recipe = Self {
            schema,
            parent_blake3,
            parent_canonical_ssa_blake3,
            parent_contract_id,
            parent_abi_id,
            pinned_toolchain_blake3,
            transform,
            rule_hashes,
            params_canonical_json,
            expected_output_blake3,
            expected_canonical_ssa_blake3,
            expected_contract_id,
            expected_abi_id,
            recipe_blake3,
        };
        recipe.validate()?;
        Ok(recipe)
    }

    /// Verify that replaying this recipe on `actual_toolchain_blake3` produced `actual_output_bytes`
    /// matching `expected_output_blake3`, after re-validating the recipe's own canonical digest.
    pub fn verify_replayed_output(
        &self,
        actual_output_bytes: &[u8],
        actual_toolchain_blake3: &str,
    ) -> Result<(), RecipeError> {
        self.validate()?;
        validate_blake3_hex64(actual_toolchain_blake3, "actual_toolchain_blake3")?;
        if actual_toolchain_blake3 != self.pinned_toolchain_blake3 {
            return Err(RecipeError::new(
                E_RECIPE_TOOLCHAIN_MISMATCH,
                format!(
                    "toolchain mismatch: recipe pins `{}`, replay ran `{actual_toolchain_blake3}`",
                    self.pinned_toolchain_blake3
                ),
            ));
        }
        let actual_hex = blake3::hash(actual_output_bytes).to_hex().to_string();
        if actual_hex != self.expected_output_blake3 {
            return Err(RecipeError::new(
                E_RECIPE_OUTPUT_MISMATCH,
                format!(
                    "replayed output BLAKE3 mismatch: expected `{}`, actual `{actual_hex}`",
                    self.expected_output_blake3
                ),
            ));
        }
        Ok(())
    }

    /// Project the parent 4-layer semantic identity for early-cutoff comparison.
    #[must_use]
    pub fn parent_layer_identity(&self) -> RecipeLayerIdentity {
        RecipeLayerIdentity {
            canonical_ssa_blake3: self.parent_canonical_ssa_blake3.clone(),
            contract_id: self.parent_contract_id.clone(),
            abi_id: self.parent_abi_id.clone(),
        }
    }

    /// Project the expected output 4-layer semantic identity for early-cutoff comparison.
    #[must_use]
    pub fn expected_layer_identity(&self) -> RecipeLayerIdentity {
        RecipeLayerIdentity {
            canonical_ssa_blake3: self.expected_canonical_ssa_blake3.clone(),
            contract_id: self.expected_contract_id.clone(),
            abi_id: self.expected_abi_id.clone(),
        }
    }
}

fn map_mini_json_err(err: MiniJsonError) -> RecipeError {
    match err {
        MiniJsonError::DuplicateKey(k) => RecipeError::new(
            E_RECIPE_DUPLICATE_KEY,
            format!("duplicate JSON key `{k}` in noble-recipe/v1"),
        ),
        MiniJsonError::DepthExceeded => RecipeError::new(
            E_RECIPE_JSON_SYNTAX,
            "recipe JSON exceeded maximum nesting depth",
        ),
        MiniJsonError::IntegerOverflow(msg) => RecipeError::new(E_RECIPE_INVALID_VALUE, msg),
        MiniJsonError::Syntax(msg) => RecipeError::new(E_RECIPE_JSON_SYNTAX, msg),
    }
}

fn require_str_field(
    obj: &BTreeMap<String, JsonValue>,
    field: &str,
) -> Result<String, RecipeError> {
    let val = obj.get(field).ok_or_else(|| {
        RecipeError::new(
            E_RECIPE_MISSING_FIELD,
            format!("missing required field `{field}`"),
        )
    })?;
    let s = val.as_str().map_err(|_| {
        RecipeError::new(
            E_RECIPE_INVALID_VALUE,
            format!("field `{field}` must be a JSON string"),
        )
    })?;
    Ok(s.to_string())
}

// ---------------------------------------------------------------------------
// 4-Layer Semantic Early Cutoff Engine
// ---------------------------------------------------------------------------

/// Closed decision returned by [`evaluate_semantic_early_cutoff`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SemanticCutoffDecision {
    /// `canonical_ssa_blake3`, `contract_id`, and `abi_id` are ALL identical:
    /// **0 Lean rebuilds, 0 `nanoda_bin` replays!**
    AstAlphaIdenticalSkipAll { canonical_ssa_blake3: String },
    /// Implementation/SSA changed, but `contract_id` & `abi_id` are preserved:
    /// re-verify callee only; every caller proof & linked composition stays cached!
    ContractPreservedReuseCallers { contract_id: String, abi_id: String },
    /// Portable `contract_id` preserved across an ISA / calling-convention `abi_id` change:
    /// reuse source/spec proofs, re-verify target ABI & linking!
    ContractPreservedNewAbi {
        contract_id: String,
        old_abi_id: String,
        new_abi_id: String,
    },
    /// `contract_id` changed: concurrent callers holding a stale `contract_id` MUST fail closed
    /// and re-verify against the new contract!
    FullReverifyRequired { reason: String },
}

/// Evaluate Noble's 4-layer semantic early cutoff between `old` and `new` identities.
///
/// Validates all 64-hex digests fail-closed before making any cutoff decision.
pub fn evaluate_semantic_early_cutoff(
    old: &RecipeLayerIdentity,
    new: &RecipeLayerIdentity,
) -> Result<SemanticCutoffDecision, RecipeError> {
    old.validate()?;
    new.validate()?;

    let RecipeLayerIdentity {
        canonical_ssa_blake3: old_ssa,
        contract_id: old_contract,
        abi_id: old_abi,
    } = old;
    let RecipeLayerIdentity {
        canonical_ssa_blake3: new_ssa,
        contract_id: new_contract,
        abi_id: new_abi,
    } = new;

    if old_contract != new_contract {
        return Ok(SemanticCutoffDecision::FullReverifyRequired {
            reason: format!(
                "contract_id changed from `{old_contract}` to `{new_contract}`: caller & callee proofs invalidated"
            ),
        });
    }

    if old_abi != new_abi {
        return Ok(SemanticCutoffDecision::ContractPreservedNewAbi {
            contract_id: new_contract.clone(),
            old_abi_id: old_abi.clone(),
            new_abi_id: new_abi.clone(),
        });
    }

    if old_ssa == new_ssa {
        return Ok(SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
            canonical_ssa_blake3: new_ssa.clone(),
        });
    }

    Ok(SemanticCutoffDecision::ContractPreservedReuseCallers {
        contract_id: new_contract.clone(),
        abi_id: new_abi.clone(),
    })
}

/// Verify that a caller's pinned `caller_expected_contract_id` is still compatible with
/// `new_callee.contract_id`.
///
/// Explicitly refutes stale-caller silent merges (e.g., a concurrent refactor updating a
/// callee's signature/contract while a caller still targets the old `contract_id`).
pub fn verify_caller_import_compatibility(
    caller_expected_contract_id: &str,
    new_callee: &RecipeLayerIdentity,
) -> Result<(), RecipeError> {
    validate_blake3_hex64(caller_expected_contract_id, "caller_expected_contract_id")?;
    new_callee.validate()?;
    if caller_expected_contract_id != new_callee.contract_id {
        return Err(RecipeError::new(
            E_RECIPE_STALE_CALLER_CONTRACT,
            format!(
                "stale caller contract_id `{caller_expected_contract_id}` disagrees with updated callee contract_id `{}`",
                new_callee.contract_id
            ),
        ));
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Pure #![no_std] Typed `.nssa` Alpha-Rename & Rewrite-Trace Helpers
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum NssaIdentKind {
    SsaVar,
    PlainIdent,
}

fn is_reserved_nssa_keyword(bare: &str) -> bool {
    NSSA_RESERVED_KEYWORDS.contains(&bare)
}

fn validate_nssa_ident(ident: &str, role: &str) -> Result<NssaIdentKind, RecipeError> {
    if ident.is_empty() {
        return Err(RecipeError::new(
            E_RECIPE_INVALID_IDENT,
            format!("{role} identifier must not be empty"),
        ));
    }
    if let Some(rest) = ident.strip_prefix('%') {
        if rest.is_empty() {
            return Err(RecipeError::new(
                E_RECIPE_INVALID_IDENT,
                format!("{role} SSA variable `{ident}` missing name after `%`"),
            ));
        }
        let first = rest.as_bytes()[0];
        if !(first.is_ascii_alphabetic() || first == b'_') {
            return Err(RecipeError::new(
                E_RECIPE_INVALID_IDENT,
                format!("{role} SSA variable `{ident}` must start with ASCII letter or `_`"),
            ));
        }
        if !rest
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'.')
        {
            return Err(RecipeError::new(
                E_RECIPE_INVALID_IDENT,
                format!("{role} SSA variable `{ident}` contains invalid characters"),
            ));
        }
        if is_reserved_nssa_keyword(rest) {
            return Err(RecipeError::new(
                E_RECIPE_RESERVED_KEYWORD,
                format!("{role} SSA variable `{ident}` collides with reserved .nssa keyword `{rest}`"),
            ));
        }
        return Ok(NssaIdentKind::SsaVar);
    }

    let first = ident.as_bytes()[0];
    if !(first.is_ascii_alphabetic() || first == b'_')
        || !ident
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(RecipeError::new(
            E_RECIPE_INVALID_IDENT,
            format!("{role} identifier `{ident}` is not a valid .nssa identifier"),
        ));
    }
    if is_reserved_nssa_keyword(ident) {
        return Err(RecipeError::new(
            E_RECIPE_RESERVED_KEYWORD,
            format!("{role} identifier `{ident}` is a reserved .nssa keyword"),
        ));
    }
    Ok(NssaIdentKind::PlainIdent)
}

/// Deterministic, token-boundary-safe `.nssa` identifier alpha-rename.
///
/// Guarantees:
/// - Both `from_ident` and `to_ident` must be valid `.nssa` identifiers of the same kind
///   (both `%var` SSA variables OR both plain `[A-Za-z_][A-Za-z0-9_]*` identifiers).
/// - Rejects reserved `.nssa` keywords (`E_RECIPE_RESERVED_KEYWORD`).
/// - Rejects collisions if `to_ident` already appears as a token in `src` (`E_RECIPE_IDENT_COLLISION`).
/// - Preserves comments (`// ...`), string literals (`"..."`), directives (`@pre`),
///   hash selectors (`#<hex>`), and opcode namespaces (`i64.add`, `buf.load.u64`) verbatim.
/// - Fails closed with `E_RECIPE_INVALID_IDENT` if `from_ident` does not occur in `src`.
pub fn alpha_rename_nssa_ident(
    src: &str,
    from_ident: &str,
    to_ident: &str,
) -> Result<String, RecipeError> {
    let from_kind = validate_nssa_ident(from_ident, "from_ident")?;
    let to_kind = validate_nssa_ident(to_ident, "to_ident")?;
    if from_kind != to_kind {
        return Err(RecipeError::new(
            E_RECIPE_INVALID_IDENT,
            format!(
                "identifier kind mismatch between `{from_ident}` and `{to_ident}` (both must be `%var` or plain ident)"
            ),
        ));
    }

    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len().saturating_add(32));
    let mut pos = 0usize;
    let mut replacements = 0usize;

    while pos < bytes.len() {
        let b = bytes[pos];

        // 1. Preserve `// ...` line comments verbatim.
        if b == b'/' && bytes.get(pos.saturating_add(1)) == Some(&b'/') {
            let start = pos;
            while pos < bytes.len() && bytes[pos] != b'\n' {
                pos += 1;
            }
            out.push_str(&src[start..pos]);
            continue;
        }

        // 2. Preserve quoted string literals verbatim.
        if b == b'"' {
            let start = pos;
            pos += 1;
            while pos < bytes.len() {
                if bytes[pos] == b'\\' && pos.saturating_add(1) < bytes.len() {
                    pos += 2;
                    continue;
                }
                if bytes[pos] == b'"' {
                    pos += 1;
                    break;
                }
                pos += 1;
            }
            out.push_str(&src[start..pos]);
            continue;
        }

        // 3. Preserve `@directive` tokens verbatim.
        if b == b'@' {
            let start = pos;
            pos += 1;
            while pos < bytes.len()
                && (bytes[pos].is_ascii_alphanumeric() || bytes[pos] == b'_' || bytes[pos] == b'.')
            {
                pos += 1;
            }
            out.push_str(&src[start..pos]);
            continue;
        }

        // 4. Preserve `#<blake3>` hash selector tokens verbatim.
        if b == b'#' {
            let start = pos;
            pos += 1;
            while pos < bytes.len() && (bytes[pos].is_ascii_alphanumeric() || bytes[pos] == b'_') {
                pos += 1;
            }
            out.push_str(&src[start..pos]);
            continue;
        }

        // 5. SSA variable token: `%[A-Za-z0-9_.]+`.
        if b == b'%' {
            let start = pos;
            pos += 1;
            while pos < bytes.len()
                && (bytes[pos].is_ascii_alphanumeric() || bytes[pos] == b'_' || bytes[pos] == b'.')
            {
                pos += 1;
            }
            let tok = &src[start..pos];
            if from_kind == NssaIdentKind::SsaVar {
                if tok == to_ident && from_ident != to_ident {
                    return Err(RecipeError::new(
                        E_RECIPE_IDENT_COLLISION,
                        format!(
                            "alpha-rename target `{to_ident}` collides with existing SSA variable in source"
                        ),
                    ));
                }
                if tok == from_ident {
                    out.push_str(to_ident);
                    replacements = replacements.saturating_add(1);
                    continue;
                }
            }
            out.push_str(tok);
            continue;
        }

        // 6. Plain identifier token: `[A-Za-z_][A-Za-z0-9_]*`.
        if b.is_ascii_alphabetic() || b == b'_' {
            let preceded_by_dot = pos > 0 && bytes[pos - 1] == b'.';
            let start = pos;
            pos += 1;
            while pos < bytes.len() && (bytes[pos].is_ascii_alphanumeric() || bytes[pos] == b'_') {
                pos += 1;
            }
            let followed_by_dot = bytes.get(pos) == Some(&b'.');
            let tok = &src[start..pos];
            if from_kind == NssaIdentKind::PlainIdent && !preceded_by_dot && !followed_by_dot {
                if tok == to_ident && from_ident != to_ident {
                    return Err(RecipeError::new(
                        E_RECIPE_IDENT_COLLISION,
                        format!(
                            "alpha-rename target `{to_ident}` collides with existing identifier in source"
                        ),
                    ));
                }
                if tok == from_ident {
                    out.push_str(to_ident);
                    replacements = replacements.saturating_add(1);
                    continue;
                }
            }
            out.push_str(tok);
            continue;
        }

        // 7. Copy any other ASCII punctuation/whitespace or valid UTF-8 multi-byte char verbatim.
        if b.is_ascii() {
            out.push(b as char);
            pos += 1;
        } else {
            let start = pos;
            pos += 1;
            while pos < bytes.len() && (bytes[pos] & 0xC0) == 0x80 {
                pos += 1;
            }
            out.push_str(&src[start..pos]);
        }
    }

    if replacements == 0 {
        return Err(RecipeError::new(
            E_RECIPE_INVALID_IDENT,
            format!("identifier `{from_ident}` not found in .nssa source"),
        ));
    }

    Ok(out)
}

/// Produce a deterministic alpha-normalized `.nssa` representation where every `%var` SSA
/// variable is canonically renamed to `%v0`, `%v1`, ... in order of first appearance and
/// comments/blank lines are stripped.
#[must_use]
pub fn alpha_normalize_nssa_source(src: &str) -> String {
    let mut var_map: BTreeMap<String, String> = BTreeMap::new();
    let mut next_idx = 0usize;
    let mut normalized_lines: Vec<String> = Vec::new();

    for raw_line in src.lines() {
        let code_only = match raw_line.find("//") {
            Some(idx) => &raw_line[..idx],
            None => raw_line,
        };
        let trimmed = code_only.trim();
        if trimmed.is_empty() {
            continue;
        }
        let bytes = trimmed.as_bytes();
        let mut line_out = String::with_capacity(trimmed.len());
        let mut pos = 0usize;
        while pos < bytes.len() {
            let b = bytes[pos];
            if b == b'%' {
                let start = pos;
                pos += 1;
                while pos < bytes.len()
                    && (bytes[pos].is_ascii_alphanumeric()
                        || bytes[pos] == b'_'
                        || bytes[pos] == b'.')
                {
                    pos += 1;
                }
                let tok = &trimmed[start..pos];
                if let Some(canon) = var_map.get(tok) {
                    line_out.push_str(canon);
                } else {
                    let canon = format!("%v{next_idx}");
                    next_idx = next_idx.saturating_add(1);
                    line_out.push_str(&canon);
                    var_map.insert(tok.to_string(), canon);
                }
            } else if b.is_ascii() {
                line_out.push(b as char);
                pos += 1;
            } else {
                let start = pos;
                pos += 1;
                while pos < bytes.len() && (bytes[pos] & 0xC0) == 0x80 {
                    pos += 1;
                }
                line_out.push_str(&trimmed[start..pos]);
            }
        }
        normalized_lines.push(line_out);
    }

    normalized_lines.join("\n")
}

/// Compute the deterministic alpha-normalized `canonical_ssa_blake3` digest for `.nssa` source.
#[must_use]
pub fn compute_alpha_canonical_ssa_blake3(src: &str) -> String {
    let canon = alpha_normalize_nssa_source(src);
    let mut h = blake3::Hasher::new();
    h.update(NSSA_ALPHA_CANON_DIGEST_DOMAIN_V1.as_bytes());
    h.update(&[0u8]);
    hash_len_prefixed_str(&mut h, &canon);
    h.finalize().to_hex().to_string()
}

/// Verify that a `PeepholeRewriteTrace` recipe carries non-empty `rule_hashes` and that EVERY
/// rule hash belongs to the consumer-owned set of Lean-proved rewrite rules.
pub fn verify_rewrite_trace_rule_hashes(
    recipe: &NobleRecipeV1,
    allowed_proved_rules: &[&str],
) -> Result<(), RecipeError> {
    recipe.validate()?;
    if recipe.transform != RecipeTransformKind::PeepholeRewriteTrace {
        return Err(RecipeError::new(
            E_RECIPE_INVALID_VALUE,
            format!(
                "expected PeepholeRewriteTrace recipe, got `{}`",
                recipe.transform.as_str()
            ),
        ));
    }
    if recipe.rule_hashes.is_empty() {
        return Err(RecipeError::new(
            E_RECIPE_UNPROVED_RULE,
            "PeepholeRewriteTrace recipe must declare at least one Lean-proved rule hash",
        ));
    }
    for rule in &recipe.rule_hashes {
        if !allowed_proved_rules.contains(&rule.as_str()) {
            return Err(RecipeError::new(
                E_RECIPE_UNPROVED_RULE,
                format!("rewrite rule `{rule}` is not in the consumer-owned proved rule set"),
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec;

    fn h(label: &[u8]) -> String {
        blake3::hash(label).to_hex().to_string()
    }

    fn sample_recipe(output_bytes: &[u8], toolchain_hex: &str) -> NobleRecipeV1 {
        NobleRecipeV1::build(NobleRecipeV1Params {
            parent_blake3: h(b"parent-raw"),
            parent_canonical_ssa_blake3: h(b"parent-ssa"),
            parent_contract_id: h(b"contract-v1"),
            parent_abi_id: h(b"abi-x86-v1"),
            pinned_toolchain_blake3: toolchain_hex.to_string(),
            transform: RecipeTransformKind::PeepholeRewriteTrace,
            rule_hashes: vec![h(b"rule-add-zero"), h(b"rule-xor-self")],
            params_canonical_json: "{\"max_steps\":8}".to_string(),
            expected_output_blake3: blake3::hash(output_bytes).to_hex().to_string(),
            expected_canonical_ssa_blake3: h(b"child-ssa"),
            expected_contract_id: h(b"contract-v1"),
            expected_abi_id: h(b"abi-x86-v1"),
        })
        .expect("build sample recipe")
    }

    #[test]
    fn recipe_roundtrip_and_replay_verification() {
        let output = b"fn add_one(%a: u64) -> u64 { %r = i64.add %a, 1\n ret %r }";
        let toolchain = h(b"noble-toolchain-4.35.0");
        let recipe = sample_recipe(output, &toolchain);

        let json = recipe.to_canonical_json();
        let parsed = NobleRecipeV1::from_json_bytes(json.as_bytes()).expect("parse recipe");
        assert_eq!(parsed, recipe);
        assert_eq!(parsed.recompute_recipe_blake3(), recipe.recipe_blake3);

        parsed
            .verify_replayed_output(output, &toolchain)
            .expect("exact replay must pass");

        let bad_out = parsed
            .verify_replayed_output(b"tampered-output", &toolchain)
            .unwrap_err();
        assert_eq!(bad_out.code, E_RECIPE_OUTPUT_MISMATCH);

        let bad_tc = parsed
            .verify_replayed_output(output, &h(b"wrong-toolchain"))
            .unwrap_err();
        assert_eq!(bad_tc.code, E_RECIPE_TOOLCHAIN_MISMATCH);
    }

    #[test]
    fn recipe_rejects_duplicate_key_unknown_field_tampered_digest_and_bounds() {
        let output = b"output-bytes";
        let toolchain = h(b"tc");
        let recipe = sample_recipe(output, &toolchain);
        let canonical = recipe.to_canonical_json();

        // 1. Duplicate JSON key rejected fail-closed.
        let dup_json = canonical.replacen(
            "\"schema\":\"noble-recipe/v1\"",
            "\"schema\":\"noble-recipe/v1\",\"schema\":\"noble-recipe/v1\"",
            1,
        );
        let err = NobleRecipeV1::from_json_bytes(dup_json.as_bytes()).unwrap_err();
        assert_eq!(err.code, E_RECIPE_DUPLICATE_KEY);

        // 2. Unknown JSON field rejected fail-closed.
        let unknown_json = canonical.replacen(
            "\"schema\":\"noble-recipe/v1\"",
            "\"schema\":\"noble-recipe/v1\",\"evil_bypass\":true",
            1,
        );
        let err = NobleRecipeV1::from_json_bytes(unknown_json.as_bytes()).unwrap_err();
        assert_eq!(err.code, E_RECIPE_UNKNOWN_FIELD);

        // 3. Tampered recipe_blake3 rejected fail-closed.
        let tampered_digest = canonical.replace(&recipe.recipe_blake3, &h(b"forged-recipe-digest"));
        let err = NobleRecipeV1::from_json_bytes(tampered_digest.as_bytes()).unwrap_err();
        assert_eq!(err.code, E_RECIPE_DIGEST_MISMATCH);

        // 4. Non-64-hex digest rejected fail-closed.
        let bad_hex = canonical.replace(&recipe.parent_blake3, "NOT_64_HEX");
        let err = NobleRecipeV1::from_json_bytes(bad_hex.as_bytes()).unwrap_err();
        assert_eq!(err.code, E_RECIPE_INVALID_DIGEST);

        // 5. rule_hashes.len() > 128 rejected fail-closed.
        let mut too_many = Vec::with_capacity(MAX_RECIPE_RULE_HASHES + 1);
        for i in 0..=MAX_RECIPE_RULE_HASHES {
            too_many.push(h(format!("rule-{i}").as_bytes()));
        }
        let err = NobleRecipeV1::build(NobleRecipeV1Params {
            parent_blake3: h(b"p"),
            parent_canonical_ssa_blake3: h(b"ps"),
            parent_contract_id: h(b"c"),
            parent_abi_id: h(b"a"),
            pinned_toolchain_blake3: h(b"t"),
            transform: RecipeTransformKind::PeepholeRewriteTrace,
            rule_hashes: too_many,
            params_canonical_json: "{}".to_string(),
            expected_output_blake3: h(b"o"),
            expected_canonical_ssa_blake3: h(b"es"),
            expected_contract_id: h(b"c"),
            expected_abi_id: h(b"a"),
        })
        .unwrap_err();
        assert_eq!(err.code, E_RECIPE_TOO_MANY_RULES);

        // 6. params_canonical_json.len() > 16_384 rejected fail-closed.
        let huge_val = "a".repeat(MAX_RECIPE_PARAMS_JSON_BYTES);
        let huge_params = format!("{{\"k\":\"{huge_val}\"}}");
        let err = NobleRecipeV1::build(NobleRecipeV1Params {
            parent_blake3: h(b"p"),
            parent_canonical_ssa_blake3: h(b"ps"),
            parent_contract_id: h(b"c"),
            parent_abi_id: h(b"a"),
            pinned_toolchain_blake3: h(b"t"),
            transform: RecipeTransformKind::SpecializePolicy,
            rule_hashes: Vec::new(),
            params_canonical_json: huge_params,
            expected_output_blake3: h(b"o"),
            expected_canonical_ssa_blake3: h(b"es"),
            expected_contract_id: h(b"c"),
            expected_abi_id: h(b"a"),
        })
        .unwrap_err();
        assert_eq!(err.code, E_RECIPE_PARAMS_TOO_LARGE);
    }

    #[test]
    fn all_four_semantic_early_cutoff_branches_and_stale_caller_rejection() {
        let base = RecipeLayerIdentity::new(h(b"ssa-1"), h(b"contract-1"), h(b"abi-x86"))
            .expect("base id");

        // Branch 1: AstAlphaIdenticalSkipAll
        let same = RecipeLayerIdentity::new(h(b"ssa-1"), h(b"contract-1"), h(b"abi-x86"))
            .expect("same id");
        assert_eq!(
            evaluate_semantic_early_cutoff(&base, &same).expect("cutoff 1"),
            SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
                canonical_ssa_blake3: h(b"ssa-1"),
            }
        );

        // Branch 2: ContractPreservedReuseCallers (SSA changed, contract & abi unchanged)
        let impl_opt = RecipeLayerIdentity::new(h(b"ssa-2"), h(b"contract-1"), h(b"abi-x86"))
            .expect("opt id");
        assert_eq!(
            evaluate_semantic_early_cutoff(&base, &impl_opt).expect("cutoff 2"),
            SemanticCutoffDecision::ContractPreservedReuseCallers {
                contract_id: h(b"contract-1"),
                abi_id: h(b"abi-x86"),
            }
        );
        verify_caller_import_compatibility(&h(b"contract-1"), &impl_opt)
            .expect("caller contract remains valid");

        // Branch 3: ContractPreservedNewAbi (contract preserved, abi changed to aarch64)
        let new_abi = RecipeLayerIdentity::new(h(b"ssa-1"), h(b"contract-1"), h(b"abi-aarch64"))
            .expect("new abi id");
        assert_eq!(
            evaluate_semantic_early_cutoff(&base, &new_abi).expect("cutoff 3"),
            SemanticCutoffDecision::ContractPreservedNewAbi {
                contract_id: h(b"contract-1"),
                old_abi_id: h(b"abi-x86"),
                new_abi_id: h(b"abi-aarch64"),
            }
        );

        // Branch 4: FullReverifyRequired (contract changed) + stale caller MUST fail closed!
        let new_contract =
            RecipeLayerIdentity::new(h(b"ssa-3"), h(b"contract-2-timeout"), h(b"abi-x86"))
                .expect("new contract id");
        match evaluate_semantic_early_cutoff(&base, &new_contract).expect("cutoff 4") {
            SemanticCutoffDecision::FullReverifyRequired { reason } => {
                assert!(reason.contains("contract_id changed"));
            }
            other => panic!("expected FullReverifyRequired, got {other:?}"),
        }

        let stale_err =
            verify_caller_import_compatibility(&h(b"contract-1"), &new_contract).unwrap_err();
        assert_eq!(stale_err.code, E_RECIPE_STALE_CALLER_CONTRACT);
    }

    #[test]
    fn alpha_rename_nssa_ident_triggers_skip_all_and_refuses_collisions_and_keywords() {
        let src = "\
// compute sum with %tmp comment preserved
fn add_mix(%x: u64, %y: u64) -> u64 {
  %tmp = i64.add %x, %y
  %tmp2 = i64.xor %tmp, %x
  ret %tmp2
}
";
        let renamed =
            alpha_rename_nssa_ident(src, "%tmp", "%sum").expect("alpha-rename %tmp -> %sum");
        // Raw bytes changed, `%tmp2` untouched (token boundary safe), comment untouched.
        assert_ne!(src, renamed);
        assert!(renamed.contains("// compute sum with %tmp comment preserved"));
        assert!(renamed.contains("%sum = i64.add %x, %y"));
        assert!(renamed.contains("%tmp2 = i64.xor %sum, %x"));

        // Alpha-normalized canonical SSA digest is IDENTICAL -> AstAlphaIdenticalSkipAll!
        let old_canon = compute_alpha_canonical_ssa_blake3(src);
        let new_canon = compute_alpha_canonical_ssa_blake3(&renamed);
        assert_eq!(old_canon, new_canon);
        assert_ne!(
            blake3::hash(src.as_bytes()).to_hex().to_string(),
            blake3::hash(renamed.as_bytes()).to_hex().to_string()
        );

        let old_id =
            RecipeLayerIdentity::new(old_canon, h(b"contract-add"), h(b"abi-x86")).expect("old");
        let new_id =
            RecipeLayerIdentity::new(new_canon, h(b"contract-add"), h(b"abi-x86")).expect("new");
        assert_eq!(
            evaluate_semantic_early_cutoff(&old_id, &new_id).expect("cutoff"),
            SemanticCutoffDecision::AstAlphaIdenticalSkipAll {
                canonical_ssa_blake3: old_id.canonical_ssa_blake3,
            }
        );

        // Collision with existing identifier `%tmp2` MUST fail closed.
        let coll = alpha_rename_nssa_ident(src, "%tmp", "%tmp2").unwrap_err();
        assert_eq!(coll.code, E_RECIPE_IDENT_COLLISION);

        // Reserved `.nssa` keyword MUST fail closed.
        let kw_var = alpha_rename_nssa_ident(src, "%tmp", "%ret").unwrap_err();
        assert_eq!(kw_var.code, E_RECIPE_RESERVED_KEYWORD);
        let kw_fn = alpha_rename_nssa_ident(src, "add_mix", "ret").unwrap_err();
        assert_eq!(kw_fn.code, E_RECIPE_RESERVED_KEYWORD);

        // Kind mismatch (`%tmp` -> `sum`) MUST fail closed.
        let kind_err = alpha_rename_nssa_ident(src, "%tmp", "sum").unwrap_err();
        assert_eq!(kind_err.code, E_RECIPE_INVALID_IDENT);
    }

    #[test]
    fn rewrite_trace_rule_hashes_verify_against_proved_set() {
        let out = b"rewritten-nssa";
        let tc = h(b"tc");
        let recipe = sample_recipe(out, &tc);
        let r1 = h(b"rule-add-zero");
        let r2 = h(b"rule-xor-self");

        verify_rewrite_trace_rule_hashes(&recipe, &[r1.as_str(), r2.as_str()])
            .expect("all rules proved");

        let unproved = verify_rewrite_trace_rule_hashes(&recipe, &[r1.as_str()]).unwrap_err();
        assert_eq!(unproved.code, E_RECIPE_UNPROVED_RULE);
    }
}
