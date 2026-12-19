#![forbid(unsafe_code)]
//! Deterministic, Exhaustively-Destructured Conversion & Parity Report Types.
//!
//! Strictly honest untrusted frontend metadata (Invariant #15 & #16):
//! - `execution_admitted` is ALWAYS `false`
//! - `source_verified` is ALWAYS `false`
//! - ZERO `..` struct wildcards in digest/validation paths

use std::collections::BTreeMap;
use std::fmt;

use serde::{Deserialize, Serialize};

/// Schema identifier for serialized [`ConversionReport`] JSON documents.
pub const CONVERSION_REPORT_SCHEMA: &str = "noble-nostd-to-nssa-report/v1";

/// Domain tag for canonical BLAKE3 digesting of [`ConversionReport`].
pub const CONVERSION_REPORT_DOMAIN: &str = "noble-nostd-to-nssa-report/v1";

/// Honest trust-role string stamped onto every emitted conversion report.
pub const UNTRUSTED_FRONTEND_TRUST_ROLE: &str = "untrusted_mechanical_nostd_frontend";

/// Closed fail-closed waist rejection error codes emitted by `noble-nostd-to-nssa`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum NostdErrorCode {
    #[serde(rename = "E_NOSTD_UNSAFE_FORBIDDEN")]
    UnsafeForbidden,
    #[serde(rename = "E_NOSTD_RAW_PTR_FORBIDDEN")]
    RawPtrForbidden,
    #[serde(rename = "E_NOSTD_ALLOC_FORBIDDEN")]
    AllocForbidden,
    #[serde(rename = "E_NOSTD_RECURSION_FORBIDDEN")]
    RecursionForbidden,
    #[serde(rename = "E_NOSTD_HIGHER_ORDER_FORBIDDEN")]
    HigherOrderForbidden,
    #[serde(rename = "E_NOSTD_FLOAT_FORBIDDEN")]
    FloatForbidden,
    #[serde(rename = "E_NOSTD_UNSUPPORTED_CONSTRUCT")]
    UnsupportedConstruct,
}

impl NostdErrorCode {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::UnsafeForbidden => "E_NOSTD_UNSAFE_FORBIDDEN",
            Self::RawPtrForbidden => "E_NOSTD_RAW_PTR_FORBIDDEN",
            Self::AllocForbidden => "E_NOSTD_ALLOC_FORBIDDEN",
            Self::RecursionForbidden => "E_NOSTD_RECURSION_FORBIDDEN",
            Self::HigherOrderForbidden => "E_NOSTD_HIGHER_ORDER_FORBIDDEN",
            Self::FloatForbidden => "E_NOSTD_FLOAT_FORBIDDEN",
            Self::UnsupportedConstruct => "E_NOSTD_UNSUPPORTED_CONSTRUCT",
        }
    }
}

impl fmt::Display for NostdErrorCode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Structured fail-closed rejection error for a single `#![no_std]` function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LowerError {
    pub code: NostdErrorCode,
    pub fn_name: String,
    pub line: usize,
    pub col: usize,
    pub reason: String,
}

impl LowerError {
    pub fn new(
        code: NostdErrorCode,
        fn_name: impl Into<String>,
        line: usize,
        col: usize,
        reason: impl Into<String>,
    ) -> Self {
        Self {
            code,
            fn_name: fn_name.into(),
            line,
            col,
            reason: reason.into(),
        }
    }
}

impl fmt::Display for LowerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} in `{}` (line {}, col {}): {}",
            self.code, self.fn_name, self.line, self.col, self.reason
        )
    }
}

impl std::error::Error for LowerError {}

/// Documented ABI encoding of a lowered function's `-> i64` return register (`rax`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ReturnEncoding {
    /// Direct scalar value (`bool` -> 0/1, unsigned/signed integers, unit enum discriminant).
    Scalar { rust_type: String },
    /// Unit `()` -> always returns `0`.
    Unit,
    /// `Option<T>`: `Some(v)` -> `v` (non-negative `i64` for 64-bit payloads), `None` -> `-1`.
    OptionScalar {
        inner_type: String,
        none_code: i64,
    },
    /// `Result<T, E>`: `Ok(())` -> `0`, `Ok(v)` -> `v` (non-negative `i64`), `Err(E::V)` -> `-(disc + 1)`.
    ResultScalar {
        ok_type: String,
        err_enum: String,
        err_codes: BTreeMap<String, i64>,
    },
}

/// ABI parameter slot descriptor emitted for every converted function.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AbiParamSlot {
    pub slot_index: usize,
    pub nssa_name: String,
    pub is_buffer: bool,
    pub is_mutable: bool,
    pub rust_param: String,
    pub rust_type: String,
}

/// Optional downstream x86-64 / WASM compilation summary (populated when requested).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct CompiledTargetSummary {
    pub x86_text_len: Option<usize>,
    pub x86_text_blake3: Option<String>,
    pub x86_static_stack_bound_bytes: Option<usize>,
    pub wasm_len: Option<usize>,
    pub wasm_blake3: Option<String>,
}

/// Per-function mechanical conversion status.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum FunctionConversionStatus {
    Converted {
        fn_name: String,
        line: usize,
        col: usize,
        arity: usize,
        ssa_blake3: String,
        nssa_source: String,
        abi_params: Vec<AbiParamSlot>,
        return_encoding: Box<ReturnEncoding>,
        compiled: Option<Box<CompiledTargetSummary>>,
    },
    Rejected {
        fn_name: String,
        line: usize,
        col: usize,
        code: NostdErrorCode,
        reason: String,
    },
}

/// Summary statistics from scanning a `#![no_std]` Rust module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleScanStats {
    pub source_blake3: String,
    pub const_count: usize,
    pub enum_count: usize,
    pub struct_count: usize,
    pub stripped_verus_items: usize,
    pub stripped_test_items: usize,
}

/// Complete deterministic conversion report for a `#![no_std]` Rust source file.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConversionReport {
    pub schema: String,
    pub trust_role: String,
    pub execution_admitted: bool,
    pub source_verified: bool,
    pub source_path: String,
    pub source_blake3: String,
    pub const_count: usize,
    pub enum_count: usize,
    pub struct_count: usize,
    pub stripped_verus_items: usize,
    pub stripped_test_items: usize,
    pub converted_count: usize,
    pub rejected_count: usize,
    pub functions: Vec<FunctionConversionStatus>,
    pub report_blake3: String,
}

fn update_len_str(h: &mut blake3::Hasher, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

fn hash_return_encoding(h: &mut blake3::Hasher, enc: &ReturnEncoding) {
    match enc {
        ReturnEncoding::Scalar { rust_type } => {
            h.update(&[1u8]);
            update_len_str(h, rust_type);
        }
        ReturnEncoding::Unit => {
            h.update(&[2u8]);
        }
        ReturnEncoding::OptionScalar {
            inner_type,
            none_code,
        } => {
            h.update(&[3u8]);
            update_len_str(h, inner_type);
            h.update(&none_code.to_le_bytes());
        }
        ReturnEncoding::ResultScalar {
            ok_type,
            err_enum,
            err_codes,
        } => {
            h.update(&[4u8]);
            update_len_str(h, ok_type);
            update_len_str(h, err_enum);
            h.update(&(err_codes.len() as u64).to_le_bytes());
            for (k, v) in err_codes {
                update_len_str(h, k);
                h.update(&v.to_le_bytes());
            }
        }
    }
}

fn hash_compiled_summary(h: &mut blake3::Hasher, c: &Option<Box<CompiledTargetSummary>>) {
    match c.as_deref() {
        None => {
            h.update(&[0u8]);
        }
        Some(CompiledTargetSummary {
            x86_text_len,
            x86_text_blake3,
            x86_static_stack_bound_bytes,
            wasm_len,
            wasm_blake3,
        }) => {
            h.update(&[1u8]);
            h.update(&(x86_text_len.unwrap_or(0) as u64).to_le_bytes());
            h.update(&[u8::from(x86_text_len.is_some())]);
            update_len_str(h, x86_text_blake3.as_deref().unwrap_or(""));
            h.update(&(x86_static_stack_bound_bytes.unwrap_or(0) as u64).to_le_bytes());
            h.update(&[u8::from(x86_static_stack_bound_bytes.is_some())]);
            h.update(&(wasm_len.unwrap_or(0) as u64).to_le_bytes());
            h.update(&[u8::from(wasm_len.is_some())]);
            update_len_str(h, wasm_blake3.as_deref().unwrap_or(""));
        }
    }
}

/// Compute the deterministic canonical BLAKE3 digest of a [`ConversionReport`]
/// using 100% exhaustive struct destructuring (ZERO `..` wildcards).
pub fn compute_conversion_report_blake3(report: &ConversionReport) -> String {
    let ConversionReport {
        schema,
        trust_role,
        execution_admitted,
        source_verified,
        source_path,
        source_blake3,
        const_count,
        enum_count,
        struct_count,
        stripped_verus_items,
        stripped_test_items,
        converted_count,
        rejected_count,
        functions,
        report_blake3: _,
    } = report;

    let mut h = blake3::Hasher::new();
    h.update(CONVERSION_REPORT_DOMAIN.as_bytes());
    h.update(&[0u8]);
    update_len_str(&mut h, schema);
    update_len_str(&mut h, trust_role);
    h.update(&[u8::from(*execution_admitted), u8::from(*source_verified)]);
    update_len_str(&mut h, source_path);
    update_len_str(&mut h, source_blake3);
    h.update(&(*const_count as u64).to_le_bytes());
    h.update(&(*enum_count as u64).to_le_bytes());
    h.update(&(*struct_count as u64).to_le_bytes());
    h.update(&(*stripped_verus_items as u64).to_le_bytes());
    h.update(&(*stripped_test_items as u64).to_le_bytes());
    h.update(&(*converted_count as u64).to_le_bytes());
    h.update(&(*rejected_count as u64).to_le_bytes());
    h.update(&(functions.len() as u64).to_le_bytes());
    for f in functions {
        match f {
            FunctionConversionStatus::Converted {
                fn_name,
                line,
                col,
                arity,
                ssa_blake3,
                nssa_source,
                abi_params,
                return_encoding,
                compiled,
            } => {
                h.update(&[1u8]);
                update_len_str(&mut h, fn_name);
                h.update(&(*line as u64).to_le_bytes());
                h.update(&(*col as u64).to_le_bytes());
                h.update(&(*arity as u64).to_le_bytes());
                update_len_str(&mut h, ssa_blake3);
                update_len_str(&mut h, nssa_source);
                h.update(&(abi_params.len() as u64).to_le_bytes());
                for p in abi_params {
                    let AbiParamSlot {
                        slot_index,
                        nssa_name,
                        is_buffer,
                        is_mutable,
                        rust_param,
                        rust_type,
                    } = p;
                    h.update(&(*slot_index as u64).to_le_bytes());
                    update_len_str(&mut h, nssa_name);
                    h.update(&[u8::from(*is_buffer), u8::from(*is_mutable)]);
                    update_len_str(&mut h, rust_param);
                    update_len_str(&mut h, rust_type);
                }
                hash_return_encoding(&mut h, return_encoding);
                hash_compiled_summary(&mut h, compiled);
            }
            FunctionConversionStatus::Rejected {
                fn_name,
                line,
                col,
                code,
                reason,
            } => {
                h.update(&[2u8]);
                update_len_str(&mut h, fn_name);
                h.update(&(*line as u64).to_le_bytes());
                h.update(&(*col as u64).to_le_bytes());
                update_len_str(&mut h, code.as_str());
                update_len_str(&mut h, reason);
            }
        }
    }
    h.finalize().to_hex().to_string()
}

/// Construct a finalized [`ConversionReport`] with strictly honest untrusted frontend flags
/// (`execution_admitted: false`, `source_verified: false`) and a deterministic `report_blake3`.
pub fn build_conversion_report(
    source_path: impl Into<String>,
    stats: ModuleScanStats,
    functions: Vec<FunctionConversionStatus>,
) -> ConversionReport {
    let ModuleScanStats {
        source_blake3,
        const_count,
        enum_count,
        struct_count,
        stripped_verus_items,
        stripped_test_items,
    } = stats;
    let mut converted_count = 0usize;
    let mut rejected_count = 0usize;
    for f in &functions {
        match f {
            FunctionConversionStatus::Converted {
                fn_name: _,
                line: _,
                col: _,
                arity: _,
                ssa_blake3: _,
                nssa_source: _,
                abi_params: _,
                return_encoding: _,
                compiled: _,
            } => converted_count = converted_count.saturating_add(1),
            FunctionConversionStatus::Rejected {
                fn_name: _,
                line: _,
                col: _,
                code: _,
                reason: _,
            } => rejected_count = rejected_count.saturating_add(1),
        }
    }
    let mut report = ConversionReport {
        schema: CONVERSION_REPORT_SCHEMA.to_string(),
        trust_role: UNTRUSTED_FRONTEND_TRUST_ROLE.to_string(),
        execution_admitted: false,
        source_verified: false,
        source_path: source_path.into(),
        source_blake3,
        const_count,
        enum_count,
        struct_count,
        stripped_verus_items,
        stripped_test_items,
        converted_count,
        rejected_count,
        functions,
        report_blake3: String::new(),
    };
    report.report_blake3 = compute_conversion_report_blake3(&report);
    report
}
