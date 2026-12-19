#![forbid(unsafe_code)]
//! Mechanical `#![no_std]` Rust -> Canonical StoreWorld Noble SSA (`.nssa`) Converter.
//!
//! Strictly UNTRUSTED frontend (`execution_admitted: false`, `source_verified: false`):
//! - Scans real `#![no_std]` Rust files (safely stripping Verus `#[cfg(verus_keep_ghost)]`
//!   blocks, `#[cfg_attr(verus_keep_ghost, ...)]`, `#[cfg(test)]`, `use`, doc comments, etc.);
//! - Mechanically lowers eligible functions to canonical StoreWorld `.nssa` verified against
//!   both `noble-ssa-ast` and `noble-ssa`;
//! - Fails closed on any forbidden Noble SSA waist construct (`E_NOSTD_*`);
//! - Optionally compiles lowered `.nssa` via `noble-lower` to native x86-64 (`FastCompiledArtifact`)
//!   and `wasm32` (`WasmEmittedArtifact`).

pub mod lower_nostd;
pub mod module_scanner;
pub mod parity_report;

use std::fs;
use std::path::Path;

use noble_lower::nssa_fast_codegen::{compile_store_world_ssa_fast, FastCompiledArtifact};
use noble_lower::wasm_emit::{
    lower_store_world_source_to_wasm, WasmEmitError, WasmEmitOptions, WasmEmittedArtifact,
};
use noble_ssa::nssa_call_ir::CalleeRegistry;

pub use lower_nostd::{lower_module_functions, lower_scanned_function, LoweredFunction};
pub use module_scanner::{
    eval_const_expr, lex_rust_tokens, scan_nostd_module, ScanError, ScannedConst, ScannedEnum,
    ScannedFunction, ScannedModule, ScannedParam, ScannedStruct, SourceSpan, Token, TokenKind,
};
pub use parity_report::{
    build_conversion_report, compute_conversion_report_blake3, AbiParamSlot,
    CompiledTargetSummary, ConversionReport, FunctionConversionStatus, LowerError, ModuleScanStats,
    NostdErrorCode, ReturnEncoding, CONVERSION_REPORT_DOMAIN, CONVERSION_REPORT_SCHEMA,
    UNTRUSTED_FRONTEND_TRUST_ROLE,
};

/// Options controlling [`convert_nostd_source`] and [`convert_nostd_file`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ConvertOptions {
    /// If `Some(name)`, only convert the named function.
    pub only_fn: Option<String>,
    /// If `true`, compile every converted `.nssa` function to native x86-64 via `noble-lower`.
    pub compile_x86: bool,
    /// If `true`, compile every converted `.nssa` function to `wasm32` via `noble-lower::wasm_emit`.
    pub compile_wasm: bool,
}

/// Compile canonical StoreWorld `.nssa` source to native x86-64 via `noble-lower::nssa_fast_codegen`.
pub fn compile_nssa_to_x86(nssa_src: &str) -> Result<FastCompiledArtifact, String> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    compile_store_world_ssa_fast(nssa_src, &reg).map_err(|e| format!("{e}"))
}

/// Compile canonical StoreWorld `.nssa` source to WebAssembly 1.0 (`wasm32`) via `noble-lower::wasm_emit`.
pub fn compile_nssa_to_wasm(nssa_src: &str) -> Result<WasmEmittedArtifact, WasmEmitError> {
    let opts = WasmEmitOptions::defined_memory(1, Some(16))?;
    lower_store_world_source_to_wasm(nssa_src, &opts)
}

/// Scan and mechanically convert a `#![no_std]` Rust source string into a deterministic [`ConversionReport`].
pub fn convert_nostd_source(
    source_path: &str,
    src: &str,
    opts: &ConvertOptions,
) -> Result<ConversionReport, String> {
    let scanned = scan_nostd_module(src).map_err(|e| e.to_string())?;
    let mut statuses = lower_module_functions(&scanned, opts.only_fn.as_deref());

    if opts.compile_x86 || opts.compile_wasm {
        for status in &mut statuses {
            if let FunctionConversionStatus::Converted {
                fn_name,
                line: _,
                col: _,
                arity: _,
                ssa_blake3: _,
                nssa_source,
                abi_params: _,
                return_encoding: _,
                compiled,
            } = status
            {
                let mut x86_text_len = None;
                let mut x86_text_blake3 = None;
                let mut x86_static_stack_bound_bytes = None;
                let mut wasm_len = None;
                let mut wasm_blake3 = None;

                if opts.compile_x86 {
                    let art = compile_nssa_to_x86(nssa_source)
                        .map_err(|e| format!("x86-64 compile failed for `{fn_name}`: {e}"))?;
                    x86_text_len = Some(art.text_len);
                    x86_text_blake3 = Some(art.text_blake3);
                    x86_static_stack_bound_bytes = Some(art.static_stack_bound_bytes);
                }
                if opts.compile_wasm {
                    let wart = compile_nssa_to_wasm(nssa_source)
                        .map_err(|e| format!("wasm32 compile failed for `{fn_name}`: {e}"))?;
                    wasm_len = Some(wart.wasm_bytes.len());
                    wasm_blake3 = Some(wart.metadata.wasm_raw_blake3);
                }
                *compiled = Some(Box::new(CompiledTargetSummary {
                    x86_text_len,
                    x86_text_blake3,
                    x86_static_stack_bound_bytes,
                    wasm_len,
                    wasm_blake3,
                }));
            }
        }
    }

    Ok(build_conversion_report(
        source_path,
        ModuleScanStats {
            source_blake3: scanned.source_blake3,
            const_count: scanned.consts.len(),
            enum_count: scanned.enums.len(),
            struct_count: scanned.structs.len(),
            stripped_verus_items: scanned.stripped_verus_items,
            stripped_test_items: scanned.stripped_test_items,
        },
        statuses,
    ))
}

/// Read a `#![no_std]` Rust file from disk and convert it into a deterministic [`ConversionReport`].
pub fn convert_nostd_file(
    path: &Path,
    opts: &ConvertOptions,
) -> Result<ConversionReport, String> {
    let src = fs::read_to_string(path)
        .map_err(|e| format!("failed to read `{}`: {e}", path.display()))?;
    convert_nostd_source(&path.display().to_string(), &src, opts)
}

/// Mechanically lower a single named function from `#![no_std]` Rust source directly to [`LoweredFunction`].
pub fn convert_single_function_in_source(
    src: &str,
    fn_name: &str,
) -> Result<LoweredFunction, LowerError> {
    let scanned = scan_nostd_module(src).map_err(|e| {
        LowerError::new(
            NostdErrorCode::UnsupportedConstruct,
            fn_name,
            e.line,
            e.col,
            e.message,
        )
    })?;
    let func = scanned
        .functions
        .iter()
        .find(|f| f.name == fn_name)
        .ok_or_else(|| {
            LowerError::new(
                NostdErrorCode::UnsupportedConstruct,
                fn_name,
                1,
                1,
                format!("function `{fn_name}` not found in module"),
            )
        })?;
    lower_scanned_function(&scanned, func)
}
