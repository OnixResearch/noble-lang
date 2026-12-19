#![forbid(unsafe_code)]
//! Real Fat Multi-Arch `.npkg` Packager for the 100% Pure Noble SSA (`.nssa`) SQLite3 Engine.
//!
//! Compiles:
//! 1. All 3 pure `.nssa` engine modules (`sql_parser_vdbe.nssa`, `sql_pager_btree.nssa`,
//!    `sql_wal_engine.nssa`) to BOTH native x86-64 (`compile_store_world_ssa_fast`) AND
//!    WebAssembly 1.0 (`wasm_emit`), merging the 3 wasm functions into a single valid
//!    multi-export WebAssembly 1.0 module.
//! 2. All 4 triple-kernel-proved x86-64/AVX-512 superopt leaves from `noble_sqlite_kernels`
//!    (`sql_filter_sum_avx512`, `sql_btree_bsearch_x86`, `sql_varint_batch_x86`,
//!    `sql_wal_checksum_x86`).
//!
//! Packages them into a page-aligned W^X-clean fat multi-arch `.npkg` container via
//! `noble_pack::format::pack_fat_npkg` and immediately verifies the output fail-closed
//! through BOTH `noble_pack::format::parse_and_verify_npkg_integrity` AND
//! `noble_verify_core::npkg_core::verify_npkg_structural_bytes`.

use std::fs;
use std::path::Path;
use std::process::Command;

use noble_lower::nssa_fast_codegen::{compile_store_world_ssa_fast, FastCompiledArtifact};
use noble_lower::wasm_emit::{
    decode_uleb128_u32, lower_store_world_source_to_wasm, validate_wasm_module_bytes,
    WasmEmitOptions, WasmExportKind, WasmImportPolicy, WasmMemLimits, WasmModuleBuilder,
};
use noble_pack::format::{
    hex_encode, pack_fat_npkg, parse_and_verify_npkg_integrity, FatPackInputs, FatSliceInput,
    NpkgMetadataSymbol, AUTHENTICATED_BYTES_TIER,
};
use noble_pack::isa::{IsaProfile, ELF_MACHINE_X86_64};
use noble_sqlite_kernels::emit_all_sql_kernels;
use noble_ssa::nssa_call_ir::CalleeRegistry;
use noble_verify_core::npkg_core::verify_npkg_structural_bytes;
use serde::{Deserialize, Serialize};

use crate::{
    default_repo_root, NpkgSqliteError, NSSA_PAGER_REL_PATH, NSSA_PARSER_REL_PATH,
    NSSA_WAL_REL_PATH, SQLITE_NPKG_PACKAGE_NAME, SUPEROPT_LEAVES_LEAN_PROOF,
    SYM_SQL_PAGER_BTREE_EXEC, SYM_SQL_PARSE_TO_VDBE, SYM_SQL_WAL_ENGINE_EXEC,
};

const ELF_TEXT_OFFSET: usize = 4096;
const ELF_TEXT_VADDR: u64 = 0x1000;
const X86_64_ALIGN_BYTES: usize = 16;
const X86_64_INT3_PAD: u8 = 0xCC;
const WASM_MIN_PAGES: u32 = 16;
const WASM_MAX_PAGES: u32 = 32;

/// Summary of one symbol embedded inside the fat `.npkg`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SqliteNpkgSymbolRecord {
    pub name: String,
    pub isa: String,
    pub exec_offset: u32,
    pub size_bytes: u32,
    pub stack_bound_bytes: u32,
    pub text_blake3: String,
    pub nssa_source: Option<String>,
    pub lean_proof: Option<String>,
    pub declared_verification_tier: String,
}

/// Summary of one ISA slice inside the fat `.npkg`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SqliteNpkgSliceRecord {
    pub isa_profile: String,
    pub target_arch: String,
    pub abi_id: String,
    pub artifact_blake3: String,
    pub exec_blake3: String,
    pub exec_offset: u64,
    pub size_bytes: u64,
    pub payload_offset: u64,
    pub payload_size_bytes: u64,
    pub stack_bound_bytes: u32,
    pub declared_verification_tier: String,
    pub unverified_exec_bytes: Option<u64>,
    pub symbol_count: usize,
}

/// Honest, non-certificate manifest describing a packed `noble-sqlite.npkg`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SqliteNpkgManifest {
    pub schema: String,
    pub package_name: String,
    pub git_commit: Option<String>,
    pub total_npkg_bytes: usize,
    pub npkg_blake3: String,
    pub header_blake3: String,
    pub spec_id: String,
    pub contract_id: String,
    pub evidence_depth: String,
    pub declared_verification_tier: String,
    pub admitted: bool,
    pub independent_kernel_verified: bool,
    pub slices: Vec<SqliteNpkgSliceRecord>,
    pub symbols: Vec<SqliteNpkgSymbolRecord>,
}

/// Built and structurally double-verified fat `.npkg` bytes plus manifest.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BuiltSqliteNpkg {
    pub npkg_bytes: Vec<u8>,
    pub manifest: SqliteNpkgManifest,
}

struct X86SymbolSpec {
    name: String,
    bytes: Vec<u8>,
    stack_bound_bytes: u32,
    nssa_source: Option<String>,
    lean_proof: Option<String>,
    declared_tier: String,
}

fn blake3_domain_hex(domain: &str, parts: &[&[u8]]) -> String {
    let mut h = blake3::Hasher::new();
    h.update(domain.as_bytes());
    h.update(&[0u8]);
    for part in parts {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    hex_encode(h.finalize().as_bytes())
}

fn detect_git_commit(repo_root: &Path) -> Option<String> {
    let output = Command::new("git")
        .args(["rev-parse", "--short=12", "HEAD"])
        .current_dir(repo_root)
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    let text = String::from_utf8(output.stdout).ok()?;
    let trimmed = text.trim();
    if trimmed.is_empty() {
        None
    } else {
        Some(trimmed.to_string())
    }
}

/// Builds a W^X-clean ELF64 `ET_DYN` with:
/// - PHDR 0: `PT_LOAD` (`PF_R`) covering headers [0..176)
/// - PHDR 1: `PT_LOAD` (`PF_R | PF_X`) at offset / vaddr `0x1000` with `p_filesz == p_memsz`
fn build_wx_clean_elf64_dyn(e_machine: u16, exec_code: &[u8]) -> Result<Vec<u8>, NpkgSqliteError> {
    if exec_code.is_empty() {
        return Err(NpkgSqliteError::PackNpkg(
            "cannot build ELF64 ET_DYN from empty executable code".to_string(),
        ));
    }
    let code_len_u64 = u64::try_from(exec_code.len())
        .map_err(|_| NpkgSqliteError::PackNpkg("ELF executable code length overflow".to_string()))?;
    let total_len = ELF_TEXT_OFFSET
        .checked_add(exec_code.len())
        .ok_or_else(|| NpkgSqliteError::PackNpkg("ELF total size overflow".to_string()))?;

    let mut elf = vec![0u8; total_len];
    // ELF64 header
    elf[0..4].copy_from_slice(&[0x7F, b'E', b'L', b'F']);
    elf[4] = 2; // ELFCLASS64
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&e_machine.to_le_bytes());
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[24..32].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes()); // e_entry
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&2u16.to_le_bytes()); // e_phnum

    // PHDR 0: PT_LOAD (1), PF_R (4), [0..176)
    let p0 = 64usize;
    elf[p0..p0 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p0 + 4..p0 + 8].copy_from_slice(&4u32.to_le_bytes());
    elf[p0 + 32..p0 + 40].copy_from_slice(&176u64.to_le_bytes());
    elf[p0 + 40..p0 + 48].copy_from_slice(&176u64.to_le_bytes());
    elf[p0 + 48..p0 + 56].copy_from_slice(&4096u64.to_le_bytes());

    // PHDR 1: PT_LOAD (1), PF_R | PF_X (5), [0x1000..0x1000+len)
    let p1 = 120usize;
    elf[p1..p1 + 4].copy_from_slice(&1u32.to_le_bytes());
    elf[p1 + 4..p1 + 8].copy_from_slice(&5u32.to_le_bytes());
    elf[p1 + 8..p1 + 16].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes()); // p_offset
    elf[p1 + 16..p1 + 24].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes()); // p_vaddr
    elf[p1 + 24..p1 + 32].copy_from_slice(&ELF_TEXT_VADDR.to_le_bytes()); // p_paddr
    elf[p1 + 32..p1 + 40].copy_from_slice(&code_len_u64.to_le_bytes()); // p_filesz
    elf[p1 + 40..p1 + 48].copy_from_slice(&code_len_u64.to_le_bytes()); // p_memsz
    elf[p1 + 48..p1 + 56].copy_from_slice(&4096u64.to_le_bytes()); // p_align

    elf[ELF_TEXT_OFFSET..total_len].copy_from_slice(exec_code);
    Ok(elf)
}

/// Parse the WebAssembly 1.0 Code section (id 10) in `wasm_bytes` and return the exact
/// `(byte_offset, byte_len)` of each defined function body in definition order.
fn locate_wasm_code_body_spans(wasm_bytes: &[u8]) -> Result<Vec<(u32, u32)>, NpkgSqliteError> {
    if wasm_bytes.len() < 8 {
        return Err(NpkgSqliteError::EmitWasm(
            "wasm module shorter than 8-byte header".to_string(),
        ));
    }
    let mut pos = 8usize;
    while pos < wasm_bytes.len() {
        let section_id = wasm_bytes[pos];
        pos += 1;
        let (sec_len_u32, len_used) = decode_uleb128_u32(&wasm_bytes[pos..])
            .map_err(|e| NpkgSqliteError::EmitWasm(format!("decode section len: {e}")))?;
        pos += len_used;
        let sec_len = usize::try_from(sec_len_u32)
            .map_err(|_| NpkgSqliteError::EmitWasm("wasm section len overflow".to_string()))?;
        let sec_end = pos
            .checked_add(sec_len)
            .filter(|&e| e <= wasm_bytes.len())
            .ok_or_else(|| NpkgSqliteError::EmitWasm("wasm section out of bounds".to_string()))?;

        if section_id == 10 {
            let mut cur = pos;
            let (fn_count, cnt_used) = decode_uleb128_u32(&wasm_bytes[cur..sec_end])
                .map_err(|e| NpkgSqliteError::EmitWasm(format!("decode code count: {e}")))?;
            cur += cnt_used;
            let mut spans = Vec::with_capacity(usize::try_from(fn_count).unwrap_or(0));
            for _ in 0..fn_count {
                let body_start = cur;
                let (body_len_u32, bl_used) = decode_uleb128_u32(&wasm_bytes[cur..sec_end])
                    .map_err(|e| NpkgSqliteError::EmitWasm(format!("decode body len: {e}")))?;
                let body_len = usize::try_from(body_len_u32)
                    .map_err(|_| NpkgSqliteError::EmitWasm("wasm body len overflow".to_string()))?;
                let body_end = cur
                    .checked_add(bl_used)
                    .and_then(|v| v.checked_add(body_len))
                    .filter(|&e| e <= sec_end)
                    .ok_or_else(|| {
                        NpkgSqliteError::EmitWasm("wasm function body out of bounds".to_string())
                    })?;
                let off_u32 = u32::try_from(body_start).map_err(|_| {
                    NpkgSqliteError::EmitWasm("wasm body offset exceeds u32".to_string())
                })?;
                let span_len = u32::try_from(body_end - body_start).map_err(|_| {
                    NpkgSqliteError::EmitWasm("wasm body span exceeds u32".to_string())
                })?;
                spans.push((off_u32, span_len));
                cur = body_end;
            }
            return Ok(spans);
        }
        pos = sec_end;
    }
    Err(NpkgSqliteError::EmitWasm(
        "wasm module missing Code section (id 10)".to_string(),
    ))
}

/// Compile one `.nssa` source file to x86-64 via `compile_store_world_ssa_fast`.
fn compile_nssa_x86(
    src: &str,
    expected_fn: &str,
    rel_path: &str,
) -> Result<FastCompiledArtifact, NpkgSqliteError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let artifact = compile_store_world_ssa_fast(src, &reg).map_err(|e| {
        NpkgSqliteError::CompileNssa(format!("failed to compile `{rel_path}`: {e}"))
    })?;
    if artifact.fn_name != expected_fn {
        return Err(NpkgSqliteError::CompileNssa(format!(
            "`{rel_path}` exported `{}` instead of expected `{expected_fn}`",
            artifact.fn_name
        )));
    }
    Ok(artifact)
}

/// Lower all 3 pure `.nssa` engine modules to a single validated multi-export WebAssembly 1.0
/// module (`memory`, `sql_parse_to_vdbe`, `sql_pager_btree_exec`, `sql_wal_engine_exec`).
fn build_combined_sqlite_wasm(
    sources: &[(&str, &str, &str)],
) -> Result<(Vec<u8>, Vec<NpkgMetadataSymbol>), NpkgSqliteError> {
    let opts = WasmEmitOptions::defined_memory(WASM_MIN_PAGES, Some(WASM_MAX_PAGES))
        .map_err(|e| NpkgSqliteError::EmitWasm(format!("wasm options: {e}")))?;
    let mem_limits = WasmMemLimits::new(WASM_MIN_PAGES, Some(WASM_MAX_PAGES))
        .map_err(|e| NpkgSqliteError::EmitWasm(format!("wasm memory limits: {e}")))?;

    let mut builder = WasmModuleBuilder::new(WasmImportPolicy::deny_all());
    let mem_idx = builder
        .add_memory(mem_limits)
        .map_err(|e| NpkgSqliteError::EmitWasm(format!("add wasm memory: {e}")))?;
    builder
        .add_export("memory", WasmExportKind::Memory, mem_idx)
        .map_err(|e| NpkgSqliteError::EmitWasm(format!("export wasm memory: {e}")))?;

    for &(fn_name, rel_path, src) in sources {
        let single = lower_store_world_source_to_wasm(src, &opts).map_err(|e| {
            NpkgSqliteError::EmitWasm(format!("lower `{rel_path}` to wasm32 failed: {e}"))
        })?;
        let decoded = validate_wasm_module_bytes(&single.wasm_bytes, &WasmImportPolicy::deny_all())
            .map_err(|e| {
                NpkgSqliteError::EmitWasm(format!("validate single wasm `{rel_path}` failed: {e}"))
            })?;
        if decoded.funcs.len() != 1 || decoded.codes.len() != 1 {
            return Err(NpkgSqliteError::EmitWasm(format!(
                "`{rel_path}` produced {} functions (expected 1)",
                decoded.funcs.len()
            )));
        }
        let type_idx = usize::try_from(decoded.funcs[0])
            .map_err(|_| NpkgSqliteError::EmitWasm("wasm type index overflow".to_string()))?;
        let func_type = decoded
            .types
            .get(type_idx)
            .ok_or_else(|| {
                NpkgSqliteError::EmitWasm(format!("missing wasm type index {type_idx}"))
            })?
            .clone();
        let body = decoded.codes[0].clone();
        let func_idx = builder
            .add_function(func_type, body)
            .map_err(|e| NpkgSqliteError::EmitWasm(format!("add wasm fn `{fn_name}`: {e}")))?;
        builder
            .add_export(fn_name, WasmExportKind::Func, func_idx)
            .map_err(|e| NpkgSqliteError::EmitWasm(format!("export wasm fn `{fn_name}`: {e}")))?;
    }

    let combined = builder
        .build_bytes()
        .map_err(|e| NpkgSqliteError::EmitWasm(format!("build combined wasm module: {e}")))?;
    let validated = validate_wasm_module_bytes(&combined, &WasmImportPolicy::deny_all())
        .map_err(|e| NpkgSqliteError::EmitWasm(format!("validate combined wasm module: {e}")))?;
    if validated.codes.len() != sources.len() {
        return Err(NpkgSqliteError::EmitWasm(format!(
            "combined wasm has {} code bodies (expected {})",
            validated.codes.len(),
            sources.len()
        )));
    }

    let spans = locate_wasm_code_body_spans(&combined)?;
    if spans.len() != sources.len() {
        return Err(NpkgSqliteError::EmitWasm(format!(
            "located {} wasm code spans (expected {})",
            spans.len(),
            sources.len()
        )));
    }

    let mut syms = Vec::with_capacity(sources.len());
    for (idx, &(fn_name, rel_path, _)) in sources.iter().enumerate() {
        let (off, len) = spans[idx];
        let start = usize::try_from(off)
            .map_err(|_| NpkgSqliteError::EmitWasm("wasm offset overflow".to_string()))?;
        let end = start
            .checked_add(
                usize::try_from(len)
                    .map_err(|_| NpkgSqliteError::EmitWasm("wasm span len overflow".to_string()))?,
            )
            .ok_or_else(|| NpkgSqliteError::EmitWasm("wasm span end overflow".to_string()))?;
        let body_bytes = combined
            .get(start..end)
            .ok_or_else(|| NpkgSqliteError::EmitWasm("wasm body span OOB".to_string()))?;
        syms.push(NpkgMetadataSymbol {
            name: fn_name.to_string(),
            vaddr: None,
            exec_offset: Some(off),
            size_bytes: len,
            stack_bound_bytes: 0,
            isa_required: IsaProfile::Wasm32.as_str().to_string(),
            artifact_blake3: Some(hex_encode(blake3::hash(body_bytes).as_bytes())),
            nssa_source: Some(rel_path.to_string()),
            lean_proof: None,
            lean_def: None,
            verification_tier: Some("T2_PORTABLE_BYTECODE".to_string()),
            evidence_scope: Some("authenticated_bytes".to_string()),
            semantic_admission: Some(false),
        });
    }

    Ok((combined, syms))
}

/// Build and double-verify the fat multi-arch `noble-sqlite.npkg` from the canonical repository
/// root resolved via `CARGO_MANIFEST_DIR`.
pub fn build_sqlite_npkg() -> Result<BuiltSqliteNpkg, NpkgSqliteError> {
    let root = default_repo_root()?;
    build_sqlite_npkg_from_repo(&root)
}

/// Build and double-verify the fat multi-arch `noble-sqlite.npkg` from an explicit `repo_root`.
pub fn build_sqlite_npkg_from_repo(repo_root: &Path) -> Result<BuiltSqliteNpkg, NpkgSqliteError> {
    let parser_src = fs::read_to_string(repo_root.join(NSSA_PARSER_REL_PATH))
        .map_err(|e| NpkgSqliteError::Io(format!("read `{NSSA_PARSER_REL_PATH}`: {e}")))?;
    let pager_src = fs::read_to_string(repo_root.join(NSSA_PAGER_REL_PATH))
        .map_err(|e| NpkgSqliteError::Io(format!("read `{NSSA_PAGER_REL_PATH}`: {e}")))?;
    let wal_src = fs::read_to_string(repo_root.join(NSSA_WAL_REL_PATH))
        .map_err(|e| NpkgSqliteError::Io(format!("read `{NSSA_WAL_REL_PATH}`: {e}")))?;

    // 1. Compile all 3 pure `.nssa` SQLite engine modules to x86-64.
    let parser_x86 = compile_nssa_x86(&parser_src, SYM_SQL_PARSE_TO_VDBE, NSSA_PARSER_REL_PATH)?;
    let pager_x86 = compile_nssa_x86(&pager_src, SYM_SQL_PAGER_BTREE_EXEC, NSSA_PAGER_REL_PATH)?;
    let wal_x86 = compile_nssa_x86(&wal_src, SYM_SQL_WAL_ENGINE_EXEC, NSSA_WAL_REL_PATH)?;

    // 2. Emit all 4 triple-kernel-proved x86-64 / AVX-512 superopt leaves.
    let superopt_leaves = emit_all_sql_kernels()
        .map_err(|e| NpkgSqliteError::CompileNssa(format!("emit superopt SQL kernels: {e}")))?;
    let superopt_nssa_sources = [
        "kernels/sqlite/sql_filter_agg.nssa",
        "kernels/sqlite/sql_btree_search.nssa",
        "kernels/sqlite/sql_varint_decode.nssa",
        "kernels/sqlite/sql_wal_checksum.nssa",
    ];

    let mut x86_specs: Vec<X86SymbolSpec> = Vec::with_capacity(7);
    for (art, rel) in [
        (&parser_x86, NSSA_PARSER_REL_PATH),
        (&pager_x86, NSSA_PAGER_REL_PATH),
        (&wal_x86, NSSA_WAL_REL_PATH),
    ] {
        let stack_u32 = u32::try_from(art.static_stack_bound_bytes).map_err(|_| {
            NpkgSqliteError::PackNpkg(format!("stack bound overflow for `{}`", art.fn_name))
        })?;
        x86_specs.push(X86SymbolSpec {
            name: art.fn_name.clone(),
            bytes: art.text_bytes.clone(),
            stack_bound_bytes: stack_u32,
            nssa_source: Some(rel.to_string()),
            lean_proof: None,
            declared_tier: AUTHENTICATED_BYTES_TIER.to_string(),
        });
    }
    for (leaf, src_rel) in superopt_leaves.iter().zip(superopt_nssa_sources.iter()) {
        let stack_u32 = u32::try_from(leaf.static_stack_bound_bytes).map_err(|_| {
            NpkgSqliteError::PackNpkg(format!("stack bound overflow for `{}`", leaf.name))
        })?;
        x86_specs.push(X86SymbolSpec {
            name: leaf.name.clone(),
            bytes: leaf.text_bytes.clone(),
            stack_bound_bytes: stack_u32,
            nssa_source: Some((*src_rel).to_string()),
            lean_proof: Some(SUPEROPT_LEAVES_LEAN_PROOF.to_string()),
            declared_tier: "T1_NATIVE_BYTES".to_string(),
        });
    }

    // Concatenate all 7 x86-64 symbols with 16-byte `0xCC` (`int3`) alignment padding
    // so `noble-pack` span-coverage check reports `unverified_bytes == 0`.
    let mut x86_text: Vec<u8> = Vec::new();
    let mut x86_meta_syms: Vec<NpkgMetadataSymbol> = Vec::with_capacity(x86_specs.len());
    let mut x86_max_stack: u32 = 0;

    for spec in &x86_specs {
        let rem = x86_text.len() % X86_64_ALIGN_BYTES;
        if rem != 0 {
            let pad = X86_64_ALIGN_BYTES - rem;
            x86_text.resize(x86_text.len() + pad, X86_64_INT3_PAD);
        }
        let rel_off = u32::try_from(x86_text.len())
            .map_err(|_| NpkgSqliteError::PackNpkg("x86 symbol offset overflow".to_string()))?;
        let size_u32 = u32::try_from(spec.bytes.len())
            .map_err(|_| NpkgSqliteError::PackNpkg("x86 symbol size overflow".to_string()))?;
        let sym_blake3 = hex_encode(blake3::hash(&spec.bytes).as_bytes());
        x86_text.extend_from_slice(&spec.bytes);
        if spec.stack_bound_bytes > x86_max_stack {
            x86_max_stack = spec.stack_bound_bytes;
        }
        x86_meta_syms.push(NpkgMetadataSymbol {
            name: spec.name.clone(),
            vaddr: Some(ELF_TEXT_VADDR + u64::from(rel_off)),
            exec_offset: Some(rel_off),
            size_bytes: size_u32,
            stack_bound_bytes: spec.stack_bound_bytes,
            isa_required: IsaProfile::X86_64Avx512Vl.as_str().to_string(),
            artifact_blake3: Some(sym_blake3),
            nssa_source: spec.nssa_source.clone(),
            lean_proof: spec.lean_proof.clone(),
            lean_def: None,
            verification_tier: Some(spec.declared_tier.clone()),
            evidence_scope: Some("authenticated_bytes".to_string()),
            semantic_admission: Some(false),
        });
    }

    let x86_elf = build_wx_clean_elf64_dyn(ELF_MACHINE_X86_64, &x86_text)?;

    // 3. Lower all 3 pure `.nssa` engine modules to a single combined WebAssembly 1.0 module.
    let nssa_sources = [
        (SYM_SQL_PARSE_TO_VDBE, NSSA_PARSER_REL_PATH, parser_src.as_str()),
        (SYM_SQL_PAGER_BTREE_EXEC, NSSA_PAGER_REL_PATH, pager_src.as_str()),
        (SYM_SQL_WAL_ENGINE_EXEC, NSSA_WAL_REL_PATH, wal_src.as_str()),
    ];
    let (wasm_bytes, wasm_meta_syms) = build_combined_sqlite_wasm(&nssa_sources)?;

    // 4. Derive deterministic 4-layer BLAKE3 identities (spec_id, contract_id, abi_ids).
    let spec_id = blake3_domain_hex(
        "noble-spec/v1",
        &[
            SQLITE_NPKG_PACKAGE_NAME.as_bytes(),
            parser_x86.ssa_blake3.as_bytes(),
            pager_x86.ssa_blake3.as_bytes(),
            wal_x86.ssa_blake3.as_bytes(),
            superopt_leaves[0].text_blake3.as_bytes(),
            superopt_leaves[1].text_blake3.as_bytes(),
            superopt_leaves[2].text_blake3.as_bytes(),
            superopt_leaves[3].text_blake3.as_bytes(),
        ],
    );
    let contract_id = blake3_domain_hex(
        "noble-contract/v1",
        &[
            spec_id.as_bytes(),
            b"sqlite3-v3-page4096-arena524288-wal262144-vdbe1024",
        ],
    );
    let abi_id_x86 = blake3_domain_hex(
        "noble-abi/v1",
        &[
            contract_id.as_bytes(),
            IsaProfile::X86_64Avx512Vl.as_str().as_bytes(),
            b"sysv-amd64-storeworld-4arg",
            &x86_max_stack.to_le_bytes(),
        ],
    );
    let abi_id_wasm = blake3_domain_hex(
        "noble-abi/v1",
        &[
            contract_id.as_bytes(),
            IsaProfile::Wasm32.as_str().as_bytes(),
            b"wasm32-mvp-memory-16-32-pages",
        ],
    );

    let git_commit = detect_git_commit(repo_root);

    // 5. Pack real fat multi-arch `.npkg` container via `noble_pack::format::pack_fat_npkg`.
    let (npkg_bytes, verified) = pack_fat_npkg(FatPackInputs {
        package_name: SQLITE_NPKG_PACKAGE_NAME.to_string(),
        git_commit: git_commit.clone(),
        evidence_scope: Some("authenticated_bytes".to_string()),
        semantic_admission: Some(false),
        spec_id: spec_id.clone(),
        contract_id: contract_id.clone(),
        slices: vec![
            FatSliceInput {
                isa_profile: IsaProfile::X86_64Avx512Vl,
                spec_id: spec_id.clone(),
                contract_id: contract_id.clone(),
                abi_id: abi_id_x86,
                artifact_bytes: &x86_elf,
                stack_bound_bytes: x86_max_stack,
                verification_tier: Some(AUTHENTICATED_BYTES_TIER.to_string()),
                symbols: x86_meta_syms,
            },
            FatSliceInput {
                isa_profile: IsaProfile::Wasm32,
                spec_id: spec_id.clone(),
                contract_id: contract_id.clone(),
                abi_id: abi_id_wasm,
                artifact_bytes: &wasm_bytes,
                stack_bound_bytes: 0,
                verification_tier: Some("T2_PORTABLE_BYTECODE".to_string()),
                symbols: wasm_meta_syms,
            },
        ],
        recipe_provenance: None,
        witness_bytes: None,
        approval_bytes: None,
    })
    .map_err(|e| NpkgSqliteError::PackNpkg(format!("pack_fat_npkg failed: {e}")))?;

    // 6. Mandatory double fail-closed verification (`noble_pack` + `noble_verify_core`).
    let reparsed = parse_and_verify_npkg_integrity(&npkg_bytes).map_err(|e| {
        NpkgSqliteError::VerifyNpkg(format!("parse_and_verify_npkg_integrity failed: {e}"))
    })?;
    if reparsed != verified {
        return Err(NpkgSqliteError::VerifyNpkg(
            "reparsed VerifiedNpkg differed from pack_fat_npkg output".to_string(),
        ));
    }
    let structural = verify_npkg_structural_bytes(&npkg_bytes).map_err(|e| {
        NpkgSqliteError::VerifyNpkg(format!("verify_npkg_structural_bytes failed: {e}"))
    })?;
    if !structural.is_fat_multi_isa() || structural.fat_slices().len() != 2 {
        return Err(NpkgSqliteError::VerifyNpkg(format!(
            "unexpected fat slice count in structural view: {}",
            structural.fat_slices().len()
        )));
    }

    let mut slice_records = Vec::with_capacity(reparsed.isa_slices().len());
    for sl in reparsed.isa_slices() {
        slice_records.push(SqliteNpkgSliceRecord {
            isa_profile: sl.isa_profile().as_str().to_string(),
            target_arch: sl.target_arch().as_str().to_string(),
            abi_id: hex_encode(sl.abi_id()),
            artifact_blake3: hex_encode(sl.artifact_blake3()),
            exec_blake3: hex_encode(sl.exec_blake3()),
            exec_offset: sl.exec_offset(),
            size_bytes: sl.size_bytes(),
            payload_offset: sl.payload_offset(),
            payload_size_bytes: sl.payload_size_bytes(),
            stack_bound_bytes: sl.stack_bound_bytes(),
            declared_verification_tier: sl.declared_verification_tier().to_string(),
            unverified_exec_bytes: sl.span_coverage().map(|c| c.unverified_bytes()),
            symbol_count: sl.symbols().len(),
        });
    }

    let mut symbol_records = Vec::with_capacity(reparsed.symbols().len());
    for (entry, meta) in reparsed
        .symbols()
        .iter()
        .zip(reparsed.metadata().symbols.iter())
    {
        symbol_records.push(SqliteNpkgSymbolRecord {
            name: entry.name.clone(),
            isa: entry.isa.clone(),
            exec_offset: entry.offset,
            size_bytes: entry.size,
            stack_bound_bytes: entry.stack_bound,
            text_blake3: entry.text_blake3.clone(),
            nssa_source: meta.nssa_source.clone(),
            lean_proof: meta.lean_proof.clone(),
            declared_verification_tier: meta
                .verification_tier
                .clone()
                .unwrap_or_else(|| AUTHENTICATED_BYTES_TIER.to_string()),
        });
    }

    let manifest = SqliteNpkgManifest {
        schema: "noble-sqlite-npkg-manifest/v1".to_string(),
        package_name: reparsed.metadata().package_name.clone(),
        git_commit,
        total_npkg_bytes: npkg_bytes.len(),
        npkg_blake3: hex_encode(blake3::hash(&npkg_bytes).as_bytes()),
        header_blake3: hex_encode(&reparsed.header().header_blake3),
        spec_id,
        contract_id,
        evidence_depth: reparsed.evidence_depth().to_string(),
        declared_verification_tier: reparsed.declared_verification_tier().to_string(),
        admitted: false,
        independent_kernel_verified: false,
        slices: slice_records,
        symbols: symbol_records,
    };

    Ok(BuiltSqliteNpkg {
        npkg_bytes,
        manifest,
    })
}

/// Build, double-verify, and write `noble-sqlite.npkg` to `out_path`.
pub fn pack_sqlite_npkg_to_file(out_path: &Path) -> Result<BuiltSqliteNpkg, NpkgSqliteError> {
    let built = build_sqlite_npkg()?;
    if let Some(parent) = out_path.parent() {
        if !parent.as_os_str().is_empty() {
            fs::create_dir_all(parent).map_err(|e| {
                NpkgSqliteError::Io(format!(
                    "failed to create output dir `{}`: {e}",
                    parent.display()
                ))
            })?;
        }
    }
    fs::write(out_path, &built.npkg_bytes).map_err(|e| {
        NpkgSqliteError::Io(format!(
            "failed to write `.npkg` to `{}`: {e}",
            out_path.display()
        ))
    })?;
    Ok(built)
}
