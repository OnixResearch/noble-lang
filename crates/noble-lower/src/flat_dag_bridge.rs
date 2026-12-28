#![forbid(unsafe_code)]
//! Direct Store-Native `NFD1` Lowering Bridge (`noble-lower::flat_dag_bridge`).
//!
//! Compiles cryptographically verified, structurally hash-consed `NFD1` flat binary SSA DAGs
//! ([`FlatDagArena`]) directly into native x86-64 (canonical stack-slot and register-allocated),
//! AArch64 (`ARMv8-A` AAPCS64), RISC-V 64 (`RV64IM` LP64), and WebAssembly 1.0 (`wasm32`)
//! machine code — and supplies direct [`StoreWorldSsaProgram`] lifting to
//! [`crate::multi_target_npkg`] for all 5 targets including clocked Verilog `rtl` — **without
//! ever emitting or re-parsing `.nssa` source text**.
//!
//! **Strict TCB Boundary (`AGENTS.md §3`):**
//! - `noble-lower` is strictly **untrusted**: this module emits zero Lean source, zero proof
//!   tactics, and zero trust claims.
//! - `NFD1` is strictly an IR/store DAG encoding, NOT an executable container format (executable
//!   containers remain `.npkg` v3 only).
//! - Every entry point decodes fail-closed via [`FlatDagArena::decode_nfd1`] FIRST, lifts the
//!   alpha-canonical [`ReconstructedStoreWorldProg`], validates definite-assignment and canonical
//!   `ssa_blake3` parity through [`StoreWorldSsaProgram`], and only then lowers to target bytes.

use noble_ssa::nssa_call_ir::{
    Blake3Hex, BuiltinCalleeKind, CalleeOrigin, CalleeRecord, CalleeRegistry, LoadWidth,
    ResolvedCallee, ScalarBinOp,
};
use noble_ssa::nssa_store_world_ir::{
    MemRegionClass, StoreWidth, StoreWorldEntryPre, StoreWorldProgramParts, StoreWorldSsaProgram,
    StoreWorldStmt, SwLinkInputTable, WritableTableExtent,
};
use noble_verify_ext::flat_ssa_dag::{
    DagDigest, FlatDagArena, FlatDagError, ReconstructedStoreWorldProg,
};
use noble_verify_ext::noble_ssa_ast::ast as ast_types;

use crate::aarch64_lower::lower_nssa_to_aarch64;
use crate::shared_ra::kits::riscv64::compile_store_world_to_riscv64;
use crate::shared_ra::regalloc::RegAllocPolicy;
use crate::store_world_emit::compile_parsed_store_world_with_link_inputs;
use crate::store_world_regalloc::compile_store_world_regalloc;
use crate::wasm_emit::{
    lower_store_world_to_wasm, validate_wasm_module_bytes, WasmEmitOptions, WasmImportPolicy,
};

/// Target architecture tag for canonical stack-slot x86-64 lowering.
pub const TARGET_ARCH_X86_64_CANONICAL: &str = "x86_64-canonical";

/// Target architecture tag for register-allocated leaf x86-64 lowering.
pub const TARGET_ARCH_X86_64_REGALLOC: &str = "x86_64-regalloc";

/// Target architecture tag for AArch64 (`ARMv8-A` AAPCS64) lowering.
pub const TARGET_ARCH_AARCH64: &str = "aarch64";

/// Target architecture tag for RISC-V 64 (`RV64IM` LP64) lowering.
pub const TARGET_ARCH_RISCV64: &str = "riscv64";

/// Target architecture tag for WebAssembly 1.0 (`wasm32`) lowering (`T2_PORTABLE_BYTECODE`).
pub const TARGET_ARCH_WASM32: &str = "wasm32";

/// Canonical alpha-erased export symbol name used when lowering a name-free `NFD1` DAG.
pub const DEFAULT_NFD1_EXPORT_NAME: &str = "nfd1_entry";

/// Fail-closed error code returned when a caller-supplied NFD1 export symbol name fails strict
/// identifier validation (`1..=128` ASCII bytes matching `[A-Za-z_][A-Za-z0-9_]*`, no trimming).
pub const E_FLAT_DAG_INVALID_EXPORT_NAME: &str = "E_FLAT_DAG_INVALID_EXPORT_NAME";

/// Maximum permitted byte length for an NFD1 export symbol name (matches
/// `WASM_T2_MAX_EXPORT_IDENT_LEN = 128`).
const MAX_FLAT_DAG_EXPORT_NAME_LEN: usize = 128;

/// Default self-contained WebAssembly linear memory minimum pages (64 KiB).
const DEFAULT_WASM_MIN_PAGES: u32 = 1;

/// Default self-contained WebAssembly linear memory maximum pages (1 MiB).
const DEFAULT_WASM_MAX_PAGES: u32 = 16;

/// Untrusted machine-code artifact compiled directly from an `NFD1` flat binary SSA DAG.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlatDagCompiledArtifact {
    pub root_digest: DagDigest,
    pub canonical_ssa_blake3: String,
    pub target_arch: &'static str,
    pub machine_code: Vec<u8>,
    pub code_blake3: String,
    pub frame_bytes: usize,
    pub max_stack_bytes: usize,
}

/// Decoded, cryptographically verified `NFD1` flat binary SSA DAG lifted directly into a
/// validated [`StoreWorldSsaProgram`] without emitting or re-parsing `.nssa` source text.
#[derive(Clone, Debug)]
pub struct DecodedFlatStoreWorld {
    pub root_digest: DagDigest,
    pub canonical_ssa_blake3: String,
    pub program: StoreWorldSsaProgram,
}

fn validate_export_name(export_name: &str) -> Result<&str, String> {
    let bytes = export_name.as_bytes();
    if bytes.is_empty() || bytes.len() > MAX_FLAT_DAG_EXPORT_NAME_LEN {
        return Err(format!(
            "{E_FLAT_DAG_INVALID_EXPORT_NAME}: export_name byte length {} outside 1..={MAX_FLAT_DAG_EXPORT_NAME_LEN}",
            bytes.len()
        ));
    }
    let first = bytes[0];
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return Err(format!(
            "{E_FLAT_DAG_INVALID_EXPORT_NAME}: export_name must start with ASCII [A-Za-z_] (no leading whitespace or digits)"
        ));
    }
    if bytes
        .iter()
        .skip(1)
        .any(|&b| !(b.is_ascii_alphanumeric() || b == b'_'))
    {
        return Err(format!(
            "{E_FLAT_DAG_INVALID_EXPORT_NAME}: export_name must contain only ASCII [A-Za-z0-9_] bytes"
        ));
    }
    Ok(export_name)
}

fn format_flat_dag_err(err: FlatDagError) -> String {
    format!("{}: {}", err.code, err.message)
}

const fn convert_binop(op: ast_types::ScalarBinOp) -> ScalarBinOp {
    match op {
        ast_types::ScalarBinOp::Add => ScalarBinOp::Add,
        ast_types::ScalarBinOp::Sub => ScalarBinOp::Sub,
        ast_types::ScalarBinOp::Mul => ScalarBinOp::Mul,
        ast_types::ScalarBinOp::Band => ScalarBinOp::Band,
        ast_types::ScalarBinOp::Bor => ScalarBinOp::Bor,
        ast_types::ScalarBinOp::Bxor => ScalarBinOp::Bxor,
        ast_types::ScalarBinOp::Shl => ScalarBinOp::Shl,
        ast_types::ScalarBinOp::Shr => ScalarBinOp::Shr,
        ast_types::ScalarBinOp::Eq => ScalarBinOp::Eq,
        ast_types::ScalarBinOp::Ne => ScalarBinOp::Ne,
        ast_types::ScalarBinOp::Ult => ScalarBinOp::Ult,
        ast_types::ScalarBinOp::Ule => ScalarBinOp::Ule,
        ast_types::ScalarBinOp::Slt => ScalarBinOp::Slt,
        ast_types::ScalarBinOp::Sle => ScalarBinOp::Sle,
    }
}

const fn convert_load_width(width: ast_types::LoadWidth) -> LoadWidth {
    match width {
        ast_types::LoadWidth::U8 => LoadWidth::U8,
        ast_types::LoadWidth::U16 => LoadWidth::U16,
        ast_types::LoadWidth::U32 => LoadWidth::U32,
        ast_types::LoadWidth::U64 => LoadWidth::U64,
    }
}

const fn convert_store_width(width: ast_types::StoreWidth) -> StoreWidth {
    match width {
        ast_types::StoreWidth::U8 => StoreWidth::U8,
        ast_types::StoreWidth::U16 => StoreWidth::U16,
        ast_types::StoreWidth::U32 => StoreWidth::U32,
        ast_types::StoreWidth::U64 => StoreWidth::U64,
    }
}

const fn convert_mem_region_class(rc: ast_types::MemRegionClass) -> MemRegionClass {
    match rc {
        ast_types::MemRegionClass::Ram => MemRegionClass::Ram,
        ast_types::MemRegionClass::MmioVolatile => MemRegionClass::MmioVolatile,
    }
}

const fn convert_builtin_kind(kind: ast_types::BuiltinCalleeKind) -> BuiltinCalleeKind {
    match kind {
        ast_types::BuiltinCalleeKind::Fnv1aHashU8 => BuiltinCalleeKind::Fnv1aHashU8,
        ast_types::BuiltinCalleeKind::BytesEqAvx512 => BuiltinCalleeKind::BytesEqAvx512,
        ast_types::BuiltinCalleeKind::Rfc1071CksumU8 => BuiltinCalleeKind::Rfc1071CksumU8,
        ast_types::BuiltinCalleeKind::RespIndexLfAvx512 => BuiltinCalleeKind::RespIndexLfAvx512,
        ast_types::BuiltinCalleeKind::K1BaseScalar => BuiltinCalleeKind::K1BaseScalar,
        ast_types::BuiltinCalleeKind::K1FastBitmask => BuiltinCalleeKind::K1FastBitmask,
        ast_types::BuiltinCalleeKind::K1Avx2Lut => BuiltinCalleeKind::K1Avx2Lut,
    }
}

fn convert_blake3_hex(hex: &ast_types::Blake3Hex) -> Result<Blake3Hex, String> {
    Blake3Hex::parse(hex.as_str()).map_err(|e| {
        format!(
            "E_FLAT_DAG_BRIDGE_HEX: invalid BLAKE3 hex `{}`: {e}",
            hex.as_str()
        )
    })
}

fn convert_entry_pre(ep: &ast_types::StoreWorldEntryPre) -> StoreWorldEntryPre {
    let ast_types::StoreWorldEntryPre {
        readable_const,
        writable_const,
        readable_slices,
        writable_tables,
        arg_bounds,
        has_world_token,
    } = ep;
    let tables = writable_tables
        .iter()
        .map(|t| {
            let ast_types::WritableTableExtent {
                ptr_arg,
                cap_arg,
                elem_stride,
                max_cap,
            } = *t;
            WritableTableExtent {
                ptr_arg,
                cap_arg,
                elem_stride,
                max_cap,
            }
        })
        .collect();
    StoreWorldEntryPre {
        readable_const: readable_const.clone(),
        writable_const: writable_const.clone(),
        readable_slices: readable_slices.clone(),
        writable_tables: tables,
        arg_bounds: arg_bounds.clone(),
        has_world_token: *has_world_token,
    }
}

fn resolve_builtin_callee(
    callee: &ast_types::ResolvedBuiltinCallee,
    reg: &CalleeRegistry,
) -> Result<ResolvedCallee, String> {
    let ast_types::ResolvedBuiltinCallee {
        callee_idx,
        arity,
        static_stack_bytes,
        builtin_kind,
        canonical_name: _,
        ssa_blake3,
        raw_text_blake3,
    } = callee;
    let expected_kind = convert_builtin_kind(*builtin_kind);
    let rec: &CalleeRecord = reg
        .all()
        .iter()
        .find(|r| r.raw_text_blake3 == raw_text_blake3.as_str())
        .ok_or_else(|| {
            format!(
                "E_FLAT_DAG_UNKNOWN_BUILTIN: builtin raw_text_blake3 `{}` not found in registry",
                raw_text_blake3.as_str()
            )
        })?;
    CalleeRegistry::verify_record_integrity(rec).map_err(|e| e.to_string())?;
    let CalleeOrigin::Builtin { kind } = rec.origin else {
        return Err(format!(
            "E_FLAT_DAG_UNKNOWN_BUILTIN: registry entry `{}` is not a builtin kernel",
            rec.canonical_name
        ));
    };
    if kind != expected_kind
        || rec.arity != *arity
        || rec.static_stack_bytes != *static_stack_bytes
        || rec.ssa_blake3 != ssa_blake3.as_str()
    {
        return Err(format!(
            "E_FLAT_DAG_BUILTIN_MISMATCH: reconstructed builtin `{}` disagrees with registry",
            rec.canonical_name
        ));
    }
    Ok(ResolvedCallee {
        callee_idx: *callee_idx,
        origin: rec.origin.clone(),
        depth: rec.depth,
        canonical_name: rec.canonical_name.clone(),
        ssa_blake3: rec.ssa_blake3.clone(),
        raw_text_blake3: rec.raw_text_blake3.clone(),
        text_blake3: rec.text_blake3.clone(),
        lean_contract_ident: rec.lean_contract_ident.clone(),
        arity: rec.arity,
        static_stack_bytes: rec.static_stack_bytes,
        text_bytes: rec.text_bytes.clone(),
        body_subranges: rec.body_subranges.clone(),
        contract_blake3: None,
        contract_max_stack_bytes: None,
        isa_required: rec.isa_required,
    })
}

enum MemAccessOp {
    Load(ast_types::LoadWidth),
    LoadBe(ast_types::LoadWidth),
    Store(ast_types::StoreWidth),
    StoreBe(ast_types::StoreWidth),
}

fn build_mem_stmt(
    op: MemAccessOp,
    rc: ast_types::MemRegionClass,
    [a, b, c]: [usize; 3],
) -> StoreWorldStmt {
    let rc = convert_mem_region_class(rc);
    match op {
        MemAccessOp::Load(width) => StoreWorldStmt::Load {
            rc,
            width: convert_load_width(width),
            dst: a,
            base: b,
            idx: c,
        },
        MemAccessOp::LoadBe(width) => StoreWorldStmt::LoadBE {
            rc,
            width: convert_load_width(width),
            dst: a,
            base: b,
            idx: c,
        },
        MemAccessOp::Store(width) => StoreWorldStmt::Store {
            rc,
            width: convert_store_width(width),
            base: a,
            idx: b,
            val: c,
        },
        MemAccessOp::StoreBe(width) => StoreWorldStmt::StoreBE {
            rc,
            width: convert_store_width(width),
            base: a,
            idx: b,
            val: c,
        },
    }
}

fn build_call_stmt(
    is_sw: bool,
    dst: usize,
    callee_idx: usize,
    callee_hash: &ast_types::Blake3Hex,
    args: &[usize],
) -> Result<StoreWorldStmt, String> {
    let callee_hash = convert_blake3_hex(callee_hash)?;
    let args = args.to_vec();
    Ok(if is_sw {
        StoreWorldStmt::CallSW {
            dst,
            callee_idx,
            callee_hash,
            args,
        }
    } else {
        StoreWorldStmt::Call {
            dst,
            callee_idx,
            callee_hash,
            args,
        }
    })
}

fn pop_converted_stmt(
    values: &mut Vec<StoreWorldStmt>,
    ctx: &str,
) -> Result<StoreWorldStmt, String> {
    values.pop().ok_or_else(|| {
        format!("E_FLAT_DAG_BRIDGE_INTERNAL: missing converted statement operand for {ctx}")
    })
}

fn convert_stmt_iterative(root: &ast_types::StoreWorldStmt) -> Result<StoreWorldStmt, String> {
    enum ConvertFrame<'a> {
        Visit(&'a ast_types::StoreWorldStmt),
        BuildIfNz(usize),
        BuildForLoop(usize, usize),
        BuildPair,
    }

    let mut stack: Vec<ConvertFrame<'_>> = vec![ConvertFrame::Visit(root)];
    let mut values: Vec<StoreWorldStmt> = Vec::new();

    while let Some(frame) = stack.pop() {
        match frame {
            ConvertFrame::Visit(stmt) => match stmt {
                ast_types::StoreWorldStmt::Nop => values.push(StoreWorldStmt::Nop),
                ast_types::StoreWorldStmt::SetConst { dst, imm } => {
                    values.push(StoreWorldStmt::SetConst {
                        dst: *dst,
                        imm: *imm,
                    });
                }
                ast_types::StoreWorldStmt::Copy { dst, src } => {
                    values.push(StoreWorldStmt::Copy {
                        dst: *dst,
                        src: *src,
                    });
                }
                ast_types::StoreWorldStmt::BinOp { op, dst, lhs, rhs } => {
                    values.push(StoreWorldStmt::BinOp {
                        op: convert_binop(*op),
                        dst: *dst,
                        lhs: *lhs,
                        rhs: *rhs,
                    });
                }
                ast_types::StoreWorldStmt::Load {
                    rc,
                    width,
                    dst,
                    base,
                    idx,
                } => values.push(build_mem_stmt(
                    MemAccessOp::Load(*width),
                    *rc,
                    [*dst, *base, *idx],
                )),
                ast_types::StoreWorldStmt::LoadBE {
                    rc,
                    width,
                    dst,
                    base,
                    idx,
                } => values.push(build_mem_stmt(
                    MemAccessOp::LoadBe(*width),
                    *rc,
                    [*dst, *base, *idx],
                )),
                ast_types::StoreWorldStmt::Store {
                    rc,
                    width,
                    base,
                    idx,
                    val,
                } => values.push(build_mem_stmt(
                    MemAccessOp::Store(*width),
                    *rc,
                    [*base, *idx, *val],
                )),
                ast_types::StoreWorldStmt::StoreBE {
                    rc,
                    width,
                    base,
                    idx,
                    val,
                } => values.push(build_mem_stmt(
                    MemAccessOp::StoreBe(*width),
                    *rc,
                    [*base, *idx, *val],
                )),
                ast_types::StoreWorldStmt::Call {
                    dst,
                    callee_idx,
                    callee_hash,
                    args,
                } => values.push(build_call_stmt(
                    false,
                    *dst,
                    *callee_idx,
                    callee_hash,
                    args,
                )?),
                ast_types::StoreWorldStmt::CallSW {
                    dst,
                    callee_idx,
                    callee_hash,
                    args,
                } => values.push(build_call_stmt(true, *dst, *callee_idx, callee_hash, args)?),
                ast_types::StoreWorldStmt::IfNz {
                    cond,
                    then_body,
                    else_body,
                } => {
                    stack.push(ConvertFrame::BuildIfNz(*cond));
                    stack.push(ConvertFrame::Visit(else_body));
                    stack.push(ConvertFrame::Visit(then_body));
                }
                ast_types::StoreWorldStmt::ForLoop {
                    count_slot,
                    iter_slot,
                    body,
                } => {
                    stack.push(ConvertFrame::BuildForLoop(*count_slot, *iter_slot));
                    stack.push(ConvertFrame::Visit(body));
                }
                ast_types::StoreWorldStmt::BreakIf { cond_slot } => {
                    values.push(StoreWorldStmt::BreakIf {
                        cond_slot: *cond_slot,
                    });
                }
                ast_types::StoreWorldStmt::Pair(first, second) => {
                    stack.push(ConvertFrame::BuildPair);
                    stack.push(ConvertFrame::Visit(second));
                    stack.push(ConvertFrame::Visit(first));
                }
            },
            ConvertFrame::BuildIfNz(cond) => {
                let else_body = pop_converted_stmt(&mut values, "IfNz else")?;
                let then_body = pop_converted_stmt(&mut values, "IfNz then")?;
                values.push(StoreWorldStmt::IfNz {
                    cond,
                    then_body: Box::new(then_body),
                    else_body: Box::new(else_body),
                });
            }
            ConvertFrame::BuildForLoop(count_slot, iter_slot) => {
                let body = pop_converted_stmt(&mut values, "ForLoop body")?;
                values.push(StoreWorldStmt::ForLoop {
                    count_slot,
                    iter_slot,
                    body: Box::new(body),
                });
            }
            ConvertFrame::BuildPair => {
                let second = pop_converted_stmt(&mut values, "Pair second")?;
                let first = pop_converted_stmt(&mut values, "Pair first")?;
                values.push(StoreWorldStmt::Pair(Box::new(first), Box::new(second)));
            }
        }
    }

    let [root]: [StoreWorldStmt; 1] = values.try_into().map_err(|v: Vec<StoreWorldStmt>| {
        format!(
            "E_FLAT_DAG_BRIDGE_INTERNAL: expected 1 root statement after conversion, got {}",
            v.len()
        )
    })?;
    Ok(root)
}

fn lift_reconstructed_to_ssa_program(
    reconstructed: &ReconstructedStoreWorldProg,
    canonical_ssa_blake3: &str,
    export_name: &str,
) -> Result<StoreWorldSsaProgram, String> {
    let valid_export_name = validate_export_name(export_name)?;

    let ReconstructedStoreWorldProg {
        arity,
        num_slots,
        frame_bytes,
        ret_slot,
        body,
        entry_pre,
        callees,
        sw_callees,
        sw_imports,
    } = reconstructed;

    if !sw_callees.is_empty() || !sw_imports.is_empty() {
        return Err(format!(
            "E_FLAT_DAG_UNRESOLVED_SW_CALLEE: standalone NFD1 lowering requires zero external sw_callees/sw_imports (got {} sw_callees, {} sw_imports)",
            sw_callees.len(),
            sw_imports.len()
        ));
    }

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut resolved_callees = Vec::with_capacity(callees.len());
    for c in callees {
        resolved_callees.push(resolve_builtin_callee(c, &reg)?);
    }

    let converted_body = convert_stmt_iterative(body)?;
    let converted_entry_pre = convert_entry_pre(entry_pre);
    let ssa_hex = Blake3Hex::parse(canonical_ssa_blake3).map_err(|e| {
        format!("E_FLAT_DAG_BRIDGE_HEX: invalid canonical_ssa_blake3 `{canonical_ssa_blake3}`: {e}")
    })?;

    let program = StoreWorldSsaProgram::from_validated_parts(StoreWorldProgramParts {
        fn_name: valid_export_name.to_string(),
        arity: *arity,
        num_slots: *num_slots,
        frame_bytes: *frame_bytes,
        body: converted_body,
        ret_slot: *ret_slot,
        entry_pre: converted_entry_pre,
        callees: resolved_callees,
        sw_callees: Vec::new(),
        sw_imports: Vec::new(),
        ssa_blake3: ssa_hex,
    })
    .map_err(|e| format!("E_FLAT_DAG_PROGRAM_INVALID: {e}"))?;

    if program.ssa_blake3() != canonical_ssa_blake3 {
        return Err(format!(
            "E_FLAT_DAG_SSA_HASH_MISMATCH: lifted StoreWorldSsaProgram ssa_blake3 ({}) != reconstructed ({})",
            program.ssa_blake3(),
            canonical_ssa_blake3
        ));
    }

    Ok(program)
}

/// Decode an `NFD1` binary flat SSA DAG fail-closed via [`FlatDagArena::decode_nfd1`] and lift
/// it directly into a validated [`StoreWorldSsaProgram`] without emitting or re-parsing `.nssa`
/// source text.
pub fn decode_and_lift_nfd1_program(
    nfd1_bytes: &[u8],
    export_name: &str,
) -> Result<DecodedFlatStoreWorld, String> {
    let valid_export_name = validate_export_name(export_name)?;
    let arena = FlatDagArena::decode_nfd1(nfd1_bytes).map_err(format_flat_dag_err)?;
    let root_digest = arena.root_digest();
    let reconstructed = arena.to_store_world_prog().map_err(format_flat_dag_err)?;
    let canonical_ssa_blake3 = reconstructed
        .canonical_ssa_blake3()
        .map_err(format_flat_dag_err)?
        .as_str()
        .to_string();
    let program = lift_reconstructed_to_ssa_program(
        &reconstructed,
        &canonical_ssa_blake3,
        valid_export_name,
    )?;
    Ok(DecodedFlatStoreWorld {
        root_digest,
        canonical_ssa_blake3,
        program,
    })
}

/// Decode an `NFD1` binary flat SSA DAG fail-closed and compile directly to canonical
/// stack-slot x86-64 machine code without ever touching `.nssa` source text.
pub fn compile_x86_canonical_from_nfd1(
    nfd1_bytes: &[u8],
) -> Result<FlatDagCompiledArtifact, String> {
    let decoded = decode_and_lift_nfd1_program(nfd1_bytes, DEFAULT_NFD1_EXPORT_NAME)?;
    let empty_links = SwLinkInputTable::new();
    let art = compile_parsed_store_world_with_link_inputs(&decoded.program, None, &empty_links)
        .map_err(|e| e.to_string())?;
    Ok(FlatDagCompiledArtifact {
        root_digest: decoded.root_digest,
        canonical_ssa_blake3: decoded.canonical_ssa_blake3,
        target_arch: TARGET_ARCH_X86_64_CANONICAL,
        machine_code: art.linked_text_bytes,
        code_blake3: art.raw_linked_text_blake3,
        frame_bytes: art.frame_bytes,
        max_stack_bytes: art.static_stack_bound_bytes,
    })
}

/// Decode an `NFD1` binary flat SSA DAG fail-closed and compile directly to register-allocated
/// leaf x86-64 machine code without ever touching `.nssa` source text.
pub fn compile_x86_regalloc_from_nfd1(
    nfd1_bytes: &[u8],
) -> Result<FlatDagCompiledArtifact, String> {
    let decoded = decode_and_lift_nfd1_program(nfd1_bytes, DEFAULT_NFD1_EXPORT_NAME)?;
    let art = compile_store_world_regalloc(&decoded.program).map_err(|e| e.to_string())?;
    Ok(FlatDagCompiledArtifact {
        root_digest: decoded.root_digest,
        canonical_ssa_blake3: decoded.canonical_ssa_blake3,
        target_arch: TARGET_ARCH_X86_64_REGALLOC,
        machine_code: art.text_bytes,
        code_blake3: art.raw_text_blake3,
        frame_bytes: art.frame_bytes,
        max_stack_bytes: art.static_stack_bound_bytes,
    })
}

/// Decode an `NFD1` binary flat SSA DAG fail-closed and compile directly to AArch64 (`ARMv8-A`
/// AAPCS64) machine code via [`lower_nssa_to_aarch64`] without ever touching `.nssa` source text.
pub fn compile_aarch64_from_nfd1(nfd1_bytes: &[u8]) -> Result<FlatDagCompiledArtifact, String> {
    let decoded = decode_and_lift_nfd1_program(nfd1_bytes, DEFAULT_NFD1_EXPORT_NAME)?;
    let kernel = lower_nssa_to_aarch64(&decoded.program).map_err(|e| e.to_string())?;
    let stack_bytes = usize::try_from(kernel.static_stack_bound_bytes).map_err(|_| {
        "E_FLAT_DAG_AARCH64_STACK_OVERFLOW: static_stack_bound_bytes overflows usize".to_string()
    })?;
    Ok(FlatDagCompiledArtifact {
        root_digest: decoded.root_digest,
        canonical_ssa_blake3: decoded.canonical_ssa_blake3,
        target_arch: TARGET_ARCH_AARCH64,
        machine_code: kernel.bytes,
        code_blake3: kernel.blake3_hex.as_str().to_string(),
        frame_bytes: stack_bytes,
        max_stack_bytes: stack_bytes,
    })
}

/// Decode an `NFD1` binary flat SSA DAG fail-closed and compile directly to RISC-V 64 (`RV64IM`
/// LP64) machine code via [`compile_store_world_to_riscv64`] using an explicit
/// [`RegAllocPolicy`], without ever touching `.nssa` source text.
pub fn compile_riscv64_from_nfd1_with_policy(
    nfd1_bytes: &[u8],
    policy: RegAllocPolicy,
) -> Result<FlatDagCompiledArtifact, String> {
    let decoded = decode_and_lift_nfd1_program(nfd1_bytes, DEFAULT_NFD1_EXPORT_NAME)?;
    let rv64 =
        compile_store_world_to_riscv64(&decoded.program, policy).map_err(|e| e.to_string())?;
    let code_blake3 = blake3::hash(&rv64.lowered.text_bytes).to_hex().to_string();
    Ok(FlatDagCompiledArtifact {
        root_digest: decoded.root_digest,
        canonical_ssa_blake3: decoded.canonical_ssa_blake3,
        target_arch: TARGET_ARCH_RISCV64,
        machine_code: rv64.lowered.text_bytes,
        code_blake3,
        frame_bytes: rv64.lowered.frame_bytes,
        max_stack_bytes: rv64.lowered.peak_stack_bytes,
    })
}

/// Decode an `NFD1` binary flat SSA DAG fail-closed and compile directly to RISC-V 64 (`RV64IM`
/// LP64) machine code (`RegAllocPolicy::CanonicalLinkedPcc`) without ever touching `.nssa`
/// source text.
pub fn compile_riscv64_from_nfd1(nfd1_bytes: &[u8]) -> Result<FlatDagCompiledArtifact, String> {
    compile_riscv64_from_nfd1_with_policy(nfd1_bytes, RegAllocPolicy::CanonicalLinkedPcc)
}

/// Decode an `NFD1` binary flat SSA DAG fail-closed and compile directly to a validated
/// WebAssembly 1.0 (`wasm32`) module binary using a specified export symbol name.
pub fn compile_wasm32_from_nfd1_with_export(
    nfd1_bytes: &[u8],
    export_name: &str,
) -> Result<FlatDagCompiledArtifact, String> {
    let decoded = decode_and_lift_nfd1_program(nfd1_bytes, export_name)?;
    let opts =
        WasmEmitOptions::defined_memory(DEFAULT_WASM_MIN_PAGES, Some(DEFAULT_WASM_MAX_PAGES))
            .map_err(|e| e.to_string())?;
    let wasm_art = lower_store_world_to_wasm(&decoded.program, &opts).map_err(|e| e.to_string())?;
    let _validated =
        validate_wasm_module_bytes(&wasm_art.wasm_bytes, &WasmImportPolicy::deny_all())
            .map_err(|e| e.to_string())?;
    Ok(FlatDagCompiledArtifact {
        root_digest: decoded.root_digest,
        canonical_ssa_blake3: decoded.canonical_ssa_blake3,
        target_arch: TARGET_ARCH_WASM32,
        machine_code: wasm_art.wasm_bytes,
        code_blake3: wasm_art.metadata.wasm_raw_blake3,
        frame_bytes: 0,
        max_stack_bytes: 0,
    })
}

/// Decode an `NFD1` binary flat SSA DAG fail-closed and compile directly to a validated
/// WebAssembly 1.0 (`wasm32`) module binary (`T2_PORTABLE_BYTECODE`) without ever touching
/// `.nssa` source text.
pub fn compile_wasm32_from_nfd1(nfd1_bytes: &[u8]) -> Result<FlatDagCompiledArtifact, String> {
    compile_wasm32_from_nfd1_with_export(nfd1_bytes, DEFAULT_NFD1_EXPORT_NAME)
}
