#![forbid(unsafe_code)]
//! `.npkg` v3 Container Producer & Verus-Backed Structural Integrity Checker (`r[NPKGV3-PACK-01]`).
//!
//! Emits canonical `.npkg` v3 (`magic == b"NPKG\x03\x00\x00\x00"`, `version == 3`, 576 B header)
//! with mandatory 1-to-1 `(isa_slice, exported_symbol) -> NLD1` embedded proof tables (`NPTB`),
//! refusing to pack any symbol missing a non-empty `NLD1` proof delta or `target_root`
//! (`E_NPKG_V3_MISSING_EMBEDDED_NLD1`). Supports `x86_64`, `aarch64`, and `riscv64` slices.

use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use noble_pcc_core::elf64_loader::{
    parse_elf64_header_for_isa, read_u32_le, read_u64_le, validate_isa_code_slice, TargetIsa,
    ELF_MAGIC,
};
use noble_pcc_core::nld1_nfat_core::{
    parse_nld1_header_envelope, MAX_NLD1_WIRE_BYTES, NLD1_HEADER_BYTES, NLD1_HEADER_PREFIX_BYTES,
};
use noble_pcc_core::npkg_header_core::{
    parse_npkg_v3_proof_table_header, validate_npkg_v3_proof_bijection,
    validate_npkg_v3_proof_table_zero_gaps, validate_npkg_v3_section_layout, NpkgV3ProofEntryGeom,
    NPKG_FLAG_HAS_PROOF_TABLE, NPKG_MAGIC_V3, NPKG_MAX_V3_PROOF_ENTRIES, NPKG_PROOF_ALIGN_8,
    NPKG_PROOF_ENTRY_BYTES, NPKG_PROOF_TABLE_HEADER_BYTES, NPKG_PROOF_TABLE_MAGIC,
    NPKG_V3_DEPTH_SPEC_VERIFIED, NPKG_V3_HEADER_SIZE, NPKG_VERSION_V3,
};
use noble_verify_core::binary_delta_export::{
    decode_binary_delta_export_with_limit, BinaryDeltaExport, DeltaDeclDetail, DeltaExpr,
};

use crate::elf::ElfKind;
use crate::format::{
    FLAG_ELF_DYN, FLAG_ELF_EXEC, FLAG_FAT_MULTI_ISA, FLAG_HAS_APPROVAL, FLAG_HAS_EXEC_TEXT,
    FLAG_HAS_WITNESS, NPKG_HEADER_HASH_COVERED, NPKG_HEADER_SIZE, NPKG_PAGE_SIZE,
    NPKG_SYMTAB_ENTRY_SIZE, NPKG_SYM_ISA_MAX, NPKG_SYM_NAME_MAX,
};
use crate::isa::IsaProfile;

pub const NPKG_V3_EXT_HEADER_DIGEST_DOMAIN: &str = "noble-npkg-v3-ext-hdr/v1";
pub const E_NPKG_V3_MISSING_EMBEDDED_NLD1: &str = "E_NPKG_V3_MISSING_EMBEDDED_NLD1";
pub const E_NPKG_V3_INVALID: &str = "E_NPKG_V3_INVALID";
pub const E_NPKG_VACUOUS_THEOREM: &str = "E_NPKG_VACUOUS_THEOREM";

/// Fail-closed error returned by `.npkg` v3 packing & structural verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackV3Error {
    pub code: &'static str,
    pub message: String,
}

impl PackV3Error {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

/// One exported `(isa_slice, symbol)` with its mandatory embedded `NLD1` proof delta.
#[derive(Clone, Debug)]
pub struct PackV3SymbolInput<'a> {
    pub name: &'a str,
    pub exec_offset: u32,
    pub size_bytes: u32,
    pub stack_bound_bytes: u32,
    pub isa_profile: IsaProfile,
    pub spec_id: [u8; 32],
    pub target_root: &'a str,
    pub nld1_bytes: &'a [u8],
}

/// Complete producer input for emitting a canonical `.npkg` v3 container.
#[derive(Clone, Debug)]
pub struct PackV3Inputs<'a> {
    pub is_fat_multi_isa: bool,
    pub elf_kind: ElfKind,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub metadata_bytes: &'a [u8],
    pub exec_text_bytes: &'a [u8],
    pub payload_bytes: &'a [u8],
    pub witness_bytes: &'a [u8],
    pub approval_bytes: &'a [u8],
    pub symbols: &'a [PackV3SymbolInput<'a>],
}

/// Summary minted after Verus-verified `.npkg` v3 structural self-check.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackedNpkgV3Summary {
    pub npkg_blake3: [u8; 32],
    pub header_blake3: [u8; 32],
    pub proof_table_blake3: [u8; 32],
    pub exec_text_off: u64,
    pub exec_text_len: u64,
    pub proof_table_off: u64,
    pub proof_table_len: u64,
    pub symbol_count: u32,
}

fn align_up(v: usize, align: usize) -> Result<usize, PackV3Error> {
    let rem = v % align;
    if rem == 0 {
        Ok(v)
    } else {
        v.checked_add(align - rem)
            .ok_or_else(|| PackV3Error::new(E_NPKG_V3_INVALID, "alignment overflow"))
    }
}

fn write_nul_padded(dst: &mut [u8], src: &str, field: &'static str) -> Result<(), PackV3Error> {
    let bytes = src.as_bytes();
    if bytes.is_empty() || bytes.len() >= dst.len() || bytes.contains(&0u8) {
        return Err(PackV3Error::new(
            E_NPKG_V3_INVALID,
            format!("invalid NUL-padded field `{field}`: `{src}`"),
        ));
    }
    dst.fill(0);
    dst[..bytes.len()].copy_from_slice(bytes);
    Ok(())
}

fn compute_v3_ext_hdr_b3(ext_hdr_64: &[u8; 64]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(NPKG_V3_EXT_HEADER_DIGEST_DOMAIN.as_bytes());
    h.update(&[0u8]);
    h.update(ext_hdr_64);
    *h.finalize().as_bytes()
}

fn validate_embedded_nld1_header(sym_name: &str, nld1_bytes: &[u8]) -> Result<(), PackV3Error> {
    let hdr = parse_nld1_header_envelope(nld1_bytes, MAX_NLD1_WIRE_BYTES).map_err(|e| {
        PackV3Error::new(
            E_NPKG_V3_INVALID,
            format!("symbol `{sym_name}` embedded NLD1 wire header invalid: {e:?}"),
        )
    })?;
    if hdr.delta_decl_count == 0 {
        return Err(PackV3Error::new(
            E_NPKG_V3_MISSING_EMBEDDED_NLD1,
            format!("symbol `{sym_name}` embedded NLD1 declares zero delta declarations"),
        ));
    }
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"noble-lean-delta-export/v1\0");
    hasher.update(&nld1_bytes[0..NLD1_HEADER_PREFIX_BYTES]);
    hasher.update(&nld1_bytes[NLD1_HEADER_BYTES..]);
    let computed = *hasher.finalize().as_bytes();
    let claimed = &nld1_bytes[NLD1_HEADER_PREFIX_BYTES..NLD1_HEADER_BYTES];
    let mut diff = 0u8;
    for (a, b) in computed.iter().zip(claimed.iter()) {
        diff |= a ^ b;
    }
    if diff != 0 {
        return Err(PackV3Error::new(
            E_NPKG_V3_INVALID,
            format!("symbol `{sym_name}` embedded NLD1 payload BLAKE3 header digest mismatch"),
        ));
    }
    Ok(())
}

/// Checks whether a decoded NLD1 expression head is an uninhabited proposition (`False`,
/// `Empty`, `PEmpty`), walking `LetE` wrappers and `App` heads with a strict step bound.
fn expr_head_is_uninhabited(delta: &BinaryDeltaExport, mut expr_idx: u32) -> bool {
    const MAX_STEPS: usize = 64;
    for _ in 0..MAX_STEPS {
        let Some(expr) = delta.exprs().get(expr_idx as usize) else {
            return false;
        };
        match expr {
            DeltaExpr::Const { name, us: _ } => {
                let full = delta.display_name(*name);
                return matches!(full.as_str(), "False" | "Empty" | "PEmpty");
            }
            DeltaExpr::App {
                fn_expr,
                arg_expr: _,
            } => {
                expr_idx = *fn_expr;
            }
            DeltaExpr::LetE {
                decl_name: _,
                ty: _,
                val: _,
                body,
                nondep: _,
            } => {
                expr_idx = *body;
            }
            DeltaExpr::BVar(_)
            | DeltaExpr::Sort(_)
            | DeltaExpr::Lam {
                binder_name: _,
                binder_info: _,
                ty: _,
                body: _,
            }
            | DeltaExpr::ForallE {
                binder_name: _,
                binder_info: _,
                ty: _,
                body: _,
            }
            | DeltaExpr::NatLit(_)
            | DeltaExpr::StrLit(_)
            | DeltaExpr::Proj {
                type_name: _,
                idx: _,
                struct_expr: _,
            } => return false,
        }
    }
    false
}

/// Returns `true` iff a theorem type is vacuously quantified over an uninhabited antecedent
/// (`False → ...`, `Empty → ...`, `PEmpty → ...`) or resolves to bare `True` / `PTrue`.
fn theorem_type_is_vacuous_antecedent(delta: &BinaryDeltaExport, mut expr_idx: u32) -> bool {
    const MAX_DEPTH: usize = 64;
    for _ in 0..MAX_DEPTH {
        let Some(expr) = delta.exprs().get(expr_idx as usize) else {
            return false;
        };
        match expr {
            DeltaExpr::ForallE {
                binder_name: _,
                binder_info: _,
                ty,
                body,
            } => {
                if expr_head_is_uninhabited(delta, *ty) {
                    return true;
                }
                expr_idx = *body;
            }
            DeltaExpr::LetE {
                decl_name: _,
                ty: _,
                val: _,
                body,
                nondep: _,
            } => {
                expr_idx = *body;
            }
            DeltaExpr::Const { name, us: _ } => {
                let full = delta.display_name(*name);
                return matches!(full.as_str(), "True" | "PTrue");
            }
            DeltaExpr::BVar(_)
            | DeltaExpr::Sort(_)
            | DeltaExpr::App {
                fn_expr: _,
                arg_expr: _,
            }
            | DeltaExpr::Lam {
                binder_name: _,
                binder_info: _,
                ty: _,
                body: _,
            }
            | DeltaExpr::NatLit(_)
            | DeltaExpr::StrLit(_)
            | DeltaExpr::Proj {
                type_name: _,
                idx: _,
                struct_expr: _,
            } => return false,
        }
    }
    false
}

/// Validates an embedded `NLD1` proof delta at pack time BEFORE writing any `.npkg` v3 file.
///
/// Rejects fail-closed:
/// 1. Malformed / truncated / checksum-mismatched `NLD1` wire payloads (`E_NPKG_V3_INVALID`).
/// 2. Any banned tautology placeholder base name or tautological theorem (`True`, `∀ P, P → P`,
///    K-combinator `∀ P Q, P → Q → P`, reflexive `Eq α x x`) via
///    [`crate::fleet_bundles::detect_tautology_nld1_reason`] (`E_NPKG_VACUOUS_THEOREM`).
/// 3. Any smuggled `Axiom` declaration or vacuous `False → ...` / `Empty → ...` theorem
///    antecedent (`E_NPKG_VACUOUS_THEOREM`).
/// 4. Unbound `target_root`: `target_root` MUST match an actual `Thm` declaration inside the
///    decoded `NLD1` delta (`E_NPKG_VACUOUS_THEOREM`).
pub fn validate_nld1_non_vacuous(
    sym_name: &str,
    target_root: &str,
    nld1_bytes: &[u8],
) -> Result<(), PackV3Error> {
    if nld1_bytes.is_empty() || target_root.trim().is_empty() {
        return Err(PackV3Error::new(
            E_NPKG_V3_MISSING_EMBEDDED_NLD1,
            format!("symbol `{sym_name}` missing embedded NLD1 delta or target_root"),
        ));
    }
    validate_embedded_nld1_header(sym_name, nld1_bytes)?;
    let decoded = decode_binary_delta_export_with_limit(nld1_bytes, MAX_NLD1_WIRE_BYTES)
        .map_err(|e| {
            PackV3Error::new(
                E_NPKG_V3_INVALID,
                format!("symbol `{sym_name}` embedded NLD1 decode failed: {e}"),
            )
        })?;

    if let Some(reason) = crate::fleet_bundles::detect_tautology_nld1_reason(nld1_bytes) {
        return Err(PackV3Error::new(
            E_NPKG_VACUOUS_THEOREM,
            format!("symbol `{sym_name}` embedded NLD1 rejected by pack-time anti-tautology gate: {reason}"),
        ));
    }

    let mut found_target_thm = false;
    for decl in decoded.decls() {
        match &decl.detail {
            DeltaDeclDetail::Axiom => {
                let ax_name = decoded.display_name(decl.name);
                return Err(PackV3Error::new(
                    E_NPKG_VACUOUS_THEOREM,
                    format!(
                        "symbol `{sym_name}` embedded NLD1 smuggles Axiom declaration `{ax_name}`"
                    ),
                ));
            }
            DeltaDeclDetail::Thm => {
                let thm_name = decoded.display_name(decl.name);
                if theorem_type_is_vacuous_antecedent(&decoded, decl.type_expr) {
                    return Err(PackV3Error::new(
                        E_NPKG_VACUOUS_THEOREM,
                        format!(
                            "symbol `{sym_name}` theorem `{thm_name}` has vacuous True or False/Empty antecedent"
                        ),
                    ));
                }
                if thm_name == target_root {
                    found_target_thm = true;
                }
            }
            DeltaDeclDetail::Def { hints: _ }
            | DeltaDeclDetail::Opaque
            | DeltaDeclDetail::Quot { quot_kind: _ }
            | DeltaDeclDetail::Ind {
                num_params: _,
                num_indices: _,
                all: _,
                ctors: _,
                is_rec: _,
                is_reflexive: _,
                num_nested: _,
            }
            | DeltaDeclDetail::Ctor {
                induct: _,
                cidx: _,
                num_params: _,
                num_fields: _,
            }
            | DeltaDeclDetail::Rec {
                all: _,
                num_params: _,
                num_indices: _,
                num_motives: _,
                num_minors: _,
                rules: _,
                k: _,
            } => {}
        }
    }

    if !found_target_thm {
        return Err(PackV3Error::new(
            E_NPKG_VACUOUS_THEOREM,
            format!(
                "symbol `{sym_name}` embedded NLD1 does not bind target_root theorem `{target_root}`"
            ),
        ));
    }
    Ok(())
}

/// Production pack entry point: runs [`validate_nld1_non_vacuous`] on every symbol's embedded
/// `NLD1` proof delta BEFORE assembling the `.npkg` v3 container, refusing vacuous `True`,
/// tautologies, smuggled axioms, or unbound `target_root`s with [`E_NPKG_VACUOUS_THEOREM`].
pub fn pack_npkg_v3_checked(
    inputs: &PackV3Inputs<'_>,
) -> Result<(Vec<u8>, PackedNpkgV3Summary), PackV3Error> {
    if noble_verified_cores::tools_runtime_core::check_pack_bundle_v3_gate(true, true, !inputs.symbols.is_empty()).is_err() || inputs.symbols.is_empty() {
        return Err(PackV3Error::new(
            E_NPKG_V3_MISSING_EMBEDDED_NLD1,
            "cannot pack .npkg v3 with zero symbols",
        ));
    }
    for sym in inputs.symbols {
        validate_nld1_non_vacuous(sym.name, sym.target_root, sym.nld1_bytes)?;
    }
    pack_npkg_v3(inputs)
}

/// Emits a canonical `.npkg` v3 container with mandatory 1-to-1 `(isa_slice, symbol) -> NLD1`
/// proof table, rejecting any unproved symbol fail-closed with [`E_NPKG_V3_MISSING_EMBEDDED_NLD1`].
pub fn pack_npkg_v3(inputs: &PackV3Inputs<'_>) -> Result<(Vec<u8>, PackedNpkgV3Summary), PackV3Error> {
    if inputs.symbols.is_empty() {
        return Err(PackV3Error::new(
            E_NPKG_V3_MISSING_EMBEDDED_NLD1,
            "cannot pack .npkg v3 with zero symbols",
        ));
    }
    let sym_count_u32 = u32::try_from(inputs.symbols.len())
        .map_err(|_| PackV3Error::new(E_NPKG_V3_INVALID, "symbol count exceeds u32"))?;
    if sym_count_u32 > NPKG_MAX_V3_PROOF_ENTRIES {
        return Err(PackV3Error::new(E_NPKG_V3_INVALID, "symbol count exceeds max"));
    }

    // Validate homogeneous ISA and ELF64 e_machine for ALL ELF-backed ISAs in single-ISA mode.
    if !inputs.is_fat_multi_isa {
        let first_isa = inputs.symbols[0].isa_profile;
        if inputs.symbols.iter().any(|s| s.isa_profile != first_isa) {
            return Err(PackV3Error::new(
                E_NPKG_V3_INVALID,
                "single-ISA .npkg v3 requires all symbols to share one homogeneous ISA profile",
            ));
        }
        if inputs.payload_bytes.starts_with(&ELF_MAGIC) {
            let expected_isa = match first_isa {
                IsaProfile::X86_64Avx512Vl | IsaProfile::X86_64Avx2 | IsaProfile::X86_64Baseline => {
                    Some(TargetIsa::X86_64)
                }
                IsaProfile::Aarch64Neon => Some(TargetIsa::Aarch64),
                IsaProfile::Riscv64 => Some(TargetIsa::Riscv64),
                IsaProfile::Wasm32 => None,
            };
            let Some(target_isa) = expected_isa else {
                return Err(PackV3Error::new(
                    E_NPKG_V3_INVALID,
                    "wasm32 .npkg v3 must not carry an ELF64 payload",
                ));
            };
            parse_elf64_header_for_isa(inputs.payload_bytes, target_isa).map_err(|e| {
                PackV3Error::new(
                    E_NPKG_V3_INVALID,
                    format!(
                        "{} ELF64 payload header/e_machine invalid: {e:?}",
                        first_isa.as_str()
                    ),
                )
            })?;
        }
    }

    let mut symtab = Vec::with_capacity(inputs.symbols.len().saturating_mul(NPKG_SYMTAB_ENTRY_SIZE));
    let dir_end = (NPKG_PROOF_TABLE_HEADER_BYTES as usize)
        .checked_add(inputs.symbols.len().saturating_mul(NPKG_PROOF_ENTRY_BYTES as usize))
        .ok_or_else(|| PackV3Error::new(E_NPKG_V3_INVALID, "proof dir size overflow"))?;
    let mut proof_table = vec![0u8; dir_end];
    proof_table[0..8].copy_from_slice(&NPKG_PROOF_TABLE_MAGIC);
    proof_table[8..12].copy_from_slice(&sym_count_u32.to_le_bytes());

    let mut geoms = Vec::with_capacity(inputs.symbols.len());
    let mut sym_stacks = Vec::with_capacity(inputs.symbols.len());
    let mut sym_isas = Vec::with_capacity(inputs.symbols.len());
    let mut seen_single: BTreeSet<&str> = BTreeSet::new();
    let mut seen_fat: BTreeSet<(&str, IsaProfile)> = BTreeSet::new();

    for (idx, sym) in inputs.symbols.iter().enumerate() {
        if sym.nld1_bytes.is_empty() || sym.target_root.trim().is_empty() {
            return Err(PackV3Error::new(
                E_NPKG_V3_MISSING_EMBEDDED_NLD1,
                format!(
                    "refusing to emit .npkg v3 for unproved symbol `{}` (missing embedded NLD1 delta)",
                    sym.name
                ),
            ));
        }
        if inputs.is_fat_multi_isa {
            if !seen_fat.insert((sym.name, sym.isa_profile)) {
                return Err(PackV3Error::new(
                    E_NPKG_V3_INVALID,
                    format!(
                        "duplicate fat .npkg v3 symbol `{}@{}`",
                        sym.name,
                        sym.isa_profile.as_str()
                    ),
                ));
            }
        } else if !seen_single.insert(sym.name) {
            return Err(PackV3Error::new(
                E_NPKG_V3_INVALID,
                format!("duplicate .npkg v3 symbol `{}`", sym.name),
            ));
        }
        validate_embedded_nld1_header(sym.name, sym.nld1_bytes)?;
        match sym.isa_profile {
            IsaProfile::Riscv64 => {
                validate_isa_code_slice(
                    TargetIsa::Riscv64,
                    u64::from(sym.exec_offset),
                    u64::from(sym.size_bytes),
                    inputs.exec_text_bytes.len() as u64,
                )
                .map_err(|e| {
                    PackV3Error::new(
                        E_NPKG_V3_INVALID,
                        format!("riscv64 symbol `{}` misaligned or OOB: {e:?}", sym.name),
                    )
                })?;
            }
            IsaProfile::Aarch64Neon => {
                validate_isa_code_slice(
                    TargetIsa::Aarch64,
                    u64::from(sym.exec_offset),
                    u64::from(sym.size_bytes),
                    inputs.exec_text_bytes.len() as u64,
                )
                .map_err(|e| {
                    PackV3Error::new(
                        E_NPKG_V3_INVALID,
                        format!("aarch64 symbol `{}` misaligned or OOB: {e:?}", sym.name),
                    )
                })?;
            }
            IsaProfile::X86_64Avx512Vl
            | IsaProfile::X86_64Avx2
            | IsaProfile::X86_64Baseline
            | IsaProfile::Wasm32 => {}
        }
        let s_start = sym.exec_offset as usize;
        let s_end = s_start
            .checked_add(sym.size_bytes as usize)
            .ok_or_else(|| PackV3Error::new(E_NPKG_V3_INVALID, "symbol span overflow"))?;
        let sym_rx = inputs.exec_text_bytes.get(s_start..s_end).ok_or_else(|| {
            PackV3Error::new(E_NPKG_V3_INVALID, format!("symbol `{}` exceeds exec_text", sym.name))
        })?;
        let sym_art_b3 = *blake3::hash(sym_rx).as_bytes();
        let nld1_b3 = *blake3::hash(sym.nld1_bytes).as_bytes();

        let mut sym_entry = [0u8; NPKG_SYMTAB_ENTRY_SIZE];
        write_nul_padded(&mut sym_entry[0..NPKG_SYM_NAME_MAX], sym.name, "sym.name")?;
        sym_entry[64..68].copy_from_slice(&sym.exec_offset.to_le_bytes());
        sym_entry[68..72].copy_from_slice(&sym.size_bytes.to_le_bytes());
        sym_entry[72..76].copy_from_slice(&sym.stack_bound_bytes.to_le_bytes());
        write_nul_padded(
            &mut sym_entry[80..80 + NPKG_SYM_ISA_MAX],
            sym.isa_profile.as_str(),
            "sym.isa",
        )?;
        symtab.extend_from_slice(&sym_entry);

        let nld1_off = align_up(proof_table.len(), NPKG_PROOF_ALIGN_8 as usize)?;
        proof_table.resize(nld1_off, 0);
        proof_table.extend_from_slice(sym.nld1_bytes);

        let rec_off = (NPKG_PROOF_TABLE_HEADER_BYTES as usize)
            .saturating_add(idx.saturating_mul(NPKG_PROOF_ENTRY_BYTES as usize));
        let rec = &mut proof_table[rec_off..rec_off + NPKG_PROOF_ENTRY_BYTES as usize];
        rec[0..32].copy_from_slice(&sym.spec_id);
        rec[32..64].copy_from_slice(&inputs.contract_id);
        rec[64..96].copy_from_slice(&inputs.abi_id);
        rec[96..128].copy_from_slice(&sym_art_b3);
        rec[128..160].copy_from_slice(&nld1_b3);
        rec[160..168].copy_from_slice(&(nld1_off as u64).to_le_bytes());
        rec[168..176].copy_from_slice(&(sym.nld1_bytes.len() as u64).to_le_bytes());
        rec[176..180].copy_from_slice(&sym.stack_bound_bytes.to_le_bytes());
        rec[180..184].copy_from_slice(&sym.isa_profile.wire_id().to_le_bytes());
        rec[184..188].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
        write_nul_padded(&mut rec[192..256], sym.target_root, "proof_entry.target_root")?;

        geoms.push(NpkgV3ProofEntryGeom {
            nld1_off: nld1_off as u64,
            nld1_len: sym.nld1_bytes.len() as u64,
            stack_bound_bytes: sym.stack_bound_bytes,
            isa_wire_id: sym.isa_profile.wire_id(),
            verification_depth: NPKG_V3_DEPTH_SPEC_VERIFIED,
        });
        sym_stacks.push(sym.stack_bound_bytes);
        sym_isas.push(sym.isa_profile.wire_id());
    }

    let pt_hdr = parse_npkg_v3_proof_table_header(&proof_table, sym_count_u32)
        .map_err(|e| PackV3Error::new(E_NPKG_V3_INVALID, format!("verus proof header: {e:?}")))?;
    validate_npkg_v3_proof_bijection(
        proof_table.len() as u64,
        pt_hdr.dir_end,
        &geoms,
        &sym_stacks,
        &sym_isas,
    )
    .map_err(|e| PackV3Error::new(E_NPKG_V3_INVALID, format!("verus proof bijection: {e:?}")))?;
    validate_npkg_v3_proof_table_zero_gaps(&proof_table, pt_hdr.dir_end, &geoms)
        .map_err(|e| PackV3Error::new(E_NPKG_V3_INVALID, format!("verus proof zero gaps: {e:?}")))?;

    let mut out = vec![0u8; NPKG_V3_HEADER_SIZE as usize];
    let symtab_off = align_up(out.len(), 8)?;
    out.resize(symtab_off, 0);
    out.extend_from_slice(&symtab);

    let metadata_off = align_up(out.len(), 8)?;
    out.resize(metadata_off, 0);
    out.extend_from_slice(inputs.metadata_bytes);

    let exec_text_off = align_up(out.len(), NPKG_PAGE_SIZE as usize)?;
    out.resize(exec_text_off, 0);
    out.extend_from_slice(inputs.exec_text_bytes);

    let payload_off = align_up(out.len(), NPKG_PAGE_SIZE as usize)?;
    out.resize(payload_off, 0);
    out.extend_from_slice(inputs.payload_bytes);

    let (witness_off, witness_len) = if inputs.witness_bytes.is_empty() {
        (0u64, 0u64)
    } else {
        let off = align_up(out.len(), 8)?;
        out.resize(off, 0);
        out.extend_from_slice(inputs.witness_bytes);
        (off as u64, inputs.witness_bytes.len() as u64)
    };
    let (approval_off, approval_len) = if inputs.approval_bytes.is_empty() {
        (0u64, 0u64)
    } else {
        let off = align_up(out.len(), 8)?;
        out.resize(off, 0);
        out.extend_from_slice(inputs.approval_bytes);
        (off as u64, inputs.approval_bytes.len() as u64)
    };

    let proof_table_off = align_up(out.len(), NPKG_PROOF_ALIGN_8 as usize)?;
    out.resize(proof_table_off, 0);
    out.extend_from_slice(&proof_table);

    let total_file_len = out.len() as u64;
    let mut flags = FLAG_HAS_EXEC_TEXT | NPKG_FLAG_HAS_PROOF_TABLE;
    if !inputs.witness_bytes.is_empty() {
        flags |= FLAG_HAS_WITNESS;
    }
    if !inputs.approval_bytes.is_empty() {
        flags |= FLAG_HAS_APPROVAL;
    }
    match inputs.elf_kind {
        ElfKind::Exec => flags |= FLAG_ELF_EXEC,
        ElfKind::Dyn => flags |= FLAG_ELF_DYN,
    }
    if inputs.is_fat_multi_isa {
        flags |= FLAG_FAT_MULTI_ISA;
    }

    validate_npkg_v3_section_layout(
        NPKG_VERSION_V3,
        flags,
        NPKG_V3_DEPTH_SPEC_VERIFIED,
        total_file_len,
        sym_count_u32,
        payload_off as u64,
        inputs.payload_bytes.len() as u64,
        exec_text_off as u64,
        inputs.exec_text_bytes.len() as u64,
        proof_table_off as u64,
        proof_table.len() as u64,
        sym_count_u32,
        NPKG_PROOF_ENTRY_BYTES as u32,
    )
    .map_err(|e| PackV3Error::new(E_NPKG_V3_INVALID, format!("verus v3 layout: {e:?}")))?;

    let symtab_b3 = *blake3::hash(&symtab).as_bytes();
    let meta_b3 = *blake3::hash(inputs.metadata_bytes).as_bytes();
    let payload_b3 = *blake3::hash(inputs.payload_bytes).as_bytes();
    let exec_b3 = *blake3::hash(inputs.exec_text_bytes).as_bytes();
    let witness_b3 = *blake3::hash(inputs.witness_bytes).as_bytes();
    let approval_b3 = *blake3::hash(inputs.approval_bytes).as_bytes();
    let proof_table_b3 = *blake3::hash(&proof_table).as_bytes();

    let mut ext_hdr = [0u8; 64];
    ext_hdr[0..8].copy_from_slice(&(proof_table_off as u64).to_le_bytes());
    ext_hdr[8..16].copy_from_slice(&(proof_table.len() as u64).to_le_bytes());
    ext_hdr[16..20].copy_from_slice(&sym_count_u32.to_le_bytes());
    ext_hdr[20..24].copy_from_slice(&(NPKG_PROOF_ENTRY_BYTES as u32).to_le_bytes());
    ext_hdr[24..28].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
    ext_hdr[32..64].copy_from_slice(&proof_table_b3);
    out[NPKG_HEADER_SIZE..NPKG_V3_HEADER_SIZE as usize].copy_from_slice(&ext_hdr);
    let ext_hdr_b3 = compute_v3_ext_hdr_b3(&ext_hdr);

    out[0..8].copy_from_slice(&NPKG_MAGIC_V3);
    out[8..12].copy_from_slice(&NPKG_VERSION_V3.to_le_bytes());
    out[12..16].copy_from_slice(&flags.to_le_bytes());
    out[16..48].copy_from_slice(&inputs.spec_id);
    out[48..80].copy_from_slice(&inputs.contract_id);
    out[80..112].copy_from_slice(&inputs.abi_id);
    out[112..144].copy_from_slice(&payload_b3);
    out[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
    out[152..156].copy_from_slice(&sym_count_u32.to_le_bytes());
    out[156..160].copy_from_slice(&(NPKG_SYMTAB_ENTRY_SIZE as u32).to_le_bytes());
    out[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
    out[168..176].copy_from_slice(&(inputs.metadata_bytes.len() as u64).to_le_bytes());
    out[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
    out[184..192].copy_from_slice(&(inputs.payload_bytes.len() as u64).to_le_bytes());
    out[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
    out[200..208].copy_from_slice(&(inputs.exec_text_bytes.len() as u64).to_le_bytes());
    out[208..216].copy_from_slice(&witness_off.to_le_bytes());
    out[216..224].copy_from_slice(&witness_len.to_le_bytes());
    out[224..232].copy_from_slice(&approval_off.to_le_bytes());
    out[232..240].copy_from_slice(&approval_len.to_le_bytes());
    out[240..248].copy_from_slice(&total_file_len.to_le_bytes());
    out[256..288].copy_from_slice(&symtab_b3);
    out[288..320].copy_from_slice(&meta_b3);
    out[320..352].copy_from_slice(&payload_b3);
    out[352..384].copy_from_slice(&exec_b3);
    out[384..416].copy_from_slice(&witness_b3);
    out[416..448].copy_from_slice(&approval_b3);
    out[448..480].copy_from_slice(&ext_hdr_b3);
    let hdr_b3 = *blake3::hash(&out[0..NPKG_HEADER_HASH_COVERED]).as_bytes();
    out[480..512].copy_from_slice(&hdr_b3);

    // Quick Verus sanity check on emitted bytes
    let chk_off = read_u64_le(&out, 512).ok_or_else(|| PackV3Error::new(E_NPKG_V3_INVALID, "ext hdr off"))?;
    let chk_cnt = read_u32_le(&out, 528).ok_or_else(|| PackV3Error::new(E_NPKG_V3_INVALID, "ext hdr cnt"))?;
    if chk_off != proof_table_off as u64 || chk_cnt != sym_count_u32 {
        return Err(PackV3Error::new(E_NPKG_V3_INVALID, "emitted header roundtrip mismatch"));
    }

    let summary = PackedNpkgV3Summary {
        npkg_blake3: *blake3::hash(&out).as_bytes(),
        header_blake3: hdr_b3,
        proof_table_blake3: proof_table_b3,
        exec_text_off: exec_text_off as u64,
        exec_text_len: inputs.exec_text_bytes.len() as u64,
        proof_table_off: proof_table_off as u64,
        proof_table_len: proof_table.len() as u64,
        symbol_count: sym_count_u32,
    };
    Ok((out, summary))
}

