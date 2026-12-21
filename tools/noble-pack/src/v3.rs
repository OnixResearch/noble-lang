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
    if inputs.symbols.is_empty() {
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

#[cfg(test)]
mod tests {
    use super::*;

    fn minimal_riscv64_elf() -> Vec<u8> {
        let mut elf = vec![0u8; 64];
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = 2; // ELFCLASS64
        elf[5] = 1; // ELFDATA2LSB
        elf[6] = 1; // EV_CURRENT
        elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
        elf[18..20].copy_from_slice(&243u16.to_le_bytes()); // EM_RISCV
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[24..32].copy_from_slice(&0x1000u64.to_le_bytes()); // 4-byte aligned entry
        elf[32..40].copy_from_slice(&64u64.to_le_bytes());
        elf[52..54].copy_from_slice(&64u16.to_le_bytes());
        elf[54..56].copy_from_slice(&56u16.to_le_bytes());
        elf
    }

    fn minimal_valid_nld1_wire() -> Vec<u8> {
        let mut wire = vec![0u8; NLD1_HEADER_BYTES + 4];
        wire[0..4].copy_from_slice(b"NLD1");
        wire[4..6].copy_from_slice(&1u16.to_le_bytes()); // version = 1
        wire[6..8].copy_from_slice(&0u16.to_le_bytes()); // flags = 0
        wire[8..40].copy_from_slice(&[0xab; 32]); // base_closure_blake3
        wire[40..44].copy_from_slice(&1u32.to_le_bytes()); // base_decl_count
        wire[44..48].copy_from_slice(&1u32.to_le_bytes()); // delta_decl_count = 1
        wire[96..100].copy_from_slice(&[0x01, 0x02, 0x03, 0x04]);
        let mut h = blake3::Hasher::new();
        h.update(b"noble-lean-delta-export/v1\0");
        h.update(&wire[0..NLD1_HEADER_PREFIX_BYTES]);
        h.update(&wire[NLD1_HEADER_BYTES..]);
        wire[NLD1_HEADER_PREFIX_BYTES..NLD1_HEADER_BYTES].copy_from_slice(h.finalize().as_bytes());
        wire
    }

    #[test]
    fn pack_npkg_v3_riscv64_roundtrip_and_negative_controls() {
        let rv_elf = minimal_riscv64_elf();
        let rv_exec = [0x13u8, 0x00, 0x00, 0x00, 0x67, 0x80, 0x00, 0x00]; // nop; ret
        let valid_nld1 = minimal_valid_nld1_wire();
        let syms = [PackV3SymbolInput {
            name: "noble_rv64_add",
            exec_offset: 0,
            size_bytes: 8,
            stack_bound_bytes: 0,
            isa_profile: IsaProfile::Riscv64,
            spec_id: [0x11; 32],
            target_root: "Noble.Rv64.add_spec",
            nld1_bytes: &valid_nld1,
        }];
        let (bytes, summary) = pack_npkg_v3(&PackV3Inputs {
            is_fat_multi_isa: false,
            elf_kind: ElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &rv_exec,
            payload_bytes: &rv_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &syms,
        })
        .expect("pack valid riscv64 v3");
        assert_eq!(&bytes[0..8], &NPKG_MAGIC_V3);
        assert_eq!(summary.symbol_count, 1);
        assert!(summary.proof_table_len > 0);

        // Duplicate symbol name MUST fail closed.
        let dup_syms = [
            syms[0].clone(),
            PackV3SymbolInput {
                exec_offset: 4,
                size_bytes: 4,
                ..syms[0].clone()
            },
        ];
        let dup_err = pack_npkg_v3(&PackV3Inputs {
            is_fat_multi_isa: false,
            elf_kind: ElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &rv_exec,
            payload_bytes: &rv_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &dup_syms,
        })
        .expect_err("duplicate symbol name must be rejected");
        assert_eq!(dup_err.code, E_NPKG_V3_INVALID);

        // Truncated/invalid NLD1 wire header MUST fail closed before packing.
        let bad_nld1_syms = [PackV3SymbolInput {
            nld1_bytes: b"NLD1\x01\x00\x00\x00dummy-delta",
            ..syms[0].clone()
        }];
        let bad_nld1_err = pack_npkg_v3(&PackV3Inputs {
            is_fat_multi_isa: false,
            elf_kind: ElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &rv_exec,
            payload_bytes: &rv_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &bad_nld1_syms,
        })
        .expect_err("invalid NLD1 wire header must be rejected");
        assert_eq!(bad_nld1_err.code, E_NPKG_V3_INVALID);

        // Missing NLD1 delta MUST fail closed with E_NPKG_V3_MISSING_EMBEDDED_NLD1.
        let missing_syms = [PackV3SymbolInput {
            nld1_bytes: &[],
            ..syms[0].clone()
        }];
        let missing_err = pack_npkg_v3(&PackV3Inputs {
            is_fat_multi_isa: false,
            elf_kind: ElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &rv_exec,
            payload_bytes: &rv_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &missing_syms,
        })
        .expect_err("empty NLD1 must be rejected");
        assert_eq!(missing_err.code, E_NPKG_V3_MISSING_EMBEDDED_NLD1);

        // Unaligned riscv64 symbol (offset=2) MUST be rejected by Verus validate_isa_code_slice.
        let unaligned_syms = [PackV3SymbolInput {
            exec_offset: 2,
            size_bytes: 4,
            ..syms[0].clone()
        }];
        let align_err = pack_npkg_v3(&PackV3Inputs {
            is_fat_multi_isa: false,
            elf_kind: ElfKind::Dyn,
            spec_id: [0x11; 32],
            contract_id: [0x22; 32],
            abi_id: [0x33; 32],
            metadata_bytes: b"{}",
            exec_text_bytes: &rv_exec,
            payload_bytes: &rv_elf,
            witness_bytes: &[],
            approval_bytes: &[],
            symbols: &unaligned_syms,
        })
        .expect_err("unaligned riscv64 symbol must be rejected");
        assert_eq!(align_err.code, E_NPKG_V3_INVALID);
    }

    #[test]
    fn pack_npkg_v3_checked_rejects_vacuous_tautologies_false_antecedents_and_unbound_roots() {
        use noble_verify_core::binary_delta_export::encode_delta_from_text_export;

        let rv_elf = minimal_riscv64_elf();
        let rv_exec = [0x13u8, 0x00, 0x00, 0x00, 0x67, 0x80, 0x00, 0x00];
        let base_names: BTreeSet<String> = [
            "True".to_string(),
            "True.intro".to_string(),
            "False".to_string(),
            "Nat".to_string(),
            "NoblePred".to_string(),
            "NoblePred.mk".to_string(),
        ]
        .into_iter()
        .collect();
        let base_b3 = [0x77u8; 32];

        // 1. Honest non-vacuous theorem: `theorem Noble.Rv64.add_spec : NoblePred 0 := NoblePred.mk`
        let honest_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Noble\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"Rv64\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"add_spec\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"NoblePred\"}}\n",
            "{\"in\":5,\"str\":{\"pre\":4,\"str\":\"mk\"}}\n",
            "{\"ie\":0,\"const\":{\"name\":4,\"us\":[]}}\n",
            "{\"ie\":1,\"natVal\":\"0\"}\n",
            "{\"ie\":2,\"app\":{\"arg\":1,\"fn\":0}}\n",
            "{\"ie\":3,\"const\":{\"name\":5,\"us\":[]}}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":3,\"type\":2,\"value\":3}}\n"
        );
        let honest_nld1 = encode_delta_from_text_export(honest_ndjson, &base_names, base_b3)
            .expect("encode honest non-vacuous NLD1");

        // 2. Vacuous `True` theorem: `theorem Noble.Rv64.add_spec : True := True.intro`
        let true_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Noble\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"Rv64\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"add_spec\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"True\"}}\n",
            "{\"in\":5,\"str\":{\"pre\":4,\"str\":\"intro\"}}\n",
            "{\"ie\":0,\"const\":{\"name\":4,\"us\":[]}}\n",
            "{\"ie\":1,\"const\":{\"name\":5,\"us\":[]}}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":3,\"type\":0,\"value\":1}}\n"
        );
        let true_nld1 = encode_delta_from_text_export(true_ndjson, &base_names, base_b3)
            .expect("encode vacuous True NLD1");

        // 3. Tautology `∀ P : Prop, P → P`
        let id_taut_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Noble\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"Rv64\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"add_spec\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"P\"}}\n",
            "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"bvar\":0}\n",
            "{\"ie\":2,\"bvar\":1}\n",
            "{\"ie\":3,\"forallE\":{\"binderInfo\":\"default\",\"body\":2,\"name\":5,\"type\":1}}\n",
            "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":4,\"type\":0}}\n",
            "{\"ie\":5,\"lam\":{\"binderInfo\":\"default\",\"body\":1,\"name\":5,\"type\":1}}\n",
            "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":4,\"type\":0}}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":3,\"type\":4,\"value\":6}}\n"
        );
        let id_taut_nld1 = encode_delta_from_text_export(id_taut_ndjson, &base_names, base_b3)
            .expect("encode P -> P tautology NLD1");

        // 4. Vacuous `False → NoblePred 0` antecedent
        let false_ant_ndjson = concat!(
            "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Noble\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"Rv64\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":2,\"str\":\"add_spec\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":0,\"str\":\"False\"}}\n",
            "{\"in\":5,\"str\":{\"pre\":0,\"str\":\"NoblePred\"}}\n",
            "{\"in\":6,\"str\":{\"pre\":5,\"str\":\"mk\"}}\n",
            "{\"in\":7,\"str\":{\"pre\":0,\"str\":\"h\"}}\n",
            "{\"ie\":0,\"const\":{\"name\":4,\"us\":[]}}\n",
            "{\"ie\":1,\"const\":{\"name\":5,\"us\":[]}}\n",
            "{\"ie\":2,\"natVal\":\"0\"}\n",
            "{\"ie\":3,\"app\":{\"arg\":2,\"fn\":1}}\n",
            "{\"ie\":4,\"forallE\":{\"binderInfo\":\"default\",\"body\":3,\"name\":7,\"type\":0}}\n",
            "{\"ie\":5,\"const\":{\"name\":6,\"us\":[]}}\n",
            "{\"ie\":6,\"lam\":{\"binderInfo\":\"default\",\"body\":5,\"name\":7,\"type\":0}}\n",
            "{\"thm\":{\"levelParams\":[],\"name\":3,\"type\":4,\"value\":6}}\n"
        );
        let false_ant_nld1 = encode_delta_from_text_export(false_ant_ndjson, &base_names, base_b3)
            .expect("encode False -> ... NLD1");

        let pack_with = |target_root: &str, nld1: &[u8]| {
            let syms = [PackV3SymbolInput {
                name: "noble_rv64_add",
                exec_offset: 0,
                size_bytes: 8,
                stack_bound_bytes: 0,
                isa_profile: IsaProfile::Riscv64,
                spec_id: [0x11; 32],
                target_root,
                nld1_bytes: nld1,
            }];
            pack_npkg_v3_checked(&PackV3Inputs {
                is_fat_multi_isa: false,
                elf_kind: ElfKind::Dyn,
                spec_id: [0x11; 32],
                contract_id: [0x22; 32],
                abi_id: [0x33; 32],
                metadata_bytes: b"{}",
                exec_text_bytes: &rv_exec,
                payload_bytes: &rv_elf,
                witness_bytes: &[],
                approval_bytes: &[],
                symbols: &syms,
            })
        };

        // Positive: honest non-vacuous theorem bound to `target_root` passes pack_npkg_v3_checked.
        let (bytes, summary) =
            pack_with("Noble.Rv64.add_spec", &honest_nld1).expect("honest NLD1 passes");
        assert_eq!(&bytes[0..8], &NPKG_MAGIC_V3);
        assert_eq!(summary.symbol_count, 1);

        // Negative 1: vacuous `True` rejected with E_NPKG_VACUOUS_THEOREM.
        let err_true = pack_with("Noble.Rv64.add_spec", &true_nld1)
            .expect_err("vacuous True theorem must be rejected at pack time");
        assert_eq!(err_true.code, E_NPKG_VACUOUS_THEOREM);

        // Negative 2: tautology `∀ P, P → P` rejected with E_NPKG_VACUOUS_THEOREM.
        let err_taut = pack_with("Noble.Rv64.add_spec", &id_taut_nld1)
            .expect_err("P -> P tautology must be rejected at pack time");
        assert_eq!(err_taut.code, E_NPKG_VACUOUS_THEOREM);

        // Negative 3: vacuous `False → ...` antecedent rejected with E_NPKG_VACUOUS_THEOREM.
        let err_false = pack_with("Noble.Rv64.add_spec", &false_ant_nld1)
            .expect_err("False antecedent must be rejected at pack time");
        assert_eq!(err_false.code, E_NPKG_VACUOUS_THEOREM);

        // Negative 4: unbound `target_root` rejected with E_NPKG_VACUOUS_THEOREM.
        let err_unbound = pack_with("Noble.Rv64.other_spec", &honest_nld1)
            .expect_err("unbound target_root must be rejected at pack time");
        assert_eq!(err_unbound.code, E_NPKG_VACUOUS_THEOREM);
    }
}
