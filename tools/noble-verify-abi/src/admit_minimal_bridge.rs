//! Minimal Production Runtime `.npkg` v3 Admission C-ABI Cutover Bridge (`noble-verify-abi`).
//!
//! Backed **directly** by `#![no_std]` `noble_pcc_self::admit_npkg_v3` and Verus-verified
//! `noble-pcc-elf-core` — ZERO `noble-pcc`, ZERO `noble-witness-check`, and ZERO
//! `noble-verify-core` admission glue on this path.
//!
//! Security & TCB invariants enforced at the FFI boundary:
//! - Strict NULL/length hygiene on every `(ptr, len)` pair:
//!   `(NULL, >0)` -> `AbiStatus::NullArg`, `(non-NULL, 0)` -> `AbiStatus::InvalidArg`.
//! - Alignment-safe (`read_unaligned` / `write_unaligned`) for byte-backed FFI buffers.
//! - Panic-safe (`run_abi_boundary` -> `catch_unwind` under `std`).
//! - Mandatory consumer-owned `expected_statements` (`(NULL, 0)` -> `NpkgV3UnboundStatement`,
//!   missing symbol -> `NpkgV3UnboundStatement`, digest mismatch -> denied).
//! - Never admits today: after a full replay `noble_pcc_self::admit_npkg_v3` refuses with
//!   `E_NPKG_V3_BINDING_REQUIRED` (`NpkgV3BindingRequired`, -135) because it cannot bind a
//!   theorem to the symbol's bytes (audit C1/C2).
//! - Unconditional `DEV_CI_LMS_PUBKEY_BLAKE3` firewall (`ReleaseDevKeyForbidden`).
//! - Honest single-kernel receipt: `is_independent_kernel_verified` is ALWAYS `0`.
//! - Zero `..` struct wildcards and zero `#[allow(...)]`.

extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::mem::size_of;
use core::slice;

use noble_pcc_elf_core::lean_kernel_ind_core::driver::{
    CicDeclEntry, CicEnvConfig, CicExprKind, CicExprNode, DriverDeclKind, DriverLimits,
};
use noble_pcc_elf_core::lean_kernel_level_core::{
    level_node_imax, level_node_max, level_node_param, level_node_succ, level_node_zero,
    LevelNode, LevelNodeKind,
};
use noble_pcc_elf_core::pqc_lms_core::ct_root_eq;
use noble_pcc_self::admit_npkg_v3;
use noble_pcc_self::types::{
    AdmitAuth, AdmitDecision, AdmitErrorKind, AdmitPolicy, ExpectedStatement, MinimalAuthVerdict,
    MinimalBaseCheckpoint, MinimalIsaProfile,
};

use crate::{check_ptr_range, run_abi_boundary, write_optional_out, AbiStatus, NPKG_MAX_FILE_BYTES};

#[cfg(all(not(feature = "std"), not(test), feature = "baremetal-panic-handler"))]
mod baremetal_alloc {
    use core::alloc::{GlobalAlloc, Layout};
    use core::cell::UnsafeCell;
    use core::ptr;
    use core::sync::atomic::{AtomicUsize, Ordering};

    const ARENA_BYTES: usize = 256 * 1024;

    #[repr(align(16))]
    struct StaticArena {
        buf: UnsafeCell<[u8; ARENA_BYTES]>,
        next: AtomicUsize,
    }

    // SAFETY: `alloc` hands out disjoint byte ranges via atomic compare-exchange.
    unsafe impl Sync for StaticArena {}

    unsafe impl GlobalAlloc for StaticArena {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let align = layout.align().max(1);
            let size = layout.size();
            let base = self.buf.get() as *mut u8 as usize;
            let mut cur = self.next.load(Ordering::Relaxed);
            loop {
                let Some(abs_cur) = base.checked_add(cur) else {
                    return ptr::null_mut();
                };
                let rem = abs_cur % align;
                let pad = if rem == 0 { 0 } else { align - rem };
                let Some(start) = cur.checked_add(pad) else {
                    return ptr::null_mut();
                };
                let Some(end) = start.checked_add(size) else {
                    return ptr::null_mut();
                };
                if end > ARENA_BYTES {
                    return ptr::null_mut();
                }
                match self.next.compare_exchange_weak(
                    cur,
                    end,
                    Ordering::AcqRel,
                    Ordering::Relaxed,
                ) {
                    Ok(_) => return unsafe { (self.buf.get() as *mut u8).add(start) },
                    Err(observed) => cur = observed,
                }
            }
        }

        unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
    }

    #[global_allocator]
    static BAREMETAL_ARENA: StaticArena = StaticArena {
        buf: UnsafeCell::new([0u8; ARENA_BYTES]),
        next: AtomicUsize::new(0),
    };
}

/// Magic + version header for minimal `#![no_std]` binary base checkpoints (`NBCP` v1).
pub const NBCP_V1_MAGIC: [u8; 8] = [b'N', b'B', b'C', b'P', 1, 0, 0, 0];
pub const MAX_BASE_CHECKPOINT_WIRE_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_BASE_CHECKPOINT_ITEMS: usize = 65_536;
pub const MAX_MINIMAL_EXPECTED_STMTS: usize = 4_096;
pub const MAX_MINIMAL_PQC_BYTES: usize = 65_536;

/// Authentication mode selectors for `noble_verify_abi_admit_npkg_v3_minimal`.
pub const NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC: u32 = 1;
pub const NOBLE_MINIMAL_AUTH_LMS_V3: u32 = 2;
pub const NOBLE_MINIMAL_AUTH_HSS_L2_V3: u32 = 3;

/// Consumer-supplied expected statement binding descriptor (`104` bytes, C-ABI aligned-safe).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NobleMinimalExpectedStmtDesc {
    pub isa_wire_id: u32,
    pub sym_name_len: u32,
    pub sym_name: [u8; 64],
    pub canonical_stmt_blake3: [u8; 32],
}

/// Output receipt for `noble_verify_abi_admit_npkg_v3_minimal` (`232` bytes, zeroed on entry/denial).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NobleMinimalAdmitOut {
    pub admitted: u32,
    pub is_independent_kernel_verified: u32,
    pub live_replayed: u32,
    pub statement_bound: u32,
    pub auth_kind: u32,
    pub replayed_symbol_count: u32,
    pub delta_checked_decls: u32,
    pub delta_checked_theorems: u32,
    pub delta_checked_defs: u32,
    pub reserved: u32,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub exec_text_blake3: [u8; 32],
    pub proof_table_blake3: [u8; 32],
}

impl NobleMinimalAdmitOut {
    pub const fn zeroed() -> Self {
        Self {
            admitted: 0,
            is_independent_kernel_verified: 0,
            live_replayed: 0,
            statement_bound: 0,
            auth_kind: 0,
            replayed_symbol_count: 0,
            delta_checked_decls: 0,
            delta_checked_theorems: 0,
            delta_checked_defs: 0,
            reserved: 0,
            spec_id: [0u8; 32],
            contract_id: [0u8; 32],
            abi_id: [0u8; 32],
            artifact_blake3: [0u8; 32],
            exec_text_blake3: [0u8; 32],
            proof_table_blake3: [0u8; 32],
        }
    }
}

const _: () = assert!(size_of::<NobleMinimalExpectedStmtDesc>() == 8 + 64 + 32);
const _: () = assert!(size_of::<NobleMinimalAdmitOut>() == 40 + 192);

/// Exhaustive mapping from `noble_pcc_self::types::AdmitErrorKind` to `AbiStatus` (zero wildcards).
pub const fn map_minimal_admit_error_kind(kind: AdmitErrorKind) -> AbiStatus {
    match kind {
        AdmitErrorKind::LegacyUnreplayedRetired => AbiStatus::NpkgLegacyUnreplayedRetired,
        AdmitErrorKind::MissingEmbeddedNld1 => AbiStatus::NpkgV3MissingEmbeddedNld1,
        AdmitErrorKind::UnverifiedForbidden => AbiStatus::NpkgV3UnverifiedForbidden,
        AdmitErrorKind::ProofTampered => AbiStatus::NpkgV3ProofTampered,
        AdmitErrorKind::ArtifactBindingMismatch => AbiStatus::NpkgV3ArtifactBindingMismatch,
        AdmitErrorKind::SpecIdMismatch => AbiStatus::NpkgSpecIdMismatch,
        AdmitErrorKind::ReplayFailed => AbiStatus::Nld1KernelRejected,
        AdmitErrorKind::UnboundStatement => AbiStatus::NpkgV3UnboundStatement,
        AdmitErrorKind::BindingRequired => AbiStatus::NpkgV3BindingRequired,
        AdmitErrorKind::CodeBindingMismatch => AbiStatus::NpkgV3CodeBindingMismatch,
        AdmitErrorKind::CodeNotReferenced => AbiStatus::NpkgV3CodeNotReferenced,
        AdmitErrorKind::MeaningClosureMismatch => AbiStatus::NpkgV3MeaningClosureMismatch,
        AdmitErrorKind::SecondaryContainerForbidden => AbiStatus::SecondaryContainerForbidden,
        AdmitErrorKind::LmsSignatureInvalid => AbiStatus::NpkgLmsSignatureInvalid,
        AdmitErrorKind::DevKeyForbidden => AbiStatus::ReleaseDevKeyForbidden,
        AdmitErrorKind::StructuralInvalid => AbiStatus::NpkgInvalidMetadata,
        AdmitErrorKind::ElfWxViolation => AbiStatus::NpkgElfInvalid,
        AdmitErrorKind::RxGapUnverified => AbiStatus::NpkgPaddingTamper,
    }
}

/// Strict NULL/length hygiene helper for required byte slices:
/// - `(NULL, _)` -> `NullArg`
/// - `(non-NULL, 0)` -> `InvalidArg`
/// - `len > max_len` -> `too_large_err`
unsafe fn borrow_strict_required_bytes<'a>(
    ptr: *const u8,
    len: usize,
    max_len: usize,
    too_large_err: AbiStatus,
) -> Result<&'a [u8], AbiStatus> {
    if ptr.is_null() {
        return Err(AbiStatus::NullArg);
    }
    if len == 0 {
        return Err(AbiStatus::InvalidArg);
    }
    if len > max_len {
        return Err(too_large_err);
    }
    check_ptr_range(ptr as usize, len)?;
    Ok(unsafe { slice::from_raw_parts(ptr, len) })
}

/// Strict NULL/length hygiene helper for optional byte slices:
/// - `(NULL, >0)` -> `NullArg`
/// - `(non-NULL, 0)` -> `InvalidArg`
/// - `(NULL, 0)` -> `Ok(None)`
unsafe fn borrow_strict_optional_bytes<'a>(
    ptr: *const u8,
    len: usize,
    max_len: usize,
) -> Result<Option<&'a [u8]>, AbiStatus> {
    if ptr.is_null() {
        if len != 0 {
            return Err(AbiStatus::NullArg);
        }
        return Ok(None);
    }
    if len == 0 {
        return Err(AbiStatus::InvalidArg);
    }
    if len > max_len {
        return Err(AbiStatus::LenOverflow);
    }
    check_ptr_range(ptr as usize, len)?;
    Ok(Some(unsafe { slice::from_raw_parts(ptr, len) }))
}

unsafe fn borrow_optional_digest32(ptr: *const u8) -> Result<Option<[u8; 32]>, AbiStatus> {
    if ptr.is_null() {
        return Ok(None);
    }
    check_ptr_range(ptr as usize, 32)?;
    let raw = unsafe { slice::from_raw_parts(ptr, 32) };
    let mut out = [0u8; 32];
    out.copy_from_slice(raw);
    Ok(Some(out))
}

unsafe fn parse_expected_statements_abi(
    ptr: *const NobleMinimalExpectedStmtDesc,
    count: usize,
) -> Result<Option<BTreeMap<(String, String), ExpectedStatement>>, AbiStatus> {
    if ptr.is_null() {
        if count != 0 {
            return Err(AbiStatus::NullArg);
        }
        return Ok(None);
    }
    if count == 0 {
        return Err(AbiStatus::InvalidArg);
    }
    if count > MAX_MINIMAL_EXPECTED_STMTS {
        return Err(AbiStatus::LenOverflow);
    }
    let total_bytes = count
        .checked_mul(size_of::<NobleMinimalExpectedStmtDesc>())
        .ok_or(AbiStatus::LenOverflow)?;
    check_ptr_range(ptr as usize, total_bytes)?;

    let mut out: BTreeMap<(String, String), ExpectedStatement> = BTreeMap::new();
    for idx in 0..count {
        let desc = unsafe { ptr.add(idx).read_unaligned() };
        let NobleMinimalExpectedStmtDesc {
            isa_wire_id,
            sym_name_len,
            sym_name,
            canonical_stmt_blake3,
        } = desc;
        let isa = MinimalIsaProfile::from_wire_id(isa_wire_id).ok_or(AbiStatus::NpkgUnknownIsa)?;
        let nlen = usize::try_from(sym_name_len).map_err(|_| AbiStatus::InvalidArg)?;
        if nlen == 0 || nlen > sym_name.len() {
            return Err(AbiStatus::InvalidArg);
        }
        // Fail closed on dirty non-zero padding bytes after `sym_name_len`.
        for &pad in &sym_name[nlen..] {
            if pad != 0 {
                return Err(AbiStatus::InvalidArg);
            }
        }
        let name_str =
            core::str::from_utf8(&sym_name[..nlen]).map_err(|_| AbiStatus::InvalidArg)?;
        if name_str.bytes().any(|b| b == 0) {
            return Err(AbiStatus::InvalidArg);
        }
        let key = (String::from(isa.as_str()), String::from(name_str));
        if out
            .insert(
                key,
                ExpectedStatement::from_canonical_blake3(canonical_stmt_blake3),
            )
            .is_some()
        {
            return Err(AbiStatus::NpkgDuplicateSymbol);
        }
    }
    Ok(Some(out))
}

/// Deterministic `#![no_std]` binary encoder for `MinimalBaseCheckpoint` (`NBCP` v1).
pub fn encode_minimal_base_checkpoint_wire(cp: &MinimalBaseCheckpoint) -> Result<Vec<u8>, AbiStatus> {
    let MinimalBaseCheckpoint {
        base_closure_blake3,
        base_decl_count,
        base_permitted_axiom_mask,
        base_levels,
        base_exprs,
        base_env,
        base_decl_names,
        env_cfg,
    } = cp;
    let CicEnvConfig {
        nat_name,
        nat_const_expr,
        nat_pinned,
        string_name,
        string_const_expr,
        string_pinned,
    } = *env_cfg;

    if base_levels.len() > MAX_BASE_CHECKPOINT_ITEMS
        || base_exprs.len() > MAX_BASE_CHECKPOINT_ITEMS
        || base_env.len() > MAX_BASE_CHECKPOINT_ITEMS
        || base_decl_names.len() > MAX_BASE_CHECKPOINT_ITEMS
    {
        return Err(AbiStatus::LenOverflow);
    }

    let mut buf = Vec::new();
    buf.extend_from_slice(&NBCP_V1_MAGIC);
    buf.extend_from_slice(base_closure_blake3);
    buf.extend_from_slice(&base_decl_count.to_le_bytes());
    buf.push(*base_permitted_axiom_mask);
    buf.push(u8::from(nat_pinned));
    buf.push(u8::from(string_pinned));
    buf.push(0u8);
    buf.extend_from_slice(&nat_name.to_le_bytes());
    buf.extend_from_slice(&nat_const_expr.to_le_bytes());
    buf.extend_from_slice(&string_name.to_le_bytes());
    buf.extend_from_slice(&string_const_expr.to_le_bytes());

    buf.extend_from_slice(&(base_levels.len() as u32).to_le_bytes());
    for lvl in base_levels {
        let LevelNode { kind, a, b } = *lvl;
        let kbyte = match kind {
            LevelNodeKind::Zero => 0u8,
            LevelNodeKind::Succ => 1u8,
            LevelNodeKind::Max => 2u8,
            LevelNodeKind::IMax => 3u8,
            LevelNodeKind::Param => 4u8,
        };
        buf.push(kbyte);
        buf.extend_from_slice(&[0u8; 3]);
        buf.extend_from_slice(&a.to_le_bytes());
        buf.extend_from_slice(&b.to_le_bytes());
    }

    buf.extend_from_slice(&(base_exprs.len() as u32).to_le_bytes());
    for ex in base_exprs {
        let CicExprNode { kind, a, b, c } = *ex;
        let kbyte = match kind {
            CicExprKind::BVar => 0u8,
            CicExprKind::Sort => 1u8,
            CicExprKind::Const => 2u8,
            CicExprKind::App => 3u8,
            CicExprKind::Lam => 4u8,
            CicExprKind::ForallE => 5u8,
            CicExprKind::LetE => 6u8,
            CicExprKind::LitNat => 7u8,
            CicExprKind::LitStr => 8u8,
            CicExprKind::Proj => 9u8,
        };
        buf.push(kbyte);
        buf.extend_from_slice(&[0u8; 3]);
        buf.extend_from_slice(&a.to_le_bytes());
        buf.extend_from_slice(&b.to_le_bytes());
        buf.extend_from_slice(&c.to_le_bytes());
    }

    buf.extend_from_slice(&(base_env.len() as u32).to_le_bytes());
    for entry in base_env {
        let CicDeclEntry {
            name,
            kind,
            level_params_len,
            type_expr,
            value_expr,
            axiom_permitted,
            quot_eq_single_ctor,
            ind_mutual_scc_valid,
            ind_ctors_strictly_positive,
            ctor_parent_ind,
            is_struct_proj_target,
            rec_rules_valid,
        } = *entry;
        let kbyte = match kind {
            DriverDeclKind::Axiom => 0u8,
            DriverDeclKind::Def => 1u8,
            DriverDeclKind::Thm => 2u8,
            DriverDeclKind::Opaque => 3u8,
            DriverDeclKind::Quot => 4u8,
            DriverDeclKind::Ind => 5u8,
            DriverDeclKind::Ctor => 6u8,
            DriverDeclKind::Rec => 7u8,
        };
        let mut flags = 0u8;
        if axiom_permitted {
            flags |= 1 << 0;
        }
        if quot_eq_single_ctor {
            flags |= 1 << 1;
        }
        if ind_mutual_scc_valid {
            flags |= 1 << 2;
        }
        if ind_ctors_strictly_positive {
            flags |= 1 << 3;
        }
        if is_struct_proj_target {
            flags |= 1 << 4;
        }
        if rec_rules_valid {
            flags |= 1 << 5;
        }
        let (has_val, val_expr) = match value_expr {
            Some(v) => (1u8, v),
            None => (0u8, 0u32),
        };
        buf.extend_from_slice(&name.to_le_bytes());
        buf.push(kbyte);
        buf.push(flags);
        buf.extend_from_slice(&[0u8; 2]);
        buf.extend_from_slice(&level_params_len.to_le_bytes());
        buf.extend_from_slice(&type_expr.to_le_bytes());
        buf.push(has_val);
        buf.extend_from_slice(&[0u8; 3]);
        buf.extend_from_slice(&val_expr.to_le_bytes());
        buf.extend_from_slice(&ctor_parent_ind.to_le_bytes());
    }

    buf.extend_from_slice(&(base_decl_names.len() as u32).to_le_bytes());
    for (name, &id) in base_decl_names {
        let nb = name.as_bytes();
        let nlen = u32::try_from(nb.len()).map_err(|_| AbiStatus::LenOverflow)?;
        buf.extend_from_slice(&id.to_le_bytes());
        buf.extend_from_slice(&nlen.to_le_bytes());
        buf.extend_from_slice(nb);
    }

    if buf.len() > MAX_BASE_CHECKPOINT_WIRE_BYTES {
        return Err(AbiStatus::LenOverflow);
    }
    Ok(buf)
}

struct WireReader<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> WireReader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], AbiStatus> {
        let end = self.pos.checked_add(n).ok_or(AbiStatus::Nld1BaseInvalid)?;
        let s = self
            .bytes
            .get(self.pos..end)
            .ok_or(AbiStatus::Nld1BaseInvalid)?;
        self.pos = end;
        Ok(s)
    }

    fn u8(&mut self) -> Result<u8, AbiStatus> {
        Ok(self.take(1)?[0])
    }

    fn bool_u8(&mut self) -> Result<bool, AbiStatus> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(AbiStatus::Nld1BaseInvalid),
        }
    }

    fn u32_le(&mut self) -> Result<u32, AbiStatus> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn arr32(&mut self) -> Result<[u8; 32], AbiStatus> {
        let b = self.take(32)?;
        let mut out = [0u8; 32];
        out.copy_from_slice(b);
        Ok(out)
    }

    fn zero_bytes(&mut self, n: usize) -> Result<(), AbiStatus> {
        for &b in self.take(n)? {
            if b != 0 {
                return Err(AbiStatus::Nld1BaseInvalid);
            }
        }
        Ok(())
    }
}

/// Fail-closed `#![no_std]` binary decoder for `MinimalBaseCheckpoint` (`NBCP` v1).
pub fn decode_minimal_base_checkpoint_wire(wire: &[u8]) -> Result<MinimalBaseCheckpoint, AbiStatus> {
    if wire.len() > MAX_BASE_CHECKPOINT_WIRE_BYTES {
        return Err(AbiStatus::Nld1TooLarge);
    }
    let mut r = WireReader { bytes: wire, pos: 0 };
    if r.take(8)? != NBCP_V1_MAGIC {
        return Err(AbiStatus::Nld1BaseInvalid);
    }
    let base_closure_blake3 = r.arr32()?;
    let base_decl_count = r.u32_le()?;
    let base_permitted_axiom_mask = r.u8()?;
    if (base_permitted_axiom_mask & !0x07) != 0 {
        return Err(AbiStatus::Nld1BaseInvalid);
    }
    let nat_pinned = r.bool_u8()?;
    let string_pinned = r.bool_u8()?;
    r.zero_bytes(1)?;
    let nat_name = r.u32_le()?;
    let nat_const_expr = r.u32_le()?;
    let string_name = r.u32_le()?;
    let string_const_expr = r.u32_le()?;

    let levels_len = r.u32_le()? as usize;
    if levels_len > MAX_BASE_CHECKPOINT_ITEMS {
        return Err(AbiStatus::Nld1BaseInvalid);
    }
    let mut base_levels = Vec::with_capacity(levels_len);
    for _ in 0..levels_len {
        let kbyte = r.u8()?;
        r.zero_bytes(3)?;
        let a = r.u32_le()?;
        let b = r.u32_le()?;
        let node = match kbyte {
            0 => {
                if a != 0 || b != 0 {
                    return Err(AbiStatus::Nld1BaseInvalid);
                }
                level_node_zero()
            }
            1 => {
                if b != 0 {
                    return Err(AbiStatus::Nld1BaseInvalid);
                }
                level_node_succ(a)
            }
            2 => level_node_max(a, b),
            3 => level_node_imax(a, b),
            4 => {
                if b != 0 {
                    return Err(AbiStatus::Nld1BaseInvalid);
                }
                level_node_param(a)
            }
            _ => return Err(AbiStatus::Nld1BaseInvalid),
        };
        base_levels.push(node);
    }

    let exprs_len = r.u32_le()? as usize;
    if exprs_len > MAX_BASE_CHECKPOINT_ITEMS {
        return Err(AbiStatus::Nld1BaseInvalid);
    }
    let mut base_exprs = Vec::with_capacity(exprs_len);
    for _ in 0..exprs_len {
        let kbyte = r.u8()?;
        r.zero_bytes(3)?;
        let a = r.u32_le()?;
        let b = r.u32_le()?;
        let c = r.u32_le()?;
        let kind = match kbyte {
            0 => CicExprKind::BVar,
            1 => CicExprKind::Sort,
            2 => CicExprKind::Const,
            3 => CicExprKind::App,
            4 => CicExprKind::Lam,
            5 => CicExprKind::ForallE,
            6 => CicExprKind::LetE,
            7 => CicExprKind::LitNat,
            8 => CicExprKind::LitStr,
            9 => CicExprKind::Proj,
            _ => return Err(AbiStatus::Nld1BaseInvalid),
        };
        base_exprs.push(CicExprNode { kind, a, b, c });
    }

    let env_len = r.u32_le()? as usize;
    if env_len > MAX_BASE_CHECKPOINT_ITEMS {
        return Err(AbiStatus::Nld1BaseInvalid);
    }
    let mut base_env = Vec::with_capacity(env_len);
    for _ in 0..env_len {
        let name = r.u32_le()?;
        let kbyte = r.u8()?;
        let flags = r.u8()?;
        if (flags & !0x3f) != 0 {
            return Err(AbiStatus::Nld1BaseInvalid);
        }
        r.zero_bytes(2)?;
        let level_params_len = r.u32_le()?;
        let type_expr = r.u32_le()?;
        let has_val = r.bool_u8()?;
        r.zero_bytes(3)?;
        let val_expr = r.u32_le()?;
        let ctor_parent_ind = r.u32_le()?;
        if !has_val && val_expr != 0 {
            return Err(AbiStatus::Nld1BaseInvalid);
        }
        let kind = match kbyte {
            0 => DriverDeclKind::Axiom,
            1 => DriverDeclKind::Def,
            2 => DriverDeclKind::Thm,
            3 => DriverDeclKind::Opaque,
            4 => DriverDeclKind::Quot,
            5 => DriverDeclKind::Ind,
            6 => DriverDeclKind::Ctor,
            7 => DriverDeclKind::Rec,
            _ => return Err(AbiStatus::Nld1BaseInvalid),
        };
        base_env.push(CicDeclEntry {
            name,
            kind,
            level_params_len,
            type_expr,
            value_expr: if has_val { Some(val_expr) } else { None },
            axiom_permitted: (flags & (1 << 0)) != 0,
            quot_eq_single_ctor: (flags & (1 << 1)) != 0,
            ind_mutual_scc_valid: (flags & (1 << 2)) != 0,
            ind_ctors_strictly_positive: (flags & (1 << 3)) != 0,
            ctor_parent_ind,
            is_struct_proj_target: (flags & (1 << 4)) != 0,
            rec_rules_valid: (flags & (1 << 5)) != 0,
        });
    }

    let names_len = r.u32_le()? as usize;
    if names_len > MAX_BASE_CHECKPOINT_ITEMS {
        return Err(AbiStatus::Nld1BaseInvalid);
    }
    let mut base_decl_names = BTreeMap::new();
    for _ in 0..names_len {
        let id = r.u32_le()?;
        let nlen = r.u32_le()? as usize;
        if nlen == 0 || nlen > 4_096 {
            return Err(AbiStatus::Nld1BaseInvalid);
        }
        let raw = r.take(nlen)?;
        let s = core::str::from_utf8(raw).map_err(|_| AbiStatus::Nld1BaseInvalid)?;
        if base_decl_names.insert(String::from(s), id).is_some() {
            return Err(AbiStatus::Nld1BaseInvalid);
        }
    }

    if r.pos != wire.len() {
        return Err(AbiStatus::Nld1TrailingBytes);
    }

    Ok(MinimalBaseCheckpoint {
        base_closure_blake3,
        base_decl_count,
        base_permitted_axiom_mask,
        base_levels,
        base_exprs,
        base_env,
        base_decl_names,
        env_cfg: CicEnvConfig {
            nat_name,
            nat_const_expr,
            nat_pinned,
            string_name,
            string_const_expr,
            string_pinned,
        },
    })
}

/// Production runtime minimal-admitter C-ABI cutover entry point.
///
/// Routes directly through `#![no_std]` `noble_pcc_self::admit_npkg_v3` with ZERO
/// `noble-pcc` / `noble-witness-check` / `noble-verify-core` admission glue.
#[no_mangle]
pub unsafe extern "C" fn noble_verify_abi_admit_npkg_v3_minimal(
    npkg_ptr: *const u8,
    npkg_len: usize,
    base_checkpoint_ptr: *const u8,
    base_checkpoint_len: usize,
    auth_mode: u32,
    expected_spec_id_32: *const u8,
    expected_exec_text_blake3_32: *const u8,
    expected_artifact_blake3_32: *const u8,
    pubkey_ptr: *const u8,
    pubkey_len: usize,
    sig_ptr: *const u8,
    sig_len: usize,
    expected_stmts_ptr: *const NobleMinimalExpectedStmtDesc,
    expected_stmts_count: usize,
    out: *mut NobleMinimalAdmitOut,
) -> i32 {
    run_abi_boundary(|| {
        if !out.is_null() {
            unsafe {
                write_optional_out(out, NobleMinimalAdmitOut::zeroed())?;
            }
        }

        // 1. Strict NULL/length hygiene on every buffer pair.
        let npkg_bytes = unsafe {
            borrow_strict_required_bytes(
                npkg_ptr,
                npkg_len,
                NPKG_MAX_FILE_BYTES as usize,
                AbiStatus::NpkgTooLarge,
            )
        }?;
        let base_wire = unsafe {
            borrow_strict_required_bytes(
                base_checkpoint_ptr,
                base_checkpoint_len,
                MAX_BASE_CHECKPOINT_WIRE_BYTES,
                AbiStatus::Nld1TooLarge,
            )
        }?;
        let exp_spec = unsafe { borrow_optional_digest32(expected_spec_id_32) }?;
        let exp_exec = unsafe { borrow_optional_digest32(expected_exec_text_blake3_32) }?;
        let exp_art = unsafe { borrow_optional_digest32(expected_artifact_blake3_32) }?;
        let pubkey_opt =
            unsafe { borrow_strict_optional_bytes(pubkey_ptr, pubkey_len, MAX_MINIMAL_PQC_BYTES) }?;
        let sig_opt =
            unsafe { borrow_strict_optional_bytes(sig_ptr, sig_len, MAX_MINIMAL_PQC_BYTES) }?;
        let expected_stmts_opt =
            unsafe { parse_expected_statements_abi(expected_stmts_ptr, expected_stmts_count) }?;

        // 2. Construct strict authentication policy (reject ambiguous auth arguments).
        let auth = match auth_mode {
            NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC => {
                if pubkey_opt.is_some() || sig_opt.is_some() {
                    return Err(AbiStatus::InvalidArg);
                }
                let expected_spec_id = exp_spec.ok_or(AbiStatus::NullArg)?;
                AdmitAuth::KeylessPinnedSpec {
                    expected_spec_id,
                    expected_exec_text_blake3: exp_exec,
                    expected_artifact_blake3: exp_art,
                }
            }
            NOBLE_MINIMAL_AUTH_LMS_V3 => {
                let pubkey_bytes = pubkey_opt.ok_or(AbiStatus::NullArg)?;
                let sig_bytes = sig_opt.ok_or(AbiStatus::NullArg)?;
                AdmitAuth::LmsV3 {
                    pubkey_bytes,
                    sig_bytes,
                }
            }
            NOBLE_MINIMAL_AUTH_HSS_L2_V3 => {
                let pubkey_bytes = pubkey_opt.ok_or(AbiStatus::NullArg)?;
                let sig_bytes = sig_opt.ok_or(AbiStatus::NullArg)?;
                AdmitAuth::HssL2V3 {
                    pubkey_bytes,
                    sig_bytes,
                }
            }
            _ => return Err(AbiStatus::InvalidArg),
        };

        // 3. Decode `#![no_std]` NBCP v1 base checkpoint and invoke `noble_pcc_self::admit_npkg_v3`.
        let base_checkpoint = decode_minimal_base_checkpoint_wire(base_wire)?;
        let policy = AdmitPolicy {
            base_checkpoint: &base_checkpoint,
            expected_statements: expected_stmts_opt.as_ref(),
            expected_symbol_spec_ids: None,
            limits: DriverLimits {
                max_steps: 100_000,
                max_depth: 512,
                max_expr_nodes: 65_536,
                max_decls: 4_096,
            },
            fuel: 64,
        };

        match admit_npkg_v3(npkg_bytes, &auth, &policy) {
            AdmitDecision::Admitted(rcpt) => {
                // Enforce optional extra digest pins even in LMS/HSS modes.
                if let Some(es) = exp_spec {
                    if !ct_root_eq(rcpt.spec_id(), &es) {
                        return Err(AbiStatus::NpkgSpecIdMismatch);
                    }
                }
                if let Some(ee) = exp_exec {
                    if !ct_root_eq(rcpt.exec_text_blake3(), &ee) {
                        return Err(AbiStatus::NpkgExecTextHashMismatch);
                    }
                }
                if let Some(ea) = exp_art {
                    if !ct_root_eq(rcpt.artifact_blake3(), &ea) {
                        return Err(AbiStatus::NpkgArtifactHashMismatch);
                    }
                }
                // Honest single-kernel receipt invariant: NEVER claim independent multi-kernel!
                if rcpt.is_independent_kernel_verified() {
                    return Err(AbiStatus::InternalPanic);
                }

                let mut total_decls: u32 = 0;
                let mut total_thms: u32 = 0;
                let mut total_defs: u32 = 0;
                for sym in rcpt.replayed_symbols() {
                    let dr = sym.delta_receipt();
                    let d_decls = u32::try_from(dr.delta_checked_decls)
                        .map_err(|_| AbiStatus::LenOverflow)?;
                    let d_thms = u32::try_from(dr.delta_checked_theorems)
                        .map_err(|_| AbiStatus::LenOverflow)?;
                    let d_defs = u32::try_from(dr.delta_checked_defs)
                        .map_err(|_| AbiStatus::LenOverflow)?;
                    total_decls = total_decls.saturating_add(d_decls);
                    total_thms = total_thms.saturating_add(d_thms);
                    total_defs = total_defs.saturating_add(d_defs);
                }
                let auth_kind = match rcpt.auth_verdict() {
                    MinimalAuthVerdict::KeylessPinnedSpec => NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC,
                    MinimalAuthVerdict::LmsVerified(_) => NOBLE_MINIMAL_AUTH_LMS_V3,
                    MinimalAuthVerdict::HssL2Verified(_) => NOBLE_MINIMAL_AUTH_HSS_L2_V3,
                };
                let sym_cnt = u32::try_from(rcpt.replayed_symbols().len())
                    .map_err(|_| AbiStatus::LenOverflow)?;
                let summary = NobleMinimalAdmitOut {
                    admitted: 1u32,
                    is_independent_kernel_verified: u32::from(
                        rcpt.is_independent_kernel_verified(),
                    ),
                    live_replayed: u32::from(rcpt.live_replayed()),
                    statement_bound: u32::from(rcpt.statement_bound()),
                    auth_kind,
                    replayed_symbol_count: sym_cnt,
                    delta_checked_decls: total_decls,
                    delta_checked_theorems: total_thms,
                    delta_checked_defs: total_defs,
                    reserved: 0u32,
                    spec_id: *rcpt.spec_id(),
                    contract_id: *rcpt.contract_id(),
                    abi_id: *rcpt.abi_id(),
                    artifact_blake3: *rcpt.artifact_blake3(),
                    exec_text_blake3: *rcpt.exec_text_blake3(),
                    proof_table_blake3: *rcpt.proof_table_blake3(),
                };
                unsafe { write_optional_out(out, summary) }?;
                Ok(())
            }
            AdmitDecision::UnboundRejected(rej) => {
                if rej.code == noble_pcc_self::types::E_NPKG_V3_BINDING_REQUIRED {
                    // Replayed, but the minimal admitter cannot bind theorems to bytes (C1/C2).
                    Err(AbiStatus::NpkgV3BindingRequired)
                } else {
                    Err(AbiStatus::NpkgV3UnboundStatement)
                }
            }
            AdmitDecision::Denied(err) => Err(map_minimal_admit_error_kind(err.kind)),
        }
    })
}

