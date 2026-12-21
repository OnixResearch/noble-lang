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

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use core::ptr;
    use noble_pcc_elf_core::blake3_core::{
        blake3_hash_256, blake3_hash_domain_nul_payload, Blake3CoreHasher,
    };
    use noble_pcc_elf_core::elf64_loader::{
        ELF64_EHDR_SIZE, ELF64_PHENTSIZE, ELFCLASS64, ELFDATA2LSB, ELF_MAGIC, EM_X86_64, ET_EXEC,
        EV_CURRENT, PF_R, PF_W, PF_X, PT_GNU_STACK, PT_LOAD,
    };
    use noble_pcc_elf_core::npkg_header_core::{
        NPKG_FLAG_HAS_PROOF_TABLE, NPKG_MAGIC_V3, NPKG_PROOF_ENTRY_BYTES,
        NPKG_PROOF_TABLE_HEADER_BYTES, NPKG_PROOF_TABLE_MAGIC, NPKG_V3_DEPTH_SPEC_VERIFIED,
        NPKG_V3_HEADER_SIZE, NPKG_VERSION_V3,
    };
    use noble_pcc_elf_core::pqc_lms_core::{
        lmots_chain_step, lmots_derive_kc, lmots_q_with_cksm, lms_internal_hash, lms_leaf_hash,
        lms_max_leaves, shake256_32, CoreLmsTreeHeight, D_MESG, HSS_L2_LEVELS, HSS_L2_NSP,
        LMOTS_P, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
    };
    use noble_pcc_self::auth::{canonical_v3_signing_message, DEV_CI_LMS_PUBKEY_BLAKE3};
    use noble_pcc_self::nld1_cic::{compute_canonical_expr_blake3, decode_nld1_wire};
    use noble_pcc_self::npkg_v3::verify_npkg_v3_structure;

    const BASE_B3: [u8; 32] = [0x42u8; 32];
    const BASE_DECLS: u32 = 4;

    fn test_checkpoint() -> MinimalBaseCheckpoint {
        let base_levels = alloc::vec![level_node_zero(), level_node_succ(0), level_node_succ(1)];
        let base_exprs = alloc::vec![
            CicExprNode { kind: CicExprKind::Sort, a: 0, b: 1, c: 0 },
            CicExprNode { kind: CicExprKind::Sort, a: 1, b: 2, c: 0 },
            CicExprNode { kind: CicExprKind::Sort, a: 2, b: 2, c: 0 },
            CicExprNode { kind: CicExprKind::Const, a: 1, b: 0, c: 0 },
            CicExprNode { kind: CicExprKind::Const, a: 2, b: 0, c: 0 },
            CicExprNode { kind: CicExprKind::ForallE, a: 3, b: 3, c: 0 },
        ];
        let mk_ax = |name: u32, ty: u32| CicDeclEntry {
            name,
            kind: DriverDeclKind::Axiom,
            level_params_len: 0,
            type_expr: ty,
            value_expr: None,
            axiom_permitted: true,
            quot_eq_single_ctor: false,
            ind_mutual_scc_valid: true,
            ind_ctors_strictly_positive: true,
            ctor_parent_ind: 0,
            is_struct_proj_target: false,
            rec_rules_valid: false,
        };
        let base_env = alloc::vec![mk_ax(4, 3), mk_ax(3, 5), mk_ax(2, 0), mk_ax(1, 0)];
        let mut base_decl_names = BTreeMap::new();
        base_decl_names.insert(String::from("P"), 1);
        base_decl_names.insert(String::from("False"), 2);
        base_decl_names.insert(String::from("f"), 3);
        base_decl_names.insert(String::from("p"), 4);
        MinimalBaseCheckpoint {
            base_closure_blake3: BASE_B3,
            base_decl_count: BASE_DECLS,
            base_permitted_axiom_mask: 0,
            base_levels,
            base_exprs,
            base_env,
            base_decl_names,
            env_cfg: CicEnvConfig {
                nat_name: 100,
                nat_const_expr: 0,
                nat_pinned: false,
                string_name: 101,
                string_const_expr: 0,
                string_pinned: false,
            },
        }
    }

    fn push_var_u32(out: &mut Vec<u8>, mut v: u32) {
        loop {
            let mut b = (v & 0x7f) as u8;
            v >>= 7;
            if v != 0 {
                b |= 0x80;
            }
            out.push(b);
            if v == 0 {
                break;
            }
        }
    }

    fn build_valid_nld1(thm_name: &str) -> Vec<u8> {
        let mut p = Vec::new();
        for s in ["P", "f", "p", thm_name] {
            push_var_u32(&mut p, s.len() as u32);
            p.extend_from_slice(s.as_bytes());
        }
        for idx in 0..4u32 {
            p.push(1);
            push_var_u32(&mut p, 0);
            push_var_u32(&mut p, idx);
        }
        p.push(2); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0);
        p.push(2); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0);
        p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0);
        p.push(3); push_var_u32(&mut p, 1); push_var_u32(&mut p, 2);
        p.push(2); push_var_u32(&mut p, 4); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 3);

        let mut wire = Vec::with_capacity(96 + p.len());
        wire.extend_from_slice(b"NLD1");
        wire.extend_from_slice(&1u16.to_le_bytes());
        wire.extend_from_slice(&0u16.to_le_bytes());
        wire.extend_from_slice(&BASE_B3);
        wire.extend_from_slice(&BASE_DECLS.to_le_bytes());
        wire.extend_from_slice(&1u32.to_le_bytes());
        wire.extend_from_slice(&4u32.to_le_bytes());
        wire.extend_from_slice(&4u32.to_le_bytes());
        wire.extend_from_slice(&0u32.to_le_bytes());
        wire.extend_from_slice(&4u32.to_le_bytes());
        wire.extend_from_slice(&[0u8; 32]);
        wire.extend_from_slice(&p);

        let mut h = Blake3CoreHasher::new();
        h.update(b"noble-lean-delta-export/v1");
        h.update(&[0u8]);
        h.update(&wire[..64]);
        h.update(&wire[96..]);
        let d = h.finalize();
        wire[64..96].copy_from_slice(&d);
        wire
    }

    fn build_valid_npkg_v3_single(spec_id: [u8; 32], sym_name: &str, thm_name: &str, nld1: &[u8]) -> Vec<u8> {
        let code = [0x48u8, 0x31, 0xc0, 0xc3];
        let mut exec_text = alloc::vec![0x90u8; 16];
        exec_text[0..4].copy_from_slice(&code);

        // ELF64 ET_EXEC with PT_LOAD(PF_R|PF_X) == exec_text + PT_GNU_STACK(RW)
        let p_off: usize = 0x1000;
        let mut elf = alloc::vec![0u8; p_off + exec_text.len()];
        elf[0..4].copy_from_slice(&ELF_MAGIC);
        elf[4] = ELFCLASS64;
        elf[5] = ELFDATA2LSB;
        elf[6] = EV_CURRENT;
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_X86_64.to_le_bytes());
        elf[20..24].copy_from_slice(&(EV_CURRENT as u32).to_le_bytes());
        let entry: u64 = 0x2000;
        elf[24..32].copy_from_slice(&entry.to_le_bytes());
        elf[32..40].copy_from_slice(&64u64.to_le_bytes());
        elf[52..54].copy_from_slice(&(ELF64_EHDR_SIZE as u16).to_le_bytes());
        elf[54..56].copy_from_slice(&ELF64_PHENTSIZE.to_le_bytes());
        elf[56..58].copy_from_slice(&2u16.to_le_bytes());
        let flen = exec_text.len() as u64;
        elf[64..68].copy_from_slice(&PT_LOAD.to_le_bytes());
        elf[68..72].copy_from_slice(&(PF_R | PF_X).to_le_bytes());
        elf[72..80].copy_from_slice(&(p_off as u64).to_le_bytes());
        elf[80..88].copy_from_slice(&entry.to_le_bytes());
        elf[88..96].copy_from_slice(&entry.to_le_bytes());
        elf[96..104].copy_from_slice(&flen.to_le_bytes());
        elf[104..112].copy_from_slice(&flen.to_le_bytes());
        elf[112..120].copy_from_slice(&0x1000u64.to_le_bytes());
        elf[120..124].copy_from_slice(&PT_GNU_STACK.to_le_bytes());
        elf[124..128].copy_from_slice(&(PF_R | PF_W).to_le_bytes());
        elf[p_off..p_off + exec_text.len()].copy_from_slice(&exec_text);

        let contract_id = [0x22u8; 32];
        let abi_id = [0x33u8; 32];
        let metadata = br#"{"schema":"noble-minimal-bridge-test/v1"}"#;
        let isa = MinimalIsaProfile::X86_64Baseline;

        let mut symtab = alloc::vec![0u8; 128];
        symtab[0..sym_name.len()].copy_from_slice(sym_name.as_bytes());
        symtab[64..68].copy_from_slice(&0u32.to_le_bytes());
        symtab[68..72].copy_from_slice(&4u32.to_le_bytes());
        symtab[72..76].copy_from_slice(&64u32.to_le_bytes());
        let isa_s = isa.as_str();
        symtab[80..80 + isa_s.len()].copy_from_slice(isa_s.as_bytes());

        let dir_end = (NPKG_PROOF_TABLE_HEADER_BYTES as usize) + (NPKG_PROOF_ENTRY_BYTES as usize);
        let mut proof_table = alloc::vec![0u8; dir_end];
        proof_table[0..8].copy_from_slice(&NPKG_PROOF_TABLE_MAGIC);
        proof_table[8..12].copy_from_slice(&1u32.to_le_bytes());
        let blob_off = (proof_table.len() + 7) & !7;
        proof_table.resize(blob_off, 0);
        proof_table.extend_from_slice(nld1);
        let art_b3 = blake3_hash_256(&exec_text[0..4]);
        let nld1_b3 = blake3_hash_256(nld1);
        proof_table[16..48].copy_from_slice(&spec_id);
        proof_table[48..80].copy_from_slice(&contract_id);
        proof_table[80..112].copy_from_slice(&abi_id);
        proof_table[112..144].copy_from_slice(&art_b3);
        proof_table[144..176].copy_from_slice(&nld1_b3);
        proof_table[176..184].copy_from_slice(&(blob_off as u64).to_le_bytes());
        proof_table[184..192].copy_from_slice(&(nld1.len() as u64).to_le_bytes());
        proof_table[192..196].copy_from_slice(&64u32.to_le_bytes());
        proof_table[196..200].copy_from_slice(&isa.wire_id().to_le_bytes());
        proof_table[200..204].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
        proof_table[208..208 + thm_name.len()].copy_from_slice(thm_name.as_bytes());
        let pt_aligned = (proof_table.len() + 7) & !7;
        proof_table.resize(pt_aligned, 0);

        let symtab_off = NPKG_V3_HEADER_SIZE as usize;
        let metadata_off = (symtab_off + symtab.len() + 7) & !7;
        let payload_off = (metadata_off + metadata.len() + 4095) & !4095;
        let exec_text_off = (payload_off + elf.len() + 4095) & !4095;
        let proof_table_off = (exec_text_off + exec_text.len() + 7) & !7;
        let total_len = proof_table_off + proof_table.len();

        let mut buf = alloc::vec![0u8; total_len];
        buf[symtab_off..symtab_off + symtab.len()].copy_from_slice(&symtab);
        buf[metadata_off..metadata_off + metadata.len()].copy_from_slice(metadata);
        buf[payload_off..payload_off + elf.len()].copy_from_slice(&elf);
        buf[exec_text_off..exec_text_off + exec_text.len()].copy_from_slice(&exec_text);
        buf[proof_table_off..proof_table_off + proof_table.len()].copy_from_slice(&proof_table);

        let flags: u32 = (1 << 0) | (1 << 3) | NPKG_FLAG_HAS_PROOF_TABLE;
        let payload_b3 = blake3_hash_256(&elf);
        let symtab_b3 = blake3_hash_256(&symtab);
        let metadata_b3 = blake3_hash_256(metadata);
        let exec_text_b3 = blake3_hash_256(&exec_text);
        let empty_b3 = blake3_hash_256(&[]);
        let proof_table_b3 = blake3_hash_256(&proof_table);

        buf[0..8].copy_from_slice(&NPKG_MAGIC_V3);
        buf[8..12].copy_from_slice(&NPKG_VERSION_V3.to_le_bytes());
        buf[12..16].copy_from_slice(&flags.to_le_bytes());
        buf[16..48].copy_from_slice(&spec_id);
        buf[48..80].copy_from_slice(&contract_id);
        buf[80..112].copy_from_slice(&abi_id);
        buf[112..144].copy_from_slice(&payload_b3);
        buf[144..152].copy_from_slice(&(symtab_off as u64).to_le_bytes());
        buf[152..156].copy_from_slice(&1u32.to_le_bytes());
        buf[156..160].copy_from_slice(&128u32.to_le_bytes());
        buf[160..168].copy_from_slice(&(metadata_off as u64).to_le_bytes());
        buf[168..176].copy_from_slice(&(metadata.len() as u64).to_le_bytes());
        buf[176..184].copy_from_slice(&(payload_off as u64).to_le_bytes());
        buf[184..192].copy_from_slice(&(elf.len() as u64).to_le_bytes());
        buf[192..200].copy_from_slice(&(exec_text_off as u64).to_le_bytes());
        buf[200..208].copy_from_slice(&(exec_text.len() as u64).to_le_bytes());
        buf[240..248].copy_from_slice(&(total_len as u64).to_le_bytes());
        buf[256..288].copy_from_slice(&symtab_b3);
        buf[288..320].copy_from_slice(&metadata_b3);
        buf[320..352].copy_from_slice(&payload_b3);
        buf[352..384].copy_from_slice(&exec_text_b3);
        buf[384..416].copy_from_slice(&empty_b3);
        buf[416..448].copy_from_slice(&empty_b3);
        buf[512..520].copy_from_slice(&(proof_table_off as u64).to_le_bytes());
        buf[520..528].copy_from_slice(&(proof_table.len() as u64).to_le_bytes());
        buf[528..532].copy_from_slice(&1u32.to_le_bytes());
        buf[532..536].copy_from_slice(&256u32.to_le_bytes());
        buf[536..540].copy_from_slice(&NPKG_V3_DEPTH_SPEC_VERIFIED.to_le_bytes());
        buf[544..576].copy_from_slice(&proof_table_b3);

        let mut ext = [0u8; 64];
        ext.copy_from_slice(&buf[512..576]);
        let ext_b3 = blake3_hash_domain_nul_payload(b"noble-npkg-v3-ext-hdr/v1", &ext);
        buf[448..480].copy_from_slice(&ext_b3);
        let hdr_b3 = blake3_hash_256(&buf[..480]);
        buf[480..512].copy_from_slice(&hdr_b3);
        buf
    }

    fn make_stmt_desc(isa: MinimalIsaProfile, sym: &str, digest: [u8; 32]) -> NobleMinimalExpectedStmtDesc {
        let mut sym_name = [0u8; 64];
        sym_name[..sym.len()].copy_from_slice(sym.as_bytes());
        NobleMinimalExpectedStmtDesc {
            isa_wire_id: isa.wire_id(),
            sym_name_len: sym.len() as u32,
            sym_name,
            canonical_stmt_blake3: digest,
        }
    }

    fn build_h5_tree(tree_i: [u8; 16], seed: [u8; 32], leaf_q: u32) -> (Vec<[u8; 32]>, [u8; 56]) {
        let max_leaves = lms_max_leaves(CoreLmsTreeHeight::H5);
        let mut nodes = alloc::vec![[0u8; 32]; (max_leaves as usize) * 2];
        for q in 0..max_leaves {
            let kc = if q == leaf_q {
                let q_be = q.to_be_bytes();
                let mut zs = [[0u8; 32]; LMOTS_P];
                for (i, slot) in zs.iter_mut().enumerate() {
                    let mut sbuf = [0u8; 55];
                    sbuf[0..16].copy_from_slice(&tree_i);
                    sbuf[16..20].copy_from_slice(&q_be);
                    sbuf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
                    sbuf[22] = 0xff;
                    sbuf[23..55].copy_from_slice(&seed);
                    let mut tmp = shake256_32(&sbuf);
                    for j in 0..255u8 {
                        tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
                    }
                    *slot = tmp;
                }
                lmots_derive_kc(&tree_i, &q_be, &zs)
            } else {
                let mut tag = [0u8; 52];
                tag[0..16].copy_from_slice(&tree_i);
                tag[16..20].copy_from_slice(&q.to_be_bytes());
                tag[20..52].copy_from_slice(&seed);
                shake256_32(&tag)
            };
            nodes[(max_leaves + q) as usize] = lms_leaf_hash(&tree_i, CoreLmsTreeHeight::H5, q, &kc);
        }
        for r in (1..max_leaves as usize).rev() {
            nodes[r] = lms_internal_hash(&tree_i, r as u32, &nodes[2 * r], &nodes[2 * r + 1]);
        }
        let mut pk = [0u8; 56];
        pk[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        pk[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        pk[8..24].copy_from_slice(&tree_i);
        pk[24..56].copy_from_slice(&nodes[1]);
        (nodes, pk)
    }

    fn sign_h5(nodes: &[[u8; 32]], tree_i: [u8; 16], seed: [u8; 32], q: u32, c: [u8; 32], msg: &[u8]) -> Vec<u8> {
        let q_be = q.to_be_bytes();
        let mut q_in = Vec::with_capacity(54 + msg.len());
        q_in.extend_from_slice(&tree_i);
        q_in.extend_from_slice(&q_be);
        q_in.extend_from_slice(&D_MESG);
        q_in.extend_from_slice(&c);
        q_in.extend_from_slice(msg);
        let q_hash = shake256_32(&q_in);
        let a = lmots_q_with_cksm(&q_hash);

        let mut sig = Vec::with_capacity(1292);
        sig.extend_from_slice(&q_be);
        sig.extend_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig.extend_from_slice(&c);
        for i in 0..LMOTS_P {
            let mut sbuf = [0u8; 55];
            sbuf[0..16].copy_from_slice(&tree_i);
            sbuf[16..20].copy_from_slice(&q_be);
            sbuf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
            sbuf[22] = 0xff;
            sbuf[23..55].copy_from_slice(&seed);
            let mut tmp = shake256_32(&sbuf);
            for j in 0..a[i] {
                tmp = lmots_chain_step(&tree_i, &q_be, i as u16, j, &tmp);
            }
            sig.extend_from_slice(&tmp);
        }
        sig.extend_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let mut idx = (lms_max_leaves(CoreLmsTreeHeight::H5) + q) as usize;
        for _ in 0..5 {
            sig.extend_from_slice(&nodes[idx ^ 1]);
            idx >>= 1;
        }
        sig
    }

    #[test]
    fn minimal_bridge_roundtrip_and_invariants() {
        let cp = test_checkpoint();
        let cp_wire = encode_minimal_base_checkpoint_wire(&cp).expect("encode NBCP v1");
        let cp_dec = decode_minimal_base_checkpoint_wire(&cp_wire).expect("decode NBCP v1");
        assert_eq!(cp, cp_dec);

        let nld1 = build_valid_nld1("thm_bridge_ok");
        let dec = decode_nld1_wire(&nld1).expect("decode nld1");
        let stmt_b3 = compute_canonical_expr_blake3(&dec, 0);
        let spec_id = [0x19u8; 32];
        let npkg = build_valid_npkg_v3_single(spec_id, "k_bridge", "thm_bridge_ok", &nld1);
        let stmt_desc = make_stmt_desc(MinimalIsaProfile::X86_64Baseline, "k_bridge", stmt_b3);

        // 1. Keyless pinned spec + bound statement -> OK, admitted=1, is_independent_kernel_verified=0!
        let mut out = NobleMinimalAdmitOut::zeroed();
        let rc = unsafe {
            noble_verify_abi_admit_npkg_v3_minimal(
                npkg.as_ptr(),
                npkg.len(),
                cp_wire.as_ptr(),
                cp_wire.len(),
                NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC,
                spec_id.as_ptr(),
                ptr::null(),
                ptr::null(),
                ptr::null(),
                0,
                ptr::null(),
                0,
                &stmt_desc,
                1,
                &mut out,
            )
        };
        // The minimal admitter replays every theorem but cannot bind it to the symbol's bytes
        // (audit C1/C2), so it never admits: -135 NpkgV3BindingRequired, zeroed receipt.
        assert_eq!(rc, AbiStatus::NpkgV3BindingRequired.as_i32());
        assert_eq!(out.admitted, 0);
        assert_eq!(out.is_independent_kernel_verified, 0);

        // 2. Unaligned input/output byte buffers (offset +1!) -> alignment-safe OK!
        let mut unaligned_in = alloc::vec![0u8; 1 + size_of::<NobleMinimalExpectedStmtDesc>()];
        let desc_bytes: [u8; size_of::<NobleMinimalExpectedStmtDesc>()] =
            unsafe { core::mem::transmute_copy(&stmt_desc) };
        unaligned_in[1..].copy_from_slice(&desc_bytes);
        let mut unaligned_out = alloc::vec![0u8; 1 + size_of::<NobleMinimalAdmitOut>()];
        let rc_ua = unsafe {
            noble_verify_abi_admit_npkg_v3_minimal(
                npkg.as_ptr(),
                npkg.len(),
                cp_wire.as_ptr(),
                cp_wire.len(),
                NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC,
                spec_id.as_ptr(),
                ptr::null(),
                ptr::null(),
                ptr::null(),
                0,
                ptr::null(),
                0,
                unaligned_in.as_ptr().add(1) as *const NobleMinimalExpectedStmtDesc,
                1,
                unaligned_out.as_mut_ptr().add(1) as *mut NobleMinimalAdmitOut,
            )
        };
        assert_eq!(rc_ua, AbiStatus::NpkgV3BindingRequired.as_i32());
        let out_ua: NobleMinimalAdmitOut = unsafe {
            (unaligned_out.as_ptr().add(1) as *const NobleMinimalAdmitOut).read_unaligned()
        };
        assert_eq!(out_ua, out);

        // 3. Unbound replay (`expected_stmts = (NULL, 0)`) -> DENIED with NpkgV3UnboundStatement (-134), out.admitted == 0!
        let mut out_ub = out;
        let rc_ub = unsafe {
            noble_verify_abi_admit_npkg_v3_minimal(
                npkg.as_ptr(),
                npkg.len(),
                cp_wire.as_ptr(),
                cp_wire.len(),
                NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC,
                spec_id.as_ptr(),
                ptr::null(),
                ptr::null(),
                ptr::null(),
                0,
                ptr::null(),
                0,
                ptr::null(),
                0,
                &mut out_ub,
            )
        };
        assert_eq!(rc_ub, AbiStatus::NpkgV3UnboundStatement.as_i32());
        assert_eq!(out_ub.admitted, 0);
        assert_eq!(out_ub.is_independent_kernel_verified, 0);

        // 4. Strict NULL/length hygiene: `(NULL, >0)` -> NullArg (-1), `(non-NULL, 0)` -> InvalidArg (-3)!
        assert_eq!(
            unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    ptr::null(), 16, cp_wire.as_ptr(), cp_wire.len(),
                    NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                    ptr::null(), 0, ptr::null(), 0, &stmt_desc, 1, ptr::null_mut(),
                )
            },
            AbiStatus::NullArg.as_i32()
        );
        assert_eq!(
            unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), 0, cp_wire.as_ptr(), cp_wire.len(),
                    NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                    ptr::null(), 0, ptr::null(), 0, &stmt_desc, 1, ptr::null_mut(),
                )
            },
            AbiStatus::InvalidArg.as_i32()
        );
        assert_eq!(
            unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), npkg.len(), ptr::null(), 16,
                    NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                    ptr::null(), 0, ptr::null(), 0, &stmt_desc, 1, ptr::null_mut(),
                )
            },
            AbiStatus::NullArg.as_i32()
        );
        assert_eq!(
            unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), 0,
                    NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                    ptr::null(), 0, ptr::null(), 0, &stmt_desc, 1, ptr::null_mut(),
                )
            },
            AbiStatus::InvalidArg.as_i32()
        );
        assert_eq!(
            unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                    NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                    ptr::null(), 56, ptr::null(), 0, &stmt_desc, 1, ptr::null_mut(),
                )
            },
            AbiStatus::NullArg.as_i32()
        );
        assert_eq!(
            unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                    NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                    spec_id.as_ptr(), 0, ptr::null(), 0, &stmt_desc, 1, ptr::null_mut(),
                )
            },
            AbiStatus::InvalidArg.as_i32()
        );
        assert_eq!(
            unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                    NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                    ptr::null(), 0, ptr::null(), 0, ptr::null(), 1, ptr::null_mut(),
                )
            },
            AbiStatus::NullArg.as_i32()
        );
        assert_eq!(
            unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                    NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                    ptr::null(), 0, ptr::null(), 0, &stmt_desc, 0, ptr::null_mut(),
                )
            },
            AbiStatus::InvalidArg.as_i32()
        );

        // 5. Wrong statement digest -> DENIED!
        let bad_stmt = make_stmt_desc(MinimalIsaProfile::X86_64Baseline, "k_bridge", [0xffu8; 32]);
        let rc_bad_stmt = unsafe {
            noble_verify_abi_admit_npkg_v3_minimal(
                npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                ptr::null(), 0, ptr::null(), 0, &bad_stmt, 1, ptr::null_mut(),
            )
        };
        assert_eq!(rc_bad_stmt, AbiStatus::Nld1KernelRejected.as_i32());

        // 6. SP 800-208 1-level LMS + 2-level HSS valid admission & unconditional DEV_CI_LMS_PUBKEY_BLAKE3 firewall!
        let st = verify_npkg_v3_structure(&npkg).expect("structure");
        let msg = canonical_v3_signing_message(&st.signing_inputs);
        let (l0_nodes, l0_pk) = build_h5_tree([0x1au8; 16], [0x2bu8; 32], 3);
        let lms_sig = sign_h5(&l0_nodes, [0x1au8; 16], [0x2bu8; 32], 3, [0x3cu8; 32], &msg);
        let mut out_lms = NobleMinimalAdmitOut::zeroed();
        let rc_lms = unsafe {
            noble_verify_abi_admit_npkg_v3_minimal(
                npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                NOBLE_MINIMAL_AUTH_LMS_V3, ptr::null(), ptr::null(), ptr::null(),
                l0_pk.as_ptr(), l0_pk.len(), lms_sig.as_ptr(), lms_sig.len(),
                &stmt_desc, 1, &mut out_lms,
            )
        };
        assert_eq!(rc_lms, AbiStatus::NpkgV3BindingRequired.as_i32());
        assert_eq!(out_lms.admitted, 0);
        assert_eq!(out_lms.is_independent_kernel_verified, 0);

        // 2-level HSS
        let (l1_nodes, l1_pk) = build_h5_tree([0x55u8; 16], [0x66u8; 32], 7);
        let l0_sig = sign_h5(&l0_nodes, [0x1au8; 16], [0x2bu8; 32], 3, [0x77u8; 32], &l1_pk);
        let l1_sig = sign_h5(&l1_nodes, [0x55u8; 16], [0x66u8; 32], 7, [0x88u8; 32], &msg);
        let mut hss_pk = Vec::with_capacity(60);
        hss_pk.extend_from_slice(&HSS_L2_LEVELS.to_be_bytes());
        hss_pk.extend_from_slice(&l0_pk);
        let mut hss_sig = Vec::new();
        hss_sig.extend_from_slice(&HSS_L2_NSP.to_be_bytes());
        hss_sig.extend_from_slice(&l0_sig);
        hss_sig.extend_from_slice(&l1_pk);
        hss_sig.extend_from_slice(&l1_sig);
        let mut out_hss = NobleMinimalAdmitOut::zeroed();
        let rc_hss = unsafe {
            noble_verify_abi_admit_npkg_v3_minimal(
                npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                NOBLE_MINIMAL_AUTH_HSS_L2_V3, ptr::null(), ptr::null(), ptr::null(),
                hss_pk.as_ptr(), hss_pk.len(), hss_sig.as_ptr(), hss_sig.len(),
                &stmt_desc, 1, &mut out_hss,
            )
        };
        assert_eq!(rc_hss, AbiStatus::NpkgV3BindingRequired.as_i32());
        assert_eq!(out_hss.admitted, 0);
        assert_eq!(out_hss.is_independent_kernel_verified, 0);

        // Unconditional DEV_CI_LMS_PUBKEY_BLAKE3 firewall test using exact deterministic dev_ci_default() tree
        // (even a cryptographically VALID signature from the dev CI key MUST be rejected with ReleaseDevKeyForbidden!)
        let dev_tree_i: [u8; 16] = core::array::from_fn(|i| ((i * 11 + 3) & 0xff) as u8);
        let dev_seed: [u8; 32] = core::array::from_fn(|i| ((i * 17 + 5) & 0xff) as u8);
        let max_leaves = lms_max_leaves(CoreLmsTreeHeight::H5);
        let mut dev_nodes = alloc::vec![[0u8; 32]; (max_leaves as usize) * 2];
        for q in 0..max_leaves {
            let q_be = q.to_be_bytes();
            let mut zs = [[0u8; 32]; LMOTS_P];
            for (i, slot) in zs.iter_mut().enumerate() {
                let mut sbuf = [0u8; 55];
                sbuf[0..16].copy_from_slice(&dev_tree_i);
                sbuf[16..20].copy_from_slice(&q_be);
                sbuf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
                sbuf[22] = 0xff;
                sbuf[23..55].copy_from_slice(&dev_seed);
                let mut tmp = shake256_32(&sbuf);
                for j in 0..255u8 {
                    tmp = lmots_chain_step(&dev_tree_i, &q_be, i as u16, j, &tmp);
                }
                *slot = tmp;
            }
            let kc = lmots_derive_kc(&dev_tree_i, &q_be, &zs);
            dev_nodes[(max_leaves + q) as usize] =
                lms_leaf_hash(&dev_tree_i, CoreLmsTreeHeight::H5, q, &kc);
        }
        for r in (1..max_leaves as usize).rev() {
            dev_nodes[r] =
                lms_internal_hash(&dev_tree_i, r as u32, &dev_nodes[2 * r], &dev_nodes[2 * r + 1]);
        }
        let mut dev_pk = [0u8; 56];
        dev_pk[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        dev_pk[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        dev_pk[8..24].copy_from_slice(&dev_tree_i);
        dev_pk[24..56].copy_from_slice(&dev_nodes[1]);
        assert_eq!(blake3_hash_256(&dev_pk), DEV_CI_LMS_PUBKEY_BLAKE3);
        let dev_sig = sign_h5(&dev_nodes, dev_tree_i, dev_seed, 0, [0x99u8; 32], &msg);
        let mut out_dev = out;
        let rc_dev = unsafe {
            noble_verify_abi_admit_npkg_v3_minimal(
                npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                NOBLE_MINIMAL_AUTH_LMS_V3, ptr::null(), ptr::null(), ptr::null(),
                dev_pk.as_ptr(), dev_pk.len(), dev_sig.as_ptr(), dev_sig.len(),
                &stmt_desc, 1, &mut out_dev,
            )
        };
        assert_eq!(rc_dev, AbiStatus::ReleaseDevKeyForbidden.as_i32());
        assert_eq!(out_dev.admitted, 0);
        assert_eq!(out_dev.is_independent_kernel_verified, 0);

        // Also reject dev key wrapped as HSS L2 top key!
        let mut dev_hss_pk = Vec::with_capacity(60);
        dev_hss_pk.extend_from_slice(&HSS_L2_LEVELS.to_be_bytes());
        dev_hss_pk.extend_from_slice(&dev_pk);
        let rc_dev_hss = unsafe {
            noble_verify_abi_admit_npkg_v3_minimal(
                npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                NOBLE_MINIMAL_AUTH_HSS_L2_V3, ptr::null(), ptr::null(), ptr::null(),
                dev_hss_pk.as_ptr(), dev_hss_pk.len(), hss_sig.as_ptr(), hss_sig.len(),
                &stmt_desc, 1, ptr::null_mut(),
            )
        };
        assert_eq!(rc_dev_hss, AbiStatus::ReleaseDevKeyForbidden.as_i32());

        // 7. Extra fail-closed boundary & tamper exploit checks
        // Invalid auth_mode
        assert_eq!(
            unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                    99, spec_id.as_ptr(), ptr::null(), ptr::null(),
                    ptr::null(), 0, ptr::null(), 0, &stmt_desc, 1, ptr::null_mut(),
                )
            },
            AbiStatus::InvalidArg.as_i32()
        );
        // Keyless mode with NULL expected_spec_id_32 -> NullArg
        assert_eq!(
            unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                    NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, ptr::null(), ptr::null(), ptr::null(),
                    ptr::null(), 0, ptr::null(), 0, &stmt_desc, 1, ptr::null_mut(),
                )
            },
            AbiStatus::NullArg.as_i32()
        );
        // Dirty trailing padding in NobleMinimalExpectedStmtDesc::sym_name -> InvalidArg
        let mut dirty_desc = stmt_desc;
        dirty_desc.sym_name[63] = b'X';
        assert_eq!(
            unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                    NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                    ptr::null(), 0, ptr::null(), 0, &dirty_desc, 1, ptr::null_mut(),
                )
            },
            AbiStatus::InvalidArg.as_i32()
        );
        // Duplicate expected statement descriptor -> NpkgDuplicateSymbol
        let dup_descs = [stmt_desc, stmt_desc];
        assert_eq!(
            unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                    NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                    ptr::null(), 0, ptr::null(), 0, dup_descs.as_ptr(), dup_descs.len(), ptr::null_mut(),
                )
            },
            AbiStatus::NpkgDuplicateSymbol.as_i32()
        );
        // LMS valid signature + wrong extra expected_spec_id_32 pin -> still refused: the minimal
        // admitter refuses every package before the receipt-level pin check (audit C1/C2).
        let wrong_spec = [0xeeu8; 32];
        assert_eq!(
            unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                    NOBLE_MINIMAL_AUTH_LMS_V3, wrong_spec.as_ptr(), ptr::null(), ptr::null(),
                    l0_pk.as_ptr(), l0_pk.len(), lms_sig.as_ptr(), lms_sig.len(),
                    &stmt_desc, 1, ptr::null_mut(),
                )
            },
            AbiStatus::NpkgV3BindingRequired.as_i32()
        );
        // Trailing byte in NBCP v1 base checkpoint -> Nld1TrailingBytes
        let mut bad_cp = cp_wire.clone();
        bad_cp.push(0x00);
        assert_eq!(decode_minimal_base_checkpoint_wire(&bad_cp), Err(AbiStatus::Nld1TrailingBytes));
        // 1-bit tamper in .npkg v3 container -> denied & out.admitted == 0
        let mut tampered_npkg = npkg.clone();
        let last_idx = tampered_npkg.len() - 1;
        tampered_npkg[last_idx] ^= 0x01;
        let mut out_tamp = out;
        let rc_tamp = unsafe {
            noble_verify_abi_admit_npkg_v3_minimal(
                tampered_npkg.as_ptr(), tampered_npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                ptr::null(), 0, ptr::null(), 0, &stmt_desc, 1, &mut out_tamp,
            )
        };
        assert_ne!(rc_tamp, AbiStatus::Ok.as_i32());
        assert_eq!(out_tamp.admitted, 0);
        assert_eq!(out_tamp.is_independent_kernel_verified, 0);
    }

    #[test]
    fn minimal_bridge_l1_c1_rejects_forged_def_quot_bvar_ovf_and_bounds_diamond_dag() {
        let cp = test_checkpoint();
        let cp_wire = encode_minimal_base_checkpoint_wire(&cp).expect("encode NBCP v1");
        let spec_id = [0x29u8; 32];

        let seal_delta = |delta_decls: u32, strs: u32, nms: u32, exs: u32, payload: &[u8]| -> Vec<u8> {
            let mut wire = Vec::with_capacity(96 + payload.len());
            wire.extend_from_slice(b"NLD1");
            wire.extend_from_slice(&1u16.to_le_bytes());
            wire.extend_from_slice(&0u16.to_le_bytes());
            wire.extend_from_slice(&BASE_B3);
            wire.extend_from_slice(&BASE_DECLS.to_le_bytes());
            wire.extend_from_slice(&delta_decls.to_le_bytes());
            wire.extend_from_slice(&strs.to_le_bytes());
            wire.extend_from_slice(&nms.to_le_bytes());
            wire.extend_from_slice(&0u32.to_le_bytes());
            wire.extend_from_slice(&exs.to_le_bytes());
            wire.extend_from_slice(&[0u8; 32]);
            wire.extend_from_slice(payload);
            let mut h = Blake3CoreHasher::new();
            h.update(b"noble-lean-delta-export/v1");
            h.update(&[0u8]);
            h.update(&wire[..64]);
            h.update(&wire[96..]);
            let d = h.finalize();
            wire[64..96].copy_from_slice(&d);
            wire
        };

        // 1. Forged delta `def Quot : P := p` -> C-ABI denies with Nld1KernelRejected!
        {
            let mut p = Vec::new();
            for s in ["P", "p", "Quot"] {
                push_var_u32(&mut p, s.len() as u32);
                p.extend_from_slice(s.as_bytes());
            }
            for idx in 0..3u32 {
                p.push(1);
                push_var_u32(&mut p, 0);
                push_var_u32(&mut p, idx);
            }
            p.push(2); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0); // 0: P
            p.push(2); push_var_u32(&mut p, 2); push_var_u32(&mut p, 0); // 1: p
            p.push(1); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 1); p.push(0);
            let nld1 = seal_delta(1, 3, 3, 2, &p);
            let dec = decode_nld1_wire(&nld1).expect("decode forged def Quot");
            let stmt_b3 = compute_canonical_expr_blake3(&dec, 0);
            let npkg = build_valid_npkg_v3_single(spec_id, "k_quot", "Quot", &nld1);
            let stmt_desc = make_stmt_desc(MinimalIsaProfile::X86_64Baseline, "k_quot", stmt_b3);
            let mut out = NobleMinimalAdmitOut::zeroed();
            let rc = unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                    NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                    ptr::null(), 0, ptr::null(), 0, &stmt_desc, 1, &mut out,
                )
            };
            assert_eq!(rc, AbiStatus::Nld1KernelRejected.as_i32());
            assert_eq!(out.admitted, 0);
        }

        // 2. BVar((u32::MAX as u64) + 1) overflow -> C-ABI denies with NpkgV3ProofTampered!
        {
            let mut p = Vec::new();
            for s in ["P", "p", "thm_ovf"] {
                push_var_u32(&mut p, s.len() as u32);
                p.extend_from_slice(s.as_bytes());
            }
            for idx in 0..3u32 {
                p.push(1);
                push_var_u32(&mut p, 0);
                push_var_u32(&mut p, idx);
            }
            // Expr 0: BVar(0x1_0000_0000) encoded as canonical 5-byte LEB128 [0x80, 0x80, 0x80, 0x80, 0x10]
            p.push(0);
            p.extend_from_slice(&[0x80, 0x80, 0x80, 0x80, 0x10]);
            p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0); push_var_u32(&mut p, 0);
            let nld1 = seal_delta(1, 3, 3, 1, &p);
            let npkg = build_valid_npkg_v3_single(spec_id, "k_ovf", "thm_ovf", &nld1);
            let stmt_desc = make_stmt_desc(MinimalIsaProfile::X86_64Baseline, "k_ovf", [0x11u8; 32]);
            let mut out = NobleMinimalAdmitOut::zeroed();
            let rc = unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                    NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                    ptr::null(), 0, ptr::null(), 0, &stmt_desc, 1, &mut out,
                )
            };
            assert_eq!(rc, AbiStatus::NpkgV3ProofTampered.as_i32());
            assert_eq!(out.admitted, 0);
        }

        // 3. 64-node diamond App(x, x) DAG -> C-ABI terminates in O(N) (no exponential hang)!
        {
            let mut p = Vec::new();
            for s in ["P", "p", "thm_dia"] {
                push_var_u32(&mut p, s.len() as u32);
                p.extend_from_slice(s.as_bytes());
            }
            for idx in 0..3u32 {
                p.push(1);
                push_var_u32(&mut p, 0);
                push_var_u32(&mut p, idx);
            }
            p.push(2); push_var_u32(&mut p, 1); push_var_u32(&mut p, 0); // 0: P
            for k in 1..=64u32 {
                p.push(3); push_var_u32(&mut p, k - 1); push_var_u32(&mut p, k - 1);
            }
            p.push(2); push_var_u32(&mut p, 3); push_var_u32(&mut p, 0); push_var_u32(&mut p, 64); push_var_u32(&mut p, 0);
            let nld1 = seal_delta(1, 3, 3, 65, &p);
            let dec = decode_nld1_wire(&nld1).expect("decode 64-node diamond");
            let stmt_b3 = compute_canonical_expr_blake3(&dec, 64);
            let npkg = build_valid_npkg_v3_single(spec_id, "k_dia", "thm_dia", &nld1);
            let stmt_desc = make_stmt_desc(MinimalIsaProfile::X86_64Baseline, "k_dia", stmt_b3);
            let mut out = NobleMinimalAdmitOut::zeroed();
            let rc = unsafe {
                noble_verify_abi_admit_npkg_v3_minimal(
                    npkg.as_ptr(), npkg.len(), cp_wire.as_ptr(), cp_wire.len(),
                    NOBLE_MINIMAL_AUTH_KEYLESS_PINNED_SPEC, spec_id.as_ptr(), ptr::null(), ptr::null(),
                    ptr::null(), 0, ptr::null(), 0, &stmt_desc, 1, &mut out,
                )
            };
            assert_eq!(rc, AbiStatus::Nld1KernelRejected.as_i32());
            assert_eq!(out.admitted, 0);
        }
    }
}
