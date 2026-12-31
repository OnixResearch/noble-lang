//! Minimal Production Runtime `.npkg` v3 Admission C-ABI Cutover Bridge (`noble-verify-abi`).
//!
//! Backed **directly** by `#![no_std]` `noble_pcc_self::canonical_admit_core` and Verus-verified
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
//! - Never admits today: after a full replay `noble_pcc_self::canonical_admit_core` refuses with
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
    level_node_imax, level_node_max, level_node_param, level_node_succ, level_node_zero, LevelNode,
    LevelNodeKind,
};
use noble_pcc_self::canonical_admit_core;
use noble_pcc_self::types::{
    AdmitAuth, AdmitDecision, AdmitErrorKind, AdmitPolicy, ExpectedStatement,
    MinimalBaseCheckpoint, MinimalIsaProfile,
};

use crate::{
    check_ptr_range, run_abi_boundary, write_optional_out, AbiStatus, NPKG_MAX_FILE_BYTES,
};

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
                match self
                    .next
                    .compare_exchange_weak(cur, end, Ordering::AcqRel, Ordering::Relaxed)
                {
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
        AdmitErrorKind::Unauthenticated => AbiStatus::NpkgV3Unauthenticated,
        AdmitErrorKind::StructuralInvalid => AbiStatus::NpkgInvalidMetadata,
        AdmitErrorKind::ElfWxViolation => AbiStatus::NpkgElfInvalid,
        AdmitErrorKind::RxGapUnverified => AbiStatus::NpkgPaddingTamper,
    }
}

/// Shared bare-metal Verus-backed `.npkg` v3 PQC envelope parity cross-check so C-ABI,
/// bare-metal, and Rust share ONE canonical structural + LMS/HSS + dev-key-firewall semantics.
#[cfg(feature = "std")]
pub(crate) fn verify_pqc_envelope_parity(
    npkg_bytes: &[u8],
    pk_bytes: &[u8],
    sig_bytes: &[u8],
) -> Result<(), AbiStatus> {
    let self_auth = if pk_bytes.len() == noble_verify_core::pqc_lms::HSS_PUBKEY_BYTES {
        AdmitAuth::HssL2V3 {
            pubkey_bytes: pk_bytes,
            sig_bytes,
        }
    } else {
        AdmitAuth::LmsV3 {
            pubkey_bytes: pk_bytes,
            sig_bytes,
        }
    };
    noble_pcc_self::canonical_verify_v3_envelope(npkg_bytes, &self_auth)
        .map_err(|e| map_minimal_admit_error_kind(e.kind))?;
    Ok(())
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
pub fn encode_minimal_base_checkpoint_wire(
    cp: &MinimalBaseCheckpoint,
) -> Result<Vec<u8>, AbiStatus> {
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
pub fn decode_minimal_base_checkpoint_wire(
    wire: &[u8],
) -> Result<MinimalBaseCheckpoint, AbiStatus> {
    if wire.len() > MAX_BASE_CHECKPOINT_WIRE_BYTES {
        return Err(AbiStatus::Nld1TooLarge);
    }
    let mut r = WireReader {
        bytes: wire,
        pos: 0,
    };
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
/// Routes directly through `#![no_std]` `noble_pcc_self::canonical_admit_core` with ZERO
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
                let expected_exec_text_blake3 = exp_exec.ok_or(AbiStatus::NpkgV3Unauthenticated)?;
                let expected_artifact_blake3 = exp_art.ok_or(AbiStatus::NpkgV3Unauthenticated)?;
                AdmitAuth::KeylessPinnedSpec {
                    expected_spec_id,
                    expected_exec_text_blake3,
                    expected_artifact_blake3,
                }
            }
            NOBLE_MINIMAL_AUTH_LMS_V3 => {
                if exp_spec.is_some() || exp_exec.is_some() || exp_art.is_some() {
                    return Err(AbiStatus::InvalidArg);
                }
                let pubkey_bytes = pubkey_opt.ok_or(AbiStatus::NullArg)?;
                let sig_bytes = sig_opt.ok_or(AbiStatus::NullArg)?;
                AdmitAuth::LmsV3 {
                    pubkey_bytes,
                    sig_bytes,
                }
            }
            NOBLE_MINIMAL_AUTH_HSS_L2_V3 => {
                if exp_spec.is_some() || exp_exec.is_some() || exp_art.is_some() {
                    return Err(AbiStatus::InvalidArg);
                }
                let pubkey_bytes = pubkey_opt.ok_or(AbiStatus::NullArg)?;
                let sig_bytes = sig_opt.ok_or(AbiStatus::NullArg)?;
                AdmitAuth::HssL2V3 {
                    pubkey_bytes,
                    sig_bytes,
                }
            }
            _ => return Err(AbiStatus::InvalidArg),
        };

        // 3. Decode `#![no_std]` NBCP v1 base checkpoint and invoke `noble_pcc_self::canonical_admit_core`.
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

        match canonical_admit_core(npkg_bytes, &auth, &policy) {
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

// ============================================================================
// First-Class Admitted `.npkg` v3 Open / Lookup / Call / Close C-ABI Bridge
// ============================================================================
//
// Routes EXCLUSIVELY through the single Gate 17 registered choke point
// `AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3` (`verify_npkg_v3_and_admit` +
// linear `SealPermit` + `OsExecMemoryPort`). ZERO new `mprotect` or RX seal sites.

#[cfg(all(feature = "std", unix))]
mod admitted_open_v3 {
    use core::mem::size_of;
    use core::ptr;
    use std::sync::{Mutex, OnceLock};

    use noble_pcc_elf_core::tcb_parsers::strict_json_core::{
        parse_strict_u64_decimal, scan_json_string_end, skip_json_ws,
        validate_strict_json_document, STRICT_JSON_MAX_DEPTH,
    };
    use noble_verify_core::npkg_v3_core::{
        reject_legacy_v1_v2_container, verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy,
        NpkgV3Auth, ReleaseKeyCustodyProfile, E_NPKG_LEGACY_UNREPLAYED_RETIRED,
        E_NPKG_V3_ARTIFACT_BINDING_MISMATCH, E_NPKG_V3_BINDING_REQUIRED,
        E_NPKG_V3_CODE_BINDING_MISMATCH, E_NPKG_V3_CODE_NOT_REFERENCED,
        E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT, E_NPKG_V3_LMS_SIGNATURE_INVALID,
        E_NPKG_V3_MEANING_CLOSURE_MISMATCH, E_NPKG_V3_MISSING_EMBEDDED_NLD1,
        E_NPKG_V3_PROOF_TAMPERED, E_NPKG_V3_UNAUTHENTICATED, E_NPKG_V3_UNBOUND_STATEMENT,
        E_NPKG_V3_UNVERIFIED_FORBIDDEN, E_RELEASE_DEV_KEY_FORBIDDEN,
    };
    use noble_verify_core::option_b_dag::OptionBNoStdExprAst;
    use noble_verify_core::{ByteListLayout, DeltaCodeBinding, KernelCheckLimits};

    use crate::admit_minimal_bridge::{borrow_strict_required_bytes, verify_pqc_envelope_parity};
    use crate::dogfood_runtime::{
        AdmittedStoreWorldRuntime, E_DOGFOOD_ABI_MISMATCH, E_DOGFOOD_BUFFER_OVERLAP,
        E_DOGFOOD_BUFFER_TOO_SMALL, E_DOGFOOD_EMPTY_BUFFER, E_DOGFOOD_SYMBOL_OOB,
        E_DOGFOOD_UNKNOWN_SYMBOL,
    };
    use crate::stdlib_cabi::{
        NobleStdlibExpectedStmtDesc, STDLIB_MAX_EXPECTED_STMTS, STDLIB_MAX_STMT_JSON_BYTES,
    };
    use crate::{
        cached_base_checkpoint, check_ptr_range, map_npkg_v3_err_to_abi, run_abi_boundary,
        write_optional_out, AbiStatus, NobleNpkgNld1VerifyOut, MAX_LOOKUP_SYM_BYTES,
        MAX_NLD1_BASE_NDJSON_BYTES, NPKG_MAX_FILE_BYTES,
    };

    const MAX_ADMIT_CODE_DEF_BYTES: usize = 1024;
    const MAX_ADMIT_EXEC_POOL_BYTES: usize = 16 * 1024 * 1024;
    const MAX_CALL_IO_BYTES: usize = 16 * 1024 * 1024;
    const MAX_ADMITTED_HANDLES: usize = 1024;

    /// Generational `u64` handle ID (`slot_index | (generation << 32)`, `0` = invalid)
    /// referencing a Gate 17 admitted and OS-W^X RX-sealed `.npkg` v3 runtime.
    pub type NobleAdmittedHandle = u64;
    pub const NOBLE_ADMITTED_HANDLE_INVALID: NobleAdmittedHandle = 0;

    struct HandleSlot {
        generation: u32,
        runtime: Option<AdmittedStoreWorldRuntime>,
    }

    struct AdmittedHandleTable {
        slots: Vec<HandleSlot>,
    }

    impl AdmittedHandleTable {
        const fn new() -> Self {
            Self { slots: Vec::new() }
        }

        fn decode(handle: NobleAdmittedHandle) -> Result<(usize, u32), AbiStatus> {
            if handle == NOBLE_ADMITTED_HANDLE_INVALID {
                return Err(AbiStatus::InvalidArg);
            }
            let slot_idx = (handle & 0xFFFF_FFFF) as usize;
            let gen = (handle >> 32) as u32;
            if gen == 0 || slot_idx >= MAX_ADMITTED_HANDLES {
                return Err(AbiStatus::InvalidArg);
            }
            Ok((slot_idx, gen))
        }

        fn insert(
            &mut self,
            runtime: AdmittedStoreWorldRuntime,
        ) -> Result<NobleAdmittedHandle, (AbiStatus, AdmittedStoreWorldRuntime)> {
            for (idx, slot) in self.slots.iter_mut().enumerate() {
                if slot.runtime.is_none() && slot.generation != u32::MAX {
                    slot.runtime = Some(runtime);
                    let id = (u64::from(slot.generation) << 32) | u64::from(idx as u32);
                    return Ok(id);
                }
            }
            if self.slots.len() >= MAX_ADMITTED_HANDLES {
                return Err((AbiStatus::LenOverflow, runtime));
            }
            let idx = self.slots.len();
            self.slots.push(HandleSlot {
                generation: 1,
                runtime: Some(runtime),
            });
            Ok((1u64 << 32) | u64::from(idx as u32))
        }

        fn get(
            &self,
            handle: NobleAdmittedHandle,
        ) -> Result<&AdmittedStoreWorldRuntime, AbiStatus> {
            let (slot_idx, gen) = Self::decode(handle)?;
            let slot = self.slots.get(slot_idx).ok_or(AbiStatus::InvalidArg)?;
            if slot.generation != gen {
                return Err(AbiStatus::InvalidArg);
            }
            slot.runtime.as_ref().ok_or(AbiStatus::InvalidArg)
        }

        fn remove(
            &mut self,
            handle: NobleAdmittedHandle,
        ) -> Result<AdmittedStoreWorldRuntime, AbiStatus> {
            let (slot_idx, gen) = Self::decode(handle)?;
            let slot = self.slots.get_mut(slot_idx).ok_or(AbiStatus::InvalidArg)?;
            if slot.generation != gen {
                return Err(AbiStatus::InvalidArg);
            }
            let runtime = slot.runtime.take().ok_or(AbiStatus::InvalidArg)?;
            // Monotonically advance generation (saturating at u32::MAX to retire slot forever).
            slot.generation = slot.generation.saturating_add(1);
            Ok(runtime)
        }
    }

    fn handle_table() -> &'static Mutex<AdmittedHandleTable> {
        static TABLE: OnceLock<Mutex<AdmittedHandleTable>> = OnceLock::new();
        TABLE.get_or_init(|| Mutex::new(AdmittedHandleTable::new()))
    }

    struct StmtJsonCursor<'a> {
        bytes: &'a [u8],
        pos: usize,
    }

    impl<'a> StmtJsonCursor<'a> {
        fn skip_ws(&mut self) {
            self.pos = skip_json_ws(self.bytes, self.pos);
        }

        fn expect_byte(&mut self, expected: u8) -> Result<(), AbiStatus> {
            self.skip_ws();
            if self.pos < self.bytes.len() && self.bytes[self.pos] == expected {
                self.pos += 1;
                Ok(())
            } else {
                Err(AbiStatus::NpkgV3UnboundStatement)
            }
        }

        fn parse_plain_string(&mut self) -> Result<String, AbiStatus> {
            self.skip_ws();
            if self.pos >= self.bytes.len() || self.bytes[self.pos] != b'"' {
                return Err(AbiStatus::NpkgV3UnboundStatement);
            }
            let end = scan_json_string_end(self.bytes, self.pos)
                .map_err(|_| AbiStatus::NpkgV3UnboundStatement)?;
            let inner = &self.bytes[self.pos + 1..end - 1];
            if inner.contains(&b'\\') {
                return Err(AbiStatus::NpkgV3UnboundStatement);
            }
            let s = core::str::from_utf8(inner)
                .map_err(|_| AbiStatus::NpkgV3UnboundStatement)?
                .to_string();
            self.pos = end;
            Ok(s)
        }

        fn parse_u64(&mut self) -> Result<u64, AbiStatus> {
            self.skip_ws();
            let start = self.pos;
            while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_digit() {
                self.pos += 1;
            }
            parse_strict_u64_decimal(&self.bytes[start..self.pos])
                .map_err(|_| AbiStatus::NpkgV3UnboundStatement)
        }

        fn parse_ast(&mut self, depth: usize) -> Result<OptionBNoStdExprAst, AbiStatus> {
            if depth > STRICT_JSON_MAX_DEPTH {
                return Err(AbiStatus::NpkgV3UnboundStatement);
            }
            self.expect_byte(b'{')?;
            let mut kind: Option<String> = None;
            let mut idx_val: Option<u64> = None;
            let mut level_val: Option<u64> = None;
            let mut name_val: Option<String> = None;
            let mut value_val: Option<String> = None;
            let mut type_name_val: Option<String> = None;
            let mut fn_ast: Option<OptionBNoStdExprAst> = None;
            let mut arg_ast: Option<OptionBNoStdExprAst> = None;
            let mut ty_ast: Option<OptionBNoStdExprAst> = None;
            let mut val_ast: Option<OptionBNoStdExprAst> = None;
            let mut body_ast: Option<OptionBNoStdExprAst> = None;
            let mut struct_expr_ast: Option<OptionBNoStdExprAst> = None;

            loop {
                self.skip_ws();
                if self.pos < self.bytes.len() && self.bytes[self.pos] == b'}' {
                    self.pos += 1;
                    break;
                }
                let key = self.parse_plain_string()?;
                self.expect_byte(b':')?;
                fn set_once<T>(slot: &mut Option<T>, val: T) -> Result<(), AbiStatus> {
                    if slot.replace(val).is_some() {
                        return Err(AbiStatus::NpkgV3UnboundStatement);
                    }
                    Ok(())
                }
                match key.as_str() {
                    "kind" => set_once(&mut kind, self.parse_plain_string()?)?,
                    "idx" => set_once(&mut idx_val, self.parse_u64()?)?,
                    "level" => set_once(&mut level_val, self.parse_u64()?)?,
                    "name" => set_once(&mut name_val, self.parse_plain_string()?)?,
                    "value" => set_once(&mut value_val, self.parse_plain_string()?)?,
                    "type_name" => set_once(&mut type_name_val, self.parse_plain_string()?)?,
                    "fn" => set_once(&mut fn_ast, self.parse_ast(depth + 1)?)?,
                    "arg" => set_once(&mut arg_ast, self.parse_ast(depth + 1)?)?,
                    "ty" => set_once(&mut ty_ast, self.parse_ast(depth + 1)?)?,
                    "val" => set_once(&mut val_ast, self.parse_ast(depth + 1)?)?,
                    "body" => set_once(&mut body_ast, self.parse_ast(depth + 1)?)?,
                    "struct_expr" => set_once(&mut struct_expr_ast, self.parse_ast(depth + 1)?)?,
                    _ => return Err(AbiStatus::NpkgV3UnboundStatement),
                }
                self.skip_ws();
                if self.pos < self.bytes.len() && self.bytes[self.pos] == b',' {
                    self.pos += 1;
                } else if self.pos < self.bytes.len() && self.bytes[self.pos] == b'}' {
                    self.pos += 1;
                    break;
                } else {
                    return Err(AbiStatus::NpkgV3UnboundStatement);
                }
            }

            match (
                kind.as_deref(),
                idx_val,
                level_val,
                name_val,
                value_val,
                type_name_val,
                fn_ast,
                arg_ast,
                ty_ast,
                val_ast,
                body_ast,
                struct_expr_ast,
            ) {
                (
                    Some("bvar"),
                    Some(idx),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ) => Ok(OptionBNoStdExprAst::BVar(idx)),
                (
                    Some("sort"),
                    None,
                    Some(level),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ) => Ok(OptionBNoStdExprAst::Sort(level)),
                (
                    Some("const"),
                    None,
                    None,
                    Some(name),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ) => Ok(OptionBNoStdExprAst::Const(name)),
                (
                    Some("nat"),
                    None,
                    None,
                    Some(val),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                )
                | (
                    Some("nat"),
                    None,
                    None,
                    None,
                    Some(val),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ) => {
                    if val.is_empty() || !val.bytes().all(|b| b.is_ascii_digit()) {
                        return Err(AbiStatus::NpkgV3UnboundStatement);
                    }
                    Ok(OptionBNoStdExprAst::NatVal(val))
                }
                (
                    Some("str"),
                    None,
                    None,
                    Some(val),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                )
                | (
                    Some("str"),
                    None,
                    None,
                    None,
                    Some(val),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                ) => Ok(OptionBNoStdExprAst::StrVal(val)),
                (
                    Some("app"),
                    None,
                    None,
                    None,
                    None,
                    None,
                    Some(f),
                    Some(a),
                    None,
                    None,
                    None,
                    None,
                ) => Ok(OptionBNoStdExprAst::App(Box::new(f), Box::new(a))),
                (
                    Some("forall"),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    Some(ty),
                    None,
                    Some(body),
                    None,
                ) => Ok(OptionBNoStdExprAst::ForallE {
                    ty: Box::new(ty),
                    body: Box::new(body),
                }),
                (
                    Some("lam"),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    Some(ty),
                    None,
                    Some(body),
                    None,
                ) => Ok(OptionBNoStdExprAst::Lam {
                    ty: Box::new(ty),
                    body: Box::new(body),
                }),
                (
                    Some("let"),
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    Some(ty),
                    Some(val),
                    Some(body),
                    None,
                ) => Ok(OptionBNoStdExprAst::LetE {
                    ty: Box::new(ty),
                    val: Box::new(val),
                    body: Box::new(body),
                }),
                (
                    Some("proj"),
                    Some(idx),
                    None,
                    None,
                    None,
                    Some(type_name),
                    None,
                    None,
                    None,
                    None,
                    None,
                    Some(struct_expr),
                ) => Ok(OptionBNoStdExprAst::Proj {
                    type_name,
                    idx,
                    struct_expr: Box::new(struct_expr),
                }),
                _ => Err(AbiStatus::NpkgV3UnboundStatement),
            }
        }
    }

    fn parse_stmt_ast_json(bytes: &[u8]) -> Result<OptionBNoStdExprAst, AbiStatus> {
        validate_strict_json_document(bytes, STRICT_JSON_MAX_DEPTH)
            .map_err(|_| AbiStatus::NpkgV3UnboundStatement)?;
        let mut cursor = StmtJsonCursor { bytes, pos: 0 };
        let ast = cursor.parse_ast(0)?;
        cursor.skip_ws();
        if cursor.pos != bytes.len() {
            return Err(AbiStatus::NpkgV3UnboundStatement);
        }
        Ok(ast)
    }

    fn map_dogfood_code_to_abi(code: &str) -> AbiStatus {
        match code {
            E_NPKG_LEGACY_UNREPLAYED_RETIRED => AbiStatus::NpkgLegacyUnreplayedRetired,
            E_NPKG_V3_MISSING_EMBEDDED_NLD1 => AbiStatus::NpkgV3MissingEmbeddedNld1,
            E_NPKG_V3_UNVERIFIED_FORBIDDEN => AbiStatus::NpkgV3UnverifiedForbidden,
            E_NPKG_V3_PROOF_TAMPERED => AbiStatus::NpkgV3ProofTampered,
            E_NPKG_V3_ARTIFACT_BINDING_MISMATCH => AbiStatus::NpkgV3ArtifactBindingMismatch,
            E_NPKG_V3_UNBOUND_STATEMENT => AbiStatus::NpkgV3UnboundStatement,
            E_NPKG_V3_BINDING_REQUIRED => AbiStatus::NpkgV3BindingRequired,
            E_NPKG_V3_CODE_BINDING_MISMATCH => AbiStatus::NpkgV3CodeBindingMismatch,
            E_NPKG_V3_CODE_NOT_REFERENCED => AbiStatus::NpkgV3CodeNotReferenced,
            E_NPKG_V3_MEANING_CLOSURE_MISMATCH => AbiStatus::NpkgV3MeaningClosureMismatch,
            E_NPKG_V3_UNAUTHENTICATED => AbiStatus::NpkgV3Unauthenticated,
            E_NPKG_V3_INTEGRITY_ONLY_NOT_ISA_REFINEMENT => {
                AbiStatus::NpkgV3IntegrityOnlyNotIsaRefinement
            }
            E_RELEASE_DEV_KEY_FORBIDDEN => AbiStatus::ReleaseDevKeyForbidden,
            E_NPKG_V3_LMS_SIGNATURE_INVALID => AbiStatus::NpkgLmsSignatureInvalid,
            E_DOGFOOD_UNKNOWN_SYMBOL => AbiStatus::NpkgBadSymbol,
            E_DOGFOOD_SYMBOL_OOB => AbiStatus::NpkgSectionOob,
            E_DOGFOOD_ABI_MISMATCH | E_DOGFOOD_BUFFER_TOO_SMALL | E_DOGFOOD_EMPTY_BUFFER => {
                AbiStatus::InvalidArg
            }
            E_DOGFOOD_BUFFER_OVERLAP => AbiStatus::NpkgOverlap,
            _ => AbiStatus::Nld1KernelRejected,
        }
    }

    enum ParsedAdmitPqc {
        Lms(
            noble_verify_core::pqc_lms::LmsPublicKey,
            noble_verify_core::pqc_lms::LmsSignature,
        ),
        Hss(
            noble_verify_core::pqc_lms::HssPublicKey,
            noble_verify_core::pqc_lms::HssSignature,
        ),
    }

    struct OpenNpkgV3Args {
        npkg_ptr: *const u8,
        npkg_len: usize,
        base_ndjson_ptr: *const u8,
        base_ndjson_len: usize,
        expected_stmts_ptr: *const NobleStdlibExpectedStmtDesc,
        expected_stmts_count: usize,
        lms_pubkey_ptr: *const u8,
        lms_pubkey_len: usize,
        lms_sig_ptr: *const u8,
        lms_sig_len: usize,
        out_handle: *mut NobleAdmittedHandle,
        out_summary: *mut NobleNpkgNld1VerifyOut,
        integrity_only: bool,
    }

    unsafe fn open_npkg_v3_impl(args: OpenNpkgV3Args) -> i32 {
        let OpenNpkgV3Args {
            npkg_ptr,
            npkg_len,
            base_ndjson_ptr,
            base_ndjson_len,
            expected_stmts_ptr,
            expected_stmts_count,
            lms_pubkey_ptr,
            lms_pubkey_len,
            lms_sig_ptr,
            lms_sig_len,
            out_handle,
            out_summary,
            integrity_only,
        } = args;
        run_abi_boundary(|| {
            if out_handle.is_null() {
                return Err(AbiStatus::NullArg);
            }
            check_ptr_range(out_handle as usize, size_of::<NobleAdmittedHandle>())?;
            unsafe {
                ptr::write_unaligned(out_handle, NOBLE_ADMITTED_HANDLE_INVALID);
            }
            if !out_summary.is_null() {
                unsafe {
                    write_optional_out(out_summary, NobleNpkgNld1VerifyOut::zeroed())?;
                }
            }

            let npkg_bytes = unsafe {
                borrow_strict_required_bytes(
                    npkg_ptr,
                    npkg_len,
                    NPKG_MAX_FILE_BYTES as usize,
                    AbiStatus::NpkgTooLarge,
                )
            }?;
            let base_ndjson = unsafe {
                borrow_strict_required_bytes(
                    base_ndjson_ptr,
                    base_ndjson_len,
                    MAX_NLD1_BASE_NDJSON_BYTES,
                    AbiStatus::Nld1TooLarge,
                )
            }?;
            reject_legacy_v1_v2_container(npkg_bytes)
                .map_err(|e| map_npkg_v3_err_to_abi(e.kind))?;

            if expected_stmts_count == 0 || expected_stmts_count > STDLIB_MAX_EXPECTED_STMTS {
                return Err(AbiStatus::NpkgV3UnboundStatement);
            }
            if expected_stmts_ptr.is_null() {
                return Err(AbiStatus::NullArg);
            }
            let descs_bytes = expected_stmts_count
                .checked_mul(size_of::<NobleStdlibExpectedStmtDesc>())
                .ok_or(AbiStatus::LenOverflow)?;
            check_ptr_range(expected_stmts_ptr as usize, descs_bytes)?;

            let mut expected_statements = std::collections::BTreeMap::new();
            let mut symbol_bindings = std::collections::BTreeMap::new();
            for idx in 0..expected_stmts_count {
                let desc = unsafe { expected_stmts_ptr.add(idx).read_unaligned() };
                let NobleStdlibExpectedStmtDesc {
                    isa_ptr,
                    isa_len,
                    symbol_ptr,
                    symbol_len,
                    stmt_json_ptr,
                    stmt_json_len,
                    code_def_ptr,
                    code_def_len,
                    code_layout,
                    reserved0,
                    meaning_closure_blake3_32,
                } = desc;

                let isa_raw = unsafe {
                    borrow_strict_required_bytes(
                        isa_ptr,
                        isa_len,
                        MAX_LOOKUP_SYM_BYTES,
                        AbiStatus::InvalidArg,
                    )
                }?;
                let sym_raw = unsafe {
                    borrow_strict_required_bytes(
                        symbol_ptr,
                        symbol_len,
                        MAX_LOOKUP_SYM_BYTES,
                        AbiStatus::InvalidArg,
                    )
                }?;
                let stmt_raw = unsafe {
                    borrow_strict_required_bytes(
                        stmt_json_ptr,
                        stmt_json_len,
                        STDLIB_MAX_STMT_JSON_BYTES,
                        AbiStatus::LenOverflow,
                    )
                }?;
                let isa_str = core::str::from_utf8(isa_raw).map_err(|_| AbiStatus::InvalidArg)?;
                let sym_str = core::str::from_utf8(sym_raw).map_err(|_| AbiStatus::InvalidArg)?;
                let ast = parse_stmt_ast_json(stmt_raw)?;

                if code_def_ptr.is_null()
                    && code_def_len == 0
                    && meaning_closure_blake3_32.is_null()
                {
                    return Err(AbiStatus::NpkgV3BindingRequired);
                }
                if reserved0 != 0 || code_def_len == 0 {
                    return Err(AbiStatus::InvalidArg);
                }
                let code_def_raw = unsafe {
                    borrow_strict_required_bytes(
                        code_def_ptr,
                        code_def_len,
                        MAX_ADMIT_CODE_DEF_BYTES,
                        AbiStatus::LenOverflow,
                    )
                }?;
                let code_def =
                    core::str::from_utf8(code_def_raw).map_err(|_| AbiStatus::InvalidArg)?;
                let layout = match code_layout {
                    0 => ByteListLayout::FlatU8,
                    1 => ByteListLayout::ChunkedListU8,
                    2 => ByteListLayout::Blake3ByteArrayRef,
                    _ => return Err(AbiStatus::InvalidArg),
                };
                let pin_raw = unsafe {
                    borrow_strict_required_bytes(
                        meaning_closure_blake3_32,
                        32,
                        32,
                        AbiStatus::InvalidArg,
                    )
                }?;
                let mut meaning_closure_blake3 = [0u8; 32];
                meaning_closure_blake3.copy_from_slice(pin_raw);
                let key = (isa_str.to_string(), sym_str.to_string());
                if expected_statements.insert(key.clone(), ast).is_some() {
                    return Err(AbiStatus::NpkgDuplicateSymbol);
                }
                symbol_bindings.insert(
                    key,
                    DeltaCodeBinding {
                        code_def: code_def.to_string(),
                        code_layout: layout,
                        meaning_closure_blake3,
                    },
                );
            }

            // Require production LMS or HSS authentication; keyless calls fail closed with -139.
            let parsed_pqc = match (
                lms_pubkey_ptr.is_null(),
                lms_pubkey_len == 0,
                lms_sig_ptr.is_null(),
                lms_sig_len == 0,
            ) {
                (true, true, true, true) => return Err(AbiStatus::NpkgV3Unauthenticated),
                (true, false, _, _) | (_, _, true, false) => return Err(AbiStatus::NullArg),
                (false, true, _, _) | (_, _, false, true) => return Err(AbiStatus::InvalidArg),
                (true, true, false, false) | (false, false, true, true) => {
                    return Err(AbiStatus::NullArg);
                }
                (false, false, false, false) => {
                    let pk_bytes = unsafe {
                        borrow_strict_required_bytes(
                            lms_pubkey_ptr,
                            lms_pubkey_len,
                            256,
                            AbiStatus::InvalidArg,
                        )
                    }?;
                    let sig_bytes = unsafe {
                        borrow_strict_required_bytes(
                            lms_sig_ptr,
                            lms_sig_len,
                            16_384,
                            AbiStatus::InvalidArg,
                        )
                    }?;
                    verify_pqc_envelope_parity(npkg_bytes, pk_bytes, sig_bytes)?;
                    if pk_bytes.len() == noble_verify_core::pqc_lms::HSS_PUBKEY_BYTES {
                        let pk = noble_verify_core::pqc_lms::HssPublicKey::from_bytes(pk_bytes)
                            .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
                        let sig = noble_verify_core::pqc_lms::HssSignature::from_bytes(sig_bytes)
                            .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
                        ParsedAdmitPqc::Hss(pk, sig)
                    } else {
                        let pk = noble_verify_core::pqc_lms::LmsPublicKey::from_bytes(pk_bytes)
                            .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
                        let sig = noble_verify_core::pqc_lms::LmsSignature::from_bytes(sig_bytes)
                            .map_err(|_| AbiStatus::NpkgLmsSignatureInvalid)?;
                        ParsedAdmitPqc::Lms(pk, sig)
                    }
                }
            };

            let checkpoint = cached_base_checkpoint(base_ndjson)?;
            let auth = match &parsed_pqc {
                ParsedAdmitPqc::Lms(pk, sig) => NpkgV3Auth::PinnedLmsSignatureV3 {
                    pubkey: pk,
                    signature: sig,
                    custody: ReleaseKeyCustodyProfile::ProductionRelease,
                },
                ParsedAdmitPqc::Hss(pk, sig) => NpkgV3Auth::PinnedHssSignatureV3 {
                    pubkey: pk,
                    signature: sig,
                    custody: ReleaseKeyCustodyProfile::ProductionRelease,
                },
            };
            let policy = NpkgV3AdmissionPolicy {
                base_checkpoint: &checkpoint,
                expected_symbol_spec_ids: None,
                expected_statements: &expected_statements,
                symbol_bindings: &symbol_bindings,
                limits: KernelCheckLimits::default_nostd(),
            };

            let mut runtime = if integrity_only {
                AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3_integrity_only(
                    npkg_bytes,
                    &auth,
                    &policy,
                    MAX_ADMIT_EXEC_POOL_BYTES,
                )
            } else {
                AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3(
                    npkg_bytes,
                    &auth,
                    &policy,
                    MAX_ADMIT_EXEC_POOL_BYTES,
                )
            }
            .map_err(|e| map_dogfood_code_to_abi(e.code))?;

            let st = match verify_npkg_v3_structural_bytes(npkg_bytes) {
                Ok(v) => v,
                Err(e) => {
                    let _ = runtime.revoke_rx();
                    return Err(map_npkg_v3_err_to_abi(e.kind));
                }
            };
            let sym_count = match u32::try_from(runtime.replayed_symbol_count()) {
                Ok(v) => v,
                Err(_) => {
                    let _ = runtime.revoke_rx();
                    return Err(AbiStatus::LenOverflow);
                }
            };
            let base_decl_count = match u32::try_from(checkpoint.base_decl_count()) {
                Ok(v) => v,
                Err(_) => {
                    let _ = runtime.revoke_rx();
                    return Err(AbiStatus::LenOverflow);
                }
            };
            let summary = NobleNpkgNld1VerifyOut {
                admitted: 1,
                npkg_version: st.version(),
                npkg_flags: st.flags(),
                sym_count,
                base_decl_count,
                delta_checked_decls: runtime.delta_checked_decls(),
                delta_checked_theorems: runtime.delta_checked_theorems(),
                delta_checked_defs: runtime.delta_checked_defs(),
                exec_text_off: st.exec_text_off(),
                exec_text_len: st.exec_text_len(),
                steps_used: runtime.steps_used(),
                delta_wire_bytes: st.proof_table_len(),
                spec_id: *st.spec_id(),
                contract_id: *st.contract_id(),
                abi_id: *st.abi_id(),
                exec_text_blake3: *runtime.exec_text_blake3(),
                npkg_blake3: *runtime.npkg_blake3(),
                base_closure_blake3: checkpoint.closure_blake3(),
                delta_payload_blake3: *st.proof_table_blake3(),
            };
            if let Err(err) = unsafe { write_optional_out(out_summary, summary) } {
                let _ = runtime.revoke_rx();
                return Err(err);
            }
            let handle_id = {
                let mut tbl = match handle_table().lock() {
                    Ok(g) => g,
                    Err(_) => {
                        let _ = runtime.revoke_rx();
                        return Err(AbiStatus::InternalPanic);
                    }
                };
                match tbl.insert(runtime) {
                    Ok(id) => id,
                    Err((status, mut rt)) => {
                        let _ = rt.revoke_rx();
                        return Err(status);
                    }
                }
            };
            unsafe {
                ptr::write_unaligned(out_handle, handle_id);
            }
            Ok(())
        })
    }

    /// First-class admitted `.npkg` v3 open + OS-W^X RX seal C-ABI entry point (`FullIsaAdmit`,
    /// `ProofSemanticsClass::IsaRefinement`).
    ///
    /// Routes exclusively through the single Gate 17 registered choke point
    /// `AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3` (embedded `#![no_std]` `NoStdLeanKernel`
    /// replay + consumer statement & exact code-byte binding + meaning-closure pin + production
    /// SP 800-208 LMS/HSS authentication + `DEV_CI_LMS_PUBKEY_BLAKE3` firewall + linear `SealPermit`
    /// + `OsExecMemoryPort`). Rejects `code_layout = 2` (`Blake3ByteArrayRef`) and integrity-only
    /// predicates fail-closed with `NpkgV3IntegrityOnlyNotIsaRefinement` (`-140`).
    #[no_mangle]
    pub unsafe extern "C" fn noble_npkg_open_admitted_v3(
        npkg_ptr: *const u8,
        npkg_len: usize,
        base_ndjson_ptr: *const u8,
        base_ndjson_len: usize,
        expected_stmts_ptr: *const NobleStdlibExpectedStmtDesc,
        expected_stmts_count: usize,
        lms_pubkey_ptr: *const u8,
        lms_pubkey_len: usize,
        lms_sig_ptr: *const u8,
        lms_sig_len: usize,
        out_handle: *mut NobleAdmittedHandle,
        out_summary: *mut NobleNpkgNld1VerifyOut,
    ) -> i32 {
        unsafe {
            open_npkg_v3_impl(OpenNpkgV3Args {
                npkg_ptr,
                npkg_len,
                base_ndjson_ptr,
                base_ndjson_len,
                expected_stmts_ptr,
                expected_stmts_count,
                lms_pubkey_ptr,
                lms_pubkey_len,
                lms_sig_ptr,
                lms_sig_len,
                out_handle,
                out_summary,
                integrity_only: false,
            })
        }
    }

    /// Integrity-only `.npkg` v3 open + OS-W^X RX seal C-ABI entry point
    /// (`ProofSemanticsClass::IntegrityByteBindingOnly`).
    ///
    /// Routes exclusively through `AdmittedStoreWorldRuntime::admit_and_seal_npkg_v3_integrity_only`,
    /// admitting O(1) `code_layout = 2` (`Blake3ByteArrayRef`) containers and integrity-only
    /// byte-binding proofs honestly without misclaiming `IsaRefinement`.
    #[no_mangle]
    pub unsafe extern "C" fn noble_npkg_open_integrity_v3(
        npkg_ptr: *const u8,
        npkg_len: usize,
        base_ndjson_ptr: *const u8,
        base_ndjson_len: usize,
        expected_stmts_ptr: *const NobleStdlibExpectedStmtDesc,
        expected_stmts_count: usize,
        lms_pubkey_ptr: *const u8,
        lms_pubkey_len: usize,
        lms_sig_ptr: *const u8,
        lms_sig_len: usize,
        out_handle: *mut NobleAdmittedHandle,
        out_summary: *mut NobleNpkgNld1VerifyOut,
    ) -> i32 {
        unsafe {
            open_npkg_v3_impl(OpenNpkgV3Args {
                npkg_ptr,
                npkg_len,
                base_ndjson_ptr,
                base_ndjson_len,
                expected_stmts_ptr,
                expected_stmts_count,
                lms_pubkey_ptr,
                lms_pubkey_len,
                lms_sig_ptr,
                lms_sig_len,
                out_handle,
                out_summary,
                integrity_only: true,
            })
        }
    }

    /// Look up an admitted host-ISA symbol inside a generational [`NobleAdmittedHandle`].
    #[no_mangle]
    pub unsafe extern "C" fn noble_npkg_admitted_lookup_v3(
        handle: NobleAdmittedHandle,
        sym_ptr: *const u8,
        sym_len: usize,
        out_exec_offset: *mut usize,
        out_size_bytes: *mut usize,
        out_stack_bound: *mut u32,
    ) -> i32 {
        run_abi_boundary(|| {
            let sym_raw = unsafe {
                borrow_strict_required_bytes(
                    sym_ptr,
                    sym_len,
                    MAX_LOOKUP_SYM_BYTES,
                    AbiStatus::InvalidArg,
                )
            }?;
            let sym_name = core::str::from_utf8(sym_raw).map_err(|_| AbiStatus::InvalidArg)?;
            let tbl = handle_table()
                .lock()
                .map_err(|_| AbiStatus::InternalPanic)?;
            let runtime = tbl.get(handle)?;
            let info = runtime
                .symbol_info(sym_name)
                .ok_or(AbiStatus::NpkgBadSymbol)?;
            let exec_offset = info.exec_offset;
            let size_bytes = info.size_bytes;
            let stack_bound_bytes = info.stack_bound_bytes;
            drop(tbl);
            unsafe {
                write_optional_out(out_exec_offset, exec_offset)?;
                write_optional_out(out_size_bytes, size_bytes)?;
                write_optional_out(out_stack_bound, stack_bound_bytes)?;
            }
            Ok(())
        })
    }

    /// Invoke an admitted zero-pointer scalar symbol (up to 6 `i64` args) inside a generational
    /// [`NobleAdmittedHandle`], refusing non-`Scalar6` symbols fail-closed.
    #[no_mangle]
    pub unsafe extern "C" fn noble_npkg_admitted_call_scalar6_v3(
        handle: NobleAdmittedHandle,
        sym_ptr: *const u8,
        sym_len: usize,
        a0: i64,
        a1: i64,
        a2: i64,
        a3: i64,
        a4: i64,
        a5: i64,
        out_ret: *mut i64,
    ) -> i32 {
        run_abi_boundary(|| {
            if out_ret.is_null() {
                return Err(AbiStatus::NullArg);
            }
            let sym_raw = unsafe {
                borrow_strict_required_bytes(
                    sym_ptr,
                    sym_len,
                    MAX_LOOKUP_SYM_BYTES,
                    AbiStatus::InvalidArg,
                )
            }?;
            let sym_name = core::str::from_utf8(sym_raw).map_err(|_| AbiStatus::InvalidArg)?;
            let tbl = handle_table()
                .lock()
                .map_err(|_| AbiStatus::InternalPanic)?;
            let runtime = tbl.get(handle)?;
            let ret = runtime
                .call_symbol_scalar6_checked(sym_name, a0, a1, a2, a3, a4, a5)
                .map_err(|e| map_dogfood_code_to_abi(e.code))?;
            drop(tbl);
            unsafe {
                write_optional_out(out_ret, ret)?;
            }
            Ok(())
        })
    }

    /// Invoke an admitted StoreWorld 4-arg symbol `(ro_buf0, rw_buf1, arg2, arg3)` inside a
    /// generational [`NobleAdmittedHandle`], enforcing `StoreWorldRo0` ABI, checked non-overlap
    /// (zero Rust `&[u8]`/`&mut [u8]` aliasing UB), and `@pre` minimum buffer lengths.
    #[no_mangle]
    pub unsafe extern "C" fn noble_npkg_admitted_call_ro0_v3(
        handle: NobleAdmittedHandle,
        sym_ptr: *const u8,
        sym_len: usize,
        buf0_ptr: *const u8,
        buf0_len: usize,
        buf1_ptr: *mut u8,
        buf1_len: usize,
        arg2: i64,
        arg3: i64,
        out_ret: *mut i64,
    ) -> i32 {
        run_abi_boundary(|| {
            if out_ret.is_null() || buf0_ptr.is_null() || buf1_ptr.is_null() {
                return Err(AbiStatus::NullArg);
            }
            if buf0_len == 0 || buf1_len == 0 {
                return Err(AbiStatus::InvalidArg);
            }
            if buf0_len > MAX_CALL_IO_BYTES || buf1_len > MAX_CALL_IO_BYTES {
                return Err(AbiStatus::LenOverflow);
            }
            check_ptr_range(buf0_ptr as usize, buf0_len)?;
            check_ptr_range(buf1_ptr as usize, buf1_len)?;
            let sym_raw = unsafe {
                borrow_strict_required_bytes(
                    sym_ptr,
                    sym_len,
                    MAX_LOOKUP_SYM_BYTES,
                    AbiStatus::InvalidArg,
                )
            }?;
            let sym_name = core::str::from_utf8(sym_raw).map_err(|_| AbiStatus::InvalidArg)?;
            let tbl = handle_table()
                .lock()
                .map_err(|_| AbiStatus::InternalPanic)?;
            let runtime = tbl.get(handle)?;
            let ret = unsafe {
                runtime.call_symbol_ro0_checked_raw(
                    sym_name, buf0_ptr, buf0_len, buf1_ptr, buf1_len, arg2, arg3,
                )
            }
            .map_err(|e| map_dogfood_code_to_abi(e.code))?;
            drop(tbl);
            unsafe {
                write_optional_out(out_ret, ret)?;
            }
            Ok(())
        })
    }

    /// Irreversibly revoke RX pages to `PROT_NONE` and retire a generational [`NobleAdmittedHandle`].
    #[no_mangle]
    pub unsafe extern "C" fn noble_npkg_admitted_close_v3(handle: NobleAdmittedHandle) -> i32 {
        run_abi_boundary(|| {
            let mut runtime = {
                let mut tbl = handle_table()
                    .lock()
                    .map_err(|_| AbiStatus::InternalPanic)?;
                tbl.remove(handle)?
            };
            runtime
                .revoke_rx()
                .map_err(|e| map_dogfood_code_to_abi(e.code))?;
            drop(runtime);
            Ok(())
        })
    }
}

#[cfg(all(feature = "std", unix))]
pub use admitted_open_v3::{
    noble_npkg_admitted_call_ro0_v3, noble_npkg_admitted_call_scalar6_v3,
    noble_npkg_admitted_close_v3, noble_npkg_admitted_lookup_v3, noble_npkg_open_admitted_v3,
    noble_npkg_open_integrity_v3, NobleAdmittedHandle, NOBLE_ADMITTED_HANDLE_INVALID,
};
