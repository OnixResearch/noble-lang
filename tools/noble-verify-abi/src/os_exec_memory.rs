//! Audited OS W^X Executable Memory Port (`OsExecMemoryPort`) with real hardware I-cache
//! coherency barriers (`mmap(RW)` -> copy -> `mprotect(RX)` + AArch64 `DC CVAU`/`IC IVAU`/`ISB`,
//! x86_64 PIC-safe `CPUID`+`LFENCE`, or `__clear_cache`).
//!
//! Gate 17 (`xtask::admission_gate`) audits this file as the sole Rust production
//! `mprotect(PROT_EXEC)` and `SealedExecRegion::from_audited_os_seal` site.

use core::ffi::{c_int, c_long, c_void};
use core::ptr;
use std::collections::BTreeMap;

use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::{
    exec_port_verify_alloc_rw_core, exec_port_verify_write_code_core,
};
use noble_verified_cores::tools_runtime_core::check_cabi_and_os_exec_mem_gate;
use noble_verify_core::ports::{
    ExecMemoryError, ExecMemoryPort, ExecRegionId, IcacheBarrierKind, SealedExecRegion,
    WxPageState, E_EXEC_MEM_ALREADY_SEALED, E_EXEC_MEM_OS_SYSCALL_FAILED, E_EXEC_MEM_OUT_OF_BOUNDS,
    E_EXEC_MEM_UNKNOWN_REGION, E_EXEC_MEM_WX_FORBIDDEN,
};

const PROT_NONE: c_int = 0x0;
const PROT_READ: c_int = 0x1;
const PROT_WRITE: c_int = 0x2;
const PROT_EXEC: c_int = 0x4;

const MAP_PRIVATE: c_int = 0x02;
#[cfg(target_os = "macos")]
const MAP_ANONYMOUS: c_int = 0x1000;
#[cfg(not(target_os = "macos"))]
const MAP_ANONYMOUS: c_int = 0x20;

#[cfg(target_os = "macos")]
const SC_PAGESIZE: c_int = 29;
#[cfg(not(target_os = "macos"))]
const SC_PAGESIZE: c_int = 30;

const MAP_FAILED: *mut c_void = usize::MAX as *mut c_void;

extern "C" {
    fn mmap(
        addr: *mut c_void,
        length: usize,
        prot: c_int,
        flags: c_int,
        fd: c_int,
        offset: isize,
    ) -> *mut c_void;
    fn mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int;
    fn munmap(addr: *mut c_void, length: usize) -> c_int;
    fn sysconf(name: c_int) -> c_long;
}

fn err(code: &'static str, msg: impl Into<String>) -> ExecMemoryError {
    ExecMemoryError::new(code, msg)
}

/// Fail-closed W^X protection mask guard: rejects simultaneous `PROT_WRITE | PROT_EXEC`.
pub fn validate_wx_prot(prot: c_int) -> Result<c_int, ExecMemoryError> {
    let is_w = (prot & PROT_WRITE) != 0;
    let is_x = (prot & PROT_EXEC) != 0;
    if is_x && check_cabi_and_os_exec_mem_gate(1, 1, is_x, is_w).is_err() {
        return Err(err(
            E_EXEC_MEM_WX_FORBIDDEN,
            "W^X violation: PROT_WRITE | PROT_EXEC forbidden",
        ));
    }
    Ok(prot)
}

fn query_os_page_size() -> usize {
    // SAFETY: `sysconf(_SC_PAGESIZE)` has no pointer arguments or memory side effects.
    usize::try_from(unsafe { sysconf(SC_PAGESIZE) })
        .ok()
        .filter(|&ps| ps >= 4096 && ps.is_power_of_two())
        .unwrap_or(4096)
}

/// Execute the mandatory architecture-specific instruction-cache / fetch-pipeline coherency
/// barrier over `[start, start + len)` after `mprotect(PROT_READ | PROT_EXEC)`.
#[cfg(target_arch = "aarch64")]
unsafe fn flush_icache_barrier(start: *const u8, len: usize) -> IcacheBarrierKind {
    // ARMv8-A B2.4.4 / D4.4.11: CTR_EL0 -> DC CVAU -> DSB ISH -> IC IVAU -> DSB ISH + ISB.
    let ctr_el0: u64;
    unsafe {
        core::arch::asm!("mrs {ctr}, ctr_el0", ctr = out(reg) ctr_el0, options(nostack, preserves_flags));
    }
    let iline_bytes = 4usize
        .checked_shl((ctr_el0 & 0xf) as u32)
        .unwrap_or(64)
        .max(4);
    let dline_bytes = 4usize
        .checked_shl(((ctr_el0 >> 16) & 0xf) as u32)
        .unwrap_or(64)
        .max(4);
    let start_addr = start as usize;
    let end_addr = start_addr.saturating_add(len);
    let mut d_addr = start_addr & !(dline_bytes - 1);
    while d_addr < end_addr {
        unsafe {
            core::arch::asm!("dc cvau, {addr}", addr = in(reg) d_addr, options(nostack, preserves_flags));
        }
        d_addr = d_addr.saturating_add(dline_bytes);
    }
    unsafe {
        core::arch::asm!("dsb ish", options(nostack, preserves_flags));
    }
    let mut i_addr = start_addr & !(iline_bytes - 1);
    while i_addr < end_addr {
        unsafe {
            core::arch::asm!("ic ivau, {addr}", addr = in(reg) i_addr, options(nostack, preserves_flags));
        }
        i_addr = i_addr.saturating_add(iline_bytes);
    }
    unsafe {
        core::arch::asm!("dsb ish", "isb", options(nostack, preserves_flags));
    }
    IcacheBarrierKind::Aarch64DcCvauIcIvauIsb
}

#[cfg(target_arch = "x86_64")]
unsafe fn flush_icache_barrier(_start: *const u8, _len: usize) -> IcacheBarrierKind {
    // Intel SDM Vol. 3A §8.1.3 / §8.3: CPUID serializes the instruction fetch pipeline;
    // LFENCE serializes speculative execution. Save/restore RBX via a scratch register so PIC
    // (`cdylib`) builds never clobber LLVM's reserved RBX register.
    unsafe {
        core::arch::asm!(
            "mov {rbx_save}, rbx",
            "cpuid",
            "mov rbx, {rbx_save}",
            "lfence",
            rbx_save = out(reg) _,
            inout("eax") 0u32 => _,
            out("ecx") _,
            out("edx") _,
            options(nostack, preserves_flags),
        );
    }
    IcacheBarrierKind::X86_64SerializingBarrier
}

#[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
unsafe fn flush_icache_barrier(start: *const u8, len: usize) -> IcacheBarrierKind {
    extern "C" {
        fn __clear_cache(begin: *mut u8, end: *mut u8);
    }
    unsafe {
        __clear_cache(start as *mut u8, start.add(len) as *mut u8);
    }
    IcacheBarrierKind::OsClearCache
}

#[derive(Debug)]
enum OsRegionState {
    RwNx,
    RxClean(SealedExecRegion),
    Revoked,
}

impl OsRegionState {
    const fn wx_page_state(&self) -> WxPageState {
        match self {
            Self::RwNx => WxPageState::RwNx,
            Self::RxClean(_) | Self::Revoked => WxPageState::RxClean,
        }
    }
}

#[derive(Debug)]
struct OsWxRegion {
    state: OsRegionState,
    ptr: *mut u8,
    requested_len: usize,
    page_aligned_len: usize,
}

/// Real POSIX OS W^X [`ExecMemoryPort`] backed by `mmap(RW)` -> `mprotect(RX)` + hardware
/// I-cache coherency barrier (`AArch64` `DC CVAU`/`DSB ISH`/`IC IVAU`/`DSB ISH`/`ISB`,
/// `x86_64` `CPUID`+`LFENCE`). Unmaps every allocated page cleanly on [`Drop`].
#[derive(Debug)]
pub struct OsExecMemoryPort {
    page_size: usize,
    max_total_bytes: usize,
    allocated_bytes: usize,
    next_id: u64,
    regions: BTreeMap<ExecRegionId, OsWxRegion>,
}

fn unknown_region(id: ExecRegionId) -> ExecMemoryError {
    err(
        E_EXEC_MEM_UNKNOWN_REGION,
        format!("unknown region {}", id.raw()),
    )
}

impl OsExecMemoryPort {
    pub fn new(max_total_bytes: usize) -> Self {
        Self {
            page_size: query_os_page_size(),
            max_total_bytes,
            allocated_bytes: 0,
            next_id: 1,
            regions: BTreeMap::new(),
        }
    }

    fn region(&self, id: ExecRegionId) -> Result<&OsWxRegion, ExecMemoryError> {
        self.regions.get(&id).ok_or_else(|| unknown_region(id))
    }

    fn region_mut(&mut self, id: ExecRegionId) -> Result<&mut OsWxRegion, ExecMemoryError> {
        self.regions.get_mut(&id).ok_or_else(|| unknown_region(id))
    }

    /// Single reference-monitor funnel validating an active, non-revoked, sealed `RxClean` region
    /// and in-bounds `symbol_offset` through Verus `check_cabi_and_os_exec_mem_gate` before any
    /// RX jump or entry-address query.
    pub fn sealed_entry_ptr(
        &self,
        sealed: &SealedExecRegion,
        symbol_offset: usize,
    ) -> Result<*const u8, ExecMemoryError> {
        let id = sealed.region_id();
        let entry = self.region(id)?;
        if !matches!(&entry.state, OsRegionState::RxClean(w) if w == sealed) {
            return Err(err(
                E_EXEC_MEM_WX_FORBIDDEN,
                format!("region {} not active sealed RxClean", id.raw()),
            ));
        }
        let req_len_u64 = u64::try_from(entry.requested_len).unwrap_or(0);
        let off_end_u64 = u64::try_from(symbol_offset.saturating_add(1)).unwrap_or(u64::MAX);
        if symbol_offset >= entry.requested_len
            || check_cabi_and_os_exec_mem_gate(off_end_u64, req_len_u64, true, false).is_err()
        {
            return Err(err(
                E_EXEC_MEM_OUT_OF_BOUNDS,
                format!("offset {symbol_offset} >= {}", entry.requested_len),
            ));
        }
        // SAFETY: `symbol_offset < entry.requested_len` within the live RX mapping.
        Ok(unsafe { entry.ptr.add(symbol_offset) })
    }

    /// Transition a sealed `RxClean` region irreversibly to `PROT_NONE` guard pages.
    pub fn revoke_rx_region(&mut self, sealed: SealedExecRegion) -> Result<(), ExecMemoryError> {
        let id = sealed.region_id();
        let entry = self.region_mut(id)?;
        if !matches!(entry.state, OsRegionState::RxClean(w) if w == sealed) {
            return Err(err(
                E_EXEC_MEM_WX_FORBIDDEN,
                format!("region {} cannot be revoked", id.raw()),
            ));
        }
        let prot_none = validate_wx_prot(PROT_NONE)?;
        // SAFETY: `entry.ptr` is a live page-aligned mapping of `entry.page_aligned_len` bytes.
        if unsafe { mprotect(entry.ptr as *mut c_void, entry.page_aligned_len, prot_none) } != 0 {
            return Err(err(
                E_EXEC_MEM_OS_SYSCALL_FAILED,
                format!("mprotect(PROT_NONE) failed for region {}", id.raw()),
            ));
        }
        entry.state = OsRegionState::Revoked;
        Ok(())
    }
}

impl Drop for OsExecMemoryPort {
    fn drop(&mut self) {
        for region in self.regions.values() {
            if !region.ptr.is_null() && region.page_aligned_len > 0 {
                // SAFETY: Each entry owns an exclusive `mmap` allocation of `page_aligned_len`.
                let _ = unsafe { munmap(region.ptr as *mut c_void, region.page_aligned_len) };
            }
        }
    }
}

impl ExecMemoryPort for OsExecMemoryPort {
    fn alloc_rw_pages(&mut self, byte_len: usize) -> Result<ExecRegionId, ExecMemoryError> {
        let (aligned, new_total, new_next_id, _w) = exec_port_verify_alloc_rw_core(
            self.page_size,
            self.max_total_bytes,
            self.allocated_bytes,
            self.next_id,
            byte_len,
        )
        .map_err(|c| err(c, c))?;
        let prot_rw = validate_wx_prot(PROT_READ | PROT_WRITE)?;
        // SAFETY: Anonymous private RW (non-executable) mapping of `aligned` bytes.
        let raw_ptr = unsafe {
            mmap(
                ptr::null_mut(),
                aligned,
                prot_rw,
                MAP_PRIVATE | MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if raw_ptr.is_null() || raw_ptr == MAP_FAILED {
            return Err(err(
                E_EXEC_MEM_OS_SYSCALL_FAILED,
                format!("mmap(RW, {aligned}) failed"),
            ));
        }
        let id = ExecRegionId::from_audited_os_port(self.next_id);
        self.next_id = new_next_id;
        self.allocated_bytes = new_total;
        self.regions.insert(
            id,
            OsWxRegion {
                state: OsRegionState::RwNx,
                ptr: raw_ptr as *mut u8,
                requested_len: byte_len,
                page_aligned_len: aligned,
            },
        );
        Ok(id)
    }

    fn write_code(
        &mut self,
        region: ExecRegionId,
        offset: usize,
        bytes: &[u8],
    ) -> Result<(), ExecMemoryError> {
        let entry = self.region_mut(region)?;
        let (_end, _w) = exec_port_verify_write_code_core(
            region.raw(),
            entry.state.wx_page_state(),
            entry.requested_len,
            offset,
            bytes.len(),
        )
        .map_err(|c| err(c, c))?;
        // SAFETY: Verus proved `state == RwNx` and `offset + bytes.len() <= entry.requested_len`.
        unsafe {
            ptr::copy_nonoverlapping(bytes.as_ptr(), entry.ptr.add(offset), bytes.len());
        }
        Ok(())
    }

    fn seal_rx_and_flush(
        &mut self,
        region: ExecRegionId,
    ) -> Result<SealedExecRegion, ExecMemoryError> {
        let entry = self.region_mut(region)?;
        if !matches!(entry.state, OsRegionState::RwNx) {
            return Err(err(
                E_EXEC_MEM_ALREADY_SEALED,
                format!("region {} already sealed or revoked", region.raw()),
            ));
        }
        // Hash staged bytes directly from the private RW mapping before RX transition (anti-TOCTOU).
        // SAFETY: `entry.ptr` is readable for `entry.requested_len` bytes.
        let staged = unsafe { core::slice::from_raw_parts(entry.ptr, entry.requested_len) };
        let code_blake3 = noble_pcc_elf_core::blake3_core::blake3_hash_256(staged);
        let prot_rx = validate_wx_prot(PROT_READ | PROT_EXEC)?;
        // SAFETY: `entry.ptr` is a page-aligned live mapping of `entry.page_aligned_len` bytes.
        if unsafe { mprotect(entry.ptr as *mut c_void, entry.page_aligned_len, prot_rx) } != 0 {
            return Err(err(
                E_EXEC_MEM_OS_SYSCALL_FAILED,
                format!("mprotect(RX) failed for region {}", region.raw()),
            ));
        }
        // Mandatory hardware I-cache / fetch-pipeline coherency barrier AFTER `mprotect(RX)`.
        // SAFETY: `entry.ptr` is readable/executable for `entry.page_aligned_len` bytes.
        let barrier_kind = unsafe { flush_icache_barrier(entry.ptr, entry.page_aligned_len) };
        let sealed = SealedExecRegion::from_audited_os_seal(
            region,
            entry.requested_len,
            entry.page_aligned_len,
            code_blake3,
            barrier_kind,
        )?;
        entry.state = OsRegionState::RxClean(sealed);
        Ok(sealed)
    }

    fn region_state(&self, region: ExecRegionId) -> Result<WxPageState, ExecMemoryError> {
        Ok(self.region(region)?.state.wx_page_state())
    }
}
