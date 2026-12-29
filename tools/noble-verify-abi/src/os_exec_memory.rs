//! Audited OS W^X Executable Memory Port (`OsExecMemoryPort`) with real hardware I-cache
//! coherency barriers (`mmap(RW)` -> copy -> `mprotect(RX)` + AArch64 `DC CVAU`/`IC IVAU`/`ISB`,
//! x86_64 PIC-safe `CPUID`+`LFENCE`, or `__clear_cache`).
//!
//! All W^X region lifecycle state, bounds checks, and protection-mask invariants live in
//! Verus-verified `#![no_std]` `noble_verify_core::ports::WxRegionTable`. Gate 17
//! (`xtask::admission_gate`) audits this file as the sole Rust production `mprotect(PROT_EXEC)`
//! and `SealedExecRegion::from_audited_os_seal` site.

use core::ffi::{c_int, c_long, c_void};
use core::ptr;

use noble_verified_cores::tools_runtime_core::check_cabi_and_os_exec_mem_gate;
#[cfg(target_arch = "aarch64")]
use noble_verify_core::ports::aarch64_ctr_el0_line_sizes;
use noble_verify_core::ports::{
    normalize_os_page_size, ExecMemoryError, ExecMemoryPort, ExecRegionId, IcacheBarrierKind,
    SealedExecRegion, WxPageState, WxRegionTable, E_EXEC_MEM_OS_SYSCALL_FAILED,
    E_EXEC_MEM_WX_FORBIDDEN,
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

fn syscall_err(msg: impl Into<String>) -> ExecMemoryError {
    ExecMemoryError::new(E_EXEC_MEM_OS_SYSCALL_FAILED, msg)
}

/// Fail-closed W^X protection mask guard: rejects simultaneous `PROT_WRITE | PROT_EXEC`.
pub fn validate_wx_prot(prot: c_int) -> Result<c_int, ExecMemoryError> {
    let (is_w, is_x) = ((prot & PROT_WRITE) != 0, (prot & PROT_EXEC) != 0);
    if is_x && check_cabi_and_os_exec_mem_gate(1, 1, is_x, is_w).is_err() {
        return Err(ExecMemoryError::new(E_EXEC_MEM_WX_FORBIDDEN, "W^X"));
    }
    Ok(prot)
}

#[cfg(target_arch = "aarch64")]
unsafe fn flush_icache_barrier(start: *const u8, len: usize) -> IcacheBarrierKind {
    // ARMv8-A B2.4.4 / D4.4.11: CTR_EL0 -> DC CVAU -> DSB ISH -> IC IVAU -> DSB ISH + ISB.
    let ctr_el0: u64;
    unsafe {
        core::arch::asm!("mrs {ctr}, ctr_el0", ctr = out(reg) ctr_el0, options(nostack, preserves_flags));
    }
    let (iline_bytes, dline_bytes) = aarch64_ctr_el0_line_sizes(ctr_el0);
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
    // Intel SDM Vol. 3A §8.1.3 / §8.3: CPUID serializes fetch; LFENCE serializes speculation.
    // Save/restore RBX via scratch register so PIC (`cdylib`) builds never clobber LLVM's RBX.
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

/// Real POSIX OS W^X [`ExecMemoryPort`] backed by `mmap(RW)` -> `mprotect(RX)` + hardware
/// I-cache coherency barrier. Region state and bounds are enforced by Verus-verified
/// [`WxRegionTable`]; all mappings are unmapped on [`Drop`].
#[derive(Debug)]
pub struct OsExecMemoryPort {
    table: WxRegionTable,
}

impl OsExecMemoryPort {
    pub fn new(max_total_bytes: usize) -> Self {
        // SAFETY: `sysconf(_SC_PAGESIZE)` has no pointer arguments or memory side effects.
        let page_size = normalize_os_page_size(unsafe { sysconf(SC_PAGESIZE) } as i64);
        Self {
            table: WxRegionTable::new(page_size, max_total_bytes),
        }
    }

    pub fn sealed_entry_ptr(
        &self,
        sealed: &SealedExecRegion,
        symbol_offset: usize,
    ) -> Result<*const u8, ExecMemoryError> {
        let base = self.table.verify_sealed_entry(sealed, symbol_offset)?;
        // SAFETY: Verus proved `sealed` is active `RxClean` and `symbol_offset < requested_len`.
        Ok(unsafe { (base as *const u8).add(symbol_offset) })
    }

    pub fn revoke_rx_region(&mut self, sealed: SealedExecRegion) -> Result<(), ExecMemoryError> {
        let (base, page_aligned_len) = self.table.prepare_revoke(&sealed)?;
        let prot_none = validate_wx_prot(PROT_NONE)?;
        // SAFETY: `base` is a live page-aligned mapping of `page_aligned_len` bytes.
        if unsafe { mprotect(base as *mut c_void, page_aligned_len, prot_none) } != 0 {
            return Err(syscall_err("mprotect(PROT_NONE) failed"));
        }
        self.table.commit_revoke(sealed.region_id());
        Ok(())
    }
}

impl Drop for OsExecMemoryPort {
    fn drop(&mut self) {
        for &(base, len) in self.table.mappings() {
            // SAFETY: Each entry owns an exclusive `mmap` allocation of `len` bytes.
            let _ = unsafe { munmap(base as *mut c_void, len) };
        }
    }
}

impl ExecMemoryPort for OsExecMemoryPort {
    fn alloc_rw_pages(&mut self, byte_len: usize) -> Result<ExecRegionId, ExecMemoryError> {
        let (aligned, new_total, id_raw, new_next_id) = self.table.plan_alloc(byte_len)?;
        let prot_rw = validate_wx_prot(PROT_READ | PROT_WRITE)?;
        // SAFETY: Anonymous private RW (non-executable) mapping of `aligned` bytes.
        let raw = unsafe {
            mmap(
                ptr::null_mut(),
                aligned,
                prot_rw,
                MAP_PRIVATE | MAP_ANONYMOUS,
                -1,
                0,
            )
        };
        if raw.is_null() || raw == MAP_FAILED {
            return Err(syscall_err("mmap(RW) failed"));
        }
        let id = ExecRegionId::from_audited_os_port(id_raw);
        self.table
            .commit_alloc(id, new_next_id, new_total, raw as usize, byte_len, aligned);
        Ok(id)
    }

    fn write_code(
        &mut self,
        region: ExecRegionId,
        offset: usize,
        bytes: &[u8],
    ) -> Result<(), ExecMemoryError> {
        let base = self.table.verify_write(region, offset, bytes.len())?;
        // SAFETY: Verus proved `state == RwNx` and `offset + bytes.len() <= requested_len`.
        unsafe {
            ptr::copy_nonoverlapping(bytes.as_ptr(), (base as *mut u8).add(offset), bytes.len());
        }
        Ok(())
    }

    fn seal_rx_and_flush(
        &mut self,
        region: ExecRegionId,
    ) -> Result<SealedExecRegion, ExecMemoryError> {
        let (base, req_len, aligned_len) = self.table.prepare_seal(region)?;
        // SAFETY: `base` is a readable RW mapping of `req_len` bytes.
        let staged = unsafe { core::slice::from_raw_parts(base as *const u8, req_len) };
        let code_blake3 = noble_pcc_elf_core::blake3_core::blake3_hash_256(staged);
        let prot_rx = validate_wx_prot(PROT_READ | PROT_EXEC)?;
        // SAFETY: `base` is a live page-aligned mapping of `aligned_len` bytes.
        if unsafe { mprotect(base as *mut c_void, aligned_len, prot_rx) } != 0 {
            return Err(syscall_err("mprotect(RX) failed"));
        }
        // SAFETY: `base` is readable/executable for `aligned_len` bytes.
        let barrier = unsafe { flush_icache_barrier(base as *const u8, aligned_len) };
        let sealed = SealedExecRegion::from_audited_os_seal(
            region,
            req_len,
            aligned_len,
            code_blake3,
            barrier,
        )?;
        self.table.commit_seal(region, sealed)?;
        Ok(sealed)
    }

    fn region_state(&self, region: ExecRegionId) -> Result<WxPageState, ExecMemoryError> {
        self.table.region_state(region)
    }
}
