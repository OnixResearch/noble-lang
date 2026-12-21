//! Audited OS W^X Executable Memory Port (`OsExecMemoryPort`) with real hardware I-cache
//! coherency barriers (`tools/noble-verify-abi/src/os_exec_memory.rs`).
//!
//! Lives in the standalone `noble-verify-abi` crate (outside the root `#![forbid(unsafe_code)]`
//! workspace) so root crates remain 100% `#![forbid(unsafe_code)]` while providing a real POSIX
//! `mmap(PROT_READ|PROT_WRITE)` -> copy -> `mprotect(PROT_READ|PROT_EXEC)` + mandatory
//! architecture-specific I-cache coherency barrier:
//! - AArch64: `CTR_EL0` (`DminLine`/`IminLine`) -> `DC CVAU` -> `DSB ISH` -> `IC IVAU` -> `DSB ISH` -> `ISB`
//! - x86_64: PIC-safe serializing `CPUID` + `LFENCE`
//! - Other Unix targets: compiler-rt `__clear_cache`
//!
//! Gate 17 (`xtask::admission_gate`) audits this file as the sole Rust production `mprotect(PROT_EXEC)`
//! and `SealedExecRegion::from_audited_os_seal` site.

use core::ffi::{c_int, c_long, c_void};
use core::ptr;
use std::collections::BTreeMap;

use noble_verify_core::ports::{
    ExecMemoryError, ExecMemoryPort, ExecRegionId, IcacheBarrierKind, SealedExecRegion,
    WxPageState, E_EXEC_MEM_ALREADY_SEALED, E_EXEC_MEM_CAPACITY_EXCEEDED,
    E_EXEC_MEM_OS_SYSCALL_FAILED, E_EXEC_MEM_OUT_OF_BOUNDS, E_EXEC_MEM_UNKNOWN_REGION,
    E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN, E_EXEC_MEM_WX_FORBIDDEN, E_EXEC_MEM_ZERO_SIZE,
};

const PROT_NONE: c_int = 0x0;
const PROT_READ: c_int = 0x1;
const PROT_WRITE: c_int = 0x2;
const PROT_EXEC: c_int = 0x4;

const MAP_PRIVATE: c_int = 0x02;
#[cfg(target_os = "linux")]
const MAP_ANONYMOUS: c_int = 0x20;
#[cfg(target_os = "macos")]
const MAP_ANONYMOUS: c_int = 0x1000;
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
const MAP_ANONYMOUS: c_int = 0x20;

#[cfg(target_os = "linux")]
const SC_PAGESIZE: c_int = 30;
#[cfg(target_os = "macos")]
const SC_PAGESIZE: c_int = 29;
#[cfg(not(any(target_os = "linux", target_os = "macos")))]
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

/// Fail-closed W^X protection mask guard: rejects simultaneous `PROT_WRITE | PROT_EXEC`.
pub fn validate_wx_prot(prot: c_int) -> Result<c_int, ExecMemoryError> {
    if (prot & (PROT_WRITE | PROT_EXEC)) == (PROT_WRITE | PROT_EXEC) {
        return Err(ExecMemoryError::new(
            E_EXEC_MEM_WX_FORBIDDEN,
            "W^X violation: simultaneous PROT_WRITE | PROT_EXEC is unconditionally forbidden",
        ));
    }
    Ok(prot)
}

fn query_os_page_size() -> usize {
    // SAFETY: `sysconf(_SC_PAGESIZE)` has no pointer arguments or memory side effects.
    let raw = unsafe { sysconf(SC_PAGESIZE) };
    if raw >= 4096 {
        let ps = raw as usize;
        if ps.is_power_of_two() {
            return ps;
        }
    }
    4096
}

/// Execute the mandatory architecture-specific instruction-cache / fetch-pipeline coherency
/// barrier over `[start, start + len)` after `mprotect(PROT_READ | PROT_EXEC)`.
#[cfg(target_arch = "aarch64")]
unsafe fn flush_icache_barrier(start: *const u8, len: usize) -> IcacheBarrierKind {
    // ARMv8-A Architecture Reference Manual (B2.4.4 / D4.4.11):
    // 1. Read CTR_EL0 to obtain IminLine (bits [3:0]) and DminLine (bits [19:16]).
    // 2. Clean D-cache to Point of Unification (DC CVAU) across [start, end).
    // 3. DSB ISH.
    // 4. Invalidate I-cache to Point of Unification (IC IVAU) across [start, end).
    // 5. DSB ISH + ISB.
    let ctr_el0: u64;
    unsafe {
        core::arch::asm!(
            "mrs {ctr}, ctr_el0",
            ctr = out(reg) ctr_el0,
            options(nostack, preserves_flags),
        );
    }
    let iline_shift = (ctr_el0 & 0xf) as u32;
    let dline_shift = ((ctr_el0 >> 16) & 0xf) as u32;
    let iline_bytes = 4usize.checked_shl(iline_shift).unwrap_or(64).max(4);
    let dline_bytes = 4usize.checked_shl(dline_shift).unwrap_or(64).max(4);

    let start_addr = start as usize;
    let end_addr = start_addr.saturating_add(len);

    let mut d_addr = start_addr & !(dline_bytes - 1);
    while d_addr < end_addr {
        unsafe {
            core::arch::asm!(
                "dc cvau, {addr}",
                addr = in(reg) d_addr,
                options(nostack, preserves_flags),
            );
        }
        d_addr = d_addr.saturating_add(dline_bytes);
    }
    unsafe {
        core::arch::asm!("dsb ish", options(nostack, preserves_flags));
    }

    let mut i_addr = start_addr & !(iline_bytes - 1);
    while i_addr < end_addr {
        unsafe {
            core::arch::asm!(
                "ic ivau, {addr}",
                addr = in(reg) i_addr,
                options(nostack, preserves_flags),
            );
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
struct OsWxRegion {
    state: WxPageState,
    revoked: bool,
    ptr: *mut u8,
    requested_len: usize,
    page_aligned_len: usize,
    sealed_witness: Option<SealedExecRegion>,
}

/// Real POSIX OS W^X [`ExecMemoryPort`] backed by `mmap(RW)` -> `mprotect(RX)` + hardware
/// I-cache coherency barrier (`AArch64` `DC CVAU`/`DSB ISH`/`IC IVAU`/`DSB ISH`/`ISB`,
/// `x86_64` `CPUID`+`LFENCE`).
///
/// Unmaps every allocated page cleanly on [`Drop`].
#[derive(Debug)]
pub struct OsExecMemoryPort {
    page_size: usize,
    max_total_bytes: usize,
    allocated_bytes: usize,
    next_id: u64,
    regions: BTreeMap<ExecRegionId, OsWxRegion>,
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

    pub const fn page_size(&self) -> usize {
        self.page_size
    }

    pub const fn allocated_bytes(&self) -> usize {
        self.allocated_bytes
    }

    /// Transition a sealed `RxClean` region irreversibly to `PROT_NONE` guard pages.
    pub fn revoke_rx_region(&mut self, sealed: SealedExecRegion) -> Result<(), ExecMemoryError> {
        let id = sealed.region_id();
        let entry = self.regions.get_mut(&id).ok_or_else(|| {
            ExecMemoryError::new(
                E_EXEC_MEM_UNKNOWN_REGION,
                format!("unknown OS executable region id {}", id.raw()),
            )
        })?;
        if entry.revoked || entry.sealed_witness != Some(sealed) {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_WX_FORBIDDEN,
                format!(
                    "region {} cannot be revoked (revoked={}, witness_mismatch)",
                    id.raw(),
                    entry.revoked
                ),
            ));
        }
        let prot_none = validate_wx_prot(PROT_NONE)?;
        // SAFETY: `entry.ptr` is a live page-aligned mapping of `entry.page_aligned_len` bytes.
        let rc = unsafe { mprotect(entry.ptr as *mut c_void, entry.page_aligned_len, prot_none) };
        if rc != 0 {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_OS_SYSCALL_FAILED,
                format!("mprotect(PROT_NONE) failed for region {}", id.raw()),
            ));
        }
        entry.revoked = true;
        Ok(())
    }

    /// Execute a zero-argument `extern "C" fn() -> u64` entry point at offset 0 of a live,
    /// sealed, non-revoked [`SealedExecRegion`].
    ///
    /// # Safety
    /// The caller must ensure the sealed bytes at offset 0 of `sealed` constitute a valid
    /// `extern "C" fn() -> u64` function for the host architecture and ABI.
    pub unsafe fn exec_u64_fn0(&self, sealed: &SealedExecRegion) -> Result<u64, ExecMemoryError> {
        let id = sealed.region_id();
        let entry = self.regions.get(&id).ok_or_else(|| {
            ExecMemoryError::new(
                E_EXEC_MEM_UNKNOWN_REGION,
                format!("unknown OS executable region id {}", id.raw()),
            )
        })?;
        if entry.revoked
            || !matches!(entry.state, WxPageState::RxClean)
            || entry.sealed_witness.as_ref() != Some(sealed)
        {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_WX_FORBIDDEN,
                format!("region {} is not an active sealed RxClean region", id.raw()),
            ));
        }
        // SAFETY: `entry.ptr` is mapped `PROT_READ | PROT_EXEC`, I-cache barrier has completed,
        // and the caller guarantees valid `extern "C" fn() -> u64` machine code.
        let func: extern "C" fn() -> u64 = unsafe { core::mem::transmute(entry.ptr) };
        Ok(func())
    }
}

impl Drop for OsExecMemoryPort {
    fn drop(&mut self) {
        for (_, region) in self.regions.iter() {
            if !region.ptr.is_null() && region.page_aligned_len > 0 {
                // SAFETY: Each entry owns an exclusive `mmap` allocation of `page_aligned_len`.
                let _ = unsafe { munmap(region.ptr as *mut c_void, region.page_aligned_len) };
            }
        }
        self.regions.clear();
        self.allocated_bytes = 0;
    }
}

impl ExecMemoryPort for OsExecMemoryPort {
    fn alloc_rw_pages(&mut self, byte_len: usize) -> Result<ExecRegionId, ExecMemoryError> {
        if byte_len == 0 {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_ZERO_SIZE,
                "OS executable region allocation must be strictly non-zero",
            ));
        }
        let rem = byte_len % self.page_size;
        let aligned = if rem == 0 {
            byte_len
        } else {
            byte_len
                .checked_add(self.page_size.saturating_sub(rem))
                .ok_or_else(|| {
                    ExecMemoryError::new(
                        E_EXEC_MEM_CAPACITY_EXCEEDED,
                        "page-aligned OS allocation size overflow",
                    )
                })?
        };
        let new_total = self.allocated_bytes.checked_add(aligned).ok_or_else(|| {
            ExecMemoryError::new(
                E_EXEC_MEM_CAPACITY_EXCEEDED,
                "total OS executable memory capacity overflow",
            )
        })?;
        if new_total > self.max_total_bytes {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_CAPACITY_EXCEEDED,
                format!(
                    "OS allocation of {aligned} bytes exceeds pool capacity {} (currently {})",
                    self.max_total_bytes, self.allocated_bytes
                ),
            ));
        }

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
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_OS_SYSCALL_FAILED,
                format!("mmap(PROT_READ|PROT_WRITE, {aligned}) failed"),
            ));
        }

        let id = ExecRegionId::from_audited_os_port(self.next_id);
        self.next_id = self.next_id.checked_add(1).ok_or_else(|| {
            let _ = unsafe { munmap(raw_ptr, aligned) };
            ExecMemoryError::new(E_EXEC_MEM_CAPACITY_EXCEEDED, "OS region id overflow")
        })?;
        self.allocated_bytes = new_total;
        self.regions.insert(
            id,
            OsWxRegion {
                state: WxPageState::RwNx,
                revoked: false,
                ptr: raw_ptr as *mut u8,
                requested_len: byte_len,
                page_aligned_len: aligned,
                sealed_witness: None,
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
        let entry = self.regions.get_mut(&region).ok_or_else(|| {
            ExecMemoryError::new(
                E_EXEC_MEM_UNKNOWN_REGION,
                format!("unknown OS executable region id {}", region.raw()),
            )
        })?;
        if entry.revoked || matches!(entry.state, WxPageState::RxClean) {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN,
                format!(
                    "W^X violation: write rejected on sealed/revoked OS region {}",
                    region.raw()
                ),
            ));
        }
        let end = offset.checked_add(bytes.len()).ok_or_else(|| {
            ExecMemoryError::new(E_EXEC_MEM_OUT_OF_BOUNDS, "write offset + len overflow")
        })?;
        if end > entry.requested_len {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_OUT_OF_BOUNDS,
                format!(
                    "write [{offset}..{end}) exceeds OS region byte length {}",
                    entry.requested_len
                ),
            ));
        }
        // SAFETY: `entry.ptr` is RW-mapped for at least `entry.requested_len` bytes and `end <= entry.requested_len`.
        unsafe {
            ptr::copy_nonoverlapping(bytes.as_ptr(), entry.ptr.add(offset), bytes.len());
        }
        Ok(())
    }

    fn seal_rx_and_flush(
        &mut self,
        region: ExecRegionId,
    ) -> Result<SealedExecRegion, ExecMemoryError> {
        let entry = self.regions.get_mut(&region).ok_or_else(|| {
            ExecMemoryError::new(
                E_EXEC_MEM_UNKNOWN_REGION,
                format!("unknown OS executable region id {}", region.raw()),
            )
        })?;
        if entry.revoked || matches!(entry.state, WxPageState::RxClean) {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_ALREADY_SEALED,
                format!("OS region {} is already sealed or revoked", region.raw()),
            ));
        }

        // Hash staged bytes directly from the private RW mapping before RX transition (anti-TOCTOU).
        // SAFETY: `entry.ptr` is readable for `entry.requested_len` bytes.
        let staged = unsafe { core::slice::from_raw_parts(entry.ptr, entry.requested_len) };
        let code_blake3 = *blake3::hash(staged).as_bytes();

        let prot_rx = validate_wx_prot(PROT_READ | PROT_EXEC)?;
        // SAFETY: `entry.ptr` is a page-aligned live mapping of `entry.page_aligned_len` bytes.
        let rc = unsafe { mprotect(entry.ptr as *mut c_void, entry.page_aligned_len, prot_rx) };
        if rc != 0 {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_OS_SYSCALL_FAILED,
                format!(
                    "mprotect(PROT_READ|PROT_EXEC) failed for region {}",
                    region.raw()
                ),
            ));
        }

        // Execute mandatory architecture-specific I-cache / fetch-pipeline coherency barrier
        // AFTER `mprotect(RX)` and BEFORE minting `IcacheFlushWitness`.
        // SAFETY: `entry.ptr` is readable/executable for `entry.page_aligned_len` bytes.
        let barrier_kind = unsafe { flush_icache_barrier(entry.ptr, entry.page_aligned_len) };

        let sealed = SealedExecRegion::from_audited_os_seal(
            region,
            entry.requested_len,
            entry.page_aligned_len,
            code_blake3,
            barrier_kind,
        )?;
        entry.state = WxPageState::RxClean;
        entry.sealed_witness = Some(sealed);
        Ok(sealed)
    }

    fn region_state(&self, region: ExecRegionId) -> Result<WxPageState, ExecMemoryError> {
        self.regions.get(&region).map(|r| r.state).ok_or_else(|| {
            ExecMemoryError::new(
                E_EXEC_MEM_UNKNOWN_REGION,
                format!("unknown OS executable region id {}", region.raw()),
            )
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use noble_pcc_elf_core::wx_hotswap_core::{
        wx_begin_stage, wx_can_execute, wx_seal_rx_after_verify,
    };
    use noble_verify_core::ports::wx_mark_tlb_flushed_with_witness;

    #[test]
    fn os_exec_memory_maps_seals_executes_real_machine_code_and_enforces_wx() {
        // 1. W+X protection mask MUST fail closed.
        let wx_err = validate_wx_prot(PROT_READ | PROT_WRITE | PROT_EXEC)
            .expect_err("W+X protection must be rejected");
        assert_eq!(wx_err.code, E_EXEC_MEM_WX_FORBIDDEN);

        // 2. Real host machine code returning 42u64 (`extern "C" fn() -> u64`).
        #[cfg(target_arch = "x86_64")]
        let (code, expected_barrier): (&[u8], IcacheBarrierKind) = (
            &[0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3], // mov eax, 42; ret
            IcacheBarrierKind::X86_64SerializingBarrier,
        );
        #[cfg(target_arch = "aarch64")]
        let (code, expected_barrier): (&[u8], IcacheBarrierKind) = (
            &[0x40, 0x05, 0x80, 0xd2, 0xc0, 0x03, 0x5f, 0xd6], // mov x0, #42; ret
            IcacheBarrierKind::Aarch64DcCvauIcIvauIsb,
        );
        #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
        let (code, expected_barrier): (&[u8], IcacheBarrierKind) =
            (&[0u8; 4], IcacheBarrierKind::OsClearCache);

        let mut mem = OsExecMemoryPort::new(64 * 1024);
        assert!(mem.page_size() >= 4096);

        // Zero-length and over-capacity allocations fail closed.
        assert_eq!(
            mem.alloc_rw_pages(0).expect_err("zero alloc").code,
            E_EXEC_MEM_ZERO_SIZE
        );
        assert_eq!(
            mem.alloc_rw_pages(128 * 1024).expect_err("over cap").code,
            E_EXEC_MEM_CAPACITY_EXCEEDED
        );

        let region = mem.alloc_rw_pages(code.len()).expect("alloc RW OS pages");
        assert_eq!(mem.region_state(region).unwrap(), WxPageState::RwNx);

        // Out-of-bounds write fails closed.
        assert_eq!(
            mem.write_code(region, code.len(), &[0x90])
                .expect_err("oob write")
                .code,
            E_EXEC_MEM_OUT_OF_BOUNDS
        );

        mem.write_code(region, 0, code).expect("write code to RW");
        let sealed = mem
            .seal_rx_and_flush(region)
            .expect("seal RX + icache barrier");
        let expected_b3 = *blake3::hash(code).as_bytes();
        assert_eq!(sealed.region_id(), region);
        assert_eq!(sealed.byte_len(), code.len());
        assert_eq!(sealed.code_blake3(), expected_b3);
        assert_eq!(
            sealed.icache_flush_witness().barrier_kind(),
            expected_barrier
        );
        assert_eq!(sealed.icache_flush_witness().code_blake3(), expected_b3);
        assert_eq!(mem.region_state(region).unwrap(), WxPageState::RxClean);

        // Bind to Verus WxPageSlot using the sealed IcacheFlushWitness!
        let staged = wx_begin_stage(0x1000_0000, 1, code.len() as u64, 1).unwrap();
        let rx_slot = wx_seal_rx_after_verify(staged, true, true).unwrap();
        let flushed_slot =
            wx_mark_tlb_flushed_with_witness(rx_slot, sealed.icache_flush_witness(), &expected_b3)
                .expect("OS IcacheFlushWitness must authorize TLB-flushed transition");
        wx_can_execute(flushed_slot).expect("flushed slot executable");

        // W^X: writing to a sealed RxClean region fails closed!
        assert_eq!(
            mem.write_code(region, 0, &[0xcc])
                .expect_err("W^X write to RX must fail")
                .code,
            E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN
        );

        // Double seal fails closed!
        assert_eq!(
            mem.seal_rx_and_flush(region)
                .expect_err("double seal must fail")
                .code,
            E_EXEC_MEM_ALREADY_SEALED
        );

        // Execute real sealed machine code on host silicon (x86_64 / aarch64)!
        #[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
        {
            let ret = unsafe { mem.exec_u64_fn0(&sealed) }.expect("execute sealed RX function");
            assert_eq!(ret, 42u64, "sealed machine code must return 42");
        }

        // Revoke to PROT_NONE guard page -> subsequent execution fails closed!
        mem.revoke_rx_region(sealed).expect("revoke to PROT_NONE");
        assert_eq!(
            unsafe { mem.exec_u64_fn0(&sealed) }
                .expect_err("revoked region must refuse execution")
                .code,
            E_EXEC_MEM_WX_FORBIDDEN
        );
    }

    #[test]
    fn from_audited_os_seal_rejects_simulated_barrier_kind() {
        let err = SealedExecRegion::from_audited_os_seal(
            ExecRegionId::from_audited_os_port(1),
            4,
            4096,
            [0x11u8; 32],
            IcacheBarrierKind::Simulated,
        )
        .expect_err("Simulated barrier kind must be rejected by from_audited_os_seal");
        assert_eq!(err.code, E_EXEC_MEM_WX_FORBIDDEN);
    }
}
