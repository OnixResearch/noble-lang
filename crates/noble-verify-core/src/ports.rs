#![forbid(unsafe_code)]
//! Shared `#![no_std]` + `alloc` Hexagonal Port contract for Noble verification cores.

use alloc::{collections::BTreeMap, format, string::{String, ToString}, vec, vec::Vec};
use core::fmt;

use crate::lean_kernel_nostd::{
    check_export_dag_kernel_with_observer, KernelCheckLimits, KernelEvalMode, NoOpUnfoldObserver,
    NoStdKernelError, UnfoldObserver,
};
use crate::npkg_core::{
    verify_npkg_container_bytes, NpkgContainerView, NpkgCoreAuth, NpkgCoreError,
};
pub use crate::npkg_v3_core::{SealPermit, SealPermitProvenance};
use crate::option_b_dag::{audit_option_b_export_nostd, NoStdOptionBBinding, OptionBNoStdError};
use crate::pqc_lms::{
    shake256, verify_hss_signature, verify_lms_signature, HssPublicKey, HssSignature, LmsError,
    LmsPublicKey, LmsSignature,
};
use crate::recipe::{define_coded_error, impl_getters};

pub trait HashKernelPort {
    fn blake3_256(&self, data: &[u8]) -> [u8; 32];
    fn shake256_xof(&self, data: &[u8], out: &mut [u8]);
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RustHashKernel;
impl RustHashKernel { pub const fn new() -> Self { Self } }
impl HashKernelPort for RustHashKernel {
    fn blake3_256(&self, data: &[u8]) -> [u8; 32] { *blake3::hash(data).as_bytes() }
    fn shake256_xof(&self, data: &[u8], out: &mut [u8]) { shake256(data, out); }
}

pub trait LmsVerifierPort {
    fn verify_lms(&self, pk: &LmsPublicKey, msg: &[u8], sig: &LmsSignature) -> Result<(), LmsError>;
    fn verify_hss(&self, pk: &HssPublicKey, msg: &[u8], sig: &HssSignature) -> Result<(), LmsError>;
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RustLmsVerifier;
impl RustLmsVerifier { pub const fn new() -> Self { Self } }
impl LmsVerifierPort for RustLmsVerifier {
    fn verify_lms(&self, pk: &LmsPublicKey, msg: &[u8], sig: &LmsSignature) -> Result<(), LmsError> {
        verify_lms_signature(pk, sig, msg).map(|_| ())
    }
    fn verify_hss(&self, pk: &HssPublicKey, msg: &[u8], sig: &HssSignature) -> Result<(), LmsError> {
        verify_hss_signature(pk, msg, sig).map(|_| ())
    }
}

pub trait NpkgVerifierPort {
    fn verify_container<'a>(&self, bytes: &'a [u8], auth: &NpkgCoreAuth<'_>) -> Result<NpkgContainerView<'a>, NpkgCoreError>;
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RustNpkgVerifier;
impl RustNpkgVerifier { pub const fn new() -> Self { Self } }
impl NpkgVerifierPort for RustNpkgVerifier {
    fn verify_container<'a>(&self, bytes: &'a [u8], auth: &NpkgCoreAuth<'_>) -> Result<NpkgContainerView<'a>, NpkgCoreError> {
        verify_npkg_container_bytes(bytes, auth)
    }
}

pub trait ArtifactByteSourcePort {
    fn load_bytes(&self, id: &[u8; 32]) -> Result<Vec<u8>, NpkgCoreError>;
}

pub trait MonotonicClockPort {
    fn now_secs(&self) -> u64;
}

pub const NOSTD_LEAN_KERNEL_ID: &str = "noble-nostd-lean435-kernel/v1";
pub const E_EXEC_MEM_ZERO_SIZE: &str = "E_EXEC_MEM_ZERO_SIZE";
pub const E_EXEC_MEM_CAPACITY_EXCEEDED: &str = "E_EXEC_MEM_CAPACITY_EXCEEDED";
pub const E_EXEC_MEM_UNKNOWN_REGION: &str = "E_EXEC_MEM_UNKNOWN_REGION";
pub const E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN: &str = "E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN";
pub const E_EXEC_MEM_OUT_OF_BOUNDS: &str = "E_EXEC_MEM_OUT_OF_BOUNDS";
pub const E_EXEC_MEM_ALREADY_SEALED: &str = "E_EXEC_MEM_ALREADY_SEALED";
pub const E_EXEC_MEM_WX_FORBIDDEN: &str = "E_EXEC_MEM_WX_FORBIDDEN";
pub const E_EXEC_MEM_OS_SYSCALL_FAILED: &str = "E_EXEC_MEM_OS_SYSCALL_FAILED";

define_coded_error!(ZeroTrustSandboxError);
define_coded_error!(ExecMemoryError);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofKernelError {
    OptionBAudit(OptionBNoStdError),
    KernelCheck(NoStdKernelError),
    Sandbox(ZeroTrustSandboxError),
}

impl ProofKernelError {
    pub const fn code(&self) -> &'static str {
        match self {
            Self::OptionBAudit(e) => e.code,
            Self::KernelCheck(e) => e.code,
            Self::Sandbox(e) => e.code,
        }
    }
}

impl fmt::Display for ProofKernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::OptionBAudit(e) => write!(f, "{e}"),
            Self::KernelCheck(e) => write!(f, "{e}"),
            Self::Sandbox(e) => write!(f, "{e}"),
        }
    }
}

impl From<OptionBNoStdError> for ProofKernelError { fn from(e: OptionBNoStdError) -> Self { Self::OptionBAudit(e) } }
impl From<NoStdKernelError> for ProofKernelError { fn from(e: NoStdKernelError) -> Self { Self::KernelCheck(e) } }
impl From<ZeroTrustSandboxError> for ProofKernelError { fn from(e: ZeroTrustSandboxError) -> Self { Self::Sandbox(e) } }

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedExportReceipt {
    export_blake3: [u8; 32],
    theorem_name: String,
    theorem_type_blake3: [u8; 32],
    format_version: String,
    checked_decls: usize,
    checked_theorems: usize,
    checked_defs: usize,
    verified_base_decls: usize,
    value_bound_defs: usize,
    axioms: Vec<String>,
    steps_used: u64,
    expr_nodes_allocated: usize,
    kernel_id: &'static str,
}

impl_getters!(CheckedExportReceipt {
    copy export_blake3: [u8; 32],
    ref theorem_name: str,
    copy theorem_type_blake3: [u8; 32],
    ref format_version: str,
    copy checked_decls: usize,
    copy checked_theorems: usize,
    copy checked_defs: usize,
    copy verified_base_decls: usize,
    copy value_bound_defs: usize,
    ref axioms: [String],
    copy steps_used: u64,
    copy expr_nodes_allocated: usize,
    copy kernel_id: &'static str,
});

pub trait ProofKernelPort {
    fn verify_option_b_export(
        &self,
        raw_ndjson: &[u8],
        binding: &NoStdOptionBBinding,
        limits: &KernelCheckLimits,
    ) -> Result<CheckedExportReceipt, ProofKernelError>;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoStdLeanKernel {
    eval_mode: KernelEvalMode,
}

impl Default for NoStdLeanKernel { fn default() -> Self { Self::new() } }

impl NoStdLeanKernel {
    pub const fn new() -> Self { Self { eval_mode: KernelEvalMode::Standard } }
    pub const fn with_eval_mode(eval_mode: KernelEvalMode) -> Self { Self { eval_mode } }
    pub const fn plain_way_no_memo() -> Self { Self { eval_mode: KernelEvalMode::PlainWayNoMemo } }
    pub const fn eval_mode(&self) -> KernelEvalMode { self.eval_mode }

    pub fn verify_option_b_export(
        &self,
        raw_ndjson: &[u8],
        binding: &NoStdOptionBBinding,
        limits: &KernelCheckLimits,
    ) -> Result<CheckedExportReceipt, ProofKernelError> {
        self.verify_option_b_export_with_observer(raw_ndjson, binding, limits, &mut NoOpUnfoldObserver)
    }

    pub fn verify_option_b_export_with_observer<O: UnfoldObserver>(
        &self,
        raw_ndjson: &[u8],
        binding: &NoStdOptionBBinding,
        limits: &KernelCheckLimits,
        observer: &mut O,
    ) -> Result<CheckedExportReceipt, ProofKernelError> {
        let (dag, audit) = audit_option_b_export_nostd(raw_ndjson, binding)?;
        let kernel = check_export_dag_kernel_with_observer(&dag, &binding.theorem_name, limits, self.eval_mode, observer)?;
        Ok(CheckedExportReceipt {
            export_blake3: audit.export_blake3(),
            theorem_name: audit.theorem_name().to_string(),
            theorem_type_blake3: audit.theorem_type_blake3(),
            format_version: audit.format_version().to_string(),
            checked_decls: kernel.checked_decls(),
            checked_theorems: kernel.checked_theorems(),
            checked_defs: kernel.checked_defs(),
            verified_base_decls: audit.verified_base_decls(),
            value_bound_defs: audit.value_bound_defs(),
            axioms: kernel.axioms_used().to_vec(),
            steps_used: kernel.steps_used(),
            expr_nodes_allocated: kernel.expr_nodes_allocated(),
            kernel_id: NOSTD_LEAN_KERNEL_ID,
        })
    }
}

impl ProofKernelPort for NoStdLeanKernel {
    fn verify_option_b_export(
        &self,
        raw_ndjson: &[u8],
        binding: &NoStdOptionBBinding,
        limits: &KernelCheckLimits,
    ) -> Result<CheckedExportReceipt, ProofKernelError> {
        Self::verify_option_b_export(self, raw_ndjson, binding, limits)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WxPageState { RwNx, RxClean }

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExecRegionId(u64);

impl ExecRegionId {
    pub const fn raw(self) -> u64 { self.0 }

    #[cfg(feature = "audited-os-exec-port")]
    pub const fn from_audited_os_port(raw: u64) -> Self { Self(raw) }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IcacheBarrierKind {
    Simulated,
    Aarch64DcCvauIcIvauIsb,
    X86_64SerializingBarrier,
    OsClearCache,
}

/// Instruction-cache / TLB coherency flush witness for a sealed region.
///
/// A struct literal does not compile:
///
/// ```compile_fail,E0451
/// use noble_verify_core::ports::{ExecRegionId, IcacheBarrierKind, IcacheFlushWitness};
/// fn forge(region_id: ExecRegionId) -> IcacheFlushWitness {
///     IcacheFlushWitness {
///         region_id,
///         byte_len: 4,
///         code_blake3: [0u8; 32],
///         barrier_kind: IcacheBarrierKind::X86_64SerializingBarrier,
///     }
/// }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IcacheFlushWitness {
    region_id: ExecRegionId,
    byte_len: usize,
    code_blake3: [u8; 32],
    barrier_kind: IcacheBarrierKind,
}

impl_getters!(IcacheFlushWitness {
    copy region_id: ExecRegionId,
    copy byte_len: usize,
    copy code_blake3: [u8; 32],
    copy barrier_kind: IcacheBarrierKind,
});

/// Witness of a region sealed from `RwNx` to `RxClean`.
#[cfg_attr(
    not(feature = "audited-os-exec-port"),
    doc = r#"
```compile_fail,E0599
use noble_verify_core::ports::{ExecRegionId, IcacheBarrierKind, SealedExecRegion};
fn forge(region_id: ExecRegionId) {
    let _ = SealedExecRegion::from_audited_os_seal(
        region_id,
        4,
        4096,
        [0u8; 32],
        IcacheBarrierKind::X86_64SerializingBarrier,
    );
}
```
"#
)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SealedExecRegion {
    region_id: ExecRegionId,
    byte_len: usize,
    page_aligned_len: usize,
    code_blake3: [u8; 32],
    icache_flush_witness: IcacheFlushWitness,
}

impl_getters!(SealedExecRegion {
    copy region_id: ExecRegionId,
    copy byte_len: usize,
    copy page_aligned_len: usize,
    copy code_blake3: [u8; 32],
    cref icache_flush_witness: IcacheFlushWitness,
});

impl SealedExecRegion {
    #[cfg(feature = "audited-os-exec-port")]
    pub fn from_audited_os_seal(
        region_id: ExecRegionId,
        byte_len: usize,
        page_aligned_len: usize,
        code_blake3: [u8; 32],
        barrier_kind: IcacheBarrierKind,
    ) -> Result<Self, ExecMemoryError> {
        if matches!(barrier_kind, IcacheBarrierKind::Simulated) {
            return Err(ExecMemoryError::new(E_EXEC_MEM_WX_FORBIDDEN, "audited OS seal must execute a real hardware I-cache coherency barrier"));
        }
        if byte_len == 0 || page_aligned_len < byte_len {
            return Err(ExecMemoryError::new(E_EXEC_MEM_ZERO_SIZE, "audited OS seal requires non-zero byte_len <= page_aligned_len"));
        }
        let icache_flush_witness = IcacheFlushWitness { region_id, byte_len, code_blake3, barrier_kind };
        Ok(Self { region_id, byte_len, page_aligned_len, code_blake3, icache_flush_witness })
    }
}

/// Transition an `RxClean` Verus `WxPageSlot` to TLB-flushed only with a sealed `IcacheFlushWitness`.
///
/// ```compile_fail,E0308
/// use noble_pcc_elf_core::wx_hotswap_core::{wx_begin_stage, wx_seal_rx_after_verify};
/// use noble_verify_core::ports::wx_mark_tlb_flushed_with_witness;
/// let staged = wx_begin_stage(0x1000, 1, 4, 1).unwrap();
/// let rx = wx_seal_rx_after_verify(staged, true, true).unwrap();
/// let _ = wx_mark_tlb_flushed_with_witness(rx, &(), &[0u8; 32]);
/// ```
pub fn wx_mark_tlb_flushed_with_witness(
    rx_slot: noble_pcc_elf_core::wx_hotswap_core::WxPageSlot,
    witness: &IcacheFlushWitness,
    expected_code_blake3: &[u8; 32],
) -> Result<noble_pcc_elf_core::wx_hotswap_core::WxPageSlot, noble_pcc_elf_core::wx_hotswap_core::WxHotswapError> {
    let witness_len = u64::try_from(witness.byte_len())
        .map_err(|_| noble_pcc_elf_core::wx_hotswap_core::WxHotswapError::BytesHashMismatch)?;
    let matched = crate::pqc_lms::ct_root_eq(&witness.code_blake3(), expected_code_blake3);
    noble_pcc_elf_core::wx_hotswap_core::wx_mark_tlb_flushed_checked(rx_slot, witness_len, matched)
}

pub trait ExecMemoryPort {
    fn alloc_rw_pages(&mut self, byte_len: usize) -> Result<ExecRegionId, ExecMemoryError>;
    fn write_code(&mut self, region: ExecRegionId, offset: usize, bytes: &[u8]) -> Result<(), ExecMemoryError>;
    fn seal_rx_and_flush(&mut self, region: ExecRegionId) -> Result<SealedExecRegion, ExecMemoryError>;
    fn region_state(&self, region: ExecRegionId) -> Result<WxPageState, ExecMemoryError>;
}

#[derive(Debug)]
struct SimulatedWxRegion {
    state: WxPageState,
    requested_len: usize,
    pages: Vec<u8>,
}

#[derive(Debug)]
pub struct SimulatedWxMemoryPort {
    page_size: usize,
    max_total_bytes: usize,
    allocated_bytes: usize,
    next_id: u64,
    regions: BTreeMap<ExecRegionId, SimulatedWxRegion>,
}

impl SimulatedWxMemoryPort {
    pub const DEFAULT_PAGE_SIZE: usize = 4096;

    pub const fn new(max_total_bytes: usize) -> Self {
        Self { page_size: Self::DEFAULT_PAGE_SIZE, max_total_bytes, allocated_bytes: 0, next_id: 1, regions: BTreeMap::new() }
    }
    pub const fn allocated_bytes(&self) -> usize { self.allocated_bytes }

    fn get_region(&self, region: ExecRegionId) -> Result<&SimulatedWxRegion, ExecMemoryError> {
        self.regions.get(&region).ok_or_else(|| ExecMemoryError::new(E_EXEC_MEM_UNKNOWN_REGION, format!("unknown executable region id {}", region.raw())))
    }

    fn get_region_mut(&mut self, region: ExecRegionId) -> Result<&mut SimulatedWxRegion, ExecMemoryError> {
        self.regions.get_mut(&region).ok_or_else(|| ExecMemoryError::new(E_EXEC_MEM_UNKNOWN_REGION, format!("unknown executable region id {}", region.raw())))
    }

    pub fn read_sealed_bytes(&self, region: ExecRegionId) -> Result<&[u8], ExecMemoryError> {
        let entry = self.get_region(region)?;
        match entry.state {
            WxPageState::RxClean => Ok(&entry.pages[..entry.requested_len]),
            WxPageState::RwNx => Err(ExecMemoryError::new(E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN, "region is not yet sealed in RxClean state")),
        }
    }
}

impl ExecMemoryPort for SimulatedWxMemoryPort {
    fn alloc_rw_pages(&mut self, byte_len: usize) -> Result<ExecRegionId, ExecMemoryError> {
        if byte_len == 0 {
            return Err(ExecMemoryError::new(E_EXEC_MEM_ZERO_SIZE, "executable region allocation must be strictly non-zero"));
        }
        let rem = byte_len % self.page_size;
        let aligned = if rem == 0 {
            byte_len
        } else {
            byte_len.checked_add(self.page_size.saturating_sub(rem))
                .ok_or_else(|| ExecMemoryError::new(E_EXEC_MEM_CAPACITY_EXCEEDED, "page-aligned allocation size overflow"))?
        };
        let new_total = self.allocated_bytes.checked_add(aligned)
            .ok_or_else(|| ExecMemoryError::new(E_EXEC_MEM_CAPACITY_EXCEEDED, "total allocated executable memory overflow"))?;
        if new_total > self.max_total_bytes {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_CAPACITY_EXCEEDED,
                format!("allocation of {aligned} bytes exceeds pool capacity {} (currently {})", self.max_total_bytes, self.allocated_bytes),
            ));
        }
        let id = ExecRegionId(self.next_id);
        self.next_id = self.next_id.checked_add(1)
            .ok_or_else(|| ExecMemoryError::new(E_EXEC_MEM_CAPACITY_EXCEEDED, "region id counter overflow"))?;
        self.allocated_bytes = new_total;
        self.regions.insert(id, SimulatedWxRegion { state: WxPageState::RwNx, requested_len: byte_len, pages: vec![0u8; aligned] });
        Ok(id)
    }

    fn write_code(&mut self, region: ExecRegionId, offset: usize, bytes: &[u8]) -> Result<(), ExecMemoryError> {
        let entry = self.get_region_mut(region)?;
        if matches!(entry.state, WxPageState::RxClean) {
            return Err(ExecMemoryError::new(E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN, format!("W^X violation: write rejected on sealed RxClean region {}", region.raw())));
        }
        let end = offset.checked_add(bytes.len())
            .ok_or_else(|| ExecMemoryError::new(E_EXEC_MEM_OUT_OF_BOUNDS, "write offset + len overflow"))?;
        if end > entry.requested_len {
            return Err(ExecMemoryError::new(E_EXEC_MEM_OUT_OF_BOUNDS, format!("write [{offset}..{end}) exceeds region byte length {}", entry.requested_len)));
        }
        entry.pages[offset..end].copy_from_slice(bytes);
        Ok(())
    }

    fn seal_rx_and_flush(&mut self, region: ExecRegionId) -> Result<SealedExecRegion, ExecMemoryError> {
        let entry = self.get_region_mut(region)?;
        if matches!(entry.state, WxPageState::RxClean) {
            return Err(ExecMemoryError::new(E_EXEC_MEM_ALREADY_SEALED, format!("region {} is already sealed in RxClean state", region.raw())));
        }
        entry.state = WxPageState::RxClean;
        let code_blake3 = *blake3::hash(&entry.pages[..entry.requested_len]).as_bytes();
        let icache_flush_witness = IcacheFlushWitness {
            region_id: region,
            byte_len: entry.requested_len,
            code_blake3,
            barrier_kind: IcacheBarrierKind::Simulated,
        };
        Ok(SealedExecRegion {
            region_id: region,
            byte_len: entry.requested_len,
            page_aligned_len: entry.pages.len(),
            code_blake3,
            icache_flush_witness,
        })
    }

    fn region_state(&self, region: ExecRegionId) -> Result<WxPageState, ExecMemoryError> {
        Ok(self.get_region(region)?.state)
    }
}
