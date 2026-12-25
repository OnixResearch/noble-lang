#![forbid(unsafe_code)]
pub use crate::npkg_v3_core::{SealPermit, SealPermitProvenance};
use crate::{lean_kernel_nostd::*, npkg_core::*, option_b_dag::*, pqc_lms::*, recipe::*};
use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::fmt;
use noble_pcc_elf_core::wx_hotswap_core::{
    wx_mark_tlb_flushed_checked, WxHotswapError, WxPageSlot,
};
macro_rules! unit_adapter {
    ($($t:ident),+ $(,)?) => {
        $(
            #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
            pub struct $t;
            impl $t {
                pub const fn new() -> Self { Self }
            }
        )+
    };
}
unit_adapter!(RustHashKernel, RustLmsVerifier, RustNpkgVerifier);
pub trait HashKernelPort {
    fn blake3_256(&self, data: &[u8]) -> [u8; 32];
    fn shake256_xof(&self, data: &[u8], out: &mut [u8]);
}
impl HashKernelPort for RustHashKernel {
    fn blake3_256(&self, d: &[u8]) -> [u8; 32] {
        blake3_bytes(d)
    }
    fn shake256_xof(&self, d: &[u8], out: &mut [u8]) {
        shake256(d, out);
    }
}
pub trait LmsVerifierPort {
    fn verify_lms(&self, pk: &LmsPublicKey, msg: &[u8], sig: &LmsSignature)
        -> Result<(), LmsError>;
    fn verify_hss(&self, pk: &HssPublicKey, msg: &[u8], sig: &HssSignature)
        -> Result<(), LmsError>;
}
impl LmsVerifierPort for RustLmsVerifier {
    fn verify_lms(&self, pk: &LmsPublicKey, m: &[u8], s: &LmsSignature) -> Result<(), LmsError> {
        verify_lms_signature(pk, s, m).map(|_| ())
    }
    fn verify_hss(&self, pk: &HssPublicKey, m: &[u8], s: &HssSignature) -> Result<(), LmsError> {
        verify_hss_signature(pk, m, s).map(|_| ())
    }
}
pub trait NpkgVerifierPort {
    fn verify_container<'a>(
        &self,
        bytes: &'a [u8],
        auth: &NpkgCoreAuth<'_>,
    ) -> Result<NpkgContainerView<'a>, NpkgCoreError>;
}
impl NpkgVerifierPort for RustNpkgVerifier {
    fn verify_container<'a>(
        &self,
        b: &'a [u8],
        a: &NpkgCoreAuth<'_>,
    ) -> Result<NpkgContainerView<'a>, NpkgCoreError> {
        verify_npkg_container_bytes(b, a)
    }
}
pub trait ArtifactByteSourcePort {
    fn load_bytes(&self, id: &[u8; 32]) -> Result<Vec<u8>, NpkgCoreError>;
}
pub trait MonotonicClockPort {
    fn now_secs(&self) -> u64;
}
pub const NOSTD_LEAN_KERNEL_ID: &str = "noble-nostd-lean435-kernel/v1";
pub_err_codes!(
    E_EXEC_MEM_ZERO_SIZE,
    E_EXEC_MEM_CAPACITY_EXCEEDED,
    E_EXEC_MEM_UNKNOWN_REGION,
    E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN,
    E_EXEC_MEM_OUT_OF_BOUNDS,
    E_EXEC_MEM_ALREADY_SEALED,
    E_EXEC_MEM_WX_FORBIDDEN,
    E_EXEC_MEM_OS_SYSCALL_FAILED
);
define_coded_error!(ZeroTrustSandboxError);
define_coded_error!(ExecMemoryError, fn emerr);
use ExecMemoryError as EME;
macro_rules! echk {
    ($cond:expr, $c:expr, $m:expr) => {
        ensure!($cond, emerr($c, $m))
    };
}
macro_rules! pk_error {
    ($($v:ident($t:ty)),+ $(,)?) => {
        #[derive(Clone, Debug, PartialEq, Eq)]
        pub enum ProofKernelError { $($v($t),)+ }
        impl ProofKernelError {
            pub const fn code(&self) -> &'static str {
                match self { $(Self::$v(e) => e.code,)+ }
            }
        }
        impl fmt::Display for ProofKernelError {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                match self { $(Self::$v(e) => write!(f, "{e}"),)+ }
            }
        }
        $(impl From<$t> for ProofKernelError {
            fn from(e: $t) -> Self { Self::$v(e) }
        })+
    };
}
pk_error!(
    OptionBAudit(OptionBNoStdError),
    KernelCheck(NoStdKernelError),
    Sandbox(ZeroTrustSandboxError),
);
use ProofKernelError as PKE;
sealed_record! {
    pub struct CheckedExportReceipt {
        copy export_blake3: [u8; 32],
        ref theorem_name: String => str,
        copy theorem_type_blake3: [u8; 32],
        ref format_version: String => str,
        copy checked_decls: usize,
        copy checked_theorems: usize,
        copy checked_defs: usize,
        copy verified_base_decls: usize,
        copy value_bound_defs: usize,
        ref axioms: Vec<String> => [String],
        copy steps_used: u64,
        copy expr_nodes_allocated: usize,
        copy kernel_id: &'static str,
    }
}
pub trait ProofKernelPort {
    fn verify_option_b_export(
        &self,
        raw: &[u8],
        binding: &NoStdOptionBBinding,
        limits: &KernelCheckLimits,
    ) -> Result<CheckedExportReceipt, PKE>;
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoStdLeanKernel {
    eval_mode: KernelEvalMode,
}
impl Default for NoStdLeanKernel {
    fn default() -> Self {
        Self::new()
    }
}
impl ProofKernelPort for NoStdLeanKernel {
    fn verify_option_b_export(
        &self,
        raw: &[u8],
        b: &NoStdOptionBBinding,
        l: &KernelCheckLimits,
    ) -> Result<CheckedExportReceipt, PKE> {
        Self::verify_option_b_export(self, raw, b, l)
    }
}
impl NoStdLeanKernel {
    pub const fn new() -> Self {
        Self::with_eval_mode(KernelEvalMode::Standard)
    }
    pub const fn with_eval_mode(eval_mode: KernelEvalMode) -> Self {
        Self { eval_mode }
    }
    pub const fn plain_way_no_memo() -> Self {
        Self::with_eval_mode(KernelEvalMode::PlainWayNoMemo)
    }
    pub const fn eval_mode(&self) -> KernelEvalMode {
        self.eval_mode
    }
    pub fn verify_option_b_export(
        &self,
        raw: &[u8],
        b: &NoStdOptionBBinding,
        l: &KernelCheckLimits,
    ) -> Result<CheckedExportReceipt, PKE> {
        self.verify_option_b_export_with_observer(raw, b, l, &mut NoOpUnfoldObserver)
    }
    pub fn verify_option_b_export_with_observer<O: UnfoldObserver>(
        &self,
        raw: &[u8],
        b: &NoStdOptionBBinding,
        l: &KernelCheckLimits,
        obs: &mut O,
    ) -> Result<CheckedExportReceipt, PKE> {
        let (dag, a) = audit_option_b_export_nostd(raw, b)?;
        let k =
            check_export_dag_kernel_with_observer(&dag, &b.theorem_name, l, self.eval_mode, obs)?;
        Ok(CheckedExportReceipt {
            export_blake3: a.export_blake3(),
            theorem_name: a.theorem_name().to_string(),
            theorem_type_blake3: a.theorem_type_blake3(),
            format_version: a.format_version().to_string(),
            checked_decls: k.checked_decls(),
            checked_theorems: k.checked_theorems(),
            checked_defs: k.checked_defs(),
            verified_base_decls: a.verified_base_decls(),
            value_bound_defs: a.value_bound_defs(),
            axioms: k.axioms_used().to_vec(),
            steps_used: k.steps_used(),
            expr_nodes_allocated: k.expr_nodes_allocated(),
            kernel_id: NOSTD_LEAN_KERNEL_ID,
        })
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WxPageState {
    RwNx,
    RxClean,
}
use WxPageState as S;
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExecRegionId(u64);
impl ExecRegionId {
    pub const fn raw(self) -> u64 {
        self.0
    }
    #[cfg(feature = "audited-os-exec-port")]
    pub const fn from_audited_os_port(raw: u64) -> Self {
        Self(raw)
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IcacheBarrierKind {
    Simulated,
    Aarch64DcCvauIcIvauIsb,
    X86_64SerializingBarrier,
    OsClearCache,
}
#[doc = "```compile_fail,E0451\nuse noble_verify_core::ports::{ExecRegionId, IcacheBarrierKind, IcacheFlushWitness}; fn forge(region_id: ExecRegionId) -> IcacheFlushWitness { IcacheFlushWitness { region_id, byte_len: 4, code_blake3: [0u8; 32], barrier_kind: IcacheBarrierKind::X86_64SerializingBarrier } }\n```"]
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
sealed_record! {
    #[cfg_attr(
        not(feature = "audited-os-exec-port"),
        doc = "```compile_fail,E0599\nuse noble_verify_core::ports::{ExecRegionId, IcacheBarrierKind, SealedExecRegion}; fn forge(r: ExecRegionId) { let _ = SealedExecRegion::from_audited_os_seal(r, 4, 4096, [0u8; 32], IcacheBarrierKind::X86_64SerializingBarrier); }\n```"
    )]
    #[derive(Copy)]
    pub struct SealedExecRegion {
        copy region_id: ExecRegionId,
        copy byte_len: usize,
        copy page_aligned_len: usize,
        copy code_blake3: [u8; 32],
        cref icache_flush_witness: IcacheFlushWitness,
    }
}
impl SealedExecRegion {
    fn mk(r: ExecRegionId, len: usize, pal: usize, b3: [u8; 32], bk: IcacheBarrierKind) -> Self {
        Self {
            region_id: r,
            byte_len: len,
            page_aligned_len: pal,
            code_blake3: b3,
            icache_flush_witness: IcacheFlushWitness {
                region_id: r,
                byte_len: len,
                code_blake3: b3,
                barrier_kind: bk,
            },
        }
    }
    #[cfg(feature = "audited-os-exec-port")]
    pub fn from_audited_os_seal(
        region_id: ExecRegionId,
        byte_len: usize,
        page_aligned_len: usize,
        code_blake3: [u8; 32],
        barrier_kind: IcacheBarrierKind,
    ) -> Result<Self, EME> {
        echk!(
            !matches!(barrier_kind, IcacheBarrierKind::Simulated),
            E_EXEC_MEM_WX_FORBIDDEN,
            "HW"
        );
        echk!(
            byte_len != 0 && page_aligned_len >= byte_len,
            E_EXEC_MEM_ZERO_SIZE,
            "sizes"
        );
        Ok(Self::mk(
            region_id,
            byte_len,
            page_aligned_len,
            code_blake3,
            barrier_kind,
        ))
    }
}
/// ```compile_fail,E0308
/// use noble_pcc_elf_core::wx_hotswap_core::{wx_begin_stage, wx_seal_rx_after_verify}; use noble_verify_core::ports::wx_mark_tlb_flushed_with_witness; let rx = wx_seal_rx_after_verify(wx_begin_stage(0x1000, 1, 4, 1).unwrap(), true, true).unwrap(); let _ = wx_mark_tlb_flushed_with_witness(rx, &(), &[0u8; 32]);
/// ```
pub fn wx_mark_tlb_flushed_with_witness(
    rx_slot: WxPageSlot,
    witness: &IcacheFlushWitness,
    expected_code_blake3: &[u8; 32],
) -> Result<WxPageSlot, WxHotswapError> {
    wx_mark_tlb_flushed_checked(
        rx_slot,
        u64::try_from(witness.byte_len()).map_err(|_| WxHotswapError::BytesHashMismatch)?,
        ct_root_eq(&witness.code_blake3(), expected_code_blake3),
    )
}
pub trait ExecMemoryPort {
    fn alloc_rw_pages(&mut self, byte_len: usize) -> Result<ExecRegionId, EME>;
    fn write_code(&mut self, region: ExecRegionId, offset: usize, bytes: &[u8]) -> Result<(), EME>;
    fn seal_rx_and_flush(&mut self, region: ExecRegionId) -> Result<SealedExecRegion, EME>;
    fn region_state(&self, region: ExecRegionId) -> Result<S, EME>;
}
#[derive(Debug)]
struct SimRegion {
    state: S,
    len: usize,
    pages: Vec<u8>,
}
#[derive(Debug)]
pub struct SimulatedWxMemoryPort {
    page_size: usize,
    max_total_bytes: usize,
    allocated_bytes: usize,
    next_id: u64,
    regions: BTreeMap<ExecRegionId, SimRegion>,
}
fn unk(r: ExecRegionId) -> EME {
    emerr(E_EXEC_MEM_UNKNOWN_REGION, format!("unknown {}", r.raw()))
}
impl SimulatedWxMemoryPort {
    pub const DEFAULT_PAGE_SIZE: usize = 4096;
    pub const fn new(max_total_bytes: usize) -> Self {
        Self {
            page_size: Self::DEFAULT_PAGE_SIZE,
            max_total_bytes,
            allocated_bytes: 0,
            next_id: 1,
            regions: BTreeMap::new(),
        }
    }
    pub const fn allocated_bytes(&self) -> usize {
        self.allocated_bytes
    }
    fn get(&self, r: ExecRegionId) -> Result<&SimRegion, EME> {
        self.regions.get(&r).ok_or_else(|| unk(r))
    }
    fn get_mut(&mut self, r: ExecRegionId) -> Result<&mut SimRegion, EME> {
        self.regions.get_mut(&r).ok_or_else(|| unk(r))
    }
    pub fn read_sealed_bytes(&self, r: ExecRegionId) -> Result<&[u8], EME> {
        let e = self.get(r)?;
        echk!(
            matches!(e.state, S::RxClean),
            E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN,
            "unsealed"
        );
        Ok(&e.pages[..e.len])
    }
}
impl ExecMemoryPort for SimulatedWxMemoryPort {
    fn alloc_rw_pages(&mut self, len: usize) -> Result<ExecRegionId, EME> {
        echk!(len != 0, E_EXEC_MEM_ZERO_SIZE, "zero");
        let cap = |m: &str| emerr(E_EXEC_MEM_CAPACITY_EXCEEDED, m);
        let aligned = match len % self.page_size {
            0 => len,
            r => len
                .checked_add(self.page_size - r)
                .ok_or_else(|| cap("align"))?,
        };
        let total = self
            .allocated_bytes
            .checked_add(aligned)
            .ok_or_else(|| cap("ovf"))?;
        ensure!(total <= self.max_total_bytes, cap("pool"));
        let id = ExecRegionId(self.next_id);
        self.next_id = self.next_id.checked_add(1).ok_or_else(|| cap("id"))?;
        self.allocated_bytes = total;
        self.regions.insert(
            id,
            SimRegion {
                state: S::RwNx,
                len,
                pages: vec![0u8; aligned],
            },
        );
        Ok(id)
    }
    fn write_code(&mut self, r: ExecRegionId, off: usize, bytes: &[u8]) -> Result<(), EME> {
        let e = self.get_mut(r)?;
        echk!(
            !matches!(e.state, S::RxClean),
            E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN,
            "RxClean"
        );
        let end = off
            .checked_add(bytes.len())
            .ok_or_else(|| emerr(E_EXEC_MEM_OUT_OF_BOUNDS, "ovf"))?;
        echk!(end <= e.len, E_EXEC_MEM_OUT_OF_BOUNDS, "OOB");
        e.pages[off..end].copy_from_slice(bytes);
        Ok(())
    }
    fn seal_rx_and_flush(&mut self, r: ExecRegionId) -> Result<SealedExecRegion, EME> {
        let e = self.get_mut(r)?;
        echk!(
            !matches!(e.state, S::RxClean),
            E_EXEC_MEM_ALREADY_SEALED,
            "sealed"
        );
        e.state = S::RxClean;
        Ok(SealedExecRegion::mk(
            r,
            e.len,
            e.pages.len(),
            blake3_bytes(&e.pages[..e.len]),
            IcacheBarrierKind::Simulated,
        ))
    }
    fn region_state(&self, r: ExecRegionId) -> Result<S, EME> {
        Ok(self.get(r)?.state)
    }
}
