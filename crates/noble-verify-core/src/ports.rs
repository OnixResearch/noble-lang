#![forbid(unsafe_code)]
pub use crate::npkg_v3_core::{SealPermit, SealPermitProvenance};
use crate::{
    lean_kernel_nostd::*,
    npkg_core::*,
    option_b_dag::{t::*, *},
    pqc_lms::*,
    recipe::*,
};
use core::fmt;
use noble_pcc_elf_core::wx_hotswap_core::*;
macro_rules! unit_adapter {
    ($($t:ident),+) => {
        $(
            der_c! { #[derive(Default)] pub struct $t; }
            impl $t {
                pub const fn new() -> Self { Self }
            }
        )+
    };
}
unit_adapter!(RustHashKernel, RustLmsVerifier, RustNpkgVerifier);
pub trait HashKernelPort {
    fn blake3_256(&self, data: &[u8]) -> B3;
    fn shake256_xof(&self, data: &[u8], out: &mut [u8]);
}
impl HashKernelPort for RustHashKernel {
    fn blake3_256(&self, d: &[u8]) -> B3 {
        blake3_bytes(d)
    }
    fn shake256_xof(&self, d: &[u8], out: &mut [u8]) {
        shake256(d, out);
    }
}
pub trait LmsVerifierPort {
    fn verify_lms(&self, pk: &LmsPublicKey, m: &[u8], s: &LmsSignature) -> Result<(), LmsError>;
    fn verify_hss(&self, pk: &HssPublicKey, m: &[u8], s: &HssSignature) -> Result<(), LmsError>;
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
        b: &'a [u8],
        a: &NpkgCoreAuth<'_>,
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
    fn load_bytes(&self, id: &B3) -> Result<V<u8>, NpkgCoreError>;
}
pub trait MonotonicClockPort {
    fn now_secs(&self) -> u64;
}
pub const NOSTD_LEAN_KERNEL_ID: &str = "noble-nostd-lean435-kernel/v1";
pub_codes!(
    E_EXEC_MEM_ZERO_SIZE => ZS,
    E_EXEC_MEM_CAPACITY_EXCEEDED => CP,
    E_EXEC_MEM_UNKNOWN_REGION => UK,
    E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN => RX,
    E_EXEC_MEM_OUT_OF_BOUNDS => OB,
    E_EXEC_MEM_ALREADY_SEALED => AS,
    E_EXEC_MEM_WX_FORBIDDEN,
    E_EXEC_MEM_OS_SYSCALL_FAILED,
);
define_coded_error!(ZeroTrustSandboxError);
define_coded_error!(ExecMemoryError);
use {
    CheckedExportReceipt as Cr, ExecRegionId as Id, IcacheBarrierKind as Bk,
    KernelCheckLimits as Kl, KernelEvalMode as Km, NoStdOptionBBinding as Ob,
    ProofKernelError as Pe, SealedExecRegion as Sr, WxPageState as St,
};
type R<T = ()> = Result<T, ExecMemoryError>;
macro_rules! pk_error {
    ($($v:ident($t:ty)),+ $(,)?) => {
        der_eq! { pub enum ProofKernelError { $($v($t),)+ } }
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
        $(
            impl From<$t> for ProofKernelError {
                fn from(e: $t) -> Self { Self::$v(e) }
            }
        )+
    };
}
pk_error!(
    OptionBAudit(OptionBNoStdError),
    KernelCheck(NoStdKernelError),
    Sandbox(ZeroTrustSandboxError),
);
sealed_record! {
    pub struct CheckedExportReceipt(
        0 copy export_blake3: B3,
        1 ref theorem_name: String => str,
        2 copy theorem_type_blake3: B3,
        3 ref format_version: String => str,
        4 copy checked_decls: U,
        5 copy checked_theorems: U,
        6 copy checked_defs: U,
        7 copy verified_base_decls: U,
        8 copy value_bound_defs: U,
        9 ref axioms: V<String> => [String],
        10 copy steps_used: u64,
        11 copy expr_nodes_allocated: U,
        12 copy kernel_id: &'static str,
    )
}
pub trait ProofKernelPort {
    fn verify_option_b_export(&self, raw: &[u8], b: &Ob, l: &Kl) -> Result<Cr, Pe>;
}
der_c! {
    pub struct NoStdLeanKernel(Km);
}
impl Default for NoStdLeanKernel {
    fn default() -> Self {
        Self::new()
    }
}
impl ProofKernelPort for NoStdLeanKernel {
    fn verify_option_b_export(&self, raw: &[u8], b: &Ob, l: &Kl) -> Result<Cr, Pe> {
        Self::verify_option_b_export(self, raw, b, l)
    }
}
impl NoStdLeanKernel {
    pub const fn new() -> Self {
        Self(Km::Standard)
    }
    pub const fn with_eval_mode(m: Km) -> Self {
        Self(m)
    }
    pub const fn plain_way_no_memo() -> Self {
        Self(Km::PlainWayNoMemo)
    }
    cim!(s; pub eval_mode() -> Km => s.0);
    im!(s; pub verify_option_b_export(raw: &[u8], b: &Ob, l: &Kl) -> Result<Cr, Pe> =>
        s.verify_option_b_export_with_observer(raw, b, l, &mut NoOpUnfoldObserver));
    pub fn verify_option_b_export_with_observer<Obv: UnfoldObserver>(
        &self,
        raw: &[u8],
        b: &Ob,
        l: &Kl,
        obs: &mut Obv,
    ) -> Result<Cr, Pe> {
        let (dag, a) = audit_option_b_export_nostd(raw, b)?;
        let k = check_export_dag_kernel_with_observer(&dag, &b.theorem_name, l, self.0, obs)?;
        Ok(Cr(
            a.export_blake3(),
            a.theorem_name().to_string(),
            a.theorem_type_blake3(),
            a.format_version().to_string(),
            k.checked_decls(),
            k.checked_theorems(),
            k.checked_defs(),
            a.verified_base_decls(),
            a.value_bound_defs(),
            k.axioms_used().to_vec(),
            k.steps_used(),
            k.expr_nodes_allocated(),
            NOSTD_LEAN_KERNEL_ID,
        ))
    }
}
der_c! {
    pub enum WxPageState { RwNx, RxClean }
    #[derive(PartialOrd, Ord, Hash)]
    pub struct ExecRegionId(u64);
    pub enum IcacheBarrierKind {
        Simulated,
        Aarch64DcCvauIcIvauIsb,
        X86_64SerializingBarrier,
        OsClearCache,
    }
}
impl Id {
    cim!(val s; pub raw() -> u64 => s.0);
    #[cfg(feature = "audited-os-exec-port")]
    pub const fn from_audited_os_port(raw: u64) -> Self {
        Self(raw)
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::*;
/// let _ = IcacheFlushWitness { region_id: todo!(), byte_len: 4, code_blake3: [0; 32], barrier_kind: todo!() };
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IcacheFlushWitness {
    region_id: ExecRegionId,
    byte_len: usize,
    code_blake3: [u8; 32],
    barrier_kind: IcacheBarrierKind,
}
impl_getters!(IcacheFlushWitness {
    copy region_id: Id,
    copy byte_len: U,
    copy code_blake3: B3,
    copy barrier_kind: Bk,
});
sealed_record! {
    #[cfg_attr(
        not(feature = "audited-os-exec-port"),
        doc = "```compile_fail,E0599\nuse noble_verify_core::*;\nlet _ = SealedExecRegion::from_audited_os_seal(todo!(), 4, 4096, [0; 32], todo!());\n```"
    )]
    #[derive(Copy)]
    pub struct SealedExecRegion(
        0 copy region_id: Id,
        1 copy byte_len: U,
        2 copy page_aligned_len: U,
        3 copy code_blake3: B3,
        4 cref icache_flush_witness: IcacheFlushWitness,
    )
}
impl Sr {
    fn mk(r: Id, len: U, pal: U, b3: B3, bk: Bk) -> Self {
        Self(
            r,
            len,
            pal,
            b3,
            IcacheFlushWitness {
                region_id: r,
                byte_len: len,
                code_blake3: b3,
                barrier_kind: bk,
            },
        )
    }
    #[cfg(feature = "audited-os-exec-port")]
    pub fn from_audited_os_seal(r: Id, len: U, pal: U, b3: B3, bk: Bk) -> R<Self> {
        ck!(bk != Bk::Simulated, E_EXEC_MEM_WX_FORBIDDEN);
        ck!(len != 0 && pal >= len, ZS);
        Ok(Self::mk(r, len, pal, b3, bk))
    }
}
/// ```compile_fail,E0308
/// use noble_verify_core::*;
/// let _ = wx_mark_tlb_flushed_with_witness(todo!(), &(), &[0; 32]);
/// ```
pub fn wx_mark_tlb_flushed_with_witness(
    rx_slot: WxPageSlot,
    witness: &IcacheFlushWitness,
    expected_code_blake3: &[u8; 32],
) -> Result<WxPageSlot, WxHotswapError> {
    wx_mark_tlb_flushed_checked(
        rx_slot,
        u64::try_from(witness.byte_len).map_err(|_| WxHotswapError::BytesHashMismatch)?,
        ct_root_eq(&witness.code_blake3, expected_code_blake3),
    )
}
pub trait ExecMemoryPort {
    fn alloc_rw_pages(&mut self, byte_len: U) -> R<Id>;
    fn write_code(&mut self, region: Id, offset: U, bytes: &[u8]) -> R;
    fn seal_rx_and_flush(&mut self, region: Id) -> R<Sr>;
    fn region_state(&self, region: Id) -> R<St>;
}
#[derive(Debug)]
struct SimRegion(St, U, V<u8>);
#[derive(Debug)]
pub struct SimulatedWxMemoryPort(U, U, U, u64, M<Id, SimRegion>);
impl SimulatedWxMemoryPort {
    pub const DEFAULT_PAGE_SIZE: U = 4096;
    pub const fn new(max: U) -> Self {
        Self(Self::DEFAULT_PAGE_SIZE, max, 0, 1, M::new())
    }
    cim!(s; pub allocated_bytes() -> U => s.2);
    im! {
        s;
        get(r: Id) -> R<&SimRegion> => s.4.get(&r).ek(UK);
        pub read_sealed_bytes(r: Id) -> R<&[u8]> => {
            let e = s.get(r)?;
            ck!(e.0 == St::RxClean, RX);
            Ok(&e.2[..e.1])
        };
    }
    im!(mut s; get_mut(r: Id) -> R<&mut SimRegion> => s.4.get_mut(&r).ek(UK));
}
impl ExecMemoryPort for SimulatedWxMemoryPort {
    fn alloc_rw_pages(&mut self, len: U) -> R<Id> {
        ck!(len != 0, ZS);
        let al = len.checked_next_multiple_of(self.0).ek(CP)?;
        let tot = self.2.checked_add(al).ek(CP)?;
        ck!(tot <= self.1, CP);
        let id = Id(self.3);
        self.3 = self.3.checked_add(1).ek(CP)?;
        self.2 = tot;
        self.4.insert(id, SimRegion(St::RwNx, len, vec![0; al]));
        Ok(id)
    }
    fn write_code(&mut self, r: Id, off: U, b: &[u8]) -> R {
        let e = self.get_mut(r)?;
        ck!(e.0 != St::RxClean, RX);
        let end = off.checked_add(b.len()).ek(OB)?;
        ck!(end <= e.1, OB);
        e.2[off..end].copy_from_slice(b);
        Ok(())
    }
    fn seal_rx_and_flush(&mut self, r: Id) -> R<Sr> {
        let e = self.get_mut(r)?;
        ck!(e.0 != St::RxClean, AS);
        e.0 = St::RxClean;
        Ok(Sr::mk(
            r,
            e.1,
            e.2.len(),
            blake3_bytes(&e.2[..e.1]),
            Bk::Simulated,
        ))
    }
    fn region_state(&self, r: Id) -> R<St> {
        Ok(self.get(r)?.0)
    }
}
