#![forbid(unsafe_code)]
pub use crate::host_io::*;
pub use crate::npkg_v3_core::{SealPermit, SealPermitProvenance};
use crate::{lean_kernel_nostd::*, npkg_core::*, option_b_dag::*, pqc_lms::*, recipe::*};
use core::fmt;
use noble_pcc_elf_core::pqc_lms_core::ct_root_eq;
use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::ops as p;
pub use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::ports_api::*;
use noble_pcc_elf_core::wx_hotswap_core::{WxHotswapError, WxPageSlot};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[derive(Default)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RustLmsVerifier;
#[derive(Default)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RustNpkgVerifier;
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl RustLmsVerifier {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new() -> Self {
        Self
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl RustNpkgVerifier {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new() -> Self {
        Self
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait LmsVerifierPort {
    fn verify_lms(&self, pk: &LmsPublicKey, m: &[u8], s: &LmsSignature) -> Result<(), LmsError>;
    fn verify_hss(&self, pk: &HssPublicKey, m: &[u8], s: &HssSignature) -> Result<(), LmsError>;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl LmsVerifierPort for RustLmsVerifier {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn verify_lms(&self, pk: &LmsPublicKey, m: &[u8], s: &LmsSignature) -> Result<(), LmsError> {
        let _v = verify_lms_signature(pk, s, m)?;
        Ok(())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn verify_hss(&self, pk: &HssPublicKey, m: &[u8], s: &HssSignature) -> Result<(), LmsError> {
        let _v = verify_hss_signature(pk, m, s)?;
        Ok(())
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait NpkgVerifierPort {
    fn verify_container<'a>(
        &self,
        b: &'a [u8],
        a: &NpkgCoreAuth<'_>,
    ) -> Result<NpkgContainerView<'a>, NpkgCoreError>;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NpkgVerifierPort for RustNpkgVerifier {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn verify_container<'a>(
        &self,
        b: &'a [u8],
        a: &NpkgCoreAuth<'_>,
    ) -> Result<NpkgContainerView<'a>, NpkgCoreError> {
        verify_npkg_container_bytes(b, a)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait ArtifactByteSourcePort {
    fn load_bytes(&self, id: &B3) -> Result<V<u8>, NpkgCoreError>;
}
pub type ZeroTrustSandboxError = crate::recipe::CodedError<8>;
pub type ExecMemoryError = crate::recipe::CodedError<9>;
use {
    CheckedExportReceipt as Cr, ExecMemoryError as Eme, ExecRegionId as Id,
    IcacheBarrierKind as Bk, KernelCheckLimits as Kl, KernelEvalMode as Km,
    NoStdOptionBBinding as Ob, ProofKernelError as Pe, SealedExecRegion as Sr, WxPageState as St,
};
type R<T = ()> = Result<T, Eme>;
use crate::recipe::map_ke as map_eme;
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofKernelError {
    OptionBAudit(OptionBNoStdError),
    KernelCheck(NoStdKernelError),
    Sandbox(ZeroTrustSandboxError),
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ProofKernelError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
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
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<OptionBNoStdError> for ProofKernelError {
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(_v: OptionBNoStdError) -> Self { vstd::prelude::arbitrary() }
}
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<OptionBNoStdError> for ProofKernelError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: OptionBNoStdError) -> Self {
        Self::OptionBAudit(e)
    }
}
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<NoStdKernelError> for ProofKernelError {
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(_v: NoStdKernelError) -> Self { vstd::prelude::arbitrary() }
}
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<NoStdKernelError> for ProofKernelError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: NoStdKernelError) -> Self {
        Self::KernelCheck(e)
    }
}
#[cfg(verus_keep_ghost)]
verus! {
impl vstd::std_specs::convert::FromSpecImpl<ZeroTrustSandboxError> for ProofKernelError {
    open spec fn obeys_from_spec() -> bool { false }
    open spec fn from_spec(_v: ZeroTrustSandboxError) -> Self { vstd::prelude::arbitrary() }
}
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl From<ZeroTrustSandboxError> for ProofKernelError {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn from(e: ZeroTrustSandboxError) -> Self {
        Self::Sandbox(e)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedExportReceipt(
    B3,
    String,
    B3,
    String,
    U,
    U,
    U,
    U,
    U,
    V<String>,
    u64,
    U,
    &'static str,
);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl CheckedExportReceipt {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn export_blake3(&self) -> B3 {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn theorem_name(&self) -> &str {
        &self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn theorem_type_blake3(&self) -> B3 {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn format_version(&self) -> &str {
        &self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn checked_decls(&self) -> U {
        self.4
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn checked_theorems(&self) -> U {
        self.5
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn checked_defs(&self) -> U {
        self.6
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn verified_base_decls(&self) -> U {
        self.7
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn value_bound_defs(&self) -> U {
        self.8
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn axioms(&self) -> &[String] {
        &self.9
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn steps_used(&self) -> u64 {
        self.10
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn expr_nodes_allocated(&self) -> U {
        self.11
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn kernel_id(&self) -> &'static str {
        self.12
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait ProofKernelPort {
    fn verify_option_b_export(&self, raw: &[u8], b: &Ob, l: &Kl) -> Result<Cr, Pe>;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoStdLeanKernel(Km);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Default for NoStdLeanKernel {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn default() -> Self {
        Self::new()
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ProofKernelPort for NoStdLeanKernel {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn verify_option_b_export(&self, raw: &[u8], b: &Ob, l: &Kl) -> Result<Cr, Pe> {
        Self::verify_option_b_export(self, raw, b, l)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NoStdLeanKernel {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new() -> Self {
        Self(Km::Standard)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn with_eval_mode(m: Km) -> Self {
        Self(m)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn plain_way_no_memo() -> Self {
        Self(Km::PlainWayNoMemo)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn eval_mode(&self) -> Km {
        self.0
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NoStdLeanKernel {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_option_b_export(&self, raw: &[u8], b: &Ob, l: &Kl) -> Result<Cr, Pe> {
        self.verify_option_b_export_with_observer(raw, b, l, &mut NoOpUnfoldObserver)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_option_b_export_with_observer<Obv: UnfoldObserver>(
        &self,
        raw: &[u8],
        b: &Ob,
        l: &Kl,
        obs: &mut Obv,
    ) -> Result<Cr, Pe> {
        let (dag, a) = audit_option_b_export_nostd(raw, b)?;
        let k =
            check_export_dag_kernel_with_observer(&dag, b.theorem_name.as_str(), l, self.0, obs)?;
        let ax = crate::recipe::map_slice(k.axioms_used());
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
            ax,
            k.steps_used(),
            k.expr_nodes_allocated(),
            NOSTD_LEAN_KERNEL_ID,
        ))
    }
}
#[derive(PartialOrd, Ord, Hash)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExecRegionId(u64);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Id {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn raw(self) -> u64 {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[cfg(feature = "audited-os-exec-port")]
    pub const fn from_audited_os_port(raw: u64) -> Self {
        Self(raw)
    }
}
/// ```compile_fail,E0451
/// use noble_verify_core::*;
/// let _ = IcacheFlushWitness { region_id: todo!(), byte_len: 4, code_blake3: [0; 32], barrier_kind: todo!() };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IcacheFlushWitness {
    region_id: ExecRegionId,
    byte_len: usize,
    code_blake3: [u8; 32],
    barrier_kind: IcacheBarrierKind,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl IcacheFlushWitness {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn region_id(&self) -> Id {
        self.region_id
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn byte_len(&self) -> U {
        self.byte_len
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn code_blake3(&self) -> B3 {
        self.code_blake3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn barrier_kind(&self) -> Bk {
        self.barrier_kind
    }
}
/// ```compile_fail,E0599
/// use noble_verify_core::*;
/// let _ = SealedExecRegion::from_audited_os_seal(todo!(), 4, 4096, [0; 32], todo!());
/// ```
#[derive(Copy)]
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedExecRegion(Id, U, U, B3, IcacheFlushWitness);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl SealedExecRegion {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn region_id(&self) -> Id {
        self.0
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn byte_len(&self) -> U {
        self.1
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn page_aligned_len(&self) -> U {
        self.2
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn code_blake3(&self) -> B3 {
        self.3
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn icache_flush_witness(&self) -> &IcacheFlushWitness {
        &self.4
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Sr {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn fw(w: &p::WxW) -> Self {
        let (r, l, pa, b3, bk) = (
            Id(w.region_id_raw()),
            w.byte_len(),
            w.page_aligned_len(),
            w.code_blake3(),
            w.barrier_kind(),
        );
        Self(
            r,
            l,
            pa,
            b3,
            IcacheFlushWitness {
                region_id: r,
                byte_len: l,
                code_blake3: b3,
                barrier_kind: bk,
            },
        )
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    #[cfg(feature = "audited-os-exec-port")]
    pub fn from_audited_os_seal(r: Id, len: U, pal: U, b3: B3, bk: Bk) -> R<Self> {
        let w = map_eme(p::wx_os_seal(r.0, len, pal, b3, bk))?;
        if !(p::wx_ok(&w)) {
            return Err(crate::recipe::ErrKey::ke(E_EXEC_MEM_WX_FORBIDDEN));
        }
        Ok(Self::fw(&w))
    }
}
/// ```compile_fail,E0308
/// use noble_verify_core::*;
/// let _ = wx_mark_tlb_flushed_with_witness(todo!(), &(), &[0; 32]);
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub fn wx_mark_tlb_flushed_with_witness(
    rx_slot: WxPageSlot,
    witness: &IcacheFlushWitness,
    expected_code_blake3: &[u8; 32],
) -> Result<WxPageSlot, WxHotswapError> {
    if !ct_root_eq(&witness.code_blake3, expected_code_blake3) {
        return Err(WxHotswapError::BytesHashMismatch);
    }
    let (slot, _w) = p::wx_flush(
        rx_slot,
        witness.region_id.0,
        witness.byte_len,
        &witness.code_blake3,
        witness.barrier_kind,
        expected_code_blake3,
    )?;
    Ok(slot)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait ExecMemoryPort {
    fn alloc_rw_pages(&mut self, byte_len: U) -> R<Id>;
    fn write_code(&mut self, region: Id, offset: U, bytes: &[u8]) -> R;
    fn seal_rx_and_flush(&mut self, region: Id) -> R<Sr>;
    fn region_state(&self, region: Id) -> R<St>;
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
struct SimRegion(St, U, V<u8>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub struct SimulatedWxMemoryPort(p::SimWx, M<Id, SimRegion>);
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl SimulatedWxMemoryPort {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const DEFAULT_PAGE_SIZE: U = 4096;
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new(max: U) -> Self {
        Self(p::SimWx::new_default(max), M::new())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn allocated_bytes(&self) -> U {
        self.0.allocated_bytes()
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn get(&self, r: Id) -> R<&SimRegion> {
        self.1.get(&r).ek(E_EXEC_MEM_UNKNOWN_REGION)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn read_sealed_bytes(&self, r: Id) -> R<&[u8]> {
        {
            let e = self.get(r)?;
            let w = map_eme(p::wx_read(r.0, e.0, e.1, e.2.len()))?;
            let blen = w.byte_len();
            if blen > e.2.len() {
                return Err(Eme::ke(E_EXEC_MEM_OUT_OF_BOUNDS));
            }
            Ok(&e.2[0..blen])
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn take_region(&mut self, r: Id) -> R<SimRegion> {
        match self.1.remove(&r) {
            Some(v) => Ok(v),
            None => Err(Eme::ke(E_EXEC_MEM_UNKNOWN_REGION)),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn put_err<T>(&mut self, r: Id, e: SimRegion, k: &'static str) -> R<T> {
        let _old = self.1.insert(r, e);
        Err(Eme::ke(k))
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl ExecMemoryPort for SimulatedWxMemoryPort {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn alloc_rw_pages(&mut self, len: U) -> R<Id> {
        let (al, w) = map_eme(self.0.alloc_step(len))?;
        let id = Id(w.region_id_raw());
        let buf: V<u8> = vec![0u8; al];
        let _old = self.1.insert(id, SimRegion(St::RwNx, w.byte_len(), buf));
        Ok(id)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn write_code(&mut self, r: Id, off: U, b: &[u8]) -> R {
        let mut e = self.take_region(r)?;
        let (end, _w) = match p::wx_write(r.0, e.0, e.1, off, b.len()) {
            Ok(v) => v,
            Err(k) => return self.put_err(r, e, k),
        };
        if end > e.2.len() || off > end || end - off != b.len() {
            return self.put_err(r, e, E_EXEC_MEM_OUT_OF_BOUNDS);
        }
        let dst = e.2.as_mut_slice();
        let mut i: U = 0;
        #[cfg_attr(
            verus_keep_ghost,
            verus_spec(
                invariant
                    0 <= i <= b@.len(),
                    off + b@.len() == end,
                    end <= dst@.len(),
                decreases b@.len() - i,
            )
        )]
        while i < b.len() {
            dst[off + i] = b[i];
            i = i + 1;
        }
        let _old = self.1.insert(r, e);
        Ok(())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn seal_rx_and_flush(&mut self, r: Id) -> R<Sr> {
        let mut e = self.take_region(r)?;
        if e.1 > e.2.len() {
            return self.put_err(r, e, E_EXEC_MEM_OUT_OF_BOUNDS);
        }
        let w = match p::wx_seal(r.0, e.0, &e.2[0..e.1], e.2.len()) {
            Ok(v) => v,
            Err(k) => return self.put_err(r, e, k),
        };
        e.0 = St::RxClean;
        let _old = self.1.insert(r, e);
        Ok(Sr::fw(&w))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn region_state(&self, r: Id) -> R<St> {
        Ok(self.get(r)?.0)
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(ret =>
        ensures
            ret >= 4096usize,
            (ret & ((ret - 1usize) as usize)) == 0usize,
    )
)]
pub const fn normalize_os_page_size(raw: i64) -> U {
    if raw >= 4096i64 {
        let u = raw as u64;
        if u <= (U::MAX as u64) {
            let ps = u as U;
            if ps >= 4096usize && (ps & (ps - 1usize)) == 0usize {
                return ps;
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert((4096usize & 4095usize) == 0usize) by (bit_vector);
    }
    4096usize
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret >= 4usize))]
const fn ctr_el0_line_bytes(exp: u32) -> U {
    if exp <= 12u32 {
        let v = 4usize << exp;
        if v >= 4usize {
            v
        } else {
            64usize
        }
    } else {
        64usize
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(verus_keep_ghost, verus_spec(ret => ensures ret.0 >= 4usize && ret.1 >= 4usize))]
pub const fn aarch64_ctr_el0_line_sizes(ctr_el0: u64) -> (U, U) {
    let iline = ctr_el0_line_bytes((ctr_el0 & 0xfu64) as u32);
    let dline = ctr_el0_line_bytes(((ctr_el0 >> 16u64) & 0xfu64) as u32);
    (iline, dline)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(res =>
        ensures
            res.is_ok() <==> !((prot & prot_write) != 0i32 && (prot & prot_exec) != 0i32),
    )
)]
pub fn validate_wx_prot_bits(prot: i32, prot_write: i32, prot_exec: i32) -> R<i32> {
    if (prot & prot_write) != 0i32 && (prot & prot_exec) != 0i32 {
        return Err(Eme::ke(E_EXEC_MEM_WX_FORBIDDEN));
    }
    Ok(prot)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn bk_eq(a: Bk, b: Bk) -> bool {
    matches!(
        (a, b),
        (Bk::Simulated, Bk::Simulated)
            | (Bk::Aarch64DcCvauIcIvauIsb, Bk::Aarch64DcCvauIcIvauIsb)
            | (Bk::X86_64SerializingBarrier, Bk::X86_64SerializingBarrier)
            | (Bk::OsClearCache, Bk::OsClearCache)
    )
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn sealed_region_eq(a: &Sr, b: &Sr) -> bool {
    a.0 .0 == b.0 .0
        && a.1 == b.1
        && a.2 == b.2
        && ct_root_eq(&a.3, &b.3)
        && a.4.region_id.0 == b.4.region_id.0
        && a.4.byte_len == b.4.byte_len
        && ct_root_eq(&a.4.code_blake3, &b.4.code_blake3)
        && bk_eq(a.4.barrier_kind, b.4.barrier_kind)
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
enum WxTrackState {
    RwNx,
    RxClean(Sr),
    Revoked,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl WxTrackState {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    const fn page_state(self) -> St {
        match self {
            Self::RwNx => St::RwNx,
            Self::RxClean(_) | Self::Revoked => St::RxClean,
        }
    }
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Clone, Copy, Debug)]
struct WxTrackedRegion {
    state: WxTrackState,
    addr: U,
    requested_len: U,
    page_aligned_len: U,
}
/// Verus-verified `#![no_std]` W^X region lifecycle state machine for OS executable memory ports.
///
/// ```compile_fail,E0451
/// use noble_verify_core::*;
/// let _ = WxRegionTable {
///     page_size: 4096,
///     max_total_bytes: 4096,
///     allocated_bytes: 0,
///     next_id: 1,
///     regions: todo!(),
///     mappings: vec![],
/// };
/// ```
#[cfg_attr(verus_keep_ghost, verus_verify)]
#[derive(Debug)]
pub struct WxRegionTable {
    page_size: U,
    max_total_bytes: U,
    allocated_bytes: U,
    next_id: u64,
    regions: M<Id, WxTrackedRegion>,
    mappings: V<(U, U)>,
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl WxRegionTable {
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub const fn new(page_size: U, max_total_bytes: U) -> Self {
        Self {
            page_size,
            max_total_bytes,
            allocated_bytes: 0usize,
            next_id: 1u64,
            regions: M::new(),
            mappings: V::new(),
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    fn get(&self, id: Id) -> R<&WxTrackedRegion> {
        self.regions.get(&id).ek(E_EXEC_MEM_UNKNOWN_REGION)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn plan_alloc(&self, byte_len: U) -> R<(U, U, u64, u64)> {
        let (aligned, new_total, new_next_id, _w) = map_eme(p::wx_alloc(
            self.page_size,
            self.max_total_bytes,
            self.allocated_bytes,
            self.next_id,
            byte_len,
        ))?;
        Ok((aligned, new_total, self.next_id, new_next_id))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn commit_alloc(
        &mut self,
        id: Id,
        new_next_id: u64,
        new_total: U,
        addr: U,
        requested_len: U,
        page_aligned_len: U,
    ) {
        self.next_id = new_next_id;
        self.allocated_bytes = new_total;
        if addr != 0usize && page_aligned_len > 0usize {
            self.mappings.push((addr, page_aligned_len));
        }
        let _old = self.regions.insert(
            id,
            WxTrackedRegion {
                state: WxTrackState::RwNx,
                addr,
                requested_len,
                page_aligned_len,
            },
        );
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_write(&self, id: Id, offset: U, len: U) -> R<U> {
        let e = self.get(id)?;
        let (_end, _w) = map_eme(p::wx_write(
            id.0,
            e.state.page_state(),
            e.requested_len,
            offset,
            len,
        ))?;
        Ok(e.addr)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn prepare_seal(&self, id: Id) -> R<(U, U, U)> {
        let e = self.get(id)?;
        match e.state {
            WxTrackState::RwNx => Ok((e.addr, e.requested_len, e.page_aligned_len)),
            WxTrackState::RxClean(_) | WxTrackState::Revoked => {
                Err(Eme::ke(E_EXEC_MEM_ALREADY_SEALED))
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn commit_seal(&mut self, id: Id, sealed: Sr) -> R {
        let mut e = match self.regions.remove(&id) {
            Some(v) => v,
            None => return Err(Eme::ke(E_EXEC_MEM_UNKNOWN_REGION)),
        };
        match e.state {
            WxTrackState::RwNx => {
                e.state = WxTrackState::RxClean(sealed);
                let _old = self.regions.insert(id, e);
                Ok(())
            }
            WxTrackState::RxClean(_) | WxTrackState::Revoked => {
                let _old = self.regions.insert(id, e);
                Err(Eme::ke(E_EXEC_MEM_ALREADY_SEALED))
            }
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn verify_sealed_entry(&self, sealed: &Sr, symbol_offset: U) -> R<U> {
        let e = self.get(sealed.region_id())?;
        let active_match = match e.state {
            WxTrackState::RxClean(ref w) => sealed_region_eq(w, sealed),
            WxTrackState::RwNx | WxTrackState::Revoked => false,
        };
        if !active_match {
            return Err(Eme::ke(E_EXEC_MEM_WX_FORBIDDEN));
        }
        if e.requested_len == 0usize || symbol_offset >= e.requested_len {
            return Err(Eme::ke(E_EXEC_MEM_OUT_OF_BOUNDS));
        }
        Ok(e.addr)
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn prepare_revoke(&self, sealed: &Sr) -> R<(U, U)> {
        let e = self.get(sealed.region_id())?;
        let active_match = match e.state {
            WxTrackState::RxClean(ref w) => sealed_region_eq(w, sealed),
            WxTrackState::RwNx | WxTrackState::Revoked => false,
        };
        if !active_match {
            return Err(Eme::ke(E_EXEC_MEM_WX_FORBIDDEN));
        }
        Ok((e.addr, e.page_aligned_len))
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn commit_revoke(&mut self, id: Id) {
        if let Some(mut e) = self.regions.remove(&id) {
            e.state = WxTrackState::Revoked;
            let _old = self.regions.insert(id, e);
        }
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn region_state(&self, id: Id) -> R<St> {
        Ok(self.get(id)?.state.page_state())
    }
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    pub fn mappings(&self) -> &[(U, U)] {
        self.mappings.as_slice()
    }
}
#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn spec_wx_writable(s: St) -> bool {
        match s {
            St::RwNx => true,
            St::RxClean => false,
        }
    }
    pub open spec fn spec_wx_executable(s: St) -> bool {
        match s {
            St::RxClean => true,
            St::RwNx => false,
        }
    }
    pub open spec fn spec_wx_rank(s: St) -> int {
        match s {
            St::RwNx => 0,
            St::RxClean => 1,
        }
    }
    pub proof fn lemma_wx_never_both_w_and_x(s: St)
        ensures
            !(spec_wx_writable(s) && spec_wx_executable(s)),
    {
    }
    pub proof fn lemma_wx_rwnx_writable_only()
        ensures
            spec_wx_writable(St::RwNx) && !spec_wx_executable(St::RwNx),
    {
    }
    pub proof fn lemma_wx_clean_exec_not_writable()
        ensures
            spec_wx_executable(St::RxClean) && !spec_wx_writable(St::RxClean),
    {
    }
    pub proof fn lemma_wx_state_partition(s: St)
        ensures
            spec_wx_writable(s) != spec_wx_executable(s),
    {
    }
    pub proof fn lemma_wx_rank_strict_seal()
        ensures
            spec_wx_rank(St::RwNx) < spec_wx_rank(St::RxClean),
    {
    }
    pub proof fn lemma_wx_rank_bounds(s: St)
        ensures
            0 <= spec_wx_rank(s) <= 1,
    {
    }
    pub proof fn lemma_wx_rank_injective(a: St, b: St)
        requires
            spec_wx_rank(a) == spec_wx_rank(b),
        ensures
            a == b,
    {
    }
    pub proof fn lemma_wx_no_write_after_seal(s: St)
        requires
            spec_wx_rank(s) >= 1,
        ensures
            !spec_wx_writable(s),
    {
    }
    pub proof fn lemma_wx_states_distinct()
        ensures
            St::RwNx != St::RxClean,
    {
    }
    pub proof fn lemma_default_page_size_pow2()
        ensures
            SimulatedWxMemoryPort::DEFAULT_PAGE_SIZE == 4096usize,
            SimulatedWxMemoryPort::DEFAULT_PAGE_SIZE > 0,
    {
    }
}
