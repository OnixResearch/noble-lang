#![forbid(unsafe_code)]
pub use crate::npkg_v3_core::{SealPermit, SealPermitProvenance};
use crate::{lean_kernel_nostd::*, npkg_core::*, option_b_dag::*, pqc_lms::*, recipe::*};
use core::fmt;
use noble_pcc_elf_core::pqc_lms_core::ct_root_eq;
use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::ops as p;
pub use noble_pcc_elf_core::tcb_parsers::pilot_port_res_core::ports_api::*;
use noble_pcc_elf_core::wx_hotswap_core::{WxHotswapError, WxPageSlot};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
der_c! {
    @v
    #[derive(Default)]
    pub struct RustLmsVerifier;
    #[derive(Default)]
    pub struct RustNpkgVerifier;
}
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
define_coded_error!(@v ZeroTrustSandboxError);
define_coded_error!(@v ExecMemoryError);
use {
    CheckedExportReceipt as Cr, ExecMemoryError as Eme, ExecRegionId as Id,
    IcacheBarrierKind as Bk, KernelCheckLimits as Kl, KernelEvalMode as Km,
    NoStdOptionBBinding as Ob, ProofKernelError as Pe, SealedExecRegion as Sr, WxPageState as St,
};
type R<T = ()> = Result<T, Eme>;
#[cfg_attr(verus_keep_ghost, verus_verify)]
fn map_eme<T>(r: Result<T, &'static str>) -> R<T> {
    match r {
        Ok(v) => Ok(v),
        Err(k) => Err(Eme::ke(k)),
    }
}
macro_rules! pk_error {
    ($($v:ident($t:ty)),+ $(,)?) => {
        der_eq! {
            @v pub enum ProofKernelError { $($v($t),)+ }
        }
        #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
        impl ProofKernelError {
            #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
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
            #[cfg(verus_keep_ghost)]
            vstd::prelude::verus! {
                impl vstd::std_specs::convert::FromSpecImpl<$t> for ProofKernelError {
                    open spec fn obeys_from_spec() -> bool {
                        false
                    }
                    open spec fn from_spec(_v: $t) -> Self {
                        vstd::prelude::arbitrary()
                    }
                }
            }
            #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
            impl From<$t> for ProofKernelError {
                #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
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
    @v
    pub struct CheckedExportReceipt(
        0 copy export_blake3: B3, 1 ref theorem_name: String => str, 2 copy theorem_type_blake3: B3,
        3 ref format_version: String => str, 4 copy checked_decls: U, 5 copy checked_theorems: U,
        6 copy checked_defs: U, 7 copy verified_base_decls: U, 8 copy value_bound_defs: U,
        9 ref axioms: V<String> => [String], 10 copy steps_used: u64, 11 copy expr_nodes_allocated: U,
        12 copy kernel_id: &'static str,
    )
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait ProofKernelPort {
    fn verify_option_b_export(&self, raw: &[u8], b: &Ob, l: &Kl) -> Result<Cr, Pe>;
}
der_c! { @v pub struct NoStdLeanKernel(Km); }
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
    cim!(@v s; pub eval_mode() -> Km => s.0);
}
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl NoStdLeanKernel {
    im!(@v s; pub verify_option_b_export(raw: &[u8], b: &Ob, l: &Kl) -> Result<Cr, Pe> =>
        s.verify_option_b_export_with_observer(raw, b, l, &mut NoOpUnfoldObserver));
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
        let ax_slice = k.axioms_used();
        let mut ax: V<String> = V::new();
        let mut i: U = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= ax_slice@.len(), decreases ax_slice@.len() - i))]
        while i < ax_slice.len() {
            ax.push(ax_slice[i].clone());
            i = i + 1;
        }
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
der_c! { @v #[derive(PartialOrd, Ord, Hash)] pub struct ExecRegionId(u64); }
#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Id {
    cim!(@v val s; pub raw() -> u64 => s.0);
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
impl_getters!(@v IcacheFlushWitness {
    copy region_id: Id, copy byte_len: U, copy code_blake3: B3, copy barrier_kind: Bk,
});
sealed_record! {
    @v
    #[cfg_attr(
        not(feature = "audited-os-exec-port"),
        doc = "```compile_fail,E0599\nuse noble_verify_core::*;\nlet _ = SealedExecRegion::from_audited_os_seal(todo!(), 4, 4096, [0; 32], todo!());\n```"
    )]
    #[derive(Copy)]
    pub struct SealedExecRegion(
        0 copy region_id: Id, 1 copy byte_len: U, 2 copy page_aligned_len: U,
        3 copy code_blake3: B3, 4 cref icache_flush_witness: IcacheFlushWitness,
    )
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
        ck!(p::wx_ok(&w), E_EXEC_MEM_WX_FORBIDDEN);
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
    cim!(@v s; pub allocated_bytes() -> U => s.0.allocated_bytes());
    im! {
        @v s;
        get(r: Id) -> R<&SimRegion> => s.1.get(&r).ek(E_EXEC_MEM_UNKNOWN_REGION);
        pub read_sealed_bytes(r: Id) -> R<&[u8]> => {
            let e = s.get(r)?;
            let w = map_eme(p::wx_read(r.0, e.0, e.1, e.2.len()))?;
            let blen = w.byte_len();
            if blen > e.2.len() {
                return Err(Eme::ke(E_EXEC_MEM_OUT_OF_BOUNDS));
            }
            Ok(&e.2[0..blen])
        };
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
        let mut e = match self.1.remove(&r) {
            Some(v) => v,
            None => return Err(Eme::ke(E_EXEC_MEM_UNKNOWN_REGION)),
        };
        let (end, _w) = match p::wx_write(r.0, e.0, e.1, off, b.len()) {
            Ok(v) => v,
            Err(k) => {
                let _old = self.1.insert(r, e);
                return Err(Eme::ke(k));
            }
        };
        if end > e.2.len() || off > end || end - off != b.len() {
            let _old = self.1.insert(r, e);
            return Err(Eme::ke(E_EXEC_MEM_OUT_OF_BOUNDS));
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
        let mut e = match self.1.remove(&r) {
            Some(v) => v,
            None => return Err(Eme::ke(E_EXEC_MEM_UNKNOWN_REGION)),
        };
        if e.1 > e.2.len() {
            let _old = self.1.insert(r, e);
            return Err(Eme::ke(E_EXEC_MEM_OUT_OF_BOUNDS));
        }
        let w = match p::wx_seal(r.0, e.0, &e.2[0..e.1], e.2.len()) {
            Ok(v) => v,
            Err(k) => {
                let _old = self.1.insert(r, e);
                return Err(Eme::ke(k));
            }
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
