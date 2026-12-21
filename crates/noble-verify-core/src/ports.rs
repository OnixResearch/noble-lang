#![forbid(unsafe_code)]
//! Shared `#![no_std]` + `alloc` Hexagonal Port contract for Noble verification cores.
//!
//! Decouples pure deterministic verification logic from concrete cryptographic primitives,
//! container verification engines, content-addressed byte stores, and monotonic clocks so
//! future Lean-proved `.nssa` kernels (`noble_blake3_compress`, `noble_keccak_f1600`,
//! `lms_verify.nssa`) can drop in behind identical zero-POSIX trait boundaries.
//!
//! TCB Invariants:
//! - Strict `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`.
//! - Zero `serde`, zero POSIX/OS/filesystem calls, zero `#[allow(...)]`, zero `..` wildcards,
//!   zero raw `bool` parameters.

use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::fmt;

use crate::lean_kernel_nostd::{
    check_export_dag_kernel_with_mode, check_export_dag_kernel_with_observer, KernelCheckLimits,
    KernelEvalMode, NoStdKernelError, UnfoldObserver,
};
use crate::npkg_core::{
    verify_npkg_container_bytes, NpkgContainerView, NpkgCoreAuth, NpkgCoreError,
};
pub use crate::npkg_v3_core::{SealPermit, SealPermitProvenance};
use crate::option_b_dag::{
    audit_option_b_export_nostd, NoStdOptionBBinding, OptionBNoStdError,
};
use crate::pqc_lms::{
    shake256, verify_hss_signature, verify_lms_signature, HssPublicKey, HssSignature, LmsError,
    LmsPublicKey, LmsSignature,
};

/// Hexagonal port for cryptographic hash & XOF kernels (`BLAKE3-256` and `NIST FIPS 202 SHAKE256`).
///
/// Designed so pure-Rust reference implementations can be swapped for Lean-proved `.nssa`
/// native kernels (`noble_blake3_compress`, `noble_keccak_f1600`) without changing callers.
pub trait HashKernelPort {
    /// Computes the 32-byte `BLAKE3-256` digest of `data`.
    fn blake3_256(&self, data: &[u8]) -> [u8; 32];

    /// Computes the `NIST FIPS 202 SHAKE256` extendable-output digest of `data` into `out`.
    fn shake256_xof(&self, data: &[u8], out: &mut [u8]);
}

/// Default pure-Rust `#![no_std]` implementation of [`HashKernelPort`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RustHashKernel;

impl RustHashKernel {
    pub const fn new() -> Self {
        Self
    }
}

impl HashKernelPort for RustHashKernel {
    fn blake3_256(&self, data: &[u8]) -> [u8; 32] {
        *blake3::hash(data).as_bytes()
    }

    fn shake256_xof(&self, data: &[u8], out: &mut [u8]) {
        shake256(data, out);
    }
}

/// Hexagonal port for post-quantum `NIST SP 800-208` / `RFC 8554` 1-level LMS and 2-level HSS
/// signature verification.
pub trait LmsVerifierPort {
    /// Verifies a 1-level `LMS_SHAKE_M32_H5` or `LMS_SHAKE_M32_H10` signature over `msg`.
    fn verify_lms(
        &self,
        pk: &LmsPublicKey,
        msg: &[u8],
        sig: &LmsSignature,
    ) -> Result<(), LmsError>;

    /// Verifies a 2-level `HSS (L = 2)` signature over `msg`.
    fn verify_hss(
        &self,
        pk: &HssPublicKey,
        msg: &[u8],
        sig: &HssSignature,
    ) -> Result<(), LmsError>;
}

/// Default pure-Rust `#![no_std]` implementation of [`LmsVerifierPort`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RustLmsVerifier;

impl RustLmsVerifier {
    pub const fn new() -> Self {
        Self
    }
}

impl LmsVerifierPort for RustLmsVerifier {
    fn verify_lms(
        &self,
        pk: &LmsPublicKey,
        msg: &[u8],
        sig: &LmsSignature,
    ) -> Result<(), LmsError> {
        let _verified = verify_lms_signature(pk, sig, msg)?;
        Ok(())
    }

    fn verify_hss(
        &self,
        pk: &HssPublicKey,
        msg: &[u8],
        sig: &HssSignature,
    ) -> Result<(), LmsError> {
        let _verified = verify_hss_signature(pk, msg, sig)?;
        Ok(())
    }
}

/// Hexagonal port for zero-POSIX `.npkg` v1/v2 container structural & cryptographic verification.
pub trait NpkgVerifierPort {
    /// Verifies binary container integrity and closed-enum authentication against `auth`.
    fn verify_container<'a>(
        &self,
        bytes: &'a [u8],
        auth: &NpkgCoreAuth<'_>,
    ) -> Result<NpkgContainerView<'a>, NpkgCoreError>;
}

/// Default pure-Rust `#![no_std]` implementation of [`NpkgVerifierPort`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RustNpkgVerifier;

impl RustNpkgVerifier {
    pub const fn new() -> Self {
        Self
    }
}

impl NpkgVerifierPort for RustNpkgVerifier {
    fn verify_container<'a>(
        &self,
        bytes: &'a [u8],
        auth: &NpkgCoreAuth<'_>,
    ) -> Result<NpkgContainerView<'a>, NpkgCoreError> {
        verify_npkg_container_bytes(bytes, auth)
    }
}

/// Hexagonal port for pure content-addressed byte loading (strictly 32-byte digest keys,
/// zero filesystem paths or ambient OS state).
pub trait ArtifactByteSourcePort {
    /// Loads the raw bytes identified by the 32-byte content-addressed digest `id`.
    fn load_bytes(&self, id: &[u8; 32]) -> Result<Vec<u8>, NpkgCoreError>;
}

/// Hexagonal port for explicit monotonic clock queries (forbids ambient wall-clock reads
/// inside pure verification cores).
pub trait MonotonicClockPort {
    /// Returns a monotonically non-decreasing timestamp in whole seconds.
    fn now_secs(&self) -> u64;
}

// ============================================================================
// Zero-POSIX Option B Proof Kernel, W^X Executable Memory & Sandbox Ports
// ============================================================================

/// Identifier stamped into [`CheckedExportReceipt`] when verified by [`NoStdLeanKernel`].
pub const NOSTD_LEAN_KERNEL_ID: &str = "noble-nostd-lean435-kernel/v1";

/// Denial code emitted by [`DisabledSandboxPort`] in bare-metal `#![no_std]` environments.
pub const E_SANDBOX_DISABLED_IN_NOSTD: &str = "E_SANDBOX_DISABLED_IN_NOSTD";

/// Denial code: zero-length executable region allocation rejected.
pub const E_EXEC_MEM_ZERO_SIZE: &str = "E_EXEC_MEM_ZERO_SIZE";
/// Denial code: simulated W^X executable memory pool capacity exceeded.
pub const E_EXEC_MEM_CAPACITY_EXCEEDED: &str = "E_EXEC_MEM_CAPACITY_EXCEEDED";
/// Denial code: unknown executable region handle.
pub const E_EXEC_MEM_UNKNOWN_REGION: &str = "E_EXEC_MEM_UNKNOWN_REGION";
/// Denial code: attempted write to a sealed `RxClean` executable region (W^X violation).
pub const E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN: &str = "E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN";
/// Denial code: write slice out of allocated region bounds.
pub const E_EXEC_MEM_OUT_OF_BOUNDS: &str = "E_EXEC_MEM_OUT_OF_BOUNDS";
/// Denial code: attempted to seal a region already in `RxClean` state.
pub const E_EXEC_MEM_ALREADY_SEALED: &str = "E_EXEC_MEM_ALREADY_SEALED";
/// Denial code: simultaneous write + execute (`W+X`) protection requested or OS seal invalid.
pub const E_EXEC_MEM_WX_FORBIDDEN: &str = "E_EXEC_MEM_WX_FORBIDDEN";
/// Denial code: OS memory mapping or `mprotect` syscall failed.
pub const E_EXEC_MEM_OS_SYSCALL_FAILED: &str = "E_EXEC_MEM_OS_SYSCALL_FAILED";

/// Fail-closed error returned by [`ProofKernelPort`] implementations.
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

impl From<OptionBNoStdError> for ProofKernelError {
    fn from(err: OptionBNoStdError) -> Self {
        Self::OptionBAudit(err)
    }
}

impl From<NoStdKernelError> for ProofKernelError {
    fn from(err: NoStdKernelError) -> Self {
        Self::KernelCheck(err)
    }
}

impl From<ZeroTrustSandboxError> for ProofKernelError {
    fn from(err: ZeroTrustSandboxError) -> Self {
        Self::Sandbox(err)
    }
}

/// Sealed proof-verification receipt minted ONLY after BOTH `option_b_dag` C1 AST/DAG audit
/// AND `lean_kernel_nostd` CIC kernel typechecking succeed.
///
/// Private fields, private constructor, ZERO `Deserialize`, ZERO `Default`.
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

impl CheckedExportReceipt {
    pub const fn export_blake3(&self) -> [u8; 32] {
        self.export_blake3
    }

    pub fn theorem_name(&self) -> &str {
        &self.theorem_name
    }

    pub const fn theorem_type_blake3(&self) -> [u8; 32] {
        self.theorem_type_blake3
    }

    pub fn format_version(&self) -> &str {
        &self.format_version
    }

    pub const fn checked_decls(&self) -> usize {
        self.checked_decls
    }

    pub const fn checked_theorems(&self) -> usize {
        self.checked_theorems
    }

    pub const fn checked_defs(&self) -> usize {
        self.checked_defs
    }

    pub const fn verified_base_decls(&self) -> usize {
        self.verified_base_decls
    }

    pub const fn value_bound_defs(&self) -> usize {
        self.value_bound_defs
    }

    pub fn axioms(&self) -> &[String] {
        &self.axioms
    }

    pub const fn steps_used(&self) -> u64 {
        self.steps_used
    }

    pub const fn expr_nodes_allocated(&self) -> usize {
        self.expr_nodes_allocated
    }

    pub const fn kernel_id(&self) -> &'static str {
        self.kernel_id
    }
}

/// Hexagonal port for zero-POSIX Option B export verification (C1 AST/DAG audit + CIC kernel check).
pub trait ProofKernelPort {
    /// Audits `raw_ndjson` against consumer-owned `binding` and independently typechecks the
    /// target theorem closure under explicit `limits`, returning a sealed [`CheckedExportReceipt`].
    fn verify_option_b_export(
        &self,
        raw_ndjson: &[u8],
        binding: &NoStdOptionBBinding,
        limits: &KernelCheckLimits,
    ) -> Result<CheckedExportReceipt, ProofKernelError>;
}

/// Default pure `#![no_std]` implementation of [`ProofKernelPort`]: executes BOTH
/// `audit_option_b_export_nostd` (C1 AST/DAG closure) AND `check_export_dag_kernel_with_mode`
/// (CIC kernel).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoStdLeanKernel {
    eval_mode: KernelEvalMode,
}

impl Default for NoStdLeanKernel {
    fn default() -> Self {
        Self::new()
    }
}

impl NoStdLeanKernel {
    pub const fn new() -> Self {
        Self {
            eval_mode: KernelEvalMode::Standard,
        }
    }

    /// Construct a [`NoStdLeanKernel`] configured with an explicit closed [`KernelEvalMode`].
    pub const fn with_eval_mode(eval_mode: KernelEvalMode) -> Self {
        Self { eval_mode }
    }

    /// Construct a `plain-way` (`--no-memo --no-fastpath`) differential verification kernel.
    pub const fn plain_way_no_memo() -> Self {
        Self {
            eval_mode: KernelEvalMode::PlainWayNoMemo,
        }
    }

    /// Returns the configured [`KernelEvalMode`] for this kernel instance.
    pub const fn eval_mode(&self) -> KernelEvalMode {
        self.eval_mode
    }

    /// Inherent entry point forwarding to [`ProofKernelPort::verify_option_b_export`].
    pub fn verify_option_b_export(
        &self,
        raw_ndjson: &[u8],
        binding: &NoStdOptionBBinding,
        limits: &KernelCheckLimits,
    ) -> Result<CheckedExportReceipt, ProofKernelError> {
        let (dag, audit) = audit_option_b_export_nostd(raw_ndjson, binding)?;
        let kernel =
            check_export_dag_kernel_with_mode(&dag, &binding.theorem_name, limits, self.eval_mode)?;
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

    /// Option B verification entrypoint parameterized with a diagnostic [`UnfoldObserver`].
    pub fn verify_option_b_export_with_observer<O: UnfoldObserver>(
        &self,
        raw_ndjson: &[u8],
        binding: &NoStdOptionBBinding,
        limits: &KernelCheckLimits,
        observer: &mut O,
    ) -> Result<CheckedExportReceipt, ProofKernelError> {
        let (dag, audit) = audit_option_b_export_nostd(raw_ndjson, binding)?;
        let kernel = check_export_dag_kernel_with_observer(
            &dag,
            &binding.theorem_name,
            limits,
            self.eval_mode,
            observer,
        )?;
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

/// Strict W^X page state machine (`RwNx -> RxClean`, one-way irreversible transition).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WxPageState {
    RwNx,
    RxClean,
}

/// Opaque handle to an allocated executable memory region.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExecRegionId(u64);

impl ExecRegionId {
    pub const fn raw(self) -> u64 {
        self.0
    }

    /// Construct a region handle from an audited OS [`ExecMemoryPort`] implementation.
    ///
    /// Compiled only with the `audited-os-exec-port` feature (audit finding F4). Gate 17
    /// (`xtask::admission_gate`) allows only `tools/noble-verify-abi` to enable it.
    #[cfg(feature = "audited-os-exec-port")]
    pub const fn from_audited_os_port(raw: u64) -> Self {
        Self(raw)
    }
}

/// Architecture-specific instruction-cache / TLB coherency barrier executed when sealing
/// executable pages from `RwNx` to `RxClean`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IcacheBarrierKind {
    /// Pure `#![no_std]` simulated memory port (no hardware OS pages mapped).
    Simulated,
    /// Real OS AArch64 hardware I-cache coherency barrier:
    /// `CTR_EL0` (`DminLine`/`IminLine`) -> `DC CVAU` -> `DSB ISH` -> `IC IVAU` -> `DSB ISH` -> `ISB`.
    Aarch64DcCvauIcIvauIsb,
    /// Real OS x86_64 serializing instruction-fetch barrier (`CPUID` + `LFENCE`).
    X86_64SerializingBarrier,
    /// Real OS fallback `__clear_cache` barrier on other Unix architectures.
    OsClearCache,
}

/// Instruction-cache / TLB coherency flush witness for a sealed region.
///
/// Private fields, no `Deserialize`, no `Default`. Two places mint one:
/// - `SimulatedWxMemoryPort::seal_rx_and_flush`, with [`IcacheBarrierKind::Simulated`]; no
///   hardware is involved;
/// - `SealedExecRegion::from_audited_os_seal`, which exists only with the
///   `audited-os-exec-port` feature. Gate 17 allows only `tools/noble-verify-abi`, whose OS port
///   runs the real barrier, to enable that feature.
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

impl IcacheFlushWitness {
    pub const fn region_id(&self) -> ExecRegionId {
        self.region_id
    }

    pub const fn byte_len(&self) -> usize {
        self.byte_len
    }

    pub const fn code_blake3(&self) -> [u8; 32] {
        self.code_blake3
    }

    pub const fn barrier_kind(&self) -> IcacheBarrierKind {
        self.barrier_kind
    }
}

/// Fail-closed error returned by [`ExecMemoryPort`] implementations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecMemoryError {
    pub code: &'static str,
    pub message: String,
}

impl ExecMemoryError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for ExecMemoryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Witness of a region sealed from `RwNx` to `RxClean`, with its I-cache barrier and the BLAKE3
/// of the immutable executable bytes.
///
/// Private fields, no `Deserialize`, no `Default`. Minted by [`SimulatedWxMemoryPort`] and, under
/// the `audited-os-exec-port` feature only, by `SealedExecRegion::from_audited_os_seal`. Without
/// the feature a caller cannot claim a hardware barrier (audit F4):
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

impl SealedExecRegion {
    /// Construct a [`SealedExecRegion`] from an audited OS [`ExecMemoryPort`] after real
    /// `mprotect(PROT_READ | PROT_EXEC)` and hardware I-cache coherency barrier completion.
    ///
    /// The caller asserts that the barrier ran; nothing here can check it. That is why this
    /// constructor exists only with the `audited-os-exec-port` feature (audit finding F4), and
    /// why Gate 17 (`xtask::admission_gate`) allows only `tools/noble-verify-abi` to enable the
    /// feature and only its OS port to call this. Rejects `IcacheBarrierKind::Simulated` and
    /// malformed region lengths fail-closed.
    #[cfg(feature = "audited-os-exec-port")]
    pub fn from_audited_os_seal(
        region_id: ExecRegionId,
        byte_len: usize,
        page_aligned_len: usize,
        code_blake3: [u8; 32],
        barrier_kind: IcacheBarrierKind,
    ) -> Result<Self, ExecMemoryError> {
        if matches!(barrier_kind, IcacheBarrierKind::Simulated) {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_WX_FORBIDDEN,
                "audited OS seal must execute a real hardware I-cache coherency barrier",
            ));
        }
        if byte_len == 0 || page_aligned_len < byte_len {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_ZERO_SIZE,
                "audited OS seal requires non-zero byte_len <= page_aligned_len",
            ));
        }
        let icache_flush_witness = IcacheFlushWitness {
            region_id,
            byte_len,
            code_blake3,
            barrier_kind,
        };
        Ok(Self {
            region_id,
            byte_len,
            page_aligned_len,
            code_blake3,
            icache_flush_witness,
        })
    }

    pub const fn region_id(&self) -> ExecRegionId {
        self.region_id
    }

    pub const fn byte_len(&self) -> usize {
        self.byte_len
    }

    pub const fn page_aligned_len(&self) -> usize {
        self.page_aligned_len
    }

    pub const fn code_blake3(&self) -> [u8; 32] {
        self.code_blake3
    }

    /// Borrow the sealed [`IcacheFlushWitness`] proving RX sealing + I-cache maintenance completed.
    pub const fn icache_flush_witness(&self) -> &IcacheFlushWitness {
        &self.icache_flush_witness
    }
}

/// Transition an `RxClean` Verus [`WxPageSlot`](noble_pcc_elf_core::wx_hotswap_core::WxPageSlot)
/// to TLB-flushed only after presenting the [`IcacheFlushWitness`] of a sealed region that covers
/// the slot's exact byte length and expected code BLAKE3 digest.
///
/// What is enforced where: the witness argument is required by this signature (the doctest
/// below), and the witness can only come from a seal (see [`IcacheFlushWitness`]). The
/// unwitnessed `noble_pcc_elf_core::wx_hotswap_core::wx_mark_tlb_flushed` stays public in the
/// Verus core; Gate 17 keeps its direct callers on a reviewed ledger.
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
) -> Result<
    noble_pcc_elf_core::wx_hotswap_core::WxPageSlot,
    noble_pcc_elf_core::wx_hotswap_core::WxHotswapError,
> {
    let witness_len = u64::try_from(witness.byte_len())
        .map_err(|_| noble_pcc_elf_core::wx_hotswap_core::WxHotswapError::BytesHashMismatch)?;
    let witness_hash_matched =
        crate::pqc_lms::ct_root_eq(&witness.code_blake3(), expected_code_blake3);
    noble_pcc_elf_core::wx_hotswap_core::wx_mark_tlb_flushed_checked(
        rx_slot,
        witness_len,
        witness_hash_matched,
    )
}

/// Hexagonal port for zero-POSIX W^X executable memory allocation, code staging, and RX sealing.
pub trait ExecMemoryPort {
    /// Allocate page-aligned writable non-executable (`RwNx`) memory covering `byte_len` bytes.
    fn alloc_rw_pages(&mut self, byte_len: usize) -> Result<ExecRegionId, ExecMemoryError>;

    /// Write code bytes into an `RwNx` region at `offset`. Fails closed on `RxClean` regions.
    fn write_code(
        &mut self,
        region: ExecRegionId,
        offset: usize,
        bytes: &[u8],
    ) -> Result<(), ExecMemoryError>;

    /// Transition `region` irreversibly from `RwNx` to `RxClean`, flush instruction cache, and
    /// return a [`SealedExecRegion`] digesting the immutable RX bytes.
    fn seal_rx_and_flush(
        &mut self,
        region: ExecRegionId,
    ) -> Result<SealedExecRegion, ExecMemoryError>;

    /// Inspect current W^X state of `region`.
    fn region_state(&self, region: ExecRegionId) -> Result<WxPageState, ExecMemoryError>;
}

#[derive(Debug)]
struct SimulatedWxRegion {
    state: WxPageState,
    requested_len: usize,
    pages: Vec<u8>,
}

/// Pure `#![no_std]` deterministic [`ExecMemoryPort`] simulator enforcing strict W^X transitions
/// (`RwNx -> RxClean`, rejecting any write to `RxClean`) with zero `unsafe` or POSIX `mmap`.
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

    /// Inspect immutable bytes of a sealed `RxClean` region.
    pub fn read_sealed_bytes(&self, region: ExecRegionId) -> Result<&[u8], ExecMemoryError> {
        let entry = self.regions.get(&region).ok_or_else(|| {
            ExecMemoryError::new(
                E_EXEC_MEM_UNKNOWN_REGION,
                format!("unknown executable region id {}", region.raw()),
            )
        })?;
        match entry.state {
            WxPageState::RxClean => Ok(&entry.pages[..entry.requested_len]),
            WxPageState::RwNx => Err(ExecMemoryError::new(
                E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN,
                "region is not yet sealed in RxClean state",
            )),
        }
    }
}

impl ExecMemoryPort for SimulatedWxMemoryPort {
    fn alloc_rw_pages(&mut self, byte_len: usize) -> Result<ExecRegionId, ExecMemoryError> {
        if byte_len == 0 {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_ZERO_SIZE,
                "executable region allocation must be strictly non-zero",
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
                        "page-aligned allocation size overflow",
                    )
                })?
        };
        let new_total = self
            .allocated_bytes
            .checked_add(aligned)
            .ok_or_else(|| {
                ExecMemoryError::new(
                    E_EXEC_MEM_CAPACITY_EXCEEDED,
                    "total allocated executable memory overflow",
                )
            })?;
        if new_total > self.max_total_bytes {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_CAPACITY_EXCEEDED,
                format!(
                    "allocation of {aligned} bytes exceeds pool capacity {} (currently {})",
                    self.max_total_bytes, self.allocated_bytes
                ),
            ));
        }
        let id = ExecRegionId(self.next_id);
        self.next_id = self.next_id.checked_add(1).ok_or_else(|| {
            ExecMemoryError::new(E_EXEC_MEM_CAPACITY_EXCEEDED, "region id counter overflow")
        })?;
        self.allocated_bytes = new_total;
        self.regions.insert(
            id,
            SimulatedWxRegion {
                state: WxPageState::RwNx,
                requested_len: byte_len,
                pages: vec![0u8; aligned],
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
                format!("unknown executable region id {}", region.raw()),
            )
        })?;
        match entry.state {
            WxPageState::RxClean => {
                return Err(ExecMemoryError::new(
                    E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN,
                    format!(
                        "W^X violation: write rejected on sealed RxClean region {}",
                        region.raw()
                    ),
                ));
            }
            WxPageState::RwNx => {}
        }
        let end = offset.checked_add(bytes.len()).ok_or_else(|| {
            ExecMemoryError::new(E_EXEC_MEM_OUT_OF_BOUNDS, "write offset + len overflow")
        })?;
        if end > entry.requested_len {
            return Err(ExecMemoryError::new(
                E_EXEC_MEM_OUT_OF_BOUNDS,
                format!(
                    "write [{offset}..{end}) exceeds region byte length {}",
                    entry.requested_len
                ),
            ));
        }
        entry.pages[offset..end].copy_from_slice(bytes);
        Ok(())
    }

    fn seal_rx_and_flush(
        &mut self,
        region: ExecRegionId,
    ) -> Result<SealedExecRegion, ExecMemoryError> {
        let entry = self.regions.get_mut(&region).ok_or_else(|| {
            ExecMemoryError::new(
                E_EXEC_MEM_UNKNOWN_REGION,
                format!("unknown executable region id {}", region.raw()),
            )
        })?;
        match entry.state {
            WxPageState::RxClean => {
                return Err(ExecMemoryError::new(
                    E_EXEC_MEM_ALREADY_SEALED,
                    format!("region {} is already sealed in RxClean state", region.raw()),
                ));
            }
            WxPageState::RwNx => {}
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
        self.regions
            .get(&region)
            .map(|r| r.state)
            .ok_or_else(|| {
                ExecMemoryError::new(
                    E_EXEC_MEM_UNKNOWN_REGION,
                    format!("unknown executable region id {}", region.raw()),
                )
            })
    }
}

/// Resource quotas passed across [`ZeroTrustSandboxPort`] for optional untrusted elaboration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SandboxQuotas {
    pub cpu_seconds_cap: u64,
    pub memory_bytes_cap: u64,
    pub wall_timeout_ms: u64,
    pub max_output_bytes: usize,
}

/// Untrusted elaboration request handed to a host/VM [`ZeroTrustSandboxPort`] adapter.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UntrustedElaborationRequest {
    pub module_name: String,
    pub source_utf8: Vec<u8>,
    pub export_roots: Vec<String>,
    pub quotas: SandboxQuotas,
}

/// Raw untrusted export bytes returned by [`ZeroTrustSandboxPort`].
///
/// Explicitly untrusted: MUST pass [`ProofKernelPort::verify_option_b_export`] before any
/// admission or execution decision.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UntrustedExportArtifact {
    pub raw_ndjson: Vec<u8>,
    pub export_blake3: [u8; 32],
    pub elapsed_ms: u64,
}

/// Fail-closed error returned by [`ZeroTrustSandboxPort`] implementations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroTrustSandboxError {
    pub code: &'static str,
    pub message: String,
}

impl ZeroTrustSandboxError {
    pub fn new(code: &'static str, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl fmt::Display for ZeroTrustSandboxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.code, self.message)
    }
}

/// Pure `#![no_std]` Hexagonal Port decoupling optional untrusted elaboration/export from
/// Linux-specific `bwrap`/`prlimit`/`seccomp` sandbox implementations.
pub trait ZeroTrustSandboxPort {
    /// Elaborate an untrusted source module inside an isolated sandbox and emit raw NDJSON bytes.
    fn elaborate_and_export(
        &self,
        request: &UntrustedElaborationRequest,
    ) -> Result<UntrustedExportArtifact, ZeroTrustSandboxError>;
}

/// Fail-closed bare-metal `#![no_std]` [`ZeroTrustSandboxPort`] implementation that refuses
/// local untrusted elaboration (bare-metal consumers verify pre-exported NDJSON artifacts only).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DisabledSandboxPort;

impl DisabledSandboxPort {
    pub const fn new() -> Self {
        Self
    }
}

impl ZeroTrustSandboxPort for DisabledSandboxPort {
    fn elaborate_and_export(
        &self,
        request: &UntrustedElaborationRequest,
    ) -> Result<UntrustedExportArtifact, ZeroTrustSandboxError> {
        let UntrustedElaborationRequest {
            ref module_name,
            source_utf8: _,
            export_roots: _,
            quotas: _,
        } = *request;
        Err(ZeroTrustSandboxError::new(
            E_SANDBOX_DISABLED_IN_NOSTD,
            format!(
                "untrusted elaboration of `{module_name}` disabled in bare-metal #![no_std] verifier"
            ),
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::npkg_core::NpkgCoreErrorKind;
    use crate::pqc_lms::{
        shake256_32, LmsTreeHeight, E_LMS_ROOT_MISMATCH, LMOTS_SHAKE_N32_W8, LMS_SHAKE_M32_H5,
    };
    use alloc::{collections::BTreeMap, vec};

    struct FixedClock {
        secs: u64,
    }

    impl MonotonicClockPort for FixedClock {
        fn now_secs(&self) -> u64 {
            self.secs
        }
    }

    struct InMemoryByteSource {
        entries: BTreeMap<[u8; 32], Vec<u8>>,
    }

    impl ArtifactByteSourcePort for InMemoryByteSource {
        fn load_bytes(&self, id: &[u8; 32]) -> Result<Vec<u8>, NpkgCoreError> {
            self.entries.get(id).cloned().ok_or_else(|| {
                NpkgCoreError::new(
                    NpkgCoreErrorKind::ArtifactHashMismatch,
                    "artifact digest not present in in-memory byte source",
                )
            })
        }
    }

    #[test]
    fn rust_hash_kernel_matches_blake3_and_shake256() {
        let kernel = RustHashKernel::new();
        let input = b"noble-verify-core-hexagonal-port";
        assert_eq!(kernel.blake3_256(input), *blake3::hash(input).as_bytes());

        let mut xof_out = [0u8; 32];
        kernel.shake256_xof(input, &mut xof_out);
        assert_eq!(xof_out, shake256_32(input));
    }

    #[test]
    fn rust_lms_verifier_rejects_forged_signature_fail_closed() {
        let verifier = RustLmsVerifier::new();

        let mut pk_raw = [0u8; 56];
        pk_raw[0..4].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        pk_raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        pk_raw[8..24].copy_from_slice(&[0x11u8; 16]);
        pk_raw[24..56].copy_from_slice(&[0x22u8; 32]);
        let pk = LmsPublicKey::from_bytes(&pk_raw).expect("valid synthetic pk");
        assert_eq!(pk.tree_height(), LmsTreeHeight::H5);

        let mut sig_raw = vec![0u8; 1292];
        sig_raw[4..8].copy_from_slice(&LMOTS_SHAKE_N32_W8.to_be_bytes());
        sig_raw[1128..1132].copy_from_slice(&LMS_SHAKE_M32_H5.to_be_bytes());
        let sig = LmsSignature::from_bytes(&sig_raw).expect("valid synthetic sig shape");

        let err = verifier
            .verify_lms(&pk, b"forged-message", &sig)
            .expect_err("forged LMS signature must fail closed");
        assert_eq!(err.code, E_LMS_ROOT_MISMATCH);
    }

    #[test]
    fn rust_npkg_verifier_byte_source_and_clock_ports_work_in_memory() {
        let hasher = RustHashKernel::new();
        let clock = FixedClock { secs: 1_700_000_042 };
        assert_eq!(clock.now_secs(), 1_700_000_042);

        let raw = b"not-a-valid-npkg".to_vec();
        let id = hasher.blake3_256(&raw);
        let mut entries = BTreeMap::new();
        entries.insert(id, raw.clone());
        let source = InMemoryByteSource { entries };

        let loaded = source.load_bytes(&id).expect("load by digest succeeds");
        assert_eq!(loaded, raw);
        let missing = source
            .load_bytes(&[0xFFu8; 32])
            .expect_err("unknown digest must fail closed");
        assert_eq!(missing.kind, NpkgCoreErrorKind::ArtifactHashMismatch);

        let npkg_verifier = RustNpkgVerifier::new();
        let auth = NpkgCoreAuth::KeylessBlake3Pin {
            expected_spec_id: [0u8; 32],
            expected_exec_text_blake3: [0u8; 32],
            expected_artifact_blake3: None,
        };
        let err = npkg_verifier
            .verify_container(&loaded, &auth)
            .expect_err("truncated non-npkg must fail closed");
        assert_eq!(err.kind, NpkgCoreErrorKind::TooShort);
    }

    #[test]
    fn simulated_wx_memory_port_enforces_wx_transitions_and_bounds() {
        let mut mem = SimulatedWxMemoryPort::new(8192);

        let err_zero = mem
            .alloc_rw_pages(0)
            .expect_err("zero-size alloc must fail closed");
        assert_eq!(err_zero.code, E_EXEC_MEM_ZERO_SIZE);

        let err_cap = mem
            .alloc_rw_pages(12_000)
            .expect_err("over-capacity alloc must fail closed");
        assert_eq!(err_cap.code, E_EXEC_MEM_CAPACITY_EXCEEDED);

        let code = [0x48u8, 0x31, 0xc0, 0xc3];
        let region = mem
            .alloc_rw_pages(code.len())
            .expect("allocate 1 RW-NX page");
        assert_eq!(mem.region_state(region).expect("state"), WxPageState::RwNx);
        assert_eq!(mem.allocated_bytes(), SimulatedWxMemoryPort::DEFAULT_PAGE_SIZE);

        let err_oob = mem
            .write_code(region, 2, &[0x90, 0x90, 0x90])
            .expect_err("out-of-bounds write must fail closed");
        assert_eq!(err_oob.code, E_EXEC_MEM_OUT_OF_BOUNDS);

        mem.write_code(region, 0, &code)
            .expect("write code into RwNx region");
        let sealed = mem
            .seal_rx_and_flush(region)
            .expect("seal RwNx -> RxClean");
        assert_eq!(sealed.region_id(), region);
        assert_eq!(sealed.byte_len(), code.len());
        assert_eq!(
            sealed.page_aligned_len(),
            SimulatedWxMemoryPort::DEFAULT_PAGE_SIZE
        );
        assert_eq!(sealed.code_blake3(), *blake3::hash(&code).as_bytes());
        assert_eq!(
            mem.region_state(region).expect("state"),
            WxPageState::RxClean
        );
        assert_eq!(mem.read_sealed_bytes(region).expect("read RX"), &code);

        let err_wx = mem
            .write_code(region, 0, &[0xcc])
            .expect_err("W^X write to RxClean must fail closed");
        assert_eq!(err_wx.code, E_EXEC_MEM_WRITE_TO_RX_FORBIDDEN);

        let err_double_seal = mem
            .seal_rx_and_flush(region)
            .expect_err("double seal must fail closed");
        assert_eq!(err_double_seal.code, E_EXEC_MEM_ALREADY_SEALED);
    }

    #[test]
    fn disabled_sandbox_port_fails_closed_in_nostd() {
        let sb = DisabledSandboxPort::new();
        let req = UntrustedElaborationRequest {
            module_name: "UntrustedProof".to_string(),
            source_utf8: b"theorem t : True := trivial".to_vec(),
            export_roots: vec!["t".to_string()],
            quotas: SandboxQuotas {
                cpu_seconds_cap: 5,
                memory_bytes_cap: 64 * 1024 * 1024,
                wall_timeout_ms: 5000,
                max_output_bytes: 1024 * 1024,
            },
        };
        let err = sb
            .elaborate_and_export(&req)
            .expect_err("disabled sandbox must fail closed");
        assert_eq!(err.code, E_SANDBOX_DISABLED_IN_NOSTD);
    }
}
