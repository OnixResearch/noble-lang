#![forbid(unsafe_code)]
//! Stage-0-Admitted `.npkg` v3 Capability-Trampoline Kernel Bridge.
//!
//! Connects [`crate::cap_trampoline`] directly to a Stage-0-admitted, Lean-4.35-proved,
//! code-bound `.npkg` v3 package of `noble_cap_shell_step` via
//! [`noble_embed::stage1_store_boot::admit_stage1_tcb_kernel`] and
//! [`noble_embed::stage1_store_boot::Stage1AdmittedKernelHandle`] under
//! [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO unverified Rust fallback).

use alloc::format;

use noble_embed::stage1_store_boot::{
    admit_stage1_tcb_kernel, Stage1AdmittedKernelHandle, Stage1CallArgs, Stage1DispatchPolicy,
    Stage1SealedExec4ArgPort, Stage1TcbRole, E_STAGE1_TCB_IO_MUTATED,
    E_STAGE1_TCB_SEAL_STATE_INVALID,
};
use noble_verify_core::npkg_v3_core::{NpkgV3AdmissionPolicy, NpkgV3Auth};
use noble_verify_core::ports::WxPageState;

use crate::cap_trampoline::{
    run_cap_trampoline_step, CapGrantTable, CapStepOutcome, CapabilityHost, ShellStepKernel,
    SHELL_CTX_BYTES, SHELL_IO_BYTES,
};
use crate::error::Failure;

/// Canonical `.nssa` symbol exported by `kernels/os/noble_cap_shell_step.nssa`.
pub const CAP_SHELL_STEP_SYMBOL: &str = "noble_cap_shell_step";

/// Returned when a Stage-0 handle does not bind [`CAP_SHELL_STEP_SYMBOL`].
pub const E_CAP_NPKG_SYMBOL_MISMATCH: &str = "E_CAP_NPKG_SYMBOL_MISMATCH";

/// Returned when a Stage-0 handle lacks complete admission and code-binding evidence.
pub const E_CAP_NPKG_NOT_ADMITTED: &str = "E_CAP_NPKG_NOT_ADMITTED";

/// Admits and RX-seals a `noble_cap_shell_step` `.npkg` v3 package strictly through Stage 0's
/// [`admit_stage1_tcb_kernel`] funnel (zero local admission or page-sealing bypasses).
pub fn admit_stage0_shell_step_kernel<P: Stage1SealedExec4ArgPort>(
    port: &mut P,
    role: Stage1TcbRole,
    npkg_bytes: &[u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<Stage1AdmittedKernelHandle, Failure> {
    admit_stage1_tcb_kernel(port, role, CAP_SHELL_STEP_SYMBOL, npkg_bytes, auth, policy)
        .map_err(|err| Failure::new(err.code, err.message))
}

/// Non-forgeable wrapper pairing a Stage-0-admitted [`Stage1AdmittedKernelHandle`]
/// (strictly [`Stage1DispatchPolicy::StrictNpkgV3Only`]) with a sealed RX execution port.
///
/// External callers cannot forge this wrapper via struct literal construction:
///
/// ```compile_fail,E0451
/// use noble_embed::stage1_store_boot::{Stage1AdmittedKernelHandle, Stage1SealedExec4ArgPort};
/// use noble_execd::cap_trampoline_npkg::Stage0AdmittedShellStepKernel;
/// fn forge<'a, P: Stage1SealedExec4ArgPort>(
///     handle: Stage1AdmittedKernelHandle,
///     port: &'a P,
/// ) -> Stage0AdmittedShellStepKernel<'a, P> {
///     Stage0AdmittedShellStepKernel {
///         handle,
///         port,
///         last_dispatch_error: None,
///     }
/// }
/// ```
///
/// Linear handles cannot be duplicated via `.clone()`:
///
/// ```compile_fail,E0599
/// use noble_embed::stage1_store_boot::Stage1SealedExec4ArgPort;
/// use noble_execd::cap_trampoline_npkg::Stage0AdmittedShellStepKernel;
/// fn dup<'a, P: Stage1SealedExec4ArgPort>(
///     kernel: Stage0AdmittedShellStepKernel<'a, P>,
/// ) -> Stage0AdmittedShellStepKernel<'a, P> {
///     kernel.clone()
/// }
/// ```
#[derive(Debug)]
pub struct Stage0AdmittedShellStepKernel<'a, P: Stage1SealedExec4ArgPort> {
    handle: Stage1AdmittedKernelHandle,
    port: &'a P,
    last_dispatch_error: Option<Failure>,
}

impl<'a, P: Stage1SealedExec4ArgPort> Stage0AdmittedShellStepKernel<'a, P> {
    /// Binds a Stage-0-admitted, RX-sealed [`Stage1AdmittedKernelHandle`] for
    /// [`CAP_SHELL_STEP_SYMBOL`] to `port` under [`Stage1DispatchPolicy::StrictNpkgV3Only`].
    pub fn from_stage0_handle(
        handle: Stage1AdmittedKernelHandle,
        port: &'a P,
    ) -> Result<Self, Failure> {
        match handle.policy() {
            Stage1DispatchPolicy::StrictNpkgV3Only => {}
        }
        let binding = handle.binding();
        if !binding.admitted()
            || !binding.spec_verified()
            || !binding.statement_bound()
            || !binding.code_bound()
            || !binding.authenticated()
            || handle.verus_genesis_witness_count() < 1
        {
            return Err(Failure::new(
                E_CAP_NPKG_NOT_ADMITTED,
                "Stage-0 shell step handle lacks complete verified admission evidence",
            ));
        }
        if handle.symbol_name() != CAP_SHELL_STEP_SYMBOL {
            return Err(Failure::new(
                E_CAP_NPKG_SYMBOL_MISMATCH,
                format!(
                    "expected Stage-0 symbol `{CAP_SHELL_STEP_SYMBOL}`, got `{}`",
                    handle.symbol_name()
                ),
            ));
        }
        let sym_end = handle
            .symbol_exec_offset()
            .checked_add(handle.symbol_size_bytes())
            .ok_or_else(|| {
                Failure::new(
                    E_STAGE1_TCB_SEAL_STATE_INVALID,
                    "Stage-0 shell step symbol range overflow",
                )
            })?;
        if handle.symbol_size_bytes() == 0 || sym_end > handle.sealed_region().byte_len() {
            return Err(Failure::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                "Stage-0 shell step symbol range out of sealed RX region bounds",
            ));
        }
        let state = port
            .region_state(handle.sealed_region().region_id())
            .map_err(|err| Failure::new(E_STAGE1_TCB_SEAL_STATE_INVALID, err.message))?;
        match state {
            WxPageState::RxClean => {}
            WxPageState::RwNx => {
                return Err(Failure::new(
                    E_STAGE1_TCB_SEAL_STATE_INVALID,
                    "Stage-0 shell step region is not sealed WxPageState::RxClean",
                ));
            }
        }
        Ok(Self {
            handle,
            port,
            last_dispatch_error: None,
        })
    }

    pub const fn handle(&self) -> &Stage1AdmittedKernelHandle {
        &self.handle
    }

    pub const fn policy(&self) -> Stage1DispatchPolicy {
        self.handle.policy()
    }

    pub fn into_handle(self) -> Stage1AdmittedKernelHandle {
        self.handle
    }

    pub fn take_last_dispatch_error(&mut self) -> Option<Failure> {
        self.last_dispatch_error.take()
    }

    fn fail_closed_step(&mut self, ctx: &mut [u8; SHELL_CTX_BYTES], err: Failure) {
        ctx.fill(0);
        self.last_dispatch_error = Some(err);
    }
}

impl<P: Stage1SealedExec4ArgPort> ShellStepKernel for Stage0AdmittedShellStepKernel<'_, P> {
    fn step(
        &mut self,
        ctx: &mut [u8; SHELL_CTX_BYTES],
        io: &[u8; SHELL_IO_BYTES],
        op: i64,
        in_len: i64,
    ) -> i64 {
        self.last_dispatch_error = None;
        match self.handle.policy() {
            Stage1DispatchPolicy::StrictNpkgV3Only => {}
        }
        if !self.handle.binding().admitted() || !self.handle.binding().spec_verified() {
            self.fail_closed_step(
                ctx,
                Failure::new(
                    E_CAP_NPKG_NOT_ADMITTED,
                    "Stage-0 shell step handle is not admitted/spec_verified",
                ),
            );
            return -1;
        }
        match self
            .port
            .region_state(self.handle.sealed_region().region_id())
        {
            Ok(WxPageState::RxClean) => {}
            Ok(WxPageState::RwNx) => {
                self.fail_closed_step(
                    ctx,
                    Failure::new(
                        E_STAGE1_TCB_SEAL_STATE_INVALID,
                        "Stage-0 shell step sealed RX region is not WxPageState::RxClean",
                    ),
                );
                return -1;
            }
            Err(err) => {
                self.fail_closed_step(
                    ctx,
                    Failure::new(E_STAGE1_TCB_SEAL_STATE_INVALID, err.message),
                );
                return -1;
            }
        }

        let mut io_copy = *io;
        let mut args = Stage1CallArgs {
            buf0: ctx,
            buf1: &mut io_copy,
            op,
            arg: in_len,
        };
        match self.port.invoke_sealed_4arg(
            self.handle.sealed_region(),
            self.handle.symbol_exec_offset(),
            self.handle.symbol_size_bytes(),
            &mut args,
        ) {
            Ok(rc) => {
                if io_copy != *io {
                    self.fail_closed_step(
                        ctx,
                        Failure::new(
                            E_STAGE1_TCB_IO_MUTATED,
                            "Stage-0 shell step kernel violated read-only %io immutability contract",
                        ),
                    );
                    return -1;
                }
                rc
            }
            Err(err) => {
                self.fail_closed_step(ctx, Failure::new(err.code, err.message));
                -1
            }
        }
    }
}

/// Executes one complete Stage-0-admitted, RX-sealed `.npkg` v3 capability-trampoline step
/// with ZERO unverified Rust fallback.
pub fn run_stage0_admitted_shell_step<P: Stage1SealedExec4ArgPort, H: CapabilityHost>(
    kernel: &mut Stage0AdmittedShellStepKernel<'_, P>,
    host: &mut H,
    grants: &CapGrantTable,
    ctx: &mut [u8; SHELL_CTX_BYTES],
    io: &[u8; SHELL_IO_BYTES],
    op: i64,
    in_len: i64,
) -> Result<CapStepOutcome, Failure> {
    let outcome = run_cap_trampoline_step(kernel, host, grants, ctx, io, op, in_len);
    if let Some(dispatch_err) = kernel.take_last_dispatch_error() {
        return Err(dispatch_err);
    }
    outcome
}
