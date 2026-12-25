#![cfg(feature = "std")]
#![forbid(unsafe_code)]
//! End-to-end tests for Stage-0 -> Stage-1 self-hosted `.npkg` v3 TCB store booting,
//! sealed RX dispatch, atomic hot-swap with revocation, zero Rust fallback, and tamper refusal.

extern crate alloc;

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use noble_code_bind_fixture::{x86_nop_padded, CodeBindFixture, X86_ROOT, X86_ZERO_RET_FORMS};
use noble_embed::spec_hotswap::{
    RevocableExecMemoryPort, RevocableInMemoryExecPort, RevocableRxState,
    E_EXEC_MEM_ALREADY_REVOKED,
};
use noble_embed::stage1_store_boot::{
    admit_stage1_tcb_kernel, Stage1BootPackage, Stage1CallArgs, Stage1DispatchPolicy,
    Stage1SealedExec4ArgPort, Stage1SelfHostedTcbRegistry, Stage1TcbRole,
    E_STAGE1_TCB_KERNEL_NOT_ADMITTED, E_STAGE1_TCB_ROLE_ALREADY_INSTALLED,
    E_STAGE1_TCB_ROLE_NOT_INSTALLED_FOR_HOTSWAP, E_STAGE1_TCB_SEAL_STATE_INVALID,
    E_STAGE1_TCB_SYMBOL_NOT_FOUND,
};
use noble_embed::EmbedError;
use noble_verify_core::npkg_v3_core::{
    verify_npkg_v3_structural_bytes, NpkgV3AdmissionPolicy, NpkgV3Auth, E_NPKG_V3_BINDING_REQUIRED,
    E_NPKG_V3_CODE_BINDING_MISMATCH, E_NPKG_V3_MEANING_CLOSURE_MISMATCH, E_NPKG_V3_PROOF_TAMPERED,
    E_NPKG_V3_UNAUTHENTICATED, E_NPKG_V3_UNBOUND_STATEMENT,
};
use noble_verify_core::ports::{
    ExecMemoryError, ExecMemoryPort, ExecRegionId, SealedExecRegion, WxPageState,
};
use noble_verify_core::{DeltaCodeBinding, NpkgCoreIsaProfile, NpkgElfKind, NpkgFatLayoutMode};
use noble_verify_ext::{build_npkg_v3_bytes, NpkgV3BuildInputs, NpkgV3BuildSymbol};

/// Safe `#![forbid(unsafe_code)]` x86-64 sealed RX execution port backed by
/// [`RevocableInMemoryExecPort`]. Reads bytes strictly from an active `RxClean` region,
/// re-checks the sealed BLAKE3, and executes the admitted x86-64 instruction stream.
struct RevocableX86Stage1Port {
    inner: RevocableInMemoryExecPort,
}

impl RevocableX86Stage1Port {
    const fn new(max_total_bytes: usize) -> Self {
        Self {
            inner: RevocableInMemoryExecPort::new(max_total_bytes),
        }
    }

    const fn allocated_bytes(&self) -> usize {
        self.inner.allocated_bytes()
    }

    fn active_rx_region_count(&self) -> usize {
        self.inner.active_rx_region_count()
    }

    fn revoked_rx_region_count(&self) -> usize {
        self.inner.revoked_rx_region_count()
    }

    fn revocable_state(&self, id: ExecRegionId) -> Option<RevocableRxState> {
        self.inner.revocable_state(id)
    }

    fn read_sealed_bytes(&self, id: ExecRegionId) -> Result<&[u8], ExecMemoryError> {
        self.inner.read_sealed_bytes(id)
    }
}

impl ExecMemoryPort for RevocableX86Stage1Port {
    fn alloc_rw_pages(&mut self, byte_len: usize) -> Result<ExecRegionId, ExecMemoryError> {
        self.inner.alloc_rw_pages(byte_len)
    }

    fn write_code(
        &mut self,
        region: ExecRegionId,
        offset: usize,
        bytes: &[u8],
    ) -> Result<(), ExecMemoryError> {
        self.inner.write_code(region, offset, bytes)
    }

    fn seal_rx_and_flush(
        &mut self,
        region: ExecRegionId,
    ) -> Result<SealedExecRegion, ExecMemoryError> {
        self.inner.seal_rx_and_flush(region)
    }

    fn region_state(&self, region: ExecRegionId) -> Result<WxPageState, ExecMemoryError> {
        self.inner.region_state(region)
    }
}

impl RevocableExecMemoryPort for RevocableX86Stage1Port {
    fn revoke_rx_region(&mut self, region: SealedExecRegion) -> Result<(), ExecMemoryError> {
        self.inner.revoke_rx_region(region)
    }

    fn active_rx_region_count(&self) -> usize {
        self.inner.active_rx_region_count()
    }
}

/// Decodes and executes the sealed x86-64 machine instruction slice directly (fails closed on any
/// unrecognized opcode or missing `ret`; never falls back to Rust).
fn execute_sealed_x86_64_bytes(code: &[u8]) -> Result<i64, EmbedError> {
    let mut pc: usize = 0;
    let mut rax: u64 = 0xDEAD_BEEF_CAFE_BABEu64;
    while pc < code.len() {
        match code[pc] {
            0x90 => {
                // nop
                pc += 1;
            }
            0x31 if pc + 1 < code.len() && code[pc + 1] == 0xC0 => {
                // xor eax, eax
                rax = 0;
                pc += 2;
            }
            0x48 if pc + 2 < code.len() && code[pc + 1] == 0x31 && code[pc + 2] == 0xC0 => {
                // xor rax, rax
                rax = 0;
                pc += 3;
            }
            0xB8 if pc + 4 < code.len() => {
                // mov eax, imm32 (zero-extends to rax)
                let imm =
                    u32::from_le_bytes([code[pc + 1], code[pc + 2], code[pc + 3], code[pc + 4]]);
                rax = u64::from(imm);
                pc += 5;
            }
            0xC3 => {
                // ret
                return Ok(i64::from_le_bytes(rax.to_le_bytes()));
            }
            other => {
                return Err(EmbedError::new(
                    "E_STAGE1_X86_UNSUPPORTED_OPCODE",
                    alloc::format!("unsupported x86-64 opcode 0x{other:02x} at offset {pc}"),
                ));
            }
        }
    }
    Err(EmbedError::new(
        "E_STAGE1_X86_MISSING_RET",
        "sealed x86-64 slice terminated without ret (0xC3)",
    ))
}

impl Stage1SealedExec4ArgPort for RevocableX86Stage1Port {
    fn invoke_sealed_4arg(
        &self,
        region: SealedExecRegion,
        symbol_offset: usize,
        symbol_size: usize,
        args: &mut Stage1CallArgs<'_>,
    ) -> Result<i64, EmbedError> {
        let Stage1CallArgs {
            buf0: _,
            buf1: _,
            op: _,
            arg: _,
        } = args;
        let bytes = self
            .inner
            .read_sealed_bytes(region.region_id())
            .map_err(|e| EmbedError::new(e.code, e.message))?;
        if *blake3::hash(bytes).as_bytes() != region.code_blake3() {
            return Err(EmbedError::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                "sealed RX region digest mismatch at dispatch time",
            ));
        }
        let end = symbol_offset.checked_add(symbol_size).ok_or_else(|| {
            EmbedError::new("E_STAGE1_TCB_SYMBOL_OOB", "symbol dispatch range overflow")
        })?;
        let slice = bytes.get(symbol_offset..end).ok_or_else(|| {
            EmbedError::new("E_STAGE1_TCB_SYMBOL_OOB", "symbol slice out of bounds")
        })?;
        execute_sealed_x86_64_bytes(slice)
    }
}

fn build_stage1_code_bound_npkg_v3(
    fx: &CodeBindFixture,
    symbol_name: &str,
    spec_tag: u8,
    shipped_code: &[u8],
    proved_code: &[u8],
) -> Vec<u8> {
    let syms = [NpkgV3BuildSymbol {
        name: symbol_name,
        exec_offset: 0,
        size_bytes: u32::try_from(shipped_code.len()).expect("code length fits u32"),
        stack_bound_bytes: 0,
        isa_profile: NpkgCoreIsaProfile::X86_64Avx2,
        spec_id: [spec_tag; 32],
        target_root: X86_ROOT,
        nld1_bytes: &fx.proof_for(proved_code).nld1,
    }];
    build_npkg_v3_bytes(&NpkgV3BuildInputs {
        layout: NpkgFatLayoutMode::SingleIsa,
        elf_kind: NpkgElfKind::Dyn,
        spec_id: [spec_tag; 32],
        contract_id: [spec_tag.wrapping_add(1); 32],
        abi_id: [spec_tag.wrapping_add(2); 32],
        metadata_bytes: b"{}",
        exec_text_bytes: shipped_code,
        payload_bytes: shipped_code,
        witness_bytes: &[],
        approval_bytes: &[],
        symbols: &syms,
    })
    .expect("build code-bound Stage-1 .npkg v3")
}

fn pinned_auth(npkg: &[u8]) -> NpkgV3Auth<'static> {
    let st = verify_npkg_v3_structural_bytes(npkg).expect("structural v3");
    NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: Some(*st.spec_id()),
        expected_exec_text_blake3: Some(*st.exec_text_blake3()),
        expected_artifact_blake3: Some(*st.artifact_blake3()),
    }
}

/// Rust reference specification matching the proved Stage-1 fixture semantics (`returns 0`).
const fn rust_reference_stage1_4arg(_buf0: &[u8], _buf1: &[u8], _op: i64, _arg: i64) -> i64 {
    0
}

#[test]
fn stage0_admits_seals_and_executes_stage1_tcb_kernel_in_registry() {
    let fx = CodeBindFixture::get();
    let mut port = RevocableX86Stage1Port::new(256 * 1024);
    let mut registry = Stage1SelfHostedTcbRegistry::new();
    assert_eq!(registry.policy(), Stage1DispatchPolicy::StrictNpkgV3Only);
    assert!(!registry.policy().allows_rust_fallback());
    assert_eq!(registry.installed_count(), 0);

    // 1. Admit & seal Stage-1 `LmsCtRootEq` v1 (`xor eax, eax ; ret`) via Stage 0.
    let lms_sym = Stage1TcbRole::LmsCtRootEq.default_symbol_name();
    let v1_code = X86_ZERO_RET_FORMS[0];
    let v1_npkg = build_stage1_code_bound_npkg_v3(fx, lms_sym, 0x31, v1_code, v1_code);
    let v1_auth = pinned_auth(&v1_npkg);
    let (v1_stmts, v1_bindings) =
        fx.x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), lms_sym)]);
    let v1_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &v1_stmts,
        symbol_bindings: &v1_bindings,
        limits: fx.limits,
    };

    let v1_handle = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::LmsCtRootEq,
        lms_sym,
        &v1_npkg,
        &v1_auth,
        &v1_policy,
    )
    .expect("Stage 0 admits and RX-seals Stage-1 LmsCtRootEq v1");
    assert_eq!(v1_handle.role(), Stage1TcbRole::LmsCtRootEq);
    assert_eq!(v1_handle.symbol_name(), lms_sym);
    assert_eq!(v1_handle.policy(), Stage1DispatchPolicy::StrictNpkgV3Only);
    assert!(v1_handle.binding().admitted());
    assert!(v1_handle.binding().spec_verified());
    assert_eq!(v1_handle.verus_genesis_witness_count(), 1);
    assert_eq!(v1_handle.meaning_closure_blake3(), &fx.x86_pin);
    assert_eq!(v1_handle.symbol_exec_offset(), 0);
    assert_eq!(v1_handle.symbol_size_bytes(), v1_code.len());
    assert_eq!(
        v1_handle.package_blake3(),
        blake3::hash(&v1_npkg).as_bytes()
    );
    assert_eq!(
        v1_handle.exec_text_blake3(),
        blake3::hash(v1_code).as_bytes()
    );
    assert_eq!(port.active_rx_region_count(), 1);
    let v1_region_id = v1_handle.sealed_region().region_id();
    assert_eq!(
        port.revocable_state(v1_region_id),
        Some(RevocableRxState::RxClean)
    );

    registry
        .install_verified(v1_handle)
        .expect("install Stage-0-admitted LmsCtRootEq v1");
    assert_eq!(registry.installed_count(), 1);
    assert!(registry.is_role_admitted(Stage1TcbRole::LmsCtRootEq));
    assert_eq!(
        registry.role_generation(Stage1TcbRole::LmsCtRootEq),
        Some(1)
    );

    // Duplicate `install_verified` for an active role must fail closed (must use hot-swap).
    let dup_handle = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::LmsCtRootEq,
        lms_sym,
        &v1_npkg,
        &v1_auth,
        &v1_policy,
    )
    .expect("fresh admit for duplicate-install negative check");
    let dup_region = dup_handle.sealed_region();
    let dup_err = registry
        .install_verified(dup_handle)
        .expect_err("duplicate install_verified must fail closed");
    assert_eq!(dup_err.code, E_STAGE1_TCB_ROLE_ALREADY_INSTALLED);
    port.revoke_rx_region(dup_region)
        .expect("clean up unused duplicate test region");
    assert_eq!(port.active_rx_region_count(), 1);

    // 2. Execute Stage-1 LmsCtRootEq v1 in sealed RX memory & verify 100% parity vs Rust.
    let mut buf0 = [0xAAu8; 64];
    let mut buf1 = [0x55u8; 64];
    let expected_rc = rust_reference_stage1_4arg(&buf0, &buf1, 7, 42);
    let mut call_args = Stage1CallArgs {
        buf0: &mut buf0,
        buf1: &mut buf1,
        op: 7,
        arg: 42,
    };
    let rc_v1 = registry
        .execute_admitted_4arg(Stage1TcbRole::LmsCtRootEq, &port, &mut call_args)
        .expect("live sealed RX execution of LmsCtRootEq v1");
    assert_eq!(rc_v1, expected_rc);
    assert_eq!(buf0, [0xAAu8; 64]);
    assert_eq!(buf1, [0x55u8; 64]);

    // 3. One-shot `seal_and_dispatch_4arg` for a second role (`Blake3Compress`).
    let b3_sym = Stage1TcbRole::Blake3Compress.default_symbol_name();
    let b3_code = X86_ZERO_RET_FORMS[2];
    let b3_npkg = build_stage1_code_bound_npkg_v3(fx, b3_sym, 0x41, b3_code, b3_code);
    let b3_auth = pinned_auth(&b3_npkg);
    let (b3_stmts, b3_bindings) =
        fx.x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), b3_sym)]);
    let b3_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &b3_stmts,
        symbol_bindings: &b3_bindings,
        limits: fx.limits,
    };
    let boot_pkg = Stage1BootPackage {
        role: Stage1TcbRole::Blake3Compress,
        symbol_name: b3_sym,
        npkg_bytes: &b3_npkg,
        auth: &b3_auth,
        policy: &b3_policy,
    };
    let mut b3_args = Stage1CallArgs {
        buf0: &mut buf0,
        buf1: &mut buf1,
        op: 1,
        arg: 2,
    };
    let rc_b3 = registry
        .seal_and_dispatch_4arg(&mut port, &boot_pkg, &mut b3_args)
        .expect("one-shot Stage-0 boot + sealed dispatch for Blake3Compress");
    assert_eq!(rc_b3, rust_reference_stage1_4arg(&buf0, &buf1, 1, 2));
    assert_eq!(registry.installed_count(), 2);
    assert_eq!(port.active_rx_region_count(), 2);

    // 4. Atomic hot-swap with RX revocation: `LmsCtRootEq` v1 (3 B) -> v2 (4 B `xor rax, rax; ret`).
    let v2_code = X86_ZERO_RET_FORMS[1];
    let v2_npkg = build_stage1_code_bound_npkg_v3(fx, lms_sym, 0x31, v2_code, v2_code);
    let v2_auth = pinned_auth(&v2_npkg);
    let v2_handle = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::LmsCtRootEq,
        lms_sym,
        &v2_npkg,
        &v2_auth,
        &v1_policy,
    )
    .expect("Stage 0 admits and RX-seals Stage-1 LmsCtRootEq v2");
    let v2_region_id = v2_handle.sealed_region().region_id();
    let swap_receipt = registry
        .hot_swap_verified_and_revoke(&mut port, v2_handle)
        .expect("atomic hot_swap_verified_and_revoke must replace role cleanly");
    assert_eq!(swap_receipt.role(), Stage1TcbRole::LmsCtRootEq);
    assert_eq!(swap_receipt.old_symbol_name(), lms_sym);
    assert_eq!(swap_receipt.new_symbol_name(), lms_sym);
    assert_eq!(swap_receipt.generation(), 2);
    assert!(swap_receipt.old_region_revoked());
    assert_ne!(
        swap_receipt.old_package_blake3(),
        swap_receipt.new_package_blake3()
    );
    assert_ne!(
        swap_receipt.old_exec_text_blake3(),
        swap_receipt.new_exec_text_blake3()
    );
    assert_eq!(swap_receipt.old_sealed_region().region_id(), v1_region_id);
    assert_eq!(swap_receipt.new_sealed_region().region_id(), v2_region_id);
    assert_eq!(
        registry.role_generation(Stage1TcbRole::LmsCtRootEq),
        Some(2)
    );
    assert_eq!(port.active_rx_region_count(), 2);
    assert_eq!(port.revoked_rx_region_count(), 2);
    assert_eq!(
        port.revocable_state(v1_region_id),
        Some(RevocableRxState::GuardUnmapped)
    );
    assert_eq!(
        port.read_sealed_bytes(v1_region_id).unwrap_err().code,
        E_EXEC_MEM_ALREADY_REVOKED
    );

    let active_lms = registry
        .lookup_verified(Stage1TcbRole::LmsCtRootEq)
        .expect("lookup active v2 LmsCtRootEq");
    assert_eq!(active_lms.symbol_size_bytes(), v2_code.len());
    assert_eq!(
        port.read_sealed_bytes(active_lms.sealed_region().region_id())
            .expect("v2 sealed bytes"),
        v2_code
    );
    let mut v2_args = Stage1CallArgs {
        buf0: &mut buf0,
        buf1: &mut buf1,
        op: 9,
        arg: 11,
    };
    let rc_v2 = registry
        .execute_admitted_4arg(Stage1TcbRole::LmsCtRootEq, &port, &mut v2_args)
        .expect("live sealed RX execution of LmsCtRootEq v2");
    assert_eq!(rc_v2, rust_reference_stage1_4arg(&buf0, &buf1, 9, 11));

    // 5. Non-revoking `hot_swap_verified` on `Blake3Compress` with 16-byte nop-padded x86-64.
    let b3_v2_code = x86_nop_padded(16);
    let b3_v2_npkg = build_stage1_code_bound_npkg_v3(fx, b3_sym, 0x41, &b3_v2_code, &b3_v2_code);
    let b3_v2_auth = pinned_auth(&b3_v2_npkg);
    let b3_v2_handle = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::Blake3Compress,
        b3_sym,
        &b3_v2_npkg,
        &b3_v2_auth,
        &b3_policy,
    )
    .expect("Stage 0 admits Blake3Compress v2");
    let b3_swap = registry
        .hot_swap_verified(b3_v2_handle)
        .expect("hot_swap_verified replaces Blake3Compress cleanly");
    assert_eq!(b3_swap.generation(), 2);
    assert!(!b3_swap.old_region_revoked());
    port.revoke_rx_region(b3_swap.old_sealed_region())
        .expect("caller revokes displaced Blake3Compress v1 region");
    assert_eq!(port.active_rx_region_count(), 2);

    let mut b3_v2_args = Stage1CallArgs {
        buf0: &mut buf0,
        buf1: &mut buf1,
        op: 3,
        arg: 4,
    };
    let rc_b3_v2 = registry
        .execute_admitted_4arg(Stage1TcbRole::Blake3Compress, &port, &mut b3_v2_args)
        .expect("live sealed RX execution of Blake3Compress v2");
    assert_eq!(rc_b3_v2, rust_reference_stage1_4arg(&buf0, &buf1, 3, 4));
}

#[test]
fn stage1_registry_fail_closed_zero_rust_fallback_and_tamper_refusal() {
    let fx = CodeBindFixture::get();
    let mut port = RevocableX86Stage1Port::new(256 * 1024);
    let mut registry = Stage1SelfHostedTcbRegistry::new();

    // (a) Querying or executing ANY unadmitted role MUST fail closed with
    //     `E_STAGE1_TCB_KERNEL_NOT_ADMITTED` (never falls back to Rust!).
    let mut buf0 = [0u8; 64];
    let mut buf1 = [0u8; 64];
    for role in Stage1TcbRole::ALL {
        let lookup_err = registry
            .lookup_verified(role)
            .expect_err("unadmitted role lookup must fail closed");
        assert_eq!(lookup_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);

        let mut args = Stage1CallArgs {
            buf0: &mut buf0,
            buf1: &mut buf1,
            op: 0,
            arg: 0,
        };
        let exec_err = registry
            .execute_admitted_4arg(role, &port, &mut args)
            .expect_err("unadmitted role dispatch must fail closed with zero Rust fallback");
        assert_eq!(exec_err.code, E_STAGE1_TCB_KERNEL_NOT_ADMITTED);
    }

    let sym = Stage1TcbRole::Utf8Validate.default_symbol_name();
    let honest_code = X86_ZERO_RET_FORMS[0];
    let honest_npkg = build_stage1_code_bound_npkg_v3(fx, sym, 0x51, honest_code, honest_code);
    let honest_auth = pinned_auth(&honest_npkg);
    let (stmts, bindings) = fx.x86_policy_maps(&[(NpkgCoreIsaProfile::X86_64Avx2.as_str(), sym)]);
    let honest_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bindings,
        limits: fx.limits,
    };

    // (b1) Swapped / tampered `.npkg` v3 code bytes vs proof -> `E_NPKG_V3_CODE_BINDING_MISMATCH`
    //      BEFORE any RX allocation!
    let swapped_npkg =
        build_stage1_code_bound_npkg_v3(fx, sym, 0x51, X86_ZERO_RET_FORMS[1], honest_code);
    let swapped_auth = pinned_auth(&swapped_npkg);
    let swap_err = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::Utf8Validate,
        sym,
        &swapped_npkg,
        &swapped_auth,
        &honest_policy,
    )
    .expect_err("code-swapped .npkg v3 must fail closed inside Stage 0");
    assert_eq!(swap_err.code, E_NPKG_V3_CODE_BINDING_MISMATCH);
    assert_eq!(port.allocated_bytes(), 0);
    assert_eq!(port.active_rx_region_count(), 0);

    // (b2) Raw 1-bit flip inside serialized `.npkg` v3 `exec_text` bytes -> `E_NPKG_V3_PROOF_TAMPERED`
    //      BEFORE any RX allocation!
    let st = verify_npkg_v3_structural_bytes(&honest_npkg).expect("structural");
    let mut bit_flipped = honest_npkg.clone();
    let exec_off = usize::try_from(st.exec_text_off()).expect("exec_text_off");
    bit_flipped[exec_off] ^= 0x01;
    let flip_err = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::Utf8Validate,
        sym,
        &bit_flipped,
        &honest_auth,
        &honest_policy,
    )
    .expect_err("1-bit exec_text flip must fail closed inside Stage 0");
    assert_eq!(flip_err.code, E_NPKG_V3_PROOF_TAMPERED);
    assert_eq!(port.allocated_bytes(), 0);

    // (c1) Missing consumer statement -> `E_NPKG_V3_UNBOUND_STATEMENT` BEFORE any RX allocation!
    let empty_stmts = BTreeMap::new();
    let missing_stmt_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &empty_stmts,
        symbol_bindings: &bindings,
        limits: fx.limits,
    };
    let stmt_err = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::Utf8Validate,
        sym,
        &honest_npkg,
        &honest_auth,
        &missing_stmt_policy,
    )
    .expect_err("missing consumer statement must fail closed");
    assert_eq!(stmt_err.code, E_NPKG_V3_UNBOUND_STATEMENT);
    assert_eq!(port.allocated_bytes(), 0);

    // (c2) Missing code binding -> `E_NPKG_V3_BINDING_REQUIRED` BEFORE any RX allocation!
    let empty_bindings: BTreeMap<(String, String), DeltaCodeBinding> = BTreeMap::new();
    let missing_binding_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &empty_bindings,
        limits: fx.limits,
    };
    let bind_err = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::Utf8Validate,
        sym,
        &honest_npkg,
        &honest_auth,
        &missing_binding_policy,
    )
    .expect_err("missing code binding must fail closed");
    assert_eq!(bind_err.code, E_NPKG_V3_BINDING_REQUIRED);
    assert_eq!(port.allocated_bytes(), 0);

    // (c3) Tampered meaning closure -> `E_NPKG_V3_MEANING_CLOSURE_MISMATCH` BEFORE any RX allocation!
    let mut bad_bindings = bindings.clone();
    for b in bad_bindings.values_mut() {
        b.meaning_closure_blake3[0] ^= 0x80;
    }
    let bad_meaning_policy = NpkgV3AdmissionPolicy {
        base_checkpoint: &fx.checkpoint,
        expected_symbol_spec_ids: None,
        expected_statements: &stmts,
        symbol_bindings: &bad_bindings,
        limits: fx.limits,
    };
    let meaning_err = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::Utf8Validate,
        sym,
        &honest_npkg,
        &honest_auth,
        &bad_meaning_policy,
    )
    .expect_err("wrong meaning closure must fail closed");
    assert_eq!(meaning_err.code, E_NPKG_V3_MEANING_CLOSURE_MISMATCH);
    assert_eq!(port.allocated_bytes(), 0);

    // (c4) Unauthenticated keyless package -> `E_NPKG_V3_UNAUTHENTICATED` BEFORE any RX allocation!
    let unauth = NpkgV3Auth::ProofReplayWithOptionalPins {
        expected_spec_id: None,
        expected_exec_text_blake3: None,
        expected_artifact_blake3: None,
    };
    let unauth_err = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::Utf8Validate,
        sym,
        &honest_npkg,
        &unauth,
        &honest_policy,
    )
    .expect_err("unauthenticated package must fail closed before entering registry");
    assert_eq!(unauth_err.code, E_NPKG_V3_UNAUTHENTICATED);
    assert_eq!(port.allocated_bytes(), 0);

    // (d) Requesting a symbol absent from the admitted `.npkg` v3 fails BEFORE sealing RX!
    let missing_sym_err = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::Utf8Validate,
        "nonexistent_stage1_symbol",
        &honest_npkg,
        &honest_auth,
        &honest_policy,
    )
    .expect_err("absent Stage-1 symbol must fail closed before RX sealing");
    assert_eq!(missing_sym_err.code, E_STAGE1_TCB_SYMBOL_NOT_FOUND);
    assert_eq!(port.allocated_bytes(), 0);
    assert_eq!(registry.installed_count(), 0);

    // (e) Hot-swapping an uninstalled role fails closed, and dispatching a revoked region fails
    //     closed with `E_STAGE1_TCB_SEAL_STATE_INVALID` (never falls back to Rust).
    let valid_handle = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::Utf8Validate,
        sym,
        &honest_npkg,
        &honest_auth,
        &honest_policy,
    )
    .expect("honest Utf8Validate admits");
    let hs_uninstalled_err = registry
        .hot_swap_verified(valid_handle)
        .expect_err("hot_swap_verified on uninstalled role must fail closed");
    assert_eq!(
        hs_uninstalled_err.code,
        E_STAGE1_TCB_ROLE_NOT_INSTALLED_FOR_HOTSWAP
    );

    let handle_for_revoke = admit_stage1_tcb_kernel(
        &mut port,
        Stage1TcbRole::Utf8Validate,
        sym,
        &honest_npkg,
        &honest_auth,
        &honest_policy,
    )
    .expect("admit Utf8Validate for revocation check");
    let sealed_region = handle_for_revoke.sealed_region();
    registry
        .install_verified(handle_for_revoke)
        .expect("install Utf8Validate");
    port.revoke_rx_region(sealed_region)
        .expect("externally revoke sealed RX region");

    let mut revoked_args = Stage1CallArgs {
        buf0: &mut buf0,
        buf1: &mut buf1,
        op: 0,
        arg: 0,
    };
    let revoked_dispatch_err = registry
        .execute_admitted_4arg(Stage1TcbRole::Utf8Validate, &port, &mut revoked_args)
        .expect_err("dispatching a revoked RX region must fail closed");
    assert_eq!(revoked_dispatch_err.code, E_STAGE1_TCB_SEAL_STATE_INVALID);
}
