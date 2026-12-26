#![forbid(unsafe_code)]
//! Stage-0 -> Stage-1 Self-Hosted `.npkg` v3 TCB Store Bootloader & Sealed RX Dispatch.
//!
//! Boots formally proved Stage-1 `.nssa` TCB kernels (`lms_ct_root_eq`, `blake3_compress`,
//! `keccak_f1600_perm`, `npkg_v3_header_check`, `nld1_header_check`, `cic_policy_gate`,
//! `lms_envelope_gate`, `nssa_definit_gate`, `utf8_validate`, `elf_pvh_gate`, `wx_seal_gate`,
//! `manifest_pin_gate`, `linked_subsumption_gate`, `option_b_custody_gate`,
//! `resource_bound_gate`, `sandbox_policy_gate`, `wasm_t2_admit_gate`,
//! `receipt_quorum_gate`, `pilot_binding_gate`, `os_roles_gate`, `claim_registry_gate`,
//! `binary_delta_gate`) strictly from
//! `.npkg` v3 packages admitted and RX-sealed through Stage 0's single audited
//! [`crate::npkg_v3::verify_npkg_v3_embed_admitted`] and
//! [`crate::npkg_v3::seal_admitted_npkg_v3_rx`] funnels.
//!
//! Security & TCB Invariants:
//! - `#![no_std]` + `alloc`, `#![forbid(unsafe_code)]`, ZERO `#[allow(...)]`,
//!   ZERO `#[cfg(test)]`, ZERO `..` struct wildcards, ZERO `_ =>` enum wildcards.
//! - [`Stage1DispatchPolicy`] has ONLY `StrictNpkgV3Only` — silent fallback to unverified Rust
//!   is unrepresentable at compile time.
//! - [`Stage1AdmittedKernelHandle`] and [`Stage1HotSwapReceipt`] have strictly private fields,
//!   ZERO `Default`, ZERO `Clone`, ZERO `Copy`, and ZERO `Deserialize`.

use alloc::{borrow::ToOwned, collections::BTreeMap, format, string::String, vec};
use core::fmt;

use noble_pcc_elf_core::tcb_parsers::stage1_boot_core::{
    verify_stage1_dispatch_frame_policy, verify_stage1_hotswap_cutover_policy,
    verify_stage1_kernel_admission_policy,
};
use noble_verify_core::npkg_v3_core::{
    NpkgExecArch, NpkgV3AdmissionPolicy, NpkgV3Auth, E_NPKG_V3_EXEC_ARCH_ABSENT,
    E_NPKG_V3_MEANING_CLOSURE_MISMATCH, E_NPKG_V3_UNAUTHENTICATED,
};
use noble_verify_core::ports::{ExecMemoryPort, SealedExecRegion, WxPageState};
use noble_verify_core::pqc_lms::ct_root_eq;

use crate::npkg_v3::{
    seal_admitted_npkg_v3_rx, verify_npkg_v3_embed_admitted, VerifiedNpkgV3EmbedBinding,
};
use crate::spec_hotswap::RevocableExecMemoryPort;
use crate::EmbedError;

/// Returned when a Stage-1 TCB role is queried or dispatched without prior Stage-0 admission.
pub const E_STAGE1_TCB_KERNEL_NOT_ADMITTED: &str = "E_STAGE1_TCB_KERNEL_NOT_ADMITTED";

/// Returned when `install_verified` is called for a role that already has an active kernel.
pub const E_STAGE1_TCB_ROLE_ALREADY_INSTALLED: &str = "E_STAGE1_TCB_ROLE_ALREADY_INSTALLED";

/// Returned when a hot-swap targets a role that has no active admitted kernel yet.
pub const E_STAGE1_TCB_ROLE_NOT_INSTALLED_FOR_HOTSWAP: &str =
    "E_STAGE1_TCB_ROLE_NOT_INSTALLED_FOR_HOTSWAP";

/// Returned when the requested Stage-1 symbol is absent for the host ISA in the `.npkg` v3.
pub const E_STAGE1_TCB_SYMBOL_NOT_FOUND: &str = "E_STAGE1_TCB_SYMBOL_NOT_FOUND";

/// Returned when multiple host-ISA symbols match the requested Stage-1 symbol name.
pub const E_STAGE1_TCB_SYMBOL_AMBIGUOUS: &str = "E_STAGE1_TCB_SYMBOL_AMBIGUOUS";

/// Returned when the admitted symbol byte range is empty or exceeds the sealed RX region.
pub const E_STAGE1_TCB_SYMBOL_OOB: &str = "E_STAGE1_TCB_SYMBOL_OOB";

/// Returned when the replayed symbol report lacks a non-zero meaning closure digest.
pub const E_STAGE1_TCB_MEANING_CLOSURE_MISSING: &str = "E_STAGE1_TCB_MEANING_CLOSURE_MISSING";

/// Returned when a sealed RX region is not in `WxPageState::RxClean` or its digest diverges.
pub const E_STAGE1_TCB_SEAL_STATE_INVALID: &str = "E_STAGE1_TCB_SEAL_STATE_INVALID";

/// Returned when revoking the replaced RX region fails during an atomic hot-swap.
pub const E_STAGE1_TCB_REVOKE_FAILED: &str = "E_STAGE1_TCB_REVOKE_FAILED";

/// Returned when a Stage-1 TCB kernel violates its read-only `%io` immutability contract.
pub const E_STAGE1_TCB_IO_MUTATED: &str = "E_STAGE1_TCB_IO_MUTATED";

/// Returned when a Stage-1 TCB wire input exceeds the kernel's `@pre` 4096-byte buffer cap.
pub const E_STAGE1_TCB_INPUT_TOO_LARGE: &str = "E_STAGE1_TCB_INPUT_TOO_LARGE";

/// Maximum `%io` wire buffer length accepted by Stage-1 header verification kernels.
pub const STAGE1_WIRE_IO_MAX_BYTES: usize = 4096;

/// Magic header (`"LMSEV2\0\x01"`) for deterministic Stage-1 binary LMS/HSS custody envelopes.
pub const STAGE1_LMS_ENVELOPE_MAGIC: u64 = 0x4C4D_5345_5632_0001;

/// Fixed byte length of a serialized Stage-1 LMS/HSS custody envelope (`%in[0..256)`).
pub const STAGE1_LMS_ENVELOPE_BYTES: usize = 256;

/// Magic header (`"NSSADI\0\x01"`) for deterministic Stage-1 binary `.nssa` definite-assignment frames.
pub const STAGE1_NSSA_DEFINIT_MAGIC: u64 = 0x4E53_5341_4449_0001;

/// Fixed byte length of a serialized Stage-1 `.nssa` definite-assignment summary frame (`%in[0..128)`).
pub const STAGE1_NSSA_DEFINIT_BYTES: usize = 128;

/// Fixed byte length of a serialized Stage-1 W^X seal transition request frame (`%inp[0..128)`).
pub const STAGE1_WX_SEAL_FRAME_BYTES: usize = 128;

/// Canonical W^X state encoding for [`Stage1WxSealInput`].
pub const STAGE1_WX_STATE_UNMAPPED: u32 = 0;
pub const STAGE1_WX_STATE_STAGED_RW: u32 = 1;
pub const STAGE1_WX_STATE_RX_CLEAN: u32 = 2;
pub const STAGE1_WX_STATE_REVOKED: u32 = 3;

/// Canonical W^X protection-flag bitmasks (`R=1`, `W=2`, `X=4`; `W|X` forbidden).
pub const STAGE1_WX_PROT_NONE: u32 = 0;
pub const STAGE1_WX_PROT_RW: u32 = 3;
pub const STAGE1_WX_PROT_RX: u32 = 5;
pub const STAGE1_WX_PROT_WX: u32 = 6;
pub const STAGE1_WX_PROT_RWX: u32 = 7;

/// Maximum permitted W^X region byte length (`16 MiB`).
pub const STAGE1_WX_MAX_REGION_BYTES: u64 = 16 * 1024 * 1024;

/// Fixed byte length of a serialized Stage-1 pinned-spec-manifest v2 entry frame (`%inp[0..256)`).
pub const STAGE1_MANIFEST_PIN_FRAME_BYTES: usize = 256;

/// Canonical schema version for Stage-1 pinned-spec-manifest v2 entries.
pub const STAGE1_MANIFEST_PIN_SCHEMA_V2: u64 = 2;

/// Canonical ISA identifiers for Stage-1 pinned-spec-manifest v2 entries.
pub const STAGE1_MANIFEST_ISA_X86_64: u64 = 1;
pub const STAGE1_MANIFEST_ISA_AARCH64: u64 = 2;
pub const STAGE1_MANIFEST_ISA_RISCV64: u64 = 3;

/// Maximum permitted entry count in a Stage-1 pinned-spec-manifest v2 frame.
pub const STAGE1_MANIFEST_MAX_ENTRIES: u64 = 64;

/// Fixed byte length of a serialized Stage-1 linked-callee subsumption frame (`%inp[0..128)`).
pub const STAGE1_LINKED_SUBSUMPTION_FRAME_BYTES: usize = 128;

/// Hard maximum linked-callee call depth enforced by `tcb_linked_subsumption_gate`.
pub const STAGE1_LINKED_SUBSUMPTION_MAX_CALL_DEPTH: u32 = 16;

/// Fixed byte length of a serialized Stage-1 Option B triple-kernel custody frame (`%inp[0..256)`).
pub const STAGE1_OPTION_B_CUSTODY_FRAME_BYTES: usize = 256;

/// Strict 8 MiB `nanoda_bin` stack bound required by `tcb_option_b_custody_gate`.
pub const STAGE1_OPTION_B_NANODA_STACK_BYTES: u64 = 8_388_608;

/// Maximum permitted `con-ron` jobs count (`1..=8`) enforced by `tcb_option_b_custody_gate`.
pub const STAGE1_OPTION_B_MAX_CON_RON_JOBS: u64 = 8;

/// Canonical `statement_authority_tag` encodings (`ConsumerOwned` ONLY is admitted).
pub const STAGE1_OPTION_B_STMT_AUTHORITY_LEGACY_CALLER_SUPPLIED: u64 = 0;
pub const STAGE1_OPTION_B_STMT_AUTHORITY_CONSUMER_OWNED: u64 = 1;

/// Canonical `verification_depth_tag` encoding (`SpecVerified` ONLY is admitted).
pub const STAGE1_OPTION_B_DEPTH_SPEC_VERIFIED: u64 = 2;

/// Fixed byte length of a serialized Stage-1 resource-bound frame (`%inp[0..128)`).
pub const STAGE1_RESOURCE_BOUND_FRAME_BYTES: usize = 128;

/// Hard maximum deterministic step budget enforced by `tcb_resource_bound_gate`.
pub const STAGE1_RESOURCE_MAX_STEP_BUDGET: u64 = 16_777_216;

/// Hard maximum static stack bound (`64 KiB`) enforced by `tcb_resource_bound_gate`.
pub const STAGE1_RESOURCE_MAX_STACK_BYTES: u32 = 65_536;

/// Hard maximum callee composition depth (`16`) enforced by `tcb_resource_bound_gate`.
pub const STAGE1_RESOURCE_MAX_CALL_DEPTH: u32 = 16;

/// Hard maximum kernel code size (`256 KiB`) enforced by `tcb_resource_bound_gate`.
pub const STAGE1_RESOURCE_MAX_CODE_BYTES: u32 = 262_144;

/// Fixed byte length of a serialized Stage-1 Option B sandbox policy frame (`%inp[0..256)`).
pub const STAGE1_SANDBOX_POLICY_FRAME_BYTES: usize = 256;

/// Isolation flag bitmasks for [`Stage1SandboxPolicyInput::isolation_flags`].
pub const STAGE1_SANDBOX_ISO_NETWORK_DISABLED: u32 = 0x01;
pub const STAGE1_SANDBOX_ISO_USERNS_DISABLED: u32 = 0x02;
pub const STAGE1_SANDBOX_ISO_CAPS_DROPPED: u32 = 0x04;
pub const STAGE1_SANDBOX_ISO_ENV_CLEARED: u32 = 0x08;
pub const STAGE1_SANDBOX_ISO_SECCOMP_ACTIVE: u32 = 0x10;
pub const STAGE1_SANDBOX_ISO_HAS_STAGED_BASE: u32 = 0x20;
pub const STAGE1_SANDBOX_ISO_LEAN_PATH_ORDERED: u32 = 0x40;
pub const STAGE1_SANDBOX_ISO_VALID_MASK: u32 = 0x7F;
pub const STAGE1_SANDBOX_ISO_REQUIRED_BASE_MASK: u32 = 0x5F;

/// `bwrap` bind-mount bitmasks for [`Stage1SandboxPolicyInput`].
pub const STAGE1_SANDBOX_MOUNT_NIX_STORE: u32 = 0x01;
pub const STAGE1_SANDBOX_MOUNT_BASE: u32 = 0x02;
pub const STAGE1_SANDBOX_MOUNT_IN: u32 = 0x04;
pub const STAGE1_SANDBOX_MOUNT_WORK: u32 = 0x08;
pub const STAGE1_SANDBOX_MOUNT_OUT: u32 = 0x10;
pub const STAGE1_SANDBOX_MOUNT_TMP: u32 = 0x20;
pub const STAGE1_SANDBOX_MOUNT_PROTECTED_RO_MASK: u32 = 0x07;
pub const STAGE1_SANDBOX_MOUNT_VALID_MASK: u32 = 0x3F;

/// Strict Option B staging permission modes enforced by `tcb_sandbox_policy_gate`.
pub const STAGE1_SANDBOX_STAGE_DIR_MODE: u32 = 0o500;
pub const STAGE1_SANDBOX_STAGE_FILE_MODE: u32 = 0o400;

/// Hard upper ceilings for Option B OS sandbox quotas enforced by `tcb_sandbox_policy_gate`.
pub const STAGE1_SANDBOX_MAX_SECCOMP_BPF_BYTES: u32 = 65_536;
pub const STAGE1_SANDBOX_MAX_CPU_SECONDS: u64 = 3_600;
pub const STAGE1_SANDBOX_MAX_RAM_BYTES: u64 = 68_719_476_736;
pub const STAGE1_SANDBOX_MAX_TMPFS_BYTES: u64 = 4_294_967_296;
pub const STAGE1_SANDBOX_MAX_WALL_TIMEOUT_MS: u64 = 3_600_000;
pub const STAGE1_SANDBOX_MAX_EXPORT_BYTES: u64 = 536_870_912;
pub const STAGE1_SANDBOX_MAX_NPROC: u64 = 65_536;

/// Fixed byte length of a serialized Stage-1 WASM T2 admission frame (`%inp[0..256)`).
pub const STAGE1_WASM_T2_ADMIT_FRAME_BYTES: usize = 256;

/// Canonical WebAssembly 1.0 binary header constants (`\0asm\x01\0\0\0`) & size bounds.
pub const STAGE1_WASM_T2_MAGIC_LE: u32 = 0x6D73_6100;
pub const STAGE1_WASM_T2_VERSION_LE: u32 = 0x0000_0001;
pub const STAGE1_WASM_T2_MIN_MODULE_BYTES: u64 = 8;
pub const STAGE1_WASM_T2_MAX_MODULE_BYTES: u64 = 16 * 1024 * 1024;
pub const STAGE1_WASM_T2_MAX_EXPORT_NAME_LEN: u64 = 128;

/// Canonical `T2_PORTABLE_BYTECODE` execution tier tags (`VerifiedInterp` / `HostJit`).
pub const STAGE1_WASM_T2_TIER_VERIFIED_INTERP: u32 = 1;
pub const STAGE1_WASM_T2_TIER_HOST_JIT: u32 = 2;

/// Canonical `ResidualAssumption` bitmasks matching Verus `wasm_t2_admit_core`.
pub const STAGE1_WASM_T2_RESIDUAL_CPU_SILICON: u32 = 0x01;
pub const STAGE1_WASM_T2_RESIDUAL_VERIFIER_BINS: u32 = 0x02;
pub const STAGE1_WASM_T2_RESIDUAL_HOST_JIT: u32 = 0x04;
pub const STAGE1_WASM_T2_RESIDUAL_MICROARCH: u32 = 0x08;
pub const STAGE1_WASM_T2_RESIDUAL_VERIFIED_INTERP: u32 = 0x10;
pub const STAGE1_WASM_T2_RESIDUAL_VALID_MASK: u32 = 0x1F;
pub const STAGE1_WASM_T2_REQUIRED_MASK_VERIFIED_INTERP: u32 = 0x03;
pub const STAGE1_WASM_T2_REQUIRED_MASK_HOST_JIT: u32 = 0x07;

/// Canonical WASM import allowlist policy tags (`DenyAll` / `EnvMemoryOnly`).
pub const STAGE1_WASM_T2_IMPORT_POLICY_DENY_ALL: u32 = 0;
pub const STAGE1_WASM_T2_IMPORT_POLICY_ENV_MEM_ONLY: u32 = 1;

/// Fixed byte length of a serialized Stage-1 Option B `ReleaseReceipt` quorum frame (`%inp[0..384)`).
pub const STAGE1_RECEIPT_QUORUM_FRAME_BYTES: usize = 384;

/// Monotonic `VerificationDepth` ladder ranks enforced by `tcb_receipt_quorum_gate`.
pub const STAGE1_RECEIPT_DEPTH_STATEMENT_CHECKED: u32 = 1;
pub const STAGE1_RECEIPT_DEPTH_COMPILATION_VERIFIED: u32 = 2;
pub const STAGE1_RECEIPT_DEPTH_SPEC_VERIFIED: u32 = 3;

/// Triple-kernel quorum + pin + statement-authority bitmasks for `tcb_receipt_quorum_gate`.
pub const STAGE1_RECEIPT_QUORUM_LEAN435_BIT: u32 = 0x01;
pub const STAGE1_RECEIPT_QUORUM_NANODA_BIT: u32 = 0x02;
pub const STAGE1_RECEIPT_QUORUM_CON_RON_BIT: u32 = 0x04;
pub const STAGE1_RECEIPT_QUORUM_PARANOID_BIT: u32 = 0x08;
pub const STAGE1_RECEIPT_QUORUM_TOOL_PINS_BIT: u32 = 0x10;
pub const STAGE1_RECEIPT_QUORUM_CONSUMER_AUTH_BIT: u32 = 0x20;
pub const STAGE1_RECEIPT_QUORUM_REQUIRED_MASK: u32 = 0x3F;

/// Permitted Lean 4.35 axiom bitmask (`propext | Classical.choice | Quot.sound`).
pub const STAGE1_RECEIPT_PERMITTED_AXIOM_MASK: u32 = 0x07;

/// Vermilion boundary solver provenance & Z3 usage tags matching `pcc_receipt_ledger_core`.
pub const STAGE1_RECEIPT_Z3_NULL: u32 = 0;
pub const STAGE1_RECEIPT_Z3_TRUE: u32 = 1;
pub const STAGE1_RECEIPT_Z3_FALSE: u32 = 2;
pub const STAGE1_RECEIPT_PROV_MEASURED_SMT: u32 = 1;
pub const STAGE1_RECEIPT_PROV_MEASURED_NO_SMT: u32 = 2;
pub const STAGE1_RECEIPT_PROV_UNKNOWN: u32 = 3;

/// Fixed byte length of a serialized Stage-1 4-layer pilot binding frame (`%inp[0..320)`).
pub const STAGE1_PILOT_BINDING_FRAME_BYTES: usize = 320;

/// Canonical schema version for Stage-1 4-layer pilot binding frames.
pub const STAGE1_PILOT_BINDING_SCHEMA_V1: u32 = 1;

/// Canonical pilot profile tags for `tcb_pilot_binding_gate`.
pub const STAGE1_PILOT_PROFILE_STATIC_PVH: u32 = 1;
pub const STAGE1_PILOT_PROFILE_DYNAMIC_SO: u32 = 2;
pub const STAGE1_PILOT_PROFILE_PORTABLE_WASM_T2: u32 = 3;
pub const STAGE1_PILOT_PROFILE_RTL_HARDWARE: u32 = 4;

/// Canonical host/package ISA wire-IDs for `tcb_pilot_binding_gate`.
pub const STAGE1_PILOT_ISA_X86_64: u32 = 1;
pub const STAGE1_PILOT_ISA_AARCH64: u32 = 2;
pub const STAGE1_PILOT_ISA_RISCV64: u32 = 3;
pub const STAGE1_PILOT_ISA_WASM32: u32 = 4;

/// Canonical honest verification tier tags for `tcb_pilot_binding_gate`.
pub const STAGE1_PILOT_TIER_T1_NATIVE_BYTES: u32 = 1;
pub const STAGE1_PILOT_TIER_T1_RTL_HARDWARE: u32 = 2;
pub const STAGE1_PILOT_TIER_T2_PORTABLE_BYTECODE: u32 = 3;

/// Canonical `ResidualAssumption` bitmasks for `tcb_pilot_binding_gate`.
pub const STAGE1_PILOT_RESIDUAL_CPU_SILICON: u32 = 0x01;
pub const STAGE1_PILOT_RESIDUAL_VERIFIER_BINS: u32 = 0x02;
pub const STAGE1_PILOT_RESIDUAL_HOST_WASM_JIT: u32 = 0x04;
pub const STAGE1_PILOT_RESIDUAL_HARDWARE_SYNTH_RTL: u32 = 0x08;
pub const STAGE1_PILOT_RESIDUAL_MICROARCH_OOO: u32 = 0x10;
pub const STAGE1_PILOT_RESIDUAL_COLD_FFI_GLUE: u32 = 0x20;
pub const STAGE1_PILOT_RESIDUAL_VALID_MASK: u32 = 0x3F;
pub const STAGE1_PILOT_REQUIRED_RESIDUAL_T1_NATIVE: u32 = 0x03;
pub const STAGE1_PILOT_REQUIRED_RESIDUAL_T1_RTL: u32 = 0x0B;
pub const STAGE1_PILOT_REQUIRED_RESIDUAL_T2_WASM: u32 = 0x07;

/// Hard upper ceilings for pilot image geometry enforced by `tcb_pilot_binding_gate`.
pub const STAGE1_PILOT_MAX_FRAGMENTS: u64 = 4_096;
pub const STAGE1_PILOT_MAX_EXTENT_BYTES: u64 = 16 * 1024 * 1024;

/// Fixed byte length of a serialized Stage-1 `os_roles` / v2 `SwImportId` frame (`%inp[0..256)`).
pub const STAGE1_OS_ROLES_FRAME_BYTES: usize = 256;

/// Canonical `SwImportId` v2 role schema tag enforced by `tcb_os_roles_gate`.
pub const STAGE1_OS_ROLES_SCHEMA_V2: u32 = 2;

/// Canonical volatile/DMA typestate bitmasks for `tcb_os_roles_gate`.
pub const STAGE1_OS_ROLES_DMA_VOLATILE_BIT: u32 = 0x01;
pub const STAGE1_OS_ROLES_DMA_COPY_OUT_VALIDATED_BIT: u32 = 0x02;
pub const STAGE1_OS_ROLES_DMA_DOUBLE_FETCH_BIT: u32 = 0x04;
pub const STAGE1_OS_ROLES_DMA_VALID_MASK: u32 = 0x07;

/// Canonical linear permit authority bitmasks for `tcb_os_roles_gate`.
pub const STAGE1_OS_ROLES_PERMIT_CONSUMES_BIT: u32 = 0x01;
pub const STAGE1_OS_ROLES_PERMIT_AUTHORITY_BOUND_BIT: u32 = 0x02;
pub const STAGE1_OS_ROLES_PERMIT_REUSED_FORGED_BIT: u32 = 0x04;
pub const STAGE1_OS_ROLES_PERMIT_VALID_MASK: u32 = 0x07;

/// Hard upper bounds enforced by `tcb_os_roles_gate`.
pub const STAGE1_OS_ROLES_MAX_ARITY: u32 = 4;
pub const STAGE1_OS_ROLES_MAX_FRAME_BYTES: u32 = 65_536;
pub const STAGE1_OS_ROLES_MAX_CALLEE_COUNT: u32 = 32;
pub const STAGE1_OS_ROLES_MAX_CALL_DEPTH: u32 = 16;

/// Fixed byte length of a serialized Stage-1 claim-registry frame (`%inp[0..256)`).
pub const STAGE1_CLAIM_REGISTRY_FRAME_BYTES: usize = 256;

/// Canonical `noble-claim-record/v2` schema version enforced by `tcb_claim_registry_gate`.
pub const STAGE1_CLAIM_REGISTRY_SCHEMA_V2: u32 = 2;

/// Canonical closed `ClaimKind` tags (`1..=5`) enforced by `tcb_claim_registry_gate`.
pub const STAGE1_CLAIM_KIND_MODEL_THEOREM: u32 = 1;
pub const STAGE1_CLAIM_KIND_SOURCE_PROPERTY: u32 = 2;
pub const STAGE1_CLAIM_KIND_BYTE_REFINEMENT: u32 = 3;
pub const STAGE1_CLAIM_KIND_IMAGE_COMPOSITION: u32 = 4;
pub const STAGE1_CLAIM_KIND_OBSERVED_RUN: u32 = 5;

/// Canonical claim provenance ladder ranks (`1..=3`) enforced by `tcb_claim_registry_gate`.
pub const STAGE1_CLAIM_PROV_OBSERVED_ONLY: u32 = 1;
pub const STAGE1_CLAIM_PROV_ASSUMED: u32 = 2;
pub const STAGE1_CLAIM_PROV_MECHANICALLY_CHECKED: u32 = 3;

/// Canonical DAG acyclicity violation bitmasks for `tcb_claim_registry_gate` (`0` = acyclic).
pub const STAGE1_CLAIM_DAG_SELF_DEP_BIT: u32 = 0x01;
pub const STAGE1_CLAIM_DAG_CYCLE_BIT: u32 = 0x02;
pub const STAGE1_CLAIM_DAG_MISSING_DEP_BIT: u32 = 0x04;

/// Canonical Vermilion zero-SMT discharge boundary bitmasks for `tcb_claim_registry_gate`.
pub const STAGE1_CLAIM_VERMILION_ZERO_SMT_BIT: u32 = 0x01;
pub const STAGE1_CLAIM_VERMILION_Z3_INVOKED_BIT: u32 = 0x02;
pub const STAGE1_CLAIM_VERMILION_ALL_VERIFIED_BIT: u32 = 0x04;
pub const STAGE1_CLAIM_VERMILION_VALID_MASK: u32 = 0x07;

/// Hard upper bounds enforced by `tcb_claim_registry_gate`.
pub const STAGE1_CLAIM_MAX_VERSION: u32 = 65_535;
pub const STAGE1_CLAIM_MAX_DEPS: u32 = 64;
pub const STAGE1_CLAIM_MAX_NODES: u32 = 4_096;
pub const STAGE1_CLAIM_MAX_DAG_DEPTH: u32 = 64;
pub const STAGE1_CLAIM_MAX_OBLIGATIONS: u64 = 1_000_000;

/// Fixed byte length of a serialized Stage-1 `NLD1` binary-delta frame (`%inp[0..256)`).
pub const STAGE1_BINARY_DELTA_FRAME_BYTES: usize = 256;

/// Canonical `NLD1` binary-delta wire magic (`"NLD1"` LE) & version constants.
pub const STAGE1_BINARY_DELTA_MAGIC_LE: u32 = 0x3144_4C4E;
pub const STAGE1_BINARY_DELTA_VERSION_V1: u32 = 1;
pub const STAGE1_BINARY_DELTA_HEADER_BYTES: u64 = 96;
pub const STAGE1_BINARY_DELTA_MAX_WIRE_BYTES: u64 = 16 * 1024 * 1024;
pub const STAGE1_BINARY_DELTA_MAX_ULEB_WIDTH: u32 = 5;
pub const STAGE1_BINARY_DELTA_MIN_ULEB_HDR_BYTES: u64 = 5;
pub const STAGE1_BINARY_DELTA_MAX_ULEB_HDR_BYTES: u64 = 25;
pub const STAGE1_BINARY_DELTA_MAX_STRINGS: u32 = 250_000;
pub const STAGE1_BINARY_DELTA_MAX_NAMES: u32 = 250_000;
pub const STAGE1_BINARY_DELTA_MAX_LEVELS: u32 = 250_000;
pub const STAGE1_BINARY_DELTA_MAX_EXPRS: u32 = 500_000;
pub const STAGE1_BINARY_DELTA_MAX_DECLS: u32 = 50_000;
pub const STAGE1_BINARY_DELTA_MAX_RECURSION_DEPTH: u32 = 2_048;

/// Closed set of Stage-1 self-hosted TCB kernel roles dispatched from `.npkg` v3 packages.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Stage1TcbRole {
    LmsCtRootEq,
    Blake3Compress,
    KeccakF1600Perm,
    NpkgV3HeaderCheck,
    Nld1HeaderCheck,
    CicPolicyGate,
    LmsEnvelopeGate,
    NssaDefInitGate,
    Utf8Validate,
    ElfPvhGate,
    WxSealGate,
    ManifestPinGate,
    LinkedSubsumptionGate,
    OptionBCustodyGate,
    ResourceBoundGate,
    SandboxPolicyGate,
    WasmT2AdmitGate,
    ReceiptQuorumGate,
    PilotBindingGate,
    OsRolesGate,
    ClaimRegistryGate,
    BinaryDeltaGate,
}

impl Stage1TcbRole {
    /// Exhaustive list of all Stage-1 TCB kernel roles.
    pub const ALL: [Self; 22] = [
        Self::LmsCtRootEq,
        Self::Blake3Compress,
        Self::KeccakF1600Perm,
        Self::NpkgV3HeaderCheck,
        Self::Nld1HeaderCheck,
        Self::CicPolicyGate,
        Self::LmsEnvelopeGate,
        Self::NssaDefInitGate,
        Self::Utf8Validate,
        Self::ElfPvhGate,
        Self::WxSealGate,
        Self::ManifestPinGate,
        Self::LinkedSubsumptionGate,
        Self::OptionBCustodyGate,
        Self::ResourceBoundGate,
        Self::SandboxPolicyGate,
        Self::WasmT2AdmitGate,
        Self::ReceiptQuorumGate,
        Self::PilotBindingGate,
        Self::OsRolesGate,
        Self::ClaimRegistryGate,
        Self::BinaryDeltaGate,
    ];

    /// Canonical Verus `stage1_boot_core` role id in `1..=5`.
    pub const fn verus_role_id(self) -> u8 {
        match self {
            Self::NpkgV3HeaderCheck
            | Self::LmsCtRootEq
            | Self::Blake3Compress
            | Self::KeccakF1600Perm
            | Self::Utf8Validate
            | Self::ElfPvhGate
            | Self::WxSealGate
            | Self::ManifestPinGate
            | Self::LinkedSubsumptionGate
            | Self::OptionBCustodyGate
            | Self::ResourceBoundGate
            | Self::SandboxPolicyGate
            | Self::WasmT2AdmitGate
            | Self::ReceiptQuorumGate
            | Self::PilotBindingGate
            | Self::OsRolesGate
            | Self::ClaimRegistryGate
            | Self::BinaryDeltaGate => 1,
            Self::Nld1HeaderCheck => 2,
            Self::CicPolicyGate => 3,
            Self::LmsEnvelopeGate => 4,
            Self::NssaDefInitGate => 5,
        }
    }

    /// Canonical machine-readable identifier for this Stage-1 TCB role.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::LmsCtRootEq => "lms_ct_root_eq",
            Self::Blake3Compress => "blake3_compress",
            Self::KeccakF1600Perm => "keccak_f1600_perm",
            Self::NpkgV3HeaderCheck => "npkg_v3_header_check",
            Self::Nld1HeaderCheck => "nld1_header_check",
            Self::CicPolicyGate => "cic_policy_gate",
            Self::LmsEnvelopeGate => "lms_envelope_gate",
            Self::NssaDefInitGate => "nssa_definit_gate",
            Self::Utf8Validate => "utf8_validate",
            Self::ElfPvhGate => "elf_pvh_gate",
            Self::WxSealGate => "wx_seal_gate",
            Self::ManifestPinGate => "manifest_pin_gate",
            Self::LinkedSubsumptionGate => "linked_subsumption_gate",
            Self::OptionBCustodyGate => "option_b_custody_gate",
            Self::ResourceBoundGate => "resource_bound_gate",
            Self::SandboxPolicyGate => "sandbox_policy_gate",
            Self::WasmT2AdmitGate => "wasm_t2_admit_gate",
            Self::ReceiptQuorumGate => "receipt_quorum_gate",
            Self::PilotBindingGate => "pilot_binding_gate",
            Self::OsRolesGate => "os_roles_gate",
            Self::ClaimRegistryGate => "claim_registry_gate",
            Self::BinaryDeltaGate => "binary_delta_gate",
        }
    }

    /// Canonical default `.nssa` symbol export name for this Stage-1 TCB role.
    pub const fn default_symbol_name(self) -> &'static str {
        match self {
            Self::LmsCtRootEq => "lms_ct_root_eq_exec",
            Self::Blake3Compress => "blake3_compress_exec",
            Self::KeccakF1600Perm => "keccak_f1600_perm_exec",
            Self::NpkgV3HeaderCheck => "npkg_v3_header_check_exec",
            Self::Nld1HeaderCheck => "nld1_header_check_exec",
            Self::CicPolicyGate => "cic_policy_gate_exec",
            Self::LmsEnvelopeGate => "lms_envelope_gate_exec",
            Self::NssaDefInitGate => "nssa_definit_gate_exec",
            Self::Utf8Validate => "utf8_validate_exec",
            Self::ElfPvhGate => "elf_pvh_gate_exec",
            Self::WxSealGate => "wx_seal_gate_exec",
            Self::ManifestPinGate => "manifest_pin_gate_exec",
            Self::LinkedSubsumptionGate => "linked_subsumption_gate_exec",
            Self::OptionBCustodyGate => "option_b_custody_gate_exec",
            Self::ResourceBoundGate => "resource_bound_gate_exec",
            Self::SandboxPolicyGate => "sandbox_policy_gate_exec",
            Self::WasmT2AdmitGate => "wasm_t2_admit_gate_exec",
            Self::ReceiptQuorumGate => "receipt_quorum_gate_exec",
            Self::PilotBindingGate => "pilot_binding_gate_exec",
            Self::OsRolesGate => "os_roles_gate_exec",
            Self::ClaimRegistryGate => "claim_registry_gate_exec",
            Self::BinaryDeltaGate => "binary_delta_gate_exec",
        }
    }
}

/// Typed binary custody envelope input for [`encode_stage1_lms_envelope`] and
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_lms_envelope_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1LmsEnvelopeInput {
    pub magic: u64,
    pub op_flags: u64,
    pub tree_height: u64,
    pub leaf_index_q: u64,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub expected_artifact_blake3: [u8; 32],
}

/// Encodes a [`Stage1LmsEnvelopeInput`] into the deterministic 256-byte binary layout expected
/// by `kernels/verify/tcb_lms_envelope_gate.nssa` (ZERO `..` wildcards).
pub fn encode_stage1_lms_envelope(
    input: &Stage1LmsEnvelopeInput,
) -> [u8; STAGE1_LMS_ENVELOPE_BYTES] {
    let Stage1LmsEnvelopeInput {
        magic,
        op_flags,
        tree_height,
        leaf_index_q,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
        expected_artifact_blake3,
    } = *input;
    let mut out = [0u8; STAGE1_LMS_ENVELOPE_BYTES];
    out[0..8].copy_from_slice(&magic.to_le_bytes());
    out[8..16].copy_from_slice(&op_flags.to_le_bytes());
    out[16..24].copy_from_slice(&tree_height.to_le_bytes());
    out[24..32].copy_from_slice(&leaf_index_q.to_le_bytes());
    out[32..64].copy_from_slice(&spec_id);
    out[64..96].copy_from_slice(&contract_id);
    out[96..128].copy_from_slice(&abi_id);
    out[128..160].copy_from_slice(&artifact_blake3);
    out[160..192].copy_from_slice(&expected_artifact_blake3);
    out
}

/// Typed binary `.nssa` ABI + definite-assignment + branch-join summary frame input for
/// [`encode_stage1_nssa_definit`] and
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_nssa_definit_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1NssaDefInitInput {
    pub magic: u64,
    pub buf_param_count: u64,
    pub scalar_param_count: u64,
    pub buffers_first_flag: u64,
    pub defined_before_mask: u64,
    pub then_defined_mask: u64,
    pub else_defined_mask: u64,
    pub claimed_join_mask: u64,
    pub read_mask: u64,
    pub max_nesting_depth: u64,
    pub stmt_after_ret_flag: u64,
}

/// Encodes a [`Stage1NssaDefInitInput`] into the deterministic 128-byte binary layout expected
/// by `kernels/verify/tcb_nssa_definit_gate.nssa` (ZERO `..` wildcards).
pub fn encode_stage1_nssa_definit(
    input: &Stage1NssaDefInitInput,
) -> [u8; STAGE1_NSSA_DEFINIT_BYTES] {
    let Stage1NssaDefInitInput {
        magic,
        buf_param_count,
        scalar_param_count,
        buffers_first_flag,
        defined_before_mask,
        then_defined_mask,
        else_defined_mask,
        claimed_join_mask,
        read_mask,
        max_nesting_depth,
        stmt_after_ret_flag,
    } = *input;
    let mut out = [0u8; STAGE1_NSSA_DEFINIT_BYTES];
    out[0..8].copy_from_slice(&magic.to_le_bytes());
    out[8..16].copy_from_slice(&buf_param_count.to_le_bytes());
    out[16..24].copy_from_slice(&scalar_param_count.to_le_bytes());
    out[24..32].copy_from_slice(&buffers_first_flag.to_le_bytes());
    out[32..40].copy_from_slice(&defined_before_mask.to_le_bytes());
    out[40..48].copy_from_slice(&then_defined_mask.to_le_bytes());
    out[48..56].copy_from_slice(&else_defined_mask.to_le_bytes());
    out[56..64].copy_from_slice(&claimed_join_mask.to_le_bytes());
    out[64..72].copy_from_slice(&read_mask.to_le_bytes());
    out[72..80].copy_from_slice(&max_nesting_depth.to_le_bytes());
    out[80..88].copy_from_slice(&stmt_after_ret_flag.to_le_bytes());
    out
}

/// Structured static-PVH ELF64 verdict decoded from `%out[0..24)` of the Stage-1
/// `tcb_elf_pvh_gate` `.nssa` kernel via
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_elf_pvh_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1ElfPvhSummary {
    pub status: i64,
    pub pt_load_count: u64,
    pub rx_load_count: u64,
    pub entry_vaddr: u64,
}

impl Stage1ElfPvhSummary {
    pub const fn is_valid(&self) -> bool {
        self.status == 0
    }
}

/// Typed binary W^X seal transition & symbol-bounds request input for [`encode_stage1_wx_seal`]
/// and [`Stage1SelfHostedTcbRegistry::dispatch_stage1_wx_seal_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1WxSealInput {
    pub cur_state: u32,
    pub next_state: u32,
    pub has_seal_permit: u32,
    pub has_tlb_flush_witness: u32,
    pub has_icache_flush_witness: u32,
    pub prot_flags: u32,
    pub page_addr: u64,
    pub region_len: u64,
    pub sym_off: u64,
    pub sym_len: u64,
    pub expected_rx_digest: [u8; 32],
    pub actual_rx_digest: [u8; 32],
}

/// Encodes a [`Stage1WxSealInput`] into the deterministic 128-byte binary layout expected by
/// `kernels/verify/tcb_wx_seal_gate.nssa` (ZERO `..` wildcards).
pub fn encode_stage1_wx_seal(input: &Stage1WxSealInput) -> [u8; STAGE1_WX_SEAL_FRAME_BYTES] {
    let Stage1WxSealInput {
        cur_state,
        next_state,
        has_seal_permit,
        has_tlb_flush_witness,
        has_icache_flush_witness,
        prot_flags,
        page_addr,
        region_len,
        sym_off,
        sym_len,
        expected_rx_digest,
        actual_rx_digest,
    } = *input;
    let mut out = [0u8; STAGE1_WX_SEAL_FRAME_BYTES];
    out[0..4].copy_from_slice(&cur_state.to_le_bytes());
    out[4..8].copy_from_slice(&next_state.to_le_bytes());
    out[8..12].copy_from_slice(&has_seal_permit.to_le_bytes());
    out[12..16].copy_from_slice(&has_tlb_flush_witness.to_le_bytes());
    out[16..20].copy_from_slice(&has_icache_flush_witness.to_le_bytes());
    out[20..24].copy_from_slice(&prot_flags.to_le_bytes());
    out[24..32].copy_from_slice(&page_addr.to_le_bytes());
    out[32..40].copy_from_slice(&region_len.to_le_bytes());
    out[40..48].copy_from_slice(&sym_off.to_le_bytes());
    out[48..56].copy_from_slice(&sym_len.to_le_bytes());
    out[64..96].copy_from_slice(&expected_rx_digest);
    out[96..128].copy_from_slice(&actual_rx_digest);
    out
}

/// Structured W^X seal transition & symbol-bounds verdict decoded from `%out[0..24)` of the
/// Stage-1 `tcb_wx_seal_gate` `.nssa` kernel via
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_wx_seal_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1WxSealSummary {
    pub status: i64,
    pub next_state: u64,
    pub region_pages: u64,
    pub sym_end: u64,
}

impl Stage1WxSealSummary {
    pub const fn is_valid(&self) -> bool {
        self.status == 0
    }
}

/// Typed binary pinned-spec-manifest v2 entry input for [`encode_stage1_manifest_pin`] and
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_manifest_pin_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1ManifestPinInput {
    pub schema_version: u64,
    pub host_isa_id: u64,
    pub pkg_isa_id: u64,
    pub entry_count: u64,
    pub require_strict_order: u64,
    pub prev_key_hash: [u8; 32],
    pub cur_key_hash: [u8; 32],
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
}

/// Encodes a [`Stage1ManifestPinInput`] into the deterministic 256-byte binary layout expected
/// by `kernels/verify/tcb_manifest_pin_gate.nssa` (ZERO `..` wildcards).
pub fn encode_stage1_manifest_pin(
    input: &Stage1ManifestPinInput,
) -> [u8; STAGE1_MANIFEST_PIN_FRAME_BYTES] {
    let Stage1ManifestPinInput {
        schema_version,
        host_isa_id,
        pkg_isa_id,
        entry_count,
        require_strict_order,
        prev_key_hash,
        cur_key_hash,
        spec_id,
        contract_id,
        abi_id,
        artifact_blake3,
    } = *input;
    let mut out = [0u8; STAGE1_MANIFEST_PIN_FRAME_BYTES];
    out[0..8].copy_from_slice(&schema_version.to_le_bytes());
    out[8..16].copy_from_slice(&host_isa_id.to_le_bytes());
    out[16..24].copy_from_slice(&pkg_isa_id.to_le_bytes());
    out[24..32].copy_from_slice(&entry_count.to_le_bytes());
    out[32..40].copy_from_slice(&require_strict_order.to_le_bytes());
    out[64..96].copy_from_slice(&prev_key_hash);
    out[96..128].copy_from_slice(&cur_key_hash);
    out[128..160].copy_from_slice(&spec_id);
    out[160..192].copy_from_slice(&contract_id);
    out[192..224].copy_from_slice(&abi_id);
    out[224..256].copy_from_slice(&artifact_blake3);
    out
}

/// Structured pinned-spec-manifest v2 verdict decoded from `%out[0..24)` of the Stage-1
/// `tcb_manifest_pin_gate` `.nssa` kernel via
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_manifest_pin_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1ManifestPinSummary {
    pub status: i64,
    pub entry_count: u64,
    pub host_isa_id: u64,
    pub verified_flag: u64,
}

impl Stage1ManifestPinSummary {
    pub const fn is_valid(&self) -> bool {
        self.status == 0
    }
}

/// Typed binary linked-callee composition & hot-swap subsumption input for
/// [`encode_stage1_linked_subsumption`] and
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_linked_subsumption_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1LinkedSubsumptionInput {
    pub old_gen: u64,
    pub new_gen: u64,
    pub old_stack_bytes: u32,
    pub new_stack_bytes: u32,
    pub call_depth: u32,
    pub max_call_depth: u32,
    pub old_ct_tier: u32,
    pub new_ct_tier: u32,
    pub isa_req_mask: u32,
    pub isa_host_mask: u32,
    pub callee_window_off: u64,
    pub callee_window_len: u32,
    pub region_len: u32,
    pub old_spec_id: [u8; 32],
    pub new_spec_id: [u8; 32],
}

/// Encodes a [`Stage1LinkedSubsumptionInput`] into the deterministic 128-byte binary layout
/// expected by `kernels/verify/tcb_linked_subsumption_gate.nssa` (ZERO `..` wildcards).
pub fn encode_stage1_linked_subsumption(
    input: &Stage1LinkedSubsumptionInput,
) -> [u8; STAGE1_LINKED_SUBSUMPTION_FRAME_BYTES] {
    let Stage1LinkedSubsumptionInput {
        old_gen,
        new_gen,
        old_stack_bytes,
        new_stack_bytes,
        call_depth,
        max_call_depth,
        old_ct_tier,
        new_ct_tier,
        isa_req_mask,
        isa_host_mask,
        callee_window_off,
        callee_window_len,
        region_len,
        old_spec_id,
        new_spec_id,
    } = *input;
    let mut out = [0u8; STAGE1_LINKED_SUBSUMPTION_FRAME_BYTES];
    out[0..8].copy_from_slice(&old_gen.to_le_bytes());
    out[8..16].copy_from_slice(&new_gen.to_le_bytes());
    out[16..20].copy_from_slice(&old_stack_bytes.to_le_bytes());
    out[20..24].copy_from_slice(&new_stack_bytes.to_le_bytes());
    out[24..28].copy_from_slice(&call_depth.to_le_bytes());
    out[28..32].copy_from_slice(&max_call_depth.to_le_bytes());
    out[32..36].copy_from_slice(&old_ct_tier.to_le_bytes());
    out[36..40].copy_from_slice(&new_ct_tier.to_le_bytes());
    out[40..44].copy_from_slice(&isa_req_mask.to_le_bytes());
    out[44..48].copy_from_slice(&isa_host_mask.to_le_bytes());
    out[48..56].copy_from_slice(&callee_window_off.to_le_bytes());
    out[56..60].copy_from_slice(&callee_window_len.to_le_bytes());
    out[60..64].copy_from_slice(&region_len.to_le_bytes());
    out[64..96].copy_from_slice(&old_spec_id);
    out[96..128].copy_from_slice(&new_spec_id);
    out
}

/// Structured linked-callee composition & hot-swap subsumption verdict decoded from `%out[0..24)`
/// of the Stage-1 `tcb_linked_subsumption_gate` `.nssa` kernel via
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_linked_subsumption_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1LinkedSubsumptionSummary {
    pub status: i64,
    pub new_gen: u64,
    pub new_stack_bytes: u64,
    pub call_depth: u64,
}

impl Stage1LinkedSubsumptionSummary {
    pub const fn is_valid(&self) -> bool {
        self.status == 0
    }
}

/// Typed binary Option B triple-kernel custody & statement-authority input for
/// [`encode_stage1_option_b_custody`] and
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_option_b_custody_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1OptionBCustodyInput {
    pub nanoda_stack_bytes: u64,
    pub nanoda_decls: u64,
    pub con_ron_decls: u64,
    pub con_ron_jobs: u64,
    pub paranoid_passed: u64,
    pub statement_authority_tag: u64,
    pub verification_depth_tag: u64,
    pub unpermitted_axiom_count: u64,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub ssa_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub export_blake3: [u8; 32],
}

/// Encodes a [`Stage1OptionBCustodyInput`] into the deterministic 256-byte binary layout expected
/// by `kernels/verify/tcb_option_b_custody_gate.nssa` (ZERO `..` wildcards).
pub fn encode_stage1_option_b_custody(
    input: &Stage1OptionBCustodyInput,
) -> [u8; STAGE1_OPTION_B_CUSTODY_FRAME_BYTES] {
    let Stage1OptionBCustodyInput {
        nanoda_stack_bytes,
        nanoda_decls,
        con_ron_decls,
        con_ron_jobs,
        paranoid_passed,
        statement_authority_tag,
        verification_depth_tag,
        unpermitted_axiom_count,
        spec_id,
        contract_id,
        abi_id,
        ssa_blake3,
        artifact_blake3,
        export_blake3,
    } = *input;
    let mut out = [0u8; STAGE1_OPTION_B_CUSTODY_FRAME_BYTES];
    out[0..8].copy_from_slice(&nanoda_stack_bytes.to_le_bytes());
    out[8..16].copy_from_slice(&nanoda_decls.to_le_bytes());
    out[16..24].copy_from_slice(&con_ron_decls.to_le_bytes());
    out[24..32].copy_from_slice(&con_ron_jobs.to_le_bytes());
    out[32..40].copy_from_slice(&paranoid_passed.to_le_bytes());
    out[40..48].copy_from_slice(&statement_authority_tag.to_le_bytes());
    out[48..56].copy_from_slice(&verification_depth_tag.to_le_bytes());
    out[56..64].copy_from_slice(&unpermitted_axiom_count.to_le_bytes());
    out[64..96].copy_from_slice(&spec_id);
    out[96..128].copy_from_slice(&contract_id);
    out[128..160].copy_from_slice(&abi_id);
    out[160..192].copy_from_slice(&ssa_blake3);
    out[192..224].copy_from_slice(&artifact_blake3);
    out[224..256].copy_from_slice(&export_blake3);
    out
}

/// Structured Option B triple-kernel custody & statement-authority verdict decoded from
/// `%out[0..24)` of the Stage-1 `tcb_option_b_custody_gate` `.nssa` kernel via
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_option_b_custody_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1OptionBCustodySummary {
    pub status: i64,
    pub nanoda_decls: u64,
    pub con_ron_decls: u64,
    pub con_ron_jobs: u64,
}

impl Stage1OptionBCustodySummary {
    pub const fn is_valid(&self) -> bool {
        self.status == 0
    }
}

/// Typed binary StoreWorld / `.npkg` v3 resource-bound & composition monotonicity input for
/// [`encode_stage1_resource_bound`] and
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_resource_bound_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1ResourceBoundInput {
    pub caller_steps: u64,
    pub callee_steps: u64,
    pub max_step_budget: u64,
    pub old_step_bound: u64,
    pub caller_stack_bytes: u32,
    pub callee_stack_bytes: u32,
    pub max_stack_bytes: u32,
    pub old_stack_bound: u32,
    pub heap_alloc_bytes: u32,
    pub heap_alloc_ops: u32,
    pub caller_call_depth: u32,
    pub callee_call_depth: u32,
    pub max_call_depth: u32,
    pub old_call_depth_bound: u32,
    pub code_bytes: u32,
    pub max_code_bytes: u32,
    pub contract_id: [u8; 32],
}

/// Encodes a [`Stage1ResourceBoundInput`] into the deterministic 128-byte binary layout expected
/// by `kernels/verify/tcb_resource_bound_gate.nssa` (ZERO `..` wildcards).
pub fn encode_stage1_resource_bound(
    input: &Stage1ResourceBoundInput,
) -> [u8; STAGE1_RESOURCE_BOUND_FRAME_BYTES] {
    let Stage1ResourceBoundInput {
        caller_steps,
        callee_steps,
        max_step_budget,
        old_step_bound,
        caller_stack_bytes,
        callee_stack_bytes,
        max_stack_bytes,
        old_stack_bound,
        heap_alloc_bytes,
        heap_alloc_ops,
        caller_call_depth,
        callee_call_depth,
        max_call_depth,
        old_call_depth_bound,
        code_bytes,
        max_code_bytes,
        contract_id,
    } = *input;
    let mut out = [0u8; STAGE1_RESOURCE_BOUND_FRAME_BYTES];
    out[0..8].copy_from_slice(&caller_steps.to_le_bytes());
    out[8..16].copy_from_slice(&callee_steps.to_le_bytes());
    out[16..24].copy_from_slice(&max_step_budget.to_le_bytes());
    out[24..32].copy_from_slice(&old_step_bound.to_le_bytes());
    out[32..36].copy_from_slice(&caller_stack_bytes.to_le_bytes());
    out[36..40].copy_from_slice(&callee_stack_bytes.to_le_bytes());
    out[40..44].copy_from_slice(&max_stack_bytes.to_le_bytes());
    out[44..48].copy_from_slice(&old_stack_bound.to_le_bytes());
    out[48..52].copy_from_slice(&heap_alloc_bytes.to_le_bytes());
    out[52..56].copy_from_slice(&heap_alloc_ops.to_le_bytes());
    out[56..60].copy_from_slice(&caller_call_depth.to_le_bytes());
    out[60..64].copy_from_slice(&callee_call_depth.to_le_bytes());
    out[64..68].copy_from_slice(&max_call_depth.to_le_bytes());
    out[68..72].copy_from_slice(&old_call_depth_bound.to_le_bytes());
    out[72..76].copy_from_slice(&code_bytes.to_le_bytes());
    out[76..80].copy_from_slice(&max_code_bytes.to_le_bytes());
    out[96..128].copy_from_slice(&contract_id);
    out
}

/// Structured StoreWorld / `.npkg` v3 resource-bound verdict decoded from `%out[0..24)` of the
/// Stage-1 `tcb_resource_bound_gate` `.nssa` kernel via
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_resource_bound_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1ResourceBoundSummary {
    pub status: i64,
    pub composed_steps: u64,
    pub composed_stack_bytes: u64,
    pub composed_call_depth: u64,
}

impl Stage1ResourceBoundSummary {
    pub const fn is_valid(&self) -> bool {
        self.status == 0
    }
}

/// Typed binary Option B OS sandbox isolation policy input for
/// [`encode_stage1_sandbox_policy`] and
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_sandbox_policy_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1SandboxPolicyInput {
    pub isolation_flags: u32,
    pub seccomp_bpf_bytes: u32,
    pub ro_mount_mask: u32,
    pub rw_mount_mask: u32,
    pub stage_dir_mode: u32,
    pub stage_file_mode: u32,
    pub cpu_seconds_cap: u64,
    pub ram_bytes_cap: u64,
    pub work_tmpfs_bytes_cap: u64,
    pub out_tmpfs_bytes_cap: u64,
    pub wall_timeout_ms: u64,
    pub max_export_bytes: u64,
    pub nproc_cap: u64,
    pub lean_path_entry_count: u64,
    pub forbidden_env_count: u64,
    pub base_closure_blake3: [u8; 32],
    pub seccomp_bpf_blake3: [u8; 32],
    pub sandbox_policy_blake3: [u8; 32],
    pub stage_manifest_blake3: [u8; 32],
}

/// Encodes a [`Stage1SandboxPolicyInput`] into the deterministic 256-byte binary layout expected
/// by `kernels/verify/tcb_sandbox_policy_gate.nssa` (ZERO `..` wildcards).
pub fn encode_stage1_sandbox_policy(
    input: &Stage1SandboxPolicyInput,
) -> [u8; STAGE1_SANDBOX_POLICY_FRAME_BYTES] {
    let Stage1SandboxPolicyInput {
        isolation_flags,
        seccomp_bpf_bytes,
        ro_mount_mask,
        rw_mount_mask,
        stage_dir_mode,
        stage_file_mode,
        cpu_seconds_cap,
        ram_bytes_cap,
        work_tmpfs_bytes_cap,
        out_tmpfs_bytes_cap,
        wall_timeout_ms,
        max_export_bytes,
        nproc_cap,
        lean_path_entry_count,
        forbidden_env_count,
        base_closure_blake3,
        seccomp_bpf_blake3,
        sandbox_policy_blake3,
        stage_manifest_blake3,
    } = *input;
    let mut out = [0u8; STAGE1_SANDBOX_POLICY_FRAME_BYTES];
    out[0..4].copy_from_slice(&isolation_flags.to_le_bytes());
    out[4..8].copy_from_slice(&seccomp_bpf_bytes.to_le_bytes());
    out[8..12].copy_from_slice(&ro_mount_mask.to_le_bytes());
    out[12..16].copy_from_slice(&rw_mount_mask.to_le_bytes());
    out[16..20].copy_from_slice(&stage_dir_mode.to_le_bytes());
    out[20..24].copy_from_slice(&stage_file_mode.to_le_bytes());
    out[24..32].copy_from_slice(&cpu_seconds_cap.to_le_bytes());
    out[32..40].copy_from_slice(&ram_bytes_cap.to_le_bytes());
    out[40..48].copy_from_slice(&work_tmpfs_bytes_cap.to_le_bytes());
    out[48..56].copy_from_slice(&out_tmpfs_bytes_cap.to_le_bytes());
    out[56..64].copy_from_slice(&wall_timeout_ms.to_le_bytes());
    out[64..72].copy_from_slice(&max_export_bytes.to_le_bytes());
    out[72..80].copy_from_slice(&nproc_cap.to_le_bytes());
    out[80..88].copy_from_slice(&lean_path_entry_count.to_le_bytes());
    out[88..96].copy_from_slice(&forbidden_env_count.to_le_bytes());
    out[128..160].copy_from_slice(&base_closure_blake3);
    out[160..192].copy_from_slice(&seccomp_bpf_blake3);
    out[192..224].copy_from_slice(&sandbox_policy_blake3);
    out[224..256].copy_from_slice(&stage_manifest_blake3);
    out
}

/// Structured Option B OS sandbox isolation policy verdict decoded from `%out[0..24)` of the
/// Stage-1 `tcb_sandbox_policy_gate` `.nssa` kernel via
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_sandbox_policy_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1SandboxPolicySummary {
    pub status: i64,
    pub cpu_seconds_cap: u64,
    pub wall_timeout_ms: u64,
    pub ro_mount_mask: u64,
}

impl Stage1SandboxPolicySummary {
    pub const fn is_valid(&self) -> bool {
        self.status == 0
    }
}

/// Typed binary WASM T2 admission input for [`encode_stage1_wasm_t2_admit`] and
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_wasm_t2_admit_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1WasmT2AdmitInput {
    pub wasm_magic: u32,
    pub wasm_version: u32,
    pub module_len: u64,
    pub execution_tier: u32,
    pub residual_mask: u32,
    pub import_policy_tag: u32,
    pub rogue_import_count: u32,
    pub lms_verified: u32,
    pub is_dev_ci_pubkey: u32,
    pub lms_tree_height: u32,
    pub lms_leaf_index_q: u32,
    pub nanoda_stack_bytes: u64,
    pub export_name_len: u64,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub lms_pubkey_blake3: [u8; 32],
    pub module_raw_blake3: [u8; 32],
    pub statement_blake3: [u8; 32],
}

/// Encodes a [`Stage1WasmT2AdmitInput`] into the deterministic 256-byte binary layout expected
/// by `kernels/verify/tcb_wasm_t2_admit_gate.nssa` (ZERO `..` wildcards).
pub fn encode_stage1_wasm_t2_admit(
    input: &Stage1WasmT2AdmitInput,
) -> [u8; STAGE1_WASM_T2_ADMIT_FRAME_BYTES] {
    let Stage1WasmT2AdmitInput {
        wasm_magic,
        wasm_version,
        module_len,
        execution_tier,
        residual_mask,
        import_policy_tag,
        rogue_import_count,
        lms_verified,
        is_dev_ci_pubkey,
        lms_tree_height,
        lms_leaf_index_q,
        nanoda_stack_bytes,
        export_name_len,
        spec_id,
        contract_id,
        artifact_blake3,
        lms_pubkey_blake3,
        module_raw_blake3,
        statement_blake3,
    } = *input;
    let mut out = [0u8; STAGE1_WASM_T2_ADMIT_FRAME_BYTES];
    out[0..4].copy_from_slice(&wasm_magic.to_le_bytes());
    out[4..8].copy_from_slice(&wasm_version.to_le_bytes());
    out[8..16].copy_from_slice(&module_len.to_le_bytes());
    out[16..20].copy_from_slice(&execution_tier.to_le_bytes());
    out[20..24].copy_from_slice(&residual_mask.to_le_bytes());
    out[24..28].copy_from_slice(&import_policy_tag.to_le_bytes());
    out[28..32].copy_from_slice(&rogue_import_count.to_le_bytes());
    out[32..36].copy_from_slice(&lms_verified.to_le_bytes());
    out[36..40].copy_from_slice(&is_dev_ci_pubkey.to_le_bytes());
    out[40..44].copy_from_slice(&lms_tree_height.to_le_bytes());
    out[44..48].copy_from_slice(&lms_leaf_index_q.to_le_bytes());
    out[48..56].copy_from_slice(&nanoda_stack_bytes.to_le_bytes());
    out[56..64].copy_from_slice(&export_name_len.to_le_bytes());
    out[64..96].copy_from_slice(&spec_id);
    out[96..128].copy_from_slice(&contract_id);
    out[128..160].copy_from_slice(&artifact_blake3);
    out[160..192].copy_from_slice(&lms_pubkey_blake3);
    out[192..224].copy_from_slice(&module_raw_blake3);
    out[224..256].copy_from_slice(&statement_blake3);
    out
}

/// Structured WASM T2 admission verdict decoded from `%out[0..24)` of the Stage-1
/// `tcb_wasm_t2_admit_gate` `.nssa` kernel via
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_wasm_t2_admit_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1WasmT2AdmitSummary {
    pub status: i64,
    pub module_len: u64,
    pub execution_tier: u64,
    pub required_residual_mask: u64,
}

impl Stage1WasmT2AdmitSummary {
    pub const fn is_valid(&self) -> bool {
        self.status == 0
    }
}

/// Typed binary Option B `ReleaseReceipt` quorum & Vermilion boundary input for
/// [`encode_stage1_receipt_quorum`] and
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_receipt_quorum_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1ReceiptQuorumInput {
    pub nanoda_stack_bytes: u64,
    pub required_depth_rank: u32,
    pub observed_depth_rank: u32,
    pub quorum_flags: u32,
    pub observed_axiom_mask: u32,
    pub forbidden_axiom_flags: u32,
    pub con_ron_jobs: u32,
    pub nanoda_decls: u64,
    pub con_ron_decls: u64,
    pub vermilion_all_fully_verified: u32,
    pub vermilion_z3_usage_tag: u32,
    pub vermilion_provenance_tag: u32,
    pub vermilion_zero_smt_modules_empty: u32,
    pub vermilion_total_obligations: u64,
    pub vermilion_passed_obligations: u64,
    pub vermilion_audited_functions: u64,
    pub vermilion_audited_obligations: u64,
    pub artifact_blake3: [u8; 32],
    pub claim_id: [u8; 32],
    pub source_closure_blake3: [u8; 32],
    pub base_closure_blake3: [u8; 32],
    pub export_blake3: [u8; 32],
    pub receipt_blake3: [u8; 32],
    pub lean_toolchain_pin_sha256: [u8; 32],
    pub semantics_pin_blake3: [u8; 32],
}

/// Encodes a [`Stage1ReceiptQuorumInput`] into the deterministic 384-byte binary layout expected
/// by `kernels/verify/tcb_receipt_quorum_gate.nssa` (ZERO `..` wildcards).
pub fn encode_stage1_receipt_quorum(
    input: &Stage1ReceiptQuorumInput,
) -> [u8; STAGE1_RECEIPT_QUORUM_FRAME_BYTES] {
    let Stage1ReceiptQuorumInput {
        nanoda_stack_bytes,
        required_depth_rank,
        observed_depth_rank,
        quorum_flags,
        observed_axiom_mask,
        forbidden_axiom_flags,
        con_ron_jobs,
        nanoda_decls,
        con_ron_decls,
        vermilion_all_fully_verified,
        vermilion_z3_usage_tag,
        vermilion_provenance_tag,
        vermilion_zero_smt_modules_empty,
        vermilion_total_obligations,
        vermilion_passed_obligations,
        vermilion_audited_functions,
        vermilion_audited_obligations,
        artifact_blake3,
        claim_id,
        source_closure_blake3,
        base_closure_blake3,
        export_blake3,
        receipt_blake3,
        lean_toolchain_pin_sha256,
        semantics_pin_blake3,
    } = *input;
    let mut out = [0u8; STAGE1_RECEIPT_QUORUM_FRAME_BYTES];
    out[0..8].copy_from_slice(&nanoda_stack_bytes.to_le_bytes());
    out[8..12].copy_from_slice(&required_depth_rank.to_le_bytes());
    out[12..16].copy_from_slice(&observed_depth_rank.to_le_bytes());
    out[16..20].copy_from_slice(&quorum_flags.to_le_bytes());
    out[20..24].copy_from_slice(&observed_axiom_mask.to_le_bytes());
    out[24..28].copy_from_slice(&forbidden_axiom_flags.to_le_bytes());
    out[28..32].copy_from_slice(&con_ron_jobs.to_le_bytes());
    out[32..40].copy_from_slice(&nanoda_decls.to_le_bytes());
    out[40..48].copy_from_slice(&con_ron_decls.to_le_bytes());
    out[48..52].copy_from_slice(&vermilion_all_fully_verified.to_le_bytes());
    out[52..56].copy_from_slice(&vermilion_z3_usage_tag.to_le_bytes());
    out[56..60].copy_from_slice(&vermilion_provenance_tag.to_le_bytes());
    out[60..64].copy_from_slice(&vermilion_zero_smt_modules_empty.to_le_bytes());
    out[64..72].copy_from_slice(&vermilion_total_obligations.to_le_bytes());
    out[72..80].copy_from_slice(&vermilion_passed_obligations.to_le_bytes());
    out[80..88].copy_from_slice(&vermilion_audited_functions.to_le_bytes());
    out[88..96].copy_from_slice(&vermilion_audited_obligations.to_le_bytes());
    out[128..160].copy_from_slice(&artifact_blake3);
    out[160..192].copy_from_slice(&claim_id);
    out[192..224].copy_from_slice(&source_closure_blake3);
    out[224..256].copy_from_slice(&base_closure_blake3);
    out[256..288].copy_from_slice(&export_blake3);
    out[288..320].copy_from_slice(&receipt_blake3);
    out[320..352].copy_from_slice(&lean_toolchain_pin_sha256);
    out[352..384].copy_from_slice(&semantics_pin_blake3);
    out
}

/// Structured Option B `ReleaseReceipt` quorum & Vermilion boundary verdict decoded from
/// `%out[0..24)` of the Stage-1 `tcb_receipt_quorum_gate` `.nssa` kernel via
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_receipt_quorum_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1ReceiptQuorumSummary {
    pub status: i64,
    pub observed_depth_rank: u64,
    pub con_ron_decls: u64,
    pub vermilion_audited_obligations: u64,
}

impl Stage1ReceiptQuorumSummary {
    pub const fn is_valid(&self) -> bool {
        self.status == 0
    }
}

/// Typed binary 4-layer pilot binding, host ISA wire-ID, honest verification-tier &
/// `ResidualAssumption` disclosure completeness input for [`encode_stage1_pilot_binding`] and
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_pilot_binding_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1PilotBindingInput {
    pub schema_version: u32,
    pub pilot_profile_tag: u32,
    pub host_isa_wire_id: u32,
    pub pkg_isa_wire_id: u32,
    pub verification_tier: u32,
    pub residual_mask: u32,
    pub isa_required_mask: u32,
    pub isa_host_mask: u32,
    pub fragment_count: u64,
    pub extent_len_bytes: u64,
    pub epilogue_offset: u64,
    pub consumer_stmt_bound: u32,
    pub dossier_frozen_flag: u32,
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub abi_id: [u8; 32],
    pub impl_cert_blake3: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub core_sem_id: [u8; 32],
    pub target_sem_id: [u8; 32],
    pub checker_id: [u8; 32],
}

/// Encodes a [`Stage1PilotBindingInput`] into the deterministic 320-byte binary layout expected
/// by `kernels/verify/tcb_pilot_binding_gate.nssa` (ZERO `..` wildcards).
pub fn encode_stage1_pilot_binding(
    input: &Stage1PilotBindingInput,
) -> [u8; STAGE1_PILOT_BINDING_FRAME_BYTES] {
    let Stage1PilotBindingInput {
        schema_version,
        pilot_profile_tag,
        host_isa_wire_id,
        pkg_isa_wire_id,
        verification_tier,
        residual_mask,
        isa_required_mask,
        isa_host_mask,
        fragment_count,
        extent_len_bytes,
        epilogue_offset,
        consumer_stmt_bound,
        dossier_frozen_flag,
        spec_id,
        contract_id,
        abi_id,
        impl_cert_blake3,
        artifact_blake3,
        core_sem_id,
        target_sem_id,
        checker_id,
    } = *input;
    let mut out = [0u8; STAGE1_PILOT_BINDING_FRAME_BYTES];
    out[0..4].copy_from_slice(&schema_version.to_le_bytes());
    out[4..8].copy_from_slice(&pilot_profile_tag.to_le_bytes());
    out[8..12].copy_from_slice(&host_isa_wire_id.to_le_bytes());
    out[12..16].copy_from_slice(&pkg_isa_wire_id.to_le_bytes());
    out[16..20].copy_from_slice(&verification_tier.to_le_bytes());
    out[20..24].copy_from_slice(&residual_mask.to_le_bytes());
    out[24..28].copy_from_slice(&isa_required_mask.to_le_bytes());
    out[28..32].copy_from_slice(&isa_host_mask.to_le_bytes());
    out[32..40].copy_from_slice(&fragment_count.to_le_bytes());
    out[40..48].copy_from_slice(&extent_len_bytes.to_le_bytes());
    out[48..56].copy_from_slice(&epilogue_offset.to_le_bytes());
    out[56..60].copy_from_slice(&consumer_stmt_bound.to_le_bytes());
    out[60..64].copy_from_slice(&dossier_frozen_flag.to_le_bytes());
    out[64..96].copy_from_slice(&spec_id);
    out[96..128].copy_from_slice(&contract_id);
    out[128..160].copy_from_slice(&abi_id);
    out[160..192].copy_from_slice(&impl_cert_blake3);
    out[192..224].copy_from_slice(&artifact_blake3);
    out[224..256].copy_from_slice(&core_sem_id);
    out[256..288].copy_from_slice(&target_sem_id);
    out[288..320].copy_from_slice(&checker_id);
    out
}

/// Structured 4-layer pilot binding verdict decoded from `%out[0..24)` of the Stage-1
/// `tcb_pilot_binding_gate` `.nssa` kernel via
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_pilot_binding_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1PilotBindingSummary {
    pub status: i64,
    pub verification_tier: u64,
    pub host_isa_wire_id: u64,
    pub required_residual_mask: u64,
}

impl Stage1PilotBindingSummary {
    pub const fn is_valid(&self) -> bool {
        self.status == 0
    }
}

/// Typed binary `.nssa` `os_roles` & v2 `SwImportId` authority invariants input for
/// [`encode_stage1_os_roles`] and [`Stage1SelfHostedTcbRegistry::dispatch_stage1_os_roles_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1OsRolesInput {
    pub role_schema_v2: u32,
    pub buf_param_count: u32,
    pub scalar_param_count: u32,
    pub buffers_first_flag: u32,
    pub world_in_count: u32,
    pub world_out_count: u32,
    pub world_alias_flags: u32,
    pub dma_typestate_flags: u32,
    pub raw_ptr_escape_count: u32,
    pub heap_alloc_flag: u32,
    pub frame_bytes: u32,
    pub callee_count: u32,
    pub call_depth: u32,
    pub permit_linear_flags: u32,
    pub defined_mask: u64,
    pub read_mask: u64,
    pub init_param_mask: u64,
    pub sw_import_id: [u8; 32],
    pub prog_merkle_blake3: [u8; 32],
    pub contract_blake3: [u8; 32],
    pub effects_blake3: [u8; 32],
    pub authority_import_id: [u8; 32],
}

/// Encodes a [`Stage1OsRolesInput`] into the deterministic 256-byte binary layout expected
/// by `kernels/verify/tcb_os_roles_gate.nssa` (ZERO `..` wildcards).
pub fn encode_stage1_os_roles(input: &Stage1OsRolesInput) -> [u8; STAGE1_OS_ROLES_FRAME_BYTES] {
    let Stage1OsRolesInput {
        role_schema_v2,
        buf_param_count,
        scalar_param_count,
        buffers_first_flag,
        world_in_count,
        world_out_count,
        world_alias_flags,
        dma_typestate_flags,
        raw_ptr_escape_count,
        heap_alloc_flag,
        frame_bytes,
        callee_count,
        call_depth,
        permit_linear_flags,
        defined_mask,
        read_mask,
        init_param_mask,
        sw_import_id,
        prog_merkle_blake3,
        contract_blake3,
        effects_blake3,
        authority_import_id,
    } = *input;
    let mut out = [0u8; STAGE1_OS_ROLES_FRAME_BYTES];
    out[0..4].copy_from_slice(&role_schema_v2.to_le_bytes());
    out[4..8].copy_from_slice(&buf_param_count.to_le_bytes());
    out[8..12].copy_from_slice(&scalar_param_count.to_le_bytes());
    out[12..16].copy_from_slice(&buffers_first_flag.to_le_bytes());
    out[16..20].copy_from_slice(&world_in_count.to_le_bytes());
    out[20..24].copy_from_slice(&world_out_count.to_le_bytes());
    out[24..28].copy_from_slice(&world_alias_flags.to_le_bytes());
    out[28..32].copy_from_slice(&dma_typestate_flags.to_le_bytes());
    out[32..36].copy_from_slice(&raw_ptr_escape_count.to_le_bytes());
    out[36..40].copy_from_slice(&heap_alloc_flag.to_le_bytes());
    out[40..44].copy_from_slice(&frame_bytes.to_le_bytes());
    out[44..48].copy_from_slice(&callee_count.to_le_bytes());
    out[48..52].copy_from_slice(&call_depth.to_le_bytes());
    out[52..56].copy_from_slice(&permit_linear_flags.to_le_bytes());
    out[56..64].copy_from_slice(&defined_mask.to_le_bytes());
    out[64..72].copy_from_slice(&read_mask.to_le_bytes());
    out[72..80].copy_from_slice(&init_param_mask.to_le_bytes());
    out[96..128].copy_from_slice(&sw_import_id);
    out[128..160].copy_from_slice(&prog_merkle_blake3);
    out[160..192].copy_from_slice(&contract_blake3);
    out[192..224].copy_from_slice(&effects_blake3);
    out[224..256].copy_from_slice(&authority_import_id);
    out
}

/// Structured `.nssa` `os_roles` & v2 `SwImportId` verdict decoded from `%out[0..24)` of the
/// Stage-1 `tcb_os_roles_gate` `.nssa` kernel via
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_os_roles_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1OsRolesSummary {
    pub status: i64,
    pub total_arity: u64,
    pub callee_count: u64,
    pub defined_mask: u64,
}

impl Stage1OsRolesSummary {
    pub const fn is_valid(&self) -> bool {
        self.status == 0
    }
}

/// Typed binary claim-registry DAG acyclicity, version/provenance monotonicity, 4-layer digest
/// binding & Vermilion zero-SMT discharge boundary input for [`encode_stage1_claim_registry`] and
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_claim_registry_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1ClaimRegistryInput {
    pub registry_schema_v2: u32,
    pub claim_kind_tag: u32,
    pub old_version: u32,
    pub new_version: u32,
    pub old_provenance_rank: u32,
    pub new_provenance_rank: u32,
    pub dep_min_provenance_rank: u32,
    pub dag_flags: u32,
    pub node_topo_rank: u32,
    pub max_dep_topo_rank: u32,
    pub dep_count: u32,
    pub total_node_count: u32,
    pub dag_depth: u32,
    pub vermilion_flags: u32,
    pub vermilion_total_obligations: u64,
    pub vermilion_passed_obligations: u64,
    pub vermilion_zero_smt_modules: u64,
    pub claim_id: [u8; 32],
    pub spec_id: [u8; 32],
    pub contract_id: [u8; 32],
    pub artifact_blake3: [u8; 32],
    pub dep_closure_blake3: [u8; 32],
}

/// Encodes a [`Stage1ClaimRegistryInput`] into the deterministic 256-byte binary layout expected
/// by `kernels/verify/tcb_claim_registry_gate.nssa` (ZERO `..` wildcards).
pub fn encode_stage1_claim_registry(
    input: &Stage1ClaimRegistryInput,
) -> [u8; STAGE1_CLAIM_REGISTRY_FRAME_BYTES] {
    let Stage1ClaimRegistryInput {
        registry_schema_v2,
        claim_kind_tag,
        old_version,
        new_version,
        old_provenance_rank,
        new_provenance_rank,
        dep_min_provenance_rank,
        dag_flags,
        node_topo_rank,
        max_dep_topo_rank,
        dep_count,
        total_node_count,
        dag_depth,
        vermilion_flags,
        vermilion_total_obligations,
        vermilion_passed_obligations,
        vermilion_zero_smt_modules,
        claim_id,
        spec_id,
        contract_id,
        artifact_blake3,
        dep_closure_blake3,
    } = *input;
    let mut out = [0u8; STAGE1_CLAIM_REGISTRY_FRAME_BYTES];
    out[0..4].copy_from_slice(&registry_schema_v2.to_le_bytes());
    out[4..8].copy_from_slice(&claim_kind_tag.to_le_bytes());
    out[8..12].copy_from_slice(&old_version.to_le_bytes());
    out[12..16].copy_from_slice(&new_version.to_le_bytes());
    out[16..20].copy_from_slice(&old_provenance_rank.to_le_bytes());
    out[20..24].copy_from_slice(&new_provenance_rank.to_le_bytes());
    out[24..28].copy_from_slice(&dep_min_provenance_rank.to_le_bytes());
    out[28..32].copy_from_slice(&dag_flags.to_le_bytes());
    out[32..36].copy_from_slice(&node_topo_rank.to_le_bytes());
    out[36..40].copy_from_slice(&max_dep_topo_rank.to_le_bytes());
    out[40..44].copy_from_slice(&dep_count.to_le_bytes());
    out[44..48].copy_from_slice(&total_node_count.to_le_bytes());
    out[48..52].copy_from_slice(&dag_depth.to_le_bytes());
    out[52..56].copy_from_slice(&vermilion_flags.to_le_bytes());
    out[56..64].copy_from_slice(&vermilion_total_obligations.to_le_bytes());
    out[64..72].copy_from_slice(&vermilion_passed_obligations.to_le_bytes());
    out[72..80].copy_from_slice(&vermilion_zero_smt_modules.to_le_bytes());
    out[96..128].copy_from_slice(&claim_id);
    out[128..160].copy_from_slice(&spec_id);
    out[160..192].copy_from_slice(&contract_id);
    out[192..224].copy_from_slice(&artifact_blake3);
    out[224..256].copy_from_slice(&dep_closure_blake3);
    out
}

/// Structured claim-registry verdict decoded from `%out[0..24)` of the Stage-1
/// `tcb_claim_registry_gate` `.nssa` kernel via
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_claim_registry_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1ClaimRegistrySummary {
    pub status: i64,
    pub total_node_count: u64,
    pub dep_count: u64,
    pub vermilion_passed_obligations: u64,
}

impl Stage1ClaimRegistrySummary {
    pub const fn is_valid(&self) -> bool {
        self.status == 0
    }
}

/// Typed binary `NLD1` binary-delta wire framing, bounded ULEB128 section counts, non-overlapping
/// section offsets, base-closure BLAKE3 binding & exact payload length conservation input for
/// [`encode_stage1_binary_delta`] and
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_binary_delta_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1BinaryDeltaInput {
    pub wire_magic: u32,
    pub wire_version: u32,
    pub header_flags: u32,
    pub max_uleb_width: u32,
    pub strings_count: u32,
    pub names_count: u32,
    pub levels_count: u32,
    pub exprs_count: u32,
    pub decls_count: u32,
    pub max_recursion_depth: u32,
    pub header_len_bytes: u64,
    pub total_wire_bytes: u64,
    pub declared_payload_len: u64,
    pub strings_off: u64,
    pub strings_len: u64,
    pub names_off: u64,
    pub names_len: u64,
    pub levels_off: u64,
    pub levels_len: u64,
    pub exprs_off: u64,
    pub exprs_len: u64,
    pub decls_off: u64,
    pub decls_len: u64,
    pub uleb_header_bytes: u64,
    pub base_closure_blake3: [u8; 32],
    pub expected_base_closure: [u8; 32],
    pub payload_blake3: [u8; 32],
}

/// Encodes a [`Stage1BinaryDeltaInput`] into the deterministic 256-byte binary layout expected
/// by `kernels/verify/tcb_binary_delta_gate.nssa` (ZERO `..` wildcards).
pub fn encode_stage1_binary_delta(
    input: &Stage1BinaryDeltaInput,
) -> [u8; STAGE1_BINARY_DELTA_FRAME_BYTES] {
    let Stage1BinaryDeltaInput {
        wire_magic,
        wire_version,
        header_flags,
        max_uleb_width,
        strings_count,
        names_count,
        levels_count,
        exprs_count,
        decls_count,
        max_recursion_depth,
        header_len_bytes,
        total_wire_bytes,
        declared_payload_len,
        strings_off,
        strings_len,
        names_off,
        names_len,
        levels_off,
        levels_len,
        exprs_off,
        exprs_len,
        decls_off,
        decls_len,
        uleb_header_bytes,
        base_closure_blake3,
        expected_base_closure,
        payload_blake3,
    } = *input;
    let mut out = [0u8; STAGE1_BINARY_DELTA_FRAME_BYTES];
    out[0..4].copy_from_slice(&wire_magic.to_le_bytes());
    out[4..8].copy_from_slice(&wire_version.to_le_bytes());
    out[8..12].copy_from_slice(&header_flags.to_le_bytes());
    out[12..16].copy_from_slice(&max_uleb_width.to_le_bytes());
    out[16..20].copy_from_slice(&strings_count.to_le_bytes());
    out[20..24].copy_from_slice(&names_count.to_le_bytes());
    out[24..28].copy_from_slice(&levels_count.to_le_bytes());
    out[28..32].copy_from_slice(&exprs_count.to_le_bytes());
    out[32..36].copy_from_slice(&decls_count.to_le_bytes());
    out[36..40].copy_from_slice(&max_recursion_depth.to_le_bytes());
    out[40..48].copy_from_slice(&header_len_bytes.to_le_bytes());
    out[48..56].copy_from_slice(&total_wire_bytes.to_le_bytes());
    out[56..64].copy_from_slice(&declared_payload_len.to_le_bytes());
    out[64..72].copy_from_slice(&strings_off.to_le_bytes());
    out[72..80].copy_from_slice(&strings_len.to_le_bytes());
    out[80..88].copy_from_slice(&names_off.to_le_bytes());
    out[88..96].copy_from_slice(&names_len.to_le_bytes());
    out[96..104].copy_from_slice(&levels_off.to_le_bytes());
    out[104..112].copy_from_slice(&levels_len.to_le_bytes());
    out[112..120].copy_from_slice(&exprs_off.to_le_bytes());
    out[120..128].copy_from_slice(&exprs_len.to_le_bytes());
    out[128..136].copy_from_slice(&decls_off.to_le_bytes());
    out[136..144].copy_from_slice(&decls_len.to_le_bytes());
    out[144..152].copy_from_slice(&uleb_header_bytes.to_le_bytes());
    out[160..192].copy_from_slice(&base_closure_blake3);
    out[192..224].copy_from_slice(&expected_base_closure);
    out[224..256].copy_from_slice(&payload_blake3);
    out
}

/// Structured `NLD1` binary-delta verdict decoded from `%out[0..24)` of the Stage-1
/// `tcb_binary_delta_gate` `.nssa` kernel via
/// [`Stage1SelfHostedTcbRegistry::dispatch_stage1_binary_delta_gate`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stage1BinaryDeltaSummary {
    pub status: i64,
    pub decls_count: u64,
    pub total_table_entries: u64,
    pub declared_payload_len: u64,
}

impl Stage1BinaryDeltaSummary {
    pub const fn is_valid(&self) -> bool {
        self.status == 0
    }
}

impl fmt::Display for Stage1TcbRole {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Closed dispatch policy for Stage-1 self-hosted TCB execution.
///
/// Intentionally has ONLY `StrictNpkgV3Only`: no `FallbackToRust` variant exists anywhere,
/// making silent fallback to unverified Rust unrepresentable at compile time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stage1DispatchPolicy {
    StrictNpkgV3Only,
}

impl Stage1DispatchPolicy {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::StrictNpkgV3Only => "strict-npkg-v3-only",
        }
    }

    pub const fn allows_rust_fallback(self) -> bool {
        match self {
            Self::StrictNpkgV3Only => false,
        }
    }
}

/// Arguments for a StoreWorld 4-arg Stage-1 TCB kernel invocation:
/// `fn(buf0: &mut [u8], buf1: &mut [u8], op: i64, arg: i64) -> i64`.
#[derive(Debug)]
pub struct Stage1CallArgs<'a> {
    pub buf0: &'a mut [u8],
    pub buf1: &'a mut [u8],
    pub op: i64,
    pub arg: i64,
}

/// Package & policy bundle for one-shot Stage-0 admission, RX sealing, and Stage-1 dispatch.
pub struct Stage1BootPackage<'a> {
    pub role: Stage1TcbRole,
    pub symbol_name: &'a str,
    pub npkg_bytes: &'a [u8],
    pub auth: &'a NpkgV3Auth<'a>,
    pub policy: &'a NpkgV3AdmissionPolicy<'a>,
}

/// Hexagonal execution port extending [`ExecMemoryPort`] to invoke a Stage-0-sealed `RxClean`
/// 4-arg StoreWorld kernel: `fn(buf0: &mut [u8], buf1: &mut [u8], op: i64, arg: i64) -> i64`.
///
/// Unifying the [`ExecMemoryPort`] and dispatch port makes passing a `SealedExecRegion` from one
/// memory port into a different executor impossible. Implementations receive only a Stage-0-minted
/// [`SealedExecRegion`] and verified symbol bounds.
pub trait Stage1SealedExec4ArgPort: ExecMemoryPort {
    fn invoke_sealed_4arg(
        &self,
        region: SealedExecRegion,
        symbol_offset: usize,
        symbol_size: usize,
        args: &mut Stage1CallArgs<'_>,
    ) -> Result<i64, EmbedError>;
}

/// Private-field, non-forgeable, linear handle to a Stage-0-admitted and RX-sealed Stage-1 TCB
/// kernel.
///
/// Minted SOLELY by [`admit_stage1_tcb_kernel`] after:
/// 1. Full Stage-0 `.npkg` v3 admission via [`verify_npkg_v3_embed_admitted`] (`NoStdLeanKernel`
///    `NLD1` replay, consumer statement + code binding + meaning closure + authentication + Verus
///    `GenesisCodeBoundWitness`), and
/// 2. Host-ISA W^X RX sealing via [`seal_admitted_npkg_v3_rx`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, and zero `Deserialize`.
///
/// ```compile_fail,E0451
/// # use noble_embed::npkg_v3::VerifiedNpkgV3EmbedBinding;
/// # use noble_embed::stage1_store_boot::{
/// #     Stage1AdmittedKernelHandle, Stage1DispatchPolicy, Stage1TcbRole,
/// # };
/// # use noble_verify_core::ports::SealedExecRegion;
/// # fn forge(
/// #     binding: VerifiedNpkgV3EmbedBinding,
/// #     sealed_region: SealedExecRegion,
/// # ) -> Stage1AdmittedKernelHandle {
/// Stage1AdmittedKernelHandle {
///     role: Stage1TcbRole::LmsCtRootEq,
///     symbol_name: String::from("lms_ct_root_eq_exec"),
///     package_blake3: [0u8; 32],
///     exec_text_blake3: [0u8; 32],
///     meaning_closure_blake3: [0u8; 32],
///     policy: Stage1DispatchPolicy::StrictNpkgV3Only,
///     binding,
///     sealed_region,
///     symbol_exec_offset: 0,
///     symbol_size_bytes: 3,
///     stack_bound_bytes: 0,
///     symbol_spec_id: [0u8; 32],
///     symbol_artifact_blake3: [0u8; 32],
///     verus_genesis_witness_count: 1,
/// }
/// # }
/// ```
///
/// ```compile_fail,E0451
/// # use noble_embed::stage1_store_boot::{Stage1AdmittedKernelHandle, Stage1TcbRole};
/// # fn retarget_role(handle: Stage1AdmittedKernelHandle) -> Stage1AdmittedKernelHandle {
/// Stage1AdmittedKernelHandle {
///     role: Stage1TcbRole::Blake3Compress,
///     ..handle
/// }
/// # }
/// ```
///
/// ```compile_fail,E0599
/// # use noble_embed::stage1_store_boot::Stage1AdmittedKernelHandle;
/// # fn dup(handle: Stage1AdmittedKernelHandle) -> Stage1AdmittedKernelHandle {
/// handle.clone()
/// # }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct Stage1AdmittedKernelHandle {
    role: Stage1TcbRole,
    symbol_name: String,
    package_blake3: [u8; 32],
    exec_text_blake3: [u8; 32],
    meaning_closure_blake3: [u8; 32],
    policy: Stage1DispatchPolicy,
    binding: VerifiedNpkgV3EmbedBinding,
    sealed_region: SealedExecRegion,
    symbol_exec_offset: usize,
    symbol_size_bytes: usize,
    stack_bound_bytes: u32,
    symbol_spec_id: [u8; 32],
    symbol_artifact_blake3: [u8; 32],
    verus_genesis_witness_count: usize,
}

impl Stage1AdmittedKernelHandle {
    pub const fn role(&self) -> Stage1TcbRole {
        self.role
    }

    pub fn symbol_name(&self) -> &str {
        &self.symbol_name
    }

    pub const fn package_blake3(&self) -> &[u8; 32] {
        &self.package_blake3
    }

    pub const fn exec_text_blake3(&self) -> &[u8; 32] {
        &self.exec_text_blake3
    }

    pub const fn meaning_closure_blake3(&self) -> &[u8; 32] {
        &self.meaning_closure_blake3
    }

    pub const fn policy(&self) -> Stage1DispatchPolicy {
        self.policy
    }

    pub const fn binding(&self) -> &VerifiedNpkgV3EmbedBinding {
        &self.binding
    }

    pub const fn sealed_region(&self) -> SealedExecRegion {
        self.sealed_region
    }

    pub const fn symbol_exec_offset(&self) -> usize {
        self.symbol_exec_offset
    }

    pub const fn symbol_size_bytes(&self) -> usize {
        self.symbol_size_bytes
    }

    pub const fn stack_bound_bytes(&self) -> u32 {
        self.stack_bound_bytes
    }

    pub const fn symbol_spec_id(&self) -> &[u8; 32] {
        &self.symbol_spec_id
    }

    pub const fn symbol_artifact_blake3(&self) -> &[u8; 32] {
        &self.symbol_artifact_blake3
    }

    pub const fn verus_genesis_witness_count(&self) -> usize {
        self.verus_genesis_witness_count
    }
}

/// Private-field receipt minted by [`Stage1SelfHostedTcbRegistry::hot_swap_verified`] and
/// [`Stage1SelfHostedTcbRegistry::hot_swap_verified_and_revoke`].
///
/// Zero public fields, zero `Default`, zero `Clone`, zero `Copy`, and zero `Deserialize`.
///
/// ```compile_fail,E0451
/// # use noble_embed::stage1_store_boot::{Stage1HotSwapReceipt, Stage1TcbRole};
/// # use noble_verify_core::ports::SealedExecRegion;
/// # fn forge_receipt(r: SealedExecRegion) -> Stage1HotSwapReceipt {
/// Stage1HotSwapReceipt {
///     role: Stage1TcbRole::LmsCtRootEq,
///     old_symbol_name: String::new(),
///     new_symbol_name: String::new(),
///     old_package_blake3: [0u8; 32],
///     new_package_blake3: [0u8; 32],
///     old_exec_text_blake3: [0u8; 32],
///     new_exec_text_blake3: [0u8; 32],
///     old_sealed_region: r,
///     new_sealed_region: r,
///     old_region_revoked: true,
///     generation: 2,
/// }
/// # }
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct Stage1HotSwapReceipt {
    role: Stage1TcbRole,
    old_symbol_name: String,
    new_symbol_name: String,
    old_package_blake3: [u8; 32],
    new_package_blake3: [u8; 32],
    old_exec_text_blake3: [u8; 32],
    new_exec_text_blake3: [u8; 32],
    old_sealed_region: SealedExecRegion,
    new_sealed_region: SealedExecRegion,
    old_region_revoked: bool,
    generation: u64,
}

impl Stage1HotSwapReceipt {
    pub const fn role(&self) -> Stage1TcbRole {
        self.role
    }

    pub fn old_symbol_name(&self) -> &str {
        &self.old_symbol_name
    }

    pub fn new_symbol_name(&self) -> &str {
        &self.new_symbol_name
    }

    pub const fn old_package_blake3(&self) -> &[u8; 32] {
        &self.old_package_blake3
    }

    pub const fn new_package_blake3(&self) -> &[u8; 32] {
        &self.new_package_blake3
    }

    pub const fn old_exec_text_blake3(&self) -> &[u8; 32] {
        &self.old_exec_text_blake3
    }

    pub const fn new_exec_text_blake3(&self) -> &[u8; 32] {
        &self.new_exec_text_blake3
    }

    pub const fn old_sealed_region(&self) -> SealedExecRegion {
        self.old_sealed_region
    }

    pub const fn new_sealed_region(&self) -> SealedExecRegion {
        self.new_sealed_region
    }

    pub const fn old_region_revoked(&self) -> bool {
        self.old_region_revoked
    }

    pub const fn generation(&self) -> u64 {
        self.generation
    }
}

struct MatchedStage1Symbol {
    exec_offset: usize,
    size_bytes: usize,
    stack_bound_bytes: u32,
    spec_id: [u8; 32],
    artifact_blake3: [u8; 32],
    meaning_closure_blake3: [u8; 32],
}

/// Admits and RX-seals a Stage-1 TCB kernel strictly through Stage 0's audited `.npkg` v3 funnel
/// ([`verify_npkg_v3_embed_admitted`] + [`seal_admitted_npkg_v3_rx`]).
///
/// Fails closed BEFORE allocating or sealing any executable memory if:
/// - Stage-0 admission rejects the container (tamper, missing statement/binding, meaning mismatch,
///   unauthenticated input, dev-CI key under production custody, or legacy container),
/// - `symbol_name` is absent or ambiguous for the host ISA,
/// - `symbol_name` lacks a verified non-zero meaning closure matching `policy.symbol_bindings`, or
/// - `symbol_name`'s byte range is empty or out of bounds.
pub fn admit_stage1_tcb_kernel<M: ExecMemoryPort>(
    mem: &mut M,
    role: Stage1TcbRole,
    symbol_name: &str,
    npkg_bytes: &[u8],
    auth: &NpkgV3Auth<'_>,
    policy: &NpkgV3AdmissionPolicy<'_>,
) -> Result<Stage1AdmittedKernelHandle, EmbedError> {
    let (binding, admitted) = verify_npkg_v3_embed_admitted(npkg_bytes, auth, policy)?;
    let view = admitted.view();
    let structure = view.structure();
    let verus_genesis_witness_count = admitted.verus_genesis_witness_count();

    if !binding.admitted()
        || !binding.spec_verified()
        || !binding.statement_bound()
        || !binding.code_bound()
        || !binding.authenticated()
        || verus_genesis_witness_count < 1
        || verus_genesis_witness_count != structure.symbols().len()
    {
        return Err(EmbedError::new(
            E_NPKG_V3_UNAUTHENTICATED,
            "Stage-0 .npkg v3 admission binding is incomplete or lacks full Verus witness coverage",
        ));
    }

    let host_arch = NpkgExecArch::native().ok_or_else(|| {
        EmbedError::new(
            E_NPKG_V3_EXEC_ARCH_ABSENT,
            "host architecture is not a supported native .npkg v3 target",
        )
    })?;

    let mut matched: Option<MatchedStage1Symbol> = None;
    for (sym, rep) in structure.symbols().iter().zip(view.replayed_symbols()) {
        if sym.name() != symbol_name {
            continue;
        }
        if NpkgExecArch::of_profile(rep.isa_profile()) != Some(host_arch) {
            continue;
        }
        if matched.is_some() {
            return Err(EmbedError::new(
                E_STAGE1_TCB_SYMBOL_AMBIGUOUS,
                format!(
                    "multiple host-ISA entries match Stage-1 symbol `{symbol_name}` for role `{role}`"
                ),
            ));
        }

        let obs_meaning = rep
            .kernel_report()
            .meaning_closure_blake3()
            .ok_or_else(|| {
                EmbedError::new(
                    E_STAGE1_TCB_MEANING_CLOSURE_MISSING,
                    format!("replayed Stage-1 symbol `{symbol_name}` lacks meaning_closure_blake3"),
                )
            })?;
        let zero = [0u8; 32];
        if ct_root_eq(&obs_meaning, &zero) {
            return Err(EmbedError::new(
                E_STAGE1_TCB_MEANING_CLOSURE_MISSING,
                format!("replayed Stage-1 symbol `{symbol_name}` has all-zero meaning closure"),
            ));
        }
        let binding_key = (
            rep.isa_profile().as_str().to_owned(),
            String::from(symbol_name),
        );
        let expected_binding = policy.symbol_bindings.get(&binding_key).ok_or_else(|| {
            EmbedError::new(
                E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
                format!("consumer policy missing code binding for Stage-1 symbol `{symbol_name}`"),
            )
        })?;
        if !ct_root_eq(&obs_meaning, &expected_binding.meaning_closure_blake3) {
            return Err(EmbedError::new(
                E_NPKG_V3_MEANING_CLOSURE_MISMATCH,
                format!(
                    "Stage-1 symbol `{symbol_name}` meaning closure disagreed with consumer pin"
                ),
            ));
        }

        let sym_off = usize::try_from(sym.exec_offset()).map_err(|_| {
            EmbedError::new(E_STAGE1_TCB_SYMBOL_OOB, "Stage-1 symbol offset overflow")
        })?;
        let sym_size = usize::try_from(sym.size_bytes()).map_err(|_| {
            EmbedError::new(E_STAGE1_TCB_SYMBOL_OOB, "Stage-1 symbol size overflow")
        })?;
        let sym_end = sym_off.checked_add(sym_size).ok_or_else(|| {
            EmbedError::new(E_STAGE1_TCB_SYMBOL_OOB, "Stage-1 symbol range overflow")
        })?;
        if sym_size == 0 || sym_end > structure.exec_text_slice().len() {
            return Err(EmbedError::new(
                E_STAGE1_TCB_SYMBOL_OOB,
                format!(
                    "Stage-1 symbol `{symbol_name}` range [{sym_off}..{sym_end}) exceeds exec_text ({})",
                    structure.exec_text_slice().len()
                ),
            ));
        }

        matched = Some(MatchedStage1Symbol {
            exec_offset: sym_off,
            size_bytes: sym_size,
            stack_bound_bytes: sym.stack_bound_bytes(),
            spec_id: *rep.spec_id(),
            artifact_blake3: *rep.artifact_blake3(),
            meaning_closure_blake3: obs_meaning,
        });
    }

    let MatchedStage1Symbol {
        exec_offset: symbol_exec_offset,
        size_bytes: symbol_size_bytes,
        stack_bound_bytes,
        spec_id: symbol_spec_id,
        artifact_blake3: symbol_artifact_blake3,
        meaning_closure_blake3,
    } = matched.ok_or_else(|| {
        EmbedError::new(
            E_STAGE1_TCB_SYMBOL_NOT_FOUND,
            format!(
                "admitted .npkg v3 has no host-ISA symbol `{symbol_name}` for Stage-1 role `{role}`"
            ),
        )
    })?;

    let native_image = structure
        .native_exec_image()
        .map_err(|e| EmbedError::new(e.code, e.message))?;
    let expected_native_blake3 = *blake3::hash(&native_image).as_bytes();
    let sealed_region = seal_admitted_npkg_v3_rx(mem, &admitted)?;

    let region_state = mem
        .region_state(sealed_region.region_id())
        .map_err(|e| EmbedError::new(E_STAGE1_TCB_SEAL_STATE_INVALID, e.message))?;
    if !matches!(region_state, WxPageState::RxClean) {
        return Err(EmbedError::new(
            E_STAGE1_TCB_SEAL_STATE_INVALID,
            "Stage-1 sealed RX region is not in WxPageState::RxClean",
        ));
    }
    let sym_end = symbol_exec_offset
        .checked_add(symbol_size_bytes)
        .ok_or_else(|| EmbedError::new(E_STAGE1_TCB_SYMBOL_OOB, "Stage-1 symbol end overflow"))?;
    if sym_end > sealed_region.byte_len()
        || !ct_root_eq(&sealed_region.code_blake3(), &expected_native_blake3)
    {
        return Err(EmbedError::new(
            E_STAGE1_TCB_SEAL_STATE_INVALID,
            "Stage-1 sealed RX region length or digest disagreed with admitted native image",
        ));
    }

    let package_blake3 = *binding.npkg_blake3();
    let exec_text_blake3 = *binding.exec_text_blake3();
    let _verus_kernel_witness = verify_stage1_kernel_admission_policy(
        role.verus_role_id(),
        true,
        binding.admitted()
            && binding.spec_verified()
            && binding.statement_bound()
            && binding.code_bound()
            && binding.authenticated(),
        !ct_root_eq(&exec_text_blake3, &[0u8; 32]),
        symbol_size_bytes as u64,
        verus_genesis_witness_count as u32,
    )
    .map_err(|e| {
        EmbedError::new(
            E_STAGE1_TCB_KERNEL_NOT_ADMITTED,
            format!("Verus stage1_boot_core kernel admission rejected: {e:?}"),
        )
    })?;

    Ok(Stage1AdmittedKernelHandle {
        role,
        symbol_name: String::from(symbol_name),
        package_blake3,
        exec_text_blake3,
        meaning_closure_blake3,
        policy: Stage1DispatchPolicy::StrictNpkgV3Only,
        binding,
        sealed_region,
        symbol_exec_offset,
        symbol_size_bytes,
        stack_bound_bytes,
        symbol_spec_id,
        symbol_artifact_blake3,
        verus_genesis_witness_count,
    })
}

/// Fail-closed Stage-1 self-hosted TCB kernel registry backed exclusively by Stage-0-admitted
/// [`Stage1AdmittedKernelHandle`]s.
///
/// Every lookup or dispatch for an unadmitted role fails closed with
/// [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] — zero unverified Rust fallback exists.
#[derive(Debug)]
pub struct Stage1SelfHostedTcbRegistry {
    policy: Stage1DispatchPolicy,
    kernels: BTreeMap<Stage1TcbRole, Stage1AdmittedKernelHandle>,
    generations: BTreeMap<Stage1TcbRole, u64>,
}

impl Default for Stage1SelfHostedTcbRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl Stage1SelfHostedTcbRegistry {
    /// Creates an empty Stage-1 registry under [`Stage1DispatchPolicy::StrictNpkgV3Only`].
    pub const fn new() -> Self {
        Self {
            policy: Stage1DispatchPolicy::StrictNpkgV3Only,
            kernels: BTreeMap::new(),
            generations: BTreeMap::new(),
        }
    }

    pub const fn policy(&self) -> Stage1DispatchPolicy {
        self.policy
    }

    pub fn installed_count(&self) -> usize {
        self.kernels.len()
    }

    pub fn is_role_admitted(&self, role: Stage1TcbRole) -> bool {
        self.kernels.contains_key(&role)
    }

    pub fn role_generation(&self, role: Stage1TcbRole) -> Option<u64> {
        self.generations.get(&role).copied()
    }

    /// Installs a Stage-0-admitted [`Stage1AdmittedKernelHandle`] for its declared role.
    ///
    /// Rejects duplicate installation with [`E_STAGE1_TCB_ROLE_ALREADY_INSTALLED`]; active roles
    /// must be replaced explicitly through [`Self::hot_swap_verified`] or
    /// [`Self::hot_swap_verified_and_revoke`].
    pub fn install_verified(
        &mut self,
        handle: Stage1AdmittedKernelHandle,
    ) -> Result<(), EmbedError> {
        match handle.policy {
            Stage1DispatchPolicy::StrictNpkgV3Only => {}
        }
        if !handle.binding.admitted() || !handle.binding.spec_verified() {
            return Err(EmbedError::new(
                E_NPKG_V3_UNAUTHENTICATED,
                "refusing to install non-admitted Stage-1 kernel handle",
            ));
        }
        let role = handle.role;
        if self.kernels.contains_key(&role) {
            return Err(EmbedError::new(
                E_STAGE1_TCB_ROLE_ALREADY_INSTALLED,
                format!(
                    "Stage-1 role `{role}` is already installed; use hot_swap_verified to replace"
                ),
            ));
        }
        let _ = self.kernels.insert(role, handle);
        let _ = self.generations.insert(role, 1);
        Ok(())
    }

    /// Atomically replaces an already-installed Stage-1 role with a freshly Stage-0-admitted
    /// handle and returns a [`Stage1HotSwapReceipt`] carrying the displaced [`SealedExecRegion`].
    pub fn hot_swap_verified(
        &mut self,
        handle: Stage1AdmittedKernelHandle,
    ) -> Result<Stage1HotSwapReceipt, EmbedError> {
        match handle.policy {
            Stage1DispatchPolicy::StrictNpkgV3Only => {}
        }
        if !handle.binding.admitted() || !handle.binding.spec_verified() {
            return Err(EmbedError::new(
                E_NPKG_V3_UNAUTHENTICATED,
                "refusing to hot-swap non-admitted Stage-1 kernel handle",
            ));
        }
        let role = handle.role;
        let cur_gen = self.generations.get(&role).copied().ok_or_else(|| {
            EmbedError::new(
                E_STAGE1_TCB_ROLE_NOT_INSTALLED_FOR_HOTSWAP,
                format!("Stage-1 role `{role}` is not installed; install_verified first"),
            )
        })?;
        let next_gen = cur_gen.checked_add(1).ok_or_else(|| {
            EmbedError::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                "Stage-1 role generation overflow",
            )
        })?;
        let new_symbol_name = handle.symbol_name.clone();
        let new_package_blake3 = handle.package_blake3;
        let new_exec_text_blake3 = handle.exec_text_blake3;
        let new_sealed_region = handle.sealed_region;

        let old = self.kernels.insert(role, handle).ok_or_else(|| {
            EmbedError::new(
                E_STAGE1_TCB_ROLE_NOT_INSTALLED_FOR_HOTSWAP,
                format!("Stage-1 role `{role}` disappeared before hot-swap"),
            )
        })?;
        let _ = self.generations.insert(role, next_gen);

        Ok(Stage1HotSwapReceipt {
            role,
            old_symbol_name: old.symbol_name,
            new_symbol_name,
            old_package_blake3: old.package_blake3,
            new_package_blake3,
            old_exec_text_blake3: old.exec_text_blake3,
            new_exec_text_blake3,
            old_sealed_region: old.sealed_region,
            new_sealed_region,
            old_region_revoked: false,
            generation: next_gen,
        })
    }

    /// Atomically replaces an installed Stage-1 role AND immediately revokes the displaced RX
    /// region to `GuardUnmapped` via [`RevocableExecMemoryPort`].
    ///
    /// Verifies the replacement region is `WxPageState::RxClean` and revokes the old region
    /// before mutating the registry so any error leaves the incumbent intact.
    pub fn hot_swap_verified_and_revoke<M: RevocableExecMemoryPort>(
        &mut self,
        mem: &mut M,
        handle: Stage1AdmittedKernelHandle,
    ) -> Result<Stage1HotSwapReceipt, EmbedError> {
        match handle.policy {
            Stage1DispatchPolicy::StrictNpkgV3Only => {}
        }
        if !handle.binding.admitted() || !handle.binding.spec_verified() {
            return Err(EmbedError::new(
                E_NPKG_V3_UNAUTHENTICATED,
                "refusing to hot-swap non-admitted Stage-1 kernel handle",
            ));
        }
        let role = handle.role;
        let old_region = self
            .kernels
            .get(&role)
            .ok_or_else(|| {
                EmbedError::new(
                    E_STAGE1_TCB_ROLE_NOT_INSTALLED_FOR_HOTSWAP,
                    format!("Stage-1 role `{role}` is not installed; install_verified first"),
                )
            })?
            .sealed_region;
        let cur_gen = self.generations.get(&role).copied().ok_or_else(|| {
            EmbedError::new(
                E_STAGE1_TCB_ROLE_NOT_INSTALLED_FOR_HOTSWAP,
                format!("Stage-1 role `{role}` generation missing"),
            )
        })?;
        let next_gen = cur_gen.checked_add(1).ok_or_else(|| {
            EmbedError::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                "Stage-1 role generation overflow",
            )
        })?;
        let new_state = mem
            .region_state(handle.sealed_region.region_id())
            .map_err(|e| EmbedError::new(E_STAGE1_TCB_SEAL_STATE_INVALID, e.message))?;
        if !matches!(new_state, WxPageState::RxClean) {
            return Err(EmbedError::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                "replacement Stage-1 kernel region is not WxPageState::RxClean",
            ));
        }

        mem.revoke_rx_region(old_region)
            .map_err(|e| EmbedError::new(E_STAGE1_TCB_REVOKE_FAILED, e.message))?;

        let _verus_cutover_witness = verify_stage1_hotswap_cutover_policy(
            role.verus_role_id(),
            handle.role.verus_role_id(),
            cur_gen,
            next_gen,
            true,
            matches!(new_state, WxPageState::RxClean) && handle.binding.admitted(),
            handle.symbol_size_bytes as u64,
        )
        .map_err(|e| {
            EmbedError::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                format!("Verus stage1_boot_core cutover rejected: {e:?}"),
            )
        })?;

        let new_symbol_name = handle.symbol_name.clone();
        let new_package_blake3 = handle.package_blake3;
        let new_exec_text_blake3 = handle.exec_text_blake3;
        let new_sealed_region = handle.sealed_region;

        let old = self.kernels.insert(role, handle).ok_or_else(|| {
            EmbedError::new(
                E_STAGE1_TCB_ROLE_NOT_INSTALLED_FOR_HOTSWAP,
                format!("Stage-1 role `{role}` disappeared before atomic swap"),
            )
        })?;
        let _ = self.generations.insert(role, next_gen);

        Ok(Stage1HotSwapReceipt {
            role,
            old_symbol_name: old.symbol_name,
            new_symbol_name,
            old_package_blake3: old.package_blake3,
            new_package_blake3,
            old_exec_text_blake3: old.exec_text_blake3,
            new_exec_text_blake3,
            old_sealed_region: old.sealed_region,
            new_sealed_region,
            old_region_revoked: true,
            generation: next_gen,
        })
    }

    /// Looks up the Stage-0-admitted handle for `role`, failing closed with
    /// [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if the role was never admitted.
    pub fn lookup_verified(
        &self,
        role: Stage1TcbRole,
    ) -> Result<&Stage1AdmittedKernelHandle, EmbedError> {
        match self.policy {
            Stage1DispatchPolicy::StrictNpkgV3Only => {}
        }
        self.kernels.get(&role).ok_or_else(|| {
            EmbedError::new(
                E_STAGE1_TCB_KERNEL_NOT_ADMITTED,
                format!("Stage-1 TCB role `{role}` is not Stage-0-admitted (zero Rust fallback)"),
            )
        })
    }

    /// Dispatches a Stage-0-admitted, `WxPageState::RxClean` 4-arg StoreWorld kernel via `mem`.
    ///
    /// Fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if `role` is not installed, or
    /// [`E_STAGE1_TCB_SEAL_STATE_INVALID`] if its sealed RX region is no longer `RxClean`.
    pub fn execute_admitted_4arg<M: Stage1SealedExec4ArgPort>(
        &self,
        role: Stage1TcbRole,
        mem: &M,
        args: &mut Stage1CallArgs<'_>,
    ) -> Result<i64, EmbedError> {
        let handle = self.lookup_verified(role)?;
        match handle.policy {
            Stage1DispatchPolicy::StrictNpkgV3Only => {}
        }
        if !handle.binding.admitted() || !handle.binding.spec_verified() {
            return Err(EmbedError::new(
                E_NPKG_V3_UNAUTHENTICATED,
                "Stage-1 kernel handle is not spec_verified/admitted",
            ));
        }
        let region_state = mem
            .region_state(handle.sealed_region.region_id())
            .map_err(|e| EmbedError::new(E_STAGE1_TCB_SEAL_STATE_INVALID, e.message))?;
        if !matches!(region_state, WxPageState::RxClean) {
            return Err(EmbedError::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                format!("Stage-1 role `{role}` sealed RX region is not WxPageState::RxClean"),
            ));
        }
        let _verus_dispatch_witness = verify_stage1_dispatch_frame_policy(
            role.verus_role_id(),
            matches!(region_state, WxPageState::RxClean),
            true,
            args.buf1.len() as u64,
            args.buf0.len() as u64,
            1,
        )
        .map_err(|e| {
            EmbedError::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                format!("Verus stage1_boot_core dispatch frame rejected: {e:?}"),
            )
        })?;
        mem.invoke_sealed_4arg(
            handle.sealed_region,
            handle.symbol_exec_offset,
            handle.symbol_size_bytes,
            args,
        )
    }

    /// Admits, RX-seals, installs, and immediately dispatches a Stage-1 TCB kernel in one
    /// fail-closed Stage-0 -> Stage-1 boot call.
    pub fn seal_and_dispatch_4arg<M: Stage1SealedExec4ArgPort>(
        &mut self,
        mem: &mut M,
        pkg: &Stage1BootPackage<'_>,
        args: &mut Stage1CallArgs<'_>,
    ) -> Result<i64, EmbedError> {
        let Stage1BootPackage {
            role,
            symbol_name,
            npkg_bytes,
            auth,
            policy,
        } = *pkg;
        let handle = admit_stage1_tcb_kernel(mem, role, symbol_name, npkg_bytes, auth, policy)?;
        self.install_verified(handle)?;
        self.execute_admitted_4arg(role, mem, args)
    }

    /// Dispatches the Stage-0-admitted `CicPolicyGate` `.nssa` kernel (`tcb_cic_policy_gate`)
    /// over a 128-byte POD policy record staged into `%io[0..128)`.
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] when
    /// [`Stage1TcbRole::CicPolicyGate`] has not been Stage-0-admitted (ZERO Rust fallback),
    /// verifies read-only `%io` immutability after sealed RX execution, and returns the kernel's
    /// `i64` verdict (`0` = ADMIT, exact negative `CoreCicPolicyError` / `-44` code on denial).
    pub fn dispatch_cic_policy_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        op: i64,
        req_pod_128: &[u8; 128],
    ) -> Result<i64, EmbedError> {
        let _ = self.lookup_verified(Stage1TcbRole::CicPolicyGate)?;
        let mut ctx = [0u8; 256];
        let mut io = [0u8; 256];
        io[..128].copy_from_slice(req_pod_128);
        let mut args = Stage1CallArgs {
            buf0: &mut ctx,
            buf1: &mut io,
            op,
            arg: 128,
        };
        let rc = self.execute_admitted_4arg(Stage1TcbRole::CicPolicyGate, port, &mut args)?;
        verify_stage1_io_immutable(&io, req_pod_128)?;
        Ok(rc)
    }

    fn dispatch_wire_4k<P: Stage1SealedExec4ArgPort>(
        &self,
        role: Stage1TcbRole,
        port: &P,
        wire: &[u8],
    ) -> Result<(i64, [u8; 256]), EmbedError> {
        let _ = self.lookup_verified(role)?;
        if wire.len() > STAGE1_WIRE_IO_MAX_BYTES {
            return Err(EmbedError::new(
                E_STAGE1_TCB_INPUT_TOO_LARGE,
                format!(
                    "Stage-1 {role} input length {} exceeds {} bytes",
                    wire.len(),
                    STAGE1_WIRE_IO_MAX_BYTES
                ),
            ));
        }
        let wire_len_i64 = i64::try_from(wire.len()).map_err(|_| {
            EmbedError::new(
                E_STAGE1_TCB_INPUT_TOO_LARGE,
                format!("Stage-1 {role} length overflow"),
            )
        })?;
        let mut ctx = [0u8; 256];
        let mut io = vec![0u8; STAGE1_WIRE_IO_MAX_BYTES];
        io[..wire.len()].copy_from_slice(wire);
        let mut args = Stage1CallArgs {
            buf0: &mut ctx,
            buf1: &mut io,
            op: 0,
            arg: wire_len_i64,
        };
        let rc = self.execute_admitted_4arg(role, port, &mut args)?;
        verify_stage1_io_immutable(&io, wire)?;
        Ok((rc, ctx))
    }

    /// Dispatches the Stage-0-admitted `NpkgV3HeaderCheck` `.nssa` kernel
    /// (`tcb_npkg_v3_header_check`) over `pkg_bytes` (`<= 4096` bytes).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted
    /// (ZERO Rust fallback) or [`E_STAGE1_TCB_INPUT_TOO_LARGE`] if `pkg_bytes.len() > 4096`,
    /// verifies read-only `%io` immutability, and returns `(rc, sym_count, total_rx_bytes)`
    /// decoded from `%ctx[0..16)`.
    pub fn dispatch_npkg_v3_header_check<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        pkg_bytes: &[u8],
    ) -> Result<(i64, u64, u64), EmbedError> {
        let (rc, ctx) = self.dispatch_wire_4k(Stage1TcbRole::NpkgV3HeaderCheck, port, pkg_bytes)?;
        Ok((
            rc,
            decode_stage1_ctx_u64_le(&ctx, 0)?,
            decode_stage1_ctx_u64_le(&ctx, 8)?,
        ))
    }

    /// Dispatches the Stage-0-admitted `Nld1HeaderCheck` `.nssa` kernel (`tcb_nld1_header_check`)
    /// over `nld1_bytes` (`<= 4096` bytes).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted
    /// (ZERO Rust fallback) or [`E_STAGE1_TCB_INPUT_TOO_LARGE`] if `nld1_bytes.len() > 4096`,
    /// verifies read-only `%io` immutability, and returns
    /// `(rc, decl_count, node_count, payload_off)` decoded from `%ctx[0..24)`.
    pub fn dispatch_nld1_header_check<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        nld1_bytes: &[u8],
    ) -> Result<(i64, u64, u64, u64), EmbedError> {
        let (rc, ctx) = self.dispatch_wire_4k(Stage1TcbRole::Nld1HeaderCheck, port, nld1_bytes)?;
        Ok((
            rc,
            decode_stage1_ctx_u64_le(&ctx, 0)?,
            decode_stage1_ctx_u64_le(&ctx, 8)?,
            decode_stage1_ctx_u64_le(&ctx, 16)?,
        ))
    }

    fn dispatch_fixed_frame_512<P: Stage1SealedExec4ArgPort>(
        &self,
        role: Stage1TcbRole,
        port: &P,
        frame: &[u8],
    ) -> Result<(i64, u64, u64), EmbedError> {
        let _ = self.lookup_verified(role)?;
        let frame_len_i64 = i64::try_from(frame.len()).map_err(|_| {
            EmbedError::new(
                E_STAGE1_TCB_INPUT_TOO_LARGE,
                format!("Stage-1 {role} frame length overflow"),
            )
        })?;
        let mut out = [0u8; 64];
        let mut io = [0u8; 512];
        let dst = io.get_mut(..frame.len()).ok_or_else(|| {
            EmbedError::new(
                E_STAGE1_TCB_INPUT_TOO_LARGE,
                format!(
                    "Stage-1 {role} frame length {} exceeds 512 bytes",
                    frame.len()
                ),
            )
        })?;
        dst.copy_from_slice(frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut io,
            op: 0,
            arg: frame_len_i64,
        };
        let rc = self.execute_admitted_4arg(role, port, &mut args)?;
        verify_stage1_io_immutable(&io, frame)?;
        let out_status = decode_stage1_ctx_u64_le(&out, 0)?;
        if out_status != u64::from_le_bytes(rc.to_le_bytes()) {
            return Err(EmbedError::new(
                E_STAGE1_TCB_SEAL_STATE_INVALID,
                format!("Stage-1 {role} decision header status disagreed with return code"),
            ));
        }
        Ok((
            rc,
            decode_stage1_ctx_u64_le(&out, 8)?,
            decode_stage1_ctx_u64_le(&out, 16)?,
        ))
    }

    /// Dispatches the Stage-0-admitted `LmsEnvelopeGate` `.nssa` kernel (`tcb_lms_envelope_gate`)
    /// over a typed [`Stage1LmsEnvelopeInput`] strictly under
    /// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted,
    /// verifies read-only `%in` immutability and `%out[0..8)` status agreement, and returns
    /// `(rc, tree_height, leaf_index_q)` decoded from `%out[0..24)`.
    pub fn dispatch_stage1_lms_envelope_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        input: &Stage1LmsEnvelopeInput,
    ) -> Result<(i64, u64, u64), EmbedError> {
        let env = encode_stage1_lms_envelope(input);
        self.dispatch_fixed_frame_512(Stage1TcbRole::LmsEnvelopeGate, port, &env)
    }

    /// Dispatches the Stage-0-admitted `NssaDefInitGate` `.nssa` kernel (`tcb_nssa_definit_gate`)
    /// over a typed [`Stage1NssaDefInitInput`] strictly under
    /// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted,
    /// verifies read-only `%in` immutability and `%out[0..8)` status agreement, and returns
    /// `(rc, claimed_join_mask, total_params)` decoded from `%out[0..24)`.
    pub fn dispatch_stage1_nssa_definit_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        input: &Stage1NssaDefInitInput,
    ) -> Result<(i64, u64, u64), EmbedError> {
        let frame = encode_stage1_nssa_definit(input);
        self.dispatch_fixed_frame_512(Stage1TcbRole::NssaDefInitGate, port, &frame)
    }

    /// Dispatches the Stage-0-admitted `ElfPvhGate` `.nssa` kernel (`tcb_elf_pvh_gate`)
    /// over a static-PVH ELF64 image buffer (`<= 4096` bytes) strictly under
    /// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback, routed through Verus
    /// `stage1_boot_core`).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted
    /// or [`E_STAGE1_TCB_INPUT_TOO_LARGE`] if `elf_bytes.len() > 4096`, verifies read-only `%inp`
    /// immutability after sealed RX execution, and returns [`Stage1ElfPvhSummary`] decoded from
    /// `%out[0..24)` (`pt_load_count`, `rx_load_count`, `entry_vaddr`).
    pub fn dispatch_stage1_elf_pvh_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        elf_bytes: &[u8],
    ) -> Result<Stage1ElfPvhSummary, EmbedError> {
        let _ = self.lookup_verified(Stage1TcbRole::ElfPvhGate)?;
        if elf_bytes.len() > STAGE1_WIRE_IO_MAX_BYTES {
            return Err(EmbedError::new(
                E_STAGE1_TCB_INPUT_TOO_LARGE,
                format!(
                    "Stage-1 {} input length {} exceeds {} bytes",
                    Stage1TcbRole::ElfPvhGate,
                    elf_bytes.len(),
                    STAGE1_WIRE_IO_MAX_BYTES
                ),
            ));
        }
        let in_len_i64 = i64::try_from(elf_bytes.len()).map_err(|_| {
            EmbedError::new(
                E_STAGE1_TCB_INPUT_TOO_LARGE,
                format!("Stage-1 {} length overflow", Stage1TcbRole::ElfPvhGate),
            )
        })?;
        let mut out = [0u8; 512];
        let mut inp = vec![0u8; STAGE1_WIRE_IO_MAX_BYTES];
        inp[..elf_bytes.len()].copy_from_slice(elf_bytes);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut inp,
            op: in_len_i64,
            arg: 0,
        };
        let status = self.execute_admitted_4arg(Stage1TcbRole::ElfPvhGate, port, &mut args)?;
        verify_stage1_io_immutable(&inp, elf_bytes)?;
        Ok(Stage1ElfPvhSummary {
            status,
            pt_load_count: decode_stage1_ctx_u64_le(&out, 0)?,
            rx_load_count: decode_stage1_ctx_u64_le(&out, 8)?,
            entry_vaddr: decode_stage1_ctx_u64_le(&out, 16)?,
        })
    }

    fn dispatch_out512_in512_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        role: Stage1TcbRole,
        port: &P,
        frame: &[u8],
    ) -> Result<(i64, u64, u64, u64), EmbedError> {
        let _ = self.lookup_verified(role)?;
        let in_len_i64 = i64::try_from(frame.len()).map_err(|_| {
            EmbedError::new(
                E_STAGE1_TCB_INPUT_TOO_LARGE,
                format!("Stage-1 {role} frame length overflow"),
            )
        })?;
        let mut out = [0u8; 512];
        let mut inp = [0u8; 512];
        let dst = inp.get_mut(..frame.len()).ok_or_else(|| {
            EmbedError::new(
                E_STAGE1_TCB_INPUT_TOO_LARGE,
                format!(
                    "Stage-1 {role} frame length {} exceeds 512 bytes",
                    frame.len()
                ),
            )
        })?;
        dst.copy_from_slice(frame);
        let mut args = Stage1CallArgs {
            buf0: &mut out,
            buf1: &mut inp,
            op: in_len_i64,
            arg: 0,
        };
        let status = self.execute_admitted_4arg(role, port, &mut args)?;
        verify_stage1_io_immutable(&inp, frame)?;
        Ok((
            status,
            decode_stage1_ctx_u64_le(&out, 0)?,
            decode_stage1_ctx_u64_le(&out, 8)?,
            decode_stage1_ctx_u64_le(&out, 16)?,
        ))
    }

    /// Dispatches the Stage-0-admitted `WxSealGate` `.nssa` kernel (`tcb_wx_seal_gate`)
    /// over a typed [`Stage1WxSealInput`] strictly under
    /// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback, routed through Verus
    /// `stage1_boot_core`).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted,
    /// verifies read-only `%inp` immutability after sealed RX execution, and returns
    /// [`Stage1WxSealSummary`] decoded from `%out[0..24)`.
    pub fn dispatch_stage1_wx_seal_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        input: &Stage1WxSealInput,
    ) -> Result<Stage1WxSealSummary, EmbedError> {
        let frame = encode_stage1_wx_seal(input);
        let (status, next_state, region_pages, sym_end) =
            self.dispatch_out512_in512_gate(Stage1TcbRole::WxSealGate, port, &frame)?;
        Ok(Stage1WxSealSummary {
            status,
            next_state,
            region_pages,
            sym_end,
        })
    }

    /// Dispatches the Stage-0-admitted `ManifestPinGate` `.nssa` kernel (`tcb_manifest_pin_gate`)
    /// over a typed [`Stage1ManifestPinInput`] strictly under
    /// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback, routed through Verus
    /// `stage1_boot_core`).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted,
    /// verifies read-only `%inp` immutability after sealed RX execution, and returns
    /// [`Stage1ManifestPinSummary`] decoded from `%out[0..24)`.
    pub fn dispatch_stage1_manifest_pin_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        input: &Stage1ManifestPinInput,
    ) -> Result<Stage1ManifestPinSummary, EmbedError> {
        let frame = encode_stage1_manifest_pin(input);
        let (status, entry_count, host_isa_id, verified_flag) =
            self.dispatch_out512_in512_gate(Stage1TcbRole::ManifestPinGate, port, &frame)?;
        Ok(Stage1ManifestPinSummary {
            status,
            entry_count,
            host_isa_id,
            verified_flag,
        })
    }

    /// Dispatches the Stage-0-admitted `LinkedSubsumptionGate` `.nssa` kernel
    /// (`tcb_linked_subsumption_gate`) over a typed [`Stage1LinkedSubsumptionInput`] strictly
    /// under [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback, routed through Verus
    /// `stage1_boot_core`).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted,
    /// verifies read-only `%inp` immutability after sealed RX execution, and returns
    /// [`Stage1LinkedSubsumptionSummary`] decoded from `%out[0..24)`.
    pub fn dispatch_stage1_linked_subsumption_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        input: &Stage1LinkedSubsumptionInput,
    ) -> Result<Stage1LinkedSubsumptionSummary, EmbedError> {
        let frame = encode_stage1_linked_subsumption(input);
        let (status, new_gen, new_stack_bytes, call_depth) =
            self.dispatch_out512_in512_gate(Stage1TcbRole::LinkedSubsumptionGate, port, &frame)?;
        Ok(Stage1LinkedSubsumptionSummary {
            status,
            new_gen,
            new_stack_bytes,
            call_depth,
        })
    }

    /// Dispatches the Stage-0-admitted `OptionBCustodyGate` `.nssa` kernel
    /// (`tcb_option_b_custody_gate`) over a typed [`Stage1OptionBCustodyInput`] strictly under
    /// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback, routed through Verus
    /// `stage1_boot_core`).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted,
    /// verifies read-only `%inp` immutability after sealed RX execution, and returns
    /// [`Stage1OptionBCustodySummary`] decoded from `%out[0..24)`.
    pub fn dispatch_stage1_option_b_custody_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        input: &Stage1OptionBCustodyInput,
    ) -> Result<Stage1OptionBCustodySummary, EmbedError> {
        let frame = encode_stage1_option_b_custody(input);
        let (status, nanoda_decls, con_ron_decls, con_ron_jobs) =
            self.dispatch_out512_in512_gate(Stage1TcbRole::OptionBCustodyGate, port, &frame)?;
        Ok(Stage1OptionBCustodySummary {
            status,
            nanoda_decls,
            con_ron_decls,
            con_ron_jobs,
        })
    }

    /// Dispatches the Stage-0-admitted `ResourceBoundGate` `.nssa` kernel
    /// (`tcb_resource_bound_gate`) over a typed [`Stage1ResourceBoundInput`] strictly under
    /// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback, routed through Verus
    /// `stage1_boot_core`).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted,
    /// verifies read-only `%inp` immutability after sealed RX execution, and returns
    /// [`Stage1ResourceBoundSummary`] decoded from `%out[0..24)`.
    pub fn dispatch_stage1_resource_bound_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        input: &Stage1ResourceBoundInput,
    ) -> Result<Stage1ResourceBoundSummary, EmbedError> {
        let frame = encode_stage1_resource_bound(input);
        let (status, composed_steps, composed_stack_bytes, composed_call_depth) =
            self.dispatch_out512_in512_gate(Stage1TcbRole::ResourceBoundGate, port, &frame)?;
        Ok(Stage1ResourceBoundSummary {
            status,
            composed_steps,
            composed_stack_bytes,
            composed_call_depth,
        })
    }

    /// Dispatches the Stage-0-admitted `SandboxPolicyGate` `.nssa` kernel
    /// (`tcb_sandbox_policy_gate`) over a typed [`Stage1SandboxPolicyInput`] strictly under
    /// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback, routed through Verus
    /// `stage1_boot_core`).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted,
    /// verifies read-only `%inp` immutability after sealed RX execution, and returns
    /// [`Stage1SandboxPolicySummary`] decoded from `%out[0..24)`.
    pub fn dispatch_stage1_sandbox_policy_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        input: &Stage1SandboxPolicyInput,
    ) -> Result<Stage1SandboxPolicySummary, EmbedError> {
        let frame = encode_stage1_sandbox_policy(input);
        let (status, cpu_seconds_cap, wall_timeout_ms, ro_mount_mask) =
            self.dispatch_out512_in512_gate(Stage1TcbRole::SandboxPolicyGate, port, &frame)?;
        Ok(Stage1SandboxPolicySummary {
            status,
            cpu_seconds_cap,
            wall_timeout_ms,
            ro_mount_mask,
        })
    }

    /// Dispatches the Stage-0-admitted `WasmT2AdmitGate` `.nssa` kernel
    /// (`tcb_wasm_t2_admit_gate`) over a typed [`Stage1WasmT2AdmitInput`] strictly under
    /// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback, routed through Verus
    /// `stage1_boot_core`).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted,
    /// verifies read-only `%inp` immutability after sealed RX execution, and returns
    /// [`Stage1WasmT2AdmitSummary`] decoded from `%out[0..24)`.
    pub fn dispatch_stage1_wasm_t2_admit_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        input: &Stage1WasmT2AdmitInput,
    ) -> Result<Stage1WasmT2AdmitSummary, EmbedError> {
        let frame = encode_stage1_wasm_t2_admit(input);
        let (status, module_len, execution_tier, required_residual_mask) =
            self.dispatch_out512_in512_gate(Stage1TcbRole::WasmT2AdmitGate, port, &frame)?;
        Ok(Stage1WasmT2AdmitSummary {
            status,
            module_len,
            execution_tier,
            required_residual_mask,
        })
    }

    /// Dispatches the Stage-0-admitted `ReceiptQuorumGate` `.nssa` kernel
    /// (`tcb_receipt_quorum_gate`) over a typed [`Stage1ReceiptQuorumInput`] strictly under
    /// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback, routed through Verus
    /// `stage1_boot_core`).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted,
    /// verifies read-only `%inp` immutability after sealed RX execution, and returns
    /// [`Stage1ReceiptQuorumSummary`] decoded from `%out[0..24)`.
    pub fn dispatch_stage1_receipt_quorum_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        input: &Stage1ReceiptQuorumInput,
    ) -> Result<Stage1ReceiptQuorumSummary, EmbedError> {
        let frame = encode_stage1_receipt_quorum(input);
        let (status, observed_depth_rank, con_ron_decls, vermilion_audited_obligations) =
            self.dispatch_out512_in512_gate(Stage1TcbRole::ReceiptQuorumGate, port, &frame)?;
        Ok(Stage1ReceiptQuorumSummary {
            status,
            observed_depth_rank,
            con_ron_decls,
            vermilion_audited_obligations,
        })
    }

    /// Dispatches the Stage-0-admitted `PilotBindingGate` `.nssa` kernel
    /// (`tcb_pilot_binding_gate`) over a typed [`Stage1PilotBindingInput`] strictly under
    /// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback, routed through Verus
    /// `stage1_boot_core`).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted,
    /// verifies read-only `%inp` immutability after sealed RX execution, and returns
    /// [`Stage1PilotBindingSummary`] decoded from `%out[0..24)`.
    pub fn dispatch_stage1_pilot_binding_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        input: &Stage1PilotBindingInput,
    ) -> Result<Stage1PilotBindingSummary, EmbedError> {
        let frame = encode_stage1_pilot_binding(input);
        let (status, verification_tier, host_isa_wire_id, required_residual_mask) =
            self.dispatch_out512_in512_gate(Stage1TcbRole::PilotBindingGate, port, &frame)?;
        Ok(Stage1PilotBindingSummary {
            status,
            verification_tier,
            host_isa_wire_id,
            required_residual_mask,
        })
    }

    /// Dispatches the Stage-0-admitted `OsRolesGate` `.nssa` kernel (`tcb_os_roles_gate`) over a
    /// typed [`Stage1OsRolesInput`] strictly under [`Stage1DispatchPolicy::StrictNpkgV3Only`]
    /// (ZERO Rust fallback, routed through Verus `stage1_boot_core`).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted,
    /// verifies read-only `%inp` immutability after sealed RX execution, and returns
    /// [`Stage1OsRolesSummary`] decoded from `%out[0..24)`.
    pub fn dispatch_stage1_os_roles_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        input: &Stage1OsRolesInput,
    ) -> Result<Stage1OsRolesSummary, EmbedError> {
        let frame = encode_stage1_os_roles(input);
        let (status, total_arity, callee_count, defined_mask) =
            self.dispatch_out512_in512_gate(Stage1TcbRole::OsRolesGate, port, &frame)?;
        Ok(Stage1OsRolesSummary {
            status,
            total_arity,
            callee_count,
            defined_mask,
        })
    }

    /// Dispatches the Stage-0-admitted `ClaimRegistryGate` `.nssa` kernel
    /// (`tcb_claim_registry_gate`) over a typed [`Stage1ClaimRegistryInput`] strictly under
    /// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback, routed through Verus
    /// `stage1_boot_core`).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted,
    /// verifies read-only `%inp` immutability after sealed RX execution, and returns
    /// [`Stage1ClaimRegistrySummary`] decoded from `%out[0..24)`.
    pub fn dispatch_stage1_claim_registry_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        input: &Stage1ClaimRegistryInput,
    ) -> Result<Stage1ClaimRegistrySummary, EmbedError> {
        let frame = encode_stage1_claim_registry(input);
        let (status, total_node_count, dep_count, vermilion_passed_obligations) =
            self.dispatch_out512_in512_gate(Stage1TcbRole::ClaimRegistryGate, port, &frame)?;
        Ok(Stage1ClaimRegistrySummary {
            status,
            total_node_count,
            dep_count,
            vermilion_passed_obligations,
        })
    }

    /// Dispatches the Stage-0-admitted `BinaryDeltaGate` `.nssa` kernel
    /// (`tcb_binary_delta_gate`) over a typed [`Stage1BinaryDeltaInput`] strictly under
    /// [`Stage1DispatchPolicy::StrictNpkgV3Only`] (ZERO Rust fallback, routed through Verus
    /// `stage1_boot_core`).
    ///
    /// Strictly fails closed with [`E_STAGE1_TCB_KERNEL_NOT_ADMITTED`] if not Stage-0-admitted,
    /// verifies read-only `%inp` immutability after sealed RX execution, and returns
    /// [`Stage1BinaryDeltaSummary`] decoded from `%out[0..24)`.
    pub fn dispatch_stage1_binary_delta_gate<P: Stage1SealedExec4ArgPort>(
        &self,
        port: &P,
        input: &Stage1BinaryDeltaInput,
    ) -> Result<Stage1BinaryDeltaSummary, EmbedError> {
        let frame = encode_stage1_binary_delta(input);
        let (status, decls_count, total_table_entries, declared_payload_len) =
            self.dispatch_out512_in512_gate(Stage1TcbRole::BinaryDeltaGate, port, &frame)?;
        Ok(Stage1BinaryDeltaSummary {
            status,
            decls_count,
            total_table_entries,
            declared_payload_len,
        })
    }
}

fn verify_stage1_io_immutable(io: &[u8], expected_prefix: &[u8]) -> Result<(), EmbedError> {
    let prefix = io.get(..expected_prefix.len()).ok_or_else(|| {
        EmbedError::new(
            E_STAGE1_TCB_IO_MUTATED,
            "Stage-1 %io buffer shorter than staged input prefix",
        )
    })?;
    let tail = io.get(expected_prefix.len()..).ok_or_else(|| {
        EmbedError::new(
            E_STAGE1_TCB_IO_MUTATED,
            "Stage-1 %io buffer tail slice out of bounds",
        )
    })?;
    if prefix != expected_prefix || tail.iter().any(|&b| b != 0) {
        return Err(EmbedError::new(
            E_STAGE1_TCB_IO_MUTATED,
            "Stage-1 TCB kernel violated read-only %io immutability contract",
        ));
    }
    Ok(())
}

fn decode_stage1_ctx_u64_le(ctx: &[u8], offset: usize) -> Result<u64, EmbedError> {
    let end = offset.checked_add(8).ok_or_else(|| {
        EmbedError::new(
            E_STAGE1_TCB_SEAL_STATE_INVALID,
            "Stage-1 %ctx u64 offset overflow",
        )
    })?;
    let slice = ctx.get(offset..end).ok_or_else(|| {
        EmbedError::new(
            E_STAGE1_TCB_SEAL_STATE_INVALID,
            "Stage-1 %ctx u64 slice out of bounds",
        )
    })?;
    let bytes: [u8; 8] = slice.try_into().map_err(|_| {
        EmbedError::new(
            E_STAGE1_TCB_SEAL_STATE_INVALID,
            "Stage-1 %ctx u64 length mismatch",
        )
    })?;
    Ok(u64::from_le_bytes(bytes))
}
