#![forbid(unsafe_code)]
//! NOS-3 Part B: Zero-C11, Zero-Clang, Zero-`ld.lld` Pure Noble PVH OS Linker.
//!
//! Compiles `kernels/os/os_pure_kernel.nssa` and all 7 certified Pure Noble OS `StoreWorld`
//! callees (`os_cap_arena`, `os_shell_parse`, `os_linear_ring`, `os_cafs_engine`,
//! `os_kv_engine`, `os_mesh_proto`, `os_sip_exec`) directly to exact Lean-proved x86-64
//! machine bytes (`41,219 B`, `raw_linked_text_blake3 =
//! c1163e6918242dc0a9d29fe628b78fdb4e9d90d790d2c3ce8c301c51a484b191`), prepends a tiny
//! pure-Rust x86-64 PVH + 4 KiB hardware W^X + COM1 serial + VM poweroff trampoline
//! (`< 512 B`), and emits a complete, standalone, loader-view-clean PVH ELF64 binary
//! directly in pure Rust — with **ZERO** C11 lines, **ZERO** Clang invocations, and
//! **ZERO** `ld.lld` invocations.
//!
//! Boots natively on both Cloud Hypervisor 54.0 and QEMU 11.1.2 KVM.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use noble_pcc::pcc_elf::PccElfError;
use noble_pcc::pcc_store_world_regalloc::{
    PCC_SW_STORE_CANONICAL_CONTRACT_NAME, PCC_SW_STORE_PORTABLE_SPEC_DOMAIN,
};
use noble_ssa::ir::blake3_domain;
use noble_ssa::nssa_call_ir::{Blake3Hex, CallError, CalleeRegistry};
use noble_ssa::nssa_store_world_ir::{
    compute_portable_store_world_prog_blake3, parse_store_world_ssa, CodeBodySubrange,
    StoreWorldSsaProgram, SwLinkCalleeInput, SwLinkInputTable, UntrustedSwLinkSpec,
};
use noble_ssa::os_roles::{
    MailboxWordInvariant, OwnedEffectSet, ParamContractKind, PermitConsumptionSpec, PermitKind,
    PermitProductionSpec, PortableSwContract, ProtectedRegionSpec, SuccessPredicate, SwImportId,
};
use serde::{Deserialize, Serialize};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SwImportRoleBinding {
    pub spec_id_override: Option<Blake3Hex>,
    pub contract_name: Option<String>,
    pub param_kinds_override: Option<Vec<ParamContractKind>>,
    pub produces_permit: PermitProductionSpec,
    pub consumes_permit: Option<PermitConsumptionSpec>,
    pub owned_effects: OwnedEffectSet,
}

impl Default for SwImportRoleBinding {
    fn default() -> Self {
        Self {
            spec_id_override: None,
            contract_name: None,
            param_kinds_override: None,
            produces_permit: PermitProductionSpec::None,
            consumes_permit: None,
            owned_effects: OwnedEffectSet {
                owned_regions: Vec::new(),
                allows_mmio_volatile: false,
                exported_permits: Vec::new(),
                consumed_permits: Vec::new(),
                required_authorities: Vec::new(),
            },
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SwImportRolePolicy {
    bindings_by_portable_prog: BTreeMap<[u8; 32], SwImportRoleBinding>,
    require_explicit_binding_for_all: bool,
}

impl SwImportRolePolicy {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn strict() -> Self {
        Self {
            bindings_by_portable_prog: BTreeMap::new(),
            require_explicit_binding_for_all: true,
        }
    }

    pub fn bind_program(
        &mut self,
        prog: &StoreWorldSsaProgram,
        binding: SwImportRoleBinding,
    ) -> Result<SwImportId, PccElfError> {
        let portable_prog_b3 = compute_portable_store_world_prog_blake3(prog).map_err(|e| {
            PccElfError::new(
                "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                format!("failed hashing portable StoreWorld program `{}`: {e}", prog.fn_name()),
            )
        })?;
        let (import_id, _, _) = derive_sw_import_id_with_role_binding(prog, &binding)?;
        self.bind_portable_prog_blake3(portable_prog_b3, binding)?;
        Ok(import_id)
    }

    pub fn bind_portable_prog_blake3(
        &mut self,
        portable_prog_blake3: [u8; 32],
        binding: SwImportRoleBinding,
    ) -> Result<(), PccElfError> {
        if let Some(existing) = self.bindings_by_portable_prog.get(&portable_prog_blake3) {
            return if existing == &binding {
                Ok(())
            } else {
                Err(PccElfError::new(
                    "E_PCC_REGALLOC_SELECTOR_MISMATCH",
                    "conflicting SwImportRoleBinding registered for identical portable_prog_blake3",
                ))
            };
        }
        self.bindings_by_portable_prog.insert(portable_prog_blake3, binding);
        Ok(())
    }

    pub fn binding_for_portable_prog(
        &self,
        portable_prog_blake3: &[u8; 32],
    ) -> Option<&SwImportRoleBinding> {
        self.bindings_by_portable_prog.get(portable_prog_blake3)
    }

    pub fn is_strict(&self) -> bool {
        self.require_explicit_binding_for_all
    }

    pub fn len(&self) -> usize {
        self.bindings_by_portable_prog.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bindings_by_portable_prog.is_empty()
    }
}

pub fn derive_sw_import_id_with_role_binding(
    prog: &StoreWorldSsaProgram,
    binding: &SwImportRoleBinding,
) -> Result<(SwImportId, PortableSwContract, OwnedEffectSet), PccElfError> {
    let SwImportRoleBinding {
        ref spec_id_override,
        ref contract_name,
        ref param_kinds_override,
        ref produces_permit,
        ref consumes_permit,
        ref owned_effects,
    } = *binding;

    let portable_prog_b3 = compute_portable_store_world_prog_blake3(prog).map_err(|e| {
        PccElfError::new(
            "E_PCC_REGALLOC_SELECTOR_MISMATCH",
            format!("failed hashing portable StoreWorld program `{}`: {e}", prog.fn_name()),
        )
    })?;
    let spec_id = match spec_id_override {
        Some(explicit) => explicit.clone(),
        None => Blake3Hex::parse(&blake3_domain(PCC_SW_STORE_PORTABLE_SPEC_DOMAIN, &portable_prog_b3))
            .map_err(|e| PccElfError::new("E_PCC_REGALLOC_SELECTOR_MISMATCH", format!("invalid derived portable spec_id: {e}")))?,
    };
    let entry_pre = prog.entry_pre();
    let param_kinds = match param_kinds_override {
        Some(explicit) => explicit.clone(),
        None => (0..prog.arity())
            .map(|arg_idx| {
                let max_in = |xs: &[(usize, u64)]| {
                    xs.iter()
                        .filter_map(|&(a, n)| (a == arg_idx && n > 0 && n < (1u64 << 62)).then_some(n))
                        .max()
                };
                if let Some(byte_len) = max_in(&entry_pre.writable_const) {
                    ParamContractKind::WritableBuffer { byte_len }
                } else if let Some(byte_len) = max_in(&entry_pre.readable_const) {
                    ParamContractKind::ReadableBuffer { byte_len }
                } else {
                    ParamContractKind::Scalar
                }
            })
            .collect(),
    };
    let contract = PortableSwContract {
        spec_id,
        contract_name: contract_name
            .clone()
            .unwrap_or_else(|| PCC_SW_STORE_CANONICAL_CONTRACT_NAME.to_string()),
        arity: prog.arity(),
        param_kinds,
        entry_pre: entry_pre.clone(),
        produces_permit: produces_permit.clone(),
        consumes_permit: consumes_permit.clone(),
    };
    let owned_effects_cloned = owned_effects.clone();
    let import_id = SwImportId::derive(prog, &contract, &owned_effects_cloned).map_err(|e| {
        PccElfError::new(
            "E_PCC_REGALLOC_SELECTOR_MISMATCH",
            format!("failed deriving canonical SwImportId for `{}`: {e}", prog.fn_name()),
        )
    })?;
    Ok((import_id, contract, owned_effects_cloned))
}

use crate::store_world_emit::{
    compile_store_world_ssa_to_linked_elf, compile_store_world_ssa_with_link_inputs,
};
use crate::store_world_regalloc::{
    compile_store_world_regalloc_ssa_with_link_table, RegallocCalleeAbiKind, RegallocEmitMode,
};

// ============================================================================
// Embedded Pure Noble SSA OS Kernel Sources (0 lines of C11!)
// ============================================================================

const OS_CAP_ARENA_SSA: &str = include_str!("../../../kernels/os/os_cap_arena.nssa");
const OS_SHELL_PARSE_SSA: &str = include_str!("../../../kernels/os/os_shell_parse.nssa");
const OS_LINEAR_RING_SSA: &str = include_str!("../../../kernels/os/os_linear_ring.nssa");
const OS_CAFS_ENGINE_SSA: &str = include_str!("../../../kernels/os/os_cafs_engine.nssa");
const OS_KV_ENGINE_SSA: &str = include_str!("../../../kernels/os/os_kv_engine.nssa");
const OS_MESH_PROTO_SSA: &str = include_str!("../../../kernels/os/os_mesh_proto.nssa");
const OS_SIP_EXEC_SSA: &str = include_str!("../../../kernels/os/os_sip_exec.nssa");
const OS_PURE_KERNEL_SSA: &str = include_str!("../../../kernels/os/os_pure_kernel.nssa");
const OS_NET_FRAME_SSA: &str = include_str!("../../../kernels/os/os_net_frame.nssa");
const OS_VIRTIO_BLK_RING_SSA: &str = include_str!("../../../kernels/os/os_virtio_blk_ring.nssa");
const OS_BLAKE3_AUTH_SSA: &str = include_str!("../../../kernels/os/os_blake3_auth.nssa");
const OS_SMP_SCHED_SSA: &str = include_str!("../../../kernels/os/os_smp_sched.nssa");
const OS_AEAD_CHACHA_SSA: &str = include_str!("../../../kernels/os/os_aead_chacha.nssa");
const OS_MERKLE_CAFS_SSA: &str = include_str!("../../../kernels/os/os_merkle_cafs.nssa");
const OS_GOSSIP_PEER_SSA: &str = include_str!("../../../kernels/os/os_gossip_peer.nssa");
const OS_NVME_QUEUE_SSA: &str = include_str!("../../../kernels/os/os_nvme_queue.nssa");
const OS_GPU_COMPOSITOR_SSA: &str = include_str!("../../../kernels/os/os_gpu_compositor.nssa");
const OS_GPU_COMPOSITOR_AUTH_SSA: &str =
    include_str!("../../../kernels/os/os_gpu_compositor_auth.nssa");
const OS_STEP_ROOT_COMPOSED_SSA: &str =
    include_str!("../../../kernels/os/os_step_root_composed.nssa");
const OS_NVME_BOOT_INIT_SSA: &str =
    include_str!("../../../kernels/os/os_nvme_boot_init.nssa");
const OS_NVME_QUEUE_V2_SSA: &str =
    include_str!("../../../kernels/os/os_nvme_queue_v2.nssa");
const OS_STEP_ROOT_NVME_AUTH_V2_SSA: &str =
    include_str!("../../../kernels/os/os_step_root_nvme_auth_v2.nssa");

/// Canonical deterministic StoreWorld `.nssa` compiled from
/// `tools/noble-core/examples/os_cap_policy.ncore` via `tools/noble-core/noble-core-storeworld.mjs`
/// (Lean 4.35 + `nanoda_bin` 8 MiB + `leanchecker-paranoid --fresh` verified, `3,833 B`).
const OS_CAP_POLICY_SSA: &str = r#"// Generated deterministically by tools/noble-core/noble-core-storeworld.mjs
// Source function: os_cap_policy_exec (3 packed structs, 1 enums, 8 consts)
@pre writable_const 0 1024
@pre writable_const 1 64
fn os_cap_policy_exec(buf.u8 %table, buf.u8 %io, %op: i64, %arg: i64) -> i64 {
  %c0 = const 1
  %c1 = const 0
  %c2 = const 8
  %c3 = const 16
  %c4 = const 24
  %c5 = const 32
  %c6 = const 31
  %c7 = const 0xFFFFFFFF
  %c8 = const 5
  %c9 = const 480
  %c10 = const 58
  %c11 = const 60
  %c12 = const 40
  %c13 = const 48
  %c14 = const 52
  %c15 = const 56
  %c16 = const 59
  %c17 = const 2
  %c18 = const 0x504F4C59
  %c19 = const -36
  %c20 = const 3
  %p0 = i64.add %table, %c10
  %p1 = i64.add %table, %c11
  %p2 = i64.add %table, %c5
  %p3 = i64.add %table, %c12
  %p4 = i64.add %table, %c13
  %p5 = i64.add %table, %c14
  %p6 = i64.add %table, %c15
  %p7 = i64.add %table, %c16
  let mut %v_rc_0 = -30
  %t0 = i64.eq %op, %c0
  if %t0 {
    %t1 = buf.load.u64 %io, %c1
    %t2 = buf.load.u64 %io, %c2
    %t3 = buf.load.u64 %io, %c3
    %t4 = buf.load.u64 %io, %c4
    %t5 = buf.load.u64 %io, %c5
    %t6 = i64.ult %t1, %c3
    %t7 = i64.ule %t3, %c6
    %t8 = i64.and %t6, %t7
    %t9 = i64.ule %t4, %c2
    %t10 = i64.and %t8, %t9
    %t11 = i64.ule %t5, %c7
    %t12 = i64.and %t10, %t11
    if %t12 {
      %t13 = i64.shl %t1, %c8
      %t14 = i64.and %t13, %c9
      %t15 = buf.load.u8 %p0, %t14
      %t16 = buf.load.u32 %p1, %t14
      %t17 = i64.eq %t15, %c1
      if %t17 {
        %t18 = buf.load.u64 %table, %c1
        %t19 = i64.add %t18, %c0
        buf.store.u64 %table, %c1, %t19
      }
      buf.store.u64 %p2, %t14, %t2
      buf.store.u64 %p3, %t14, %t3
      buf.store.u32 %p4, %t14, %t5
      buf.store.u32 %p5, %t14, %c1
      buf.store.u16 %p6, %t14, %t4
      buf.store.u8 %p0, %t14, %c0
      buf.store.u8 %p7, %t14, %c0
      %t20 = i64.add %t16, %c0
      buf.store.u32 %p1, %t14, %t20
      %v_rc_0 = const 0
    } else {
      %v_rc_0 = const -37
    }
  } else {
    %t21 = i64.eq %op, %c17
    if %t21 {
      %t22 = buf.load.u64 %io, %c2
      %t23 = buf.load.u64 %io, %c3
      %t24 = buf.load.u64 %io, %c4
      let mut %v_matched_1 = 0
      let mut %v_matched_slot_2 = 0
      let mut %v_rem_quota_3 = 0
      for %v_i_4 in 0..%c3 {
        %t25 = i64.eq %v_matched_1, %c1
        if %t25 {
          %t26 = i64.shl %v_i_4, %c8
          %t27 = i64.and %t26, %c9
          %t28 = buf.load.u8 %p0, %t27
          %t29 = buf.load.u64 %p2, %t27
          %t30 = i64.eq %t28, %c0
          %t31 = i64.eq %t29, %t22
          %t32 = i64.and %t30, %t31
          if %t32 {
            %t33 = buf.load.u64 %p3, %t27
            %t34 = buf.load.u16 %p6, %t27
            %t35 = buf.load.u32 %p4, %t27
            %t36 = buf.load.u32 %p5, %t27
            %t37 = i64.and %t23, %t33
            %t38 = i64.eq %t37, %t23
            %t39 = i64.ule %t24, %t34
            %v_matched_1 = const 1
            %v_matched_slot_2 = copy %v_i_4
            %t40 = i64.and %t38, %t39
            if %t40 {
              %t41 = i64.ult %t36, %t35
              if %t41 {
                %t42 = i64.add %t36, %c0
                buf.store.u32 %p5, %t27, %t42
                %t43 = i64.sub %t35, %t42
                %v_rem_quota_3 = copy %t43
                %v_rc_0 = const 0
              } else {
                %v_rem_quota_3 = const 0
                %v_rc_0 = const -36
              }
            } else {
              %v_rc_0 = const -30
            }
          }
        }
      }
      %t44 = i64.eq %v_rc_0, %c1
      if %t44 {
        %t45 = buf.load.u64 %table, %c2
        %t46 = i64.add %t45, %c0
        buf.store.u64 %table, %c2, %t46
        buf.store.u64 %io, %c12, %v_matched_slot_2
        buf.store.u64 %io, %c13, %v_rem_quota_3
        buf.store_be.u32 %io, %c15, %c18
        buf.store_be.u16 %io, %c11, %c0
      } else {
        %t47 = i64.eq %v_rc_0, %c19
        if %t47 {
          %t48 = buf.load.u64 %table, %c4
          %t49 = i64.add %t48, %c0
          buf.store.u64 %table, %c4, %t49
          buf.store.u64 %io, %c12, %v_matched_slot_2
          buf.store.u64 %io, %c13, %c1
        } else {
          %t50 = buf.load.u64 %table, %c3
          %t51 = i64.add %t50, %c0
          buf.store.u64 %table, %c3, %t51
        }
      }
    } else {
      %t52 = i64.eq %op, %c20
      if %t52 {
        %t53 = buf.load.u64 %io, %c2
        let mut %v_revoked_5 = 0
        for %v_i_6 in 0..%c3 {
          %t54 = i64.shl %v_i_6, %c8
          %t55 = i64.and %t54, %c9
          %t56 = buf.load.u8 %p0, %t55
          %t57 = buf.load.u64 %p2, %t55
          %t58 = i64.eq %t56, %c0
          %t59 = i64.eq %t57, %t53
          %t60 = i64.and %t58, %t59
          if %t60 {
            buf.store.u8 %p0, %t55, %c1
            buf.store.u32 %p5, %t55, %c1
            %t61 = i64.add %v_revoked_5, %c0
            %v_revoked_5 = copy %t61
            %t62 = buf.load.u64 %table, %c1
            %t63 = i64.sub %t62, %c0
            buf.store.u64 %table, %c1, %t63
          }
        }
        buf.store.u64 %io, %c12, %v_revoked_5
        %v_rc_0 = const 0
      }
    }
  }
  ret %v_rc_0
}
"#;

const PURE_OS_CALLEE_SOURCES: [(&str, &str); 7] = [
    ("os_cap_arena", OS_CAP_ARENA_SSA),
    ("os_shell_parse", OS_SHELL_PARSE_SSA),
    ("os_linear_ring", OS_LINEAR_RING_SSA),
    ("os_cafs_engine", OS_CAFS_ENGINE_SSA),
    ("os_kv_engine", OS_KV_ENGINE_SSA),
    ("os_mesh_proto", OS_MESH_PROTO_SSA),
    ("os_sip_exec", OS_SIP_EXEC_SSA),
];

/// Exact byte length of the Lean-proved Pure Noble OS linked kernel (`os_pure_kernel_step` + 7 callees).
pub const EXPECTED_PURE_OS_KERNEL_LEN: usize = 41_219;

/// Exact BLAKE3 digest of the Lean-proved Pure Noble OS linked `.text` bytes (`NOS-3 Part A`).
pub const EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3: &str =
    "c1163e6918242dc0a9d29fe628b78fdb4e9d90d790d2c3ce8c301c51a484b191";

/// Exact byte length and BLAKE3 digest of Lean-proved `os_net_frame_exec` (`NOS-2 Part A`).
pub const EXPECTED_OS_NET_FRAME_LEN: usize = 3_797;
pub const EXPECTED_OS_NET_FRAME_RAW_TEXT_BLAKE3: &str =
    "066bd3898b653fc3c6da1086edcbb1a3a898aafed90f7c8210b907ed9a74d92d";

/// Exact byte length and BLAKE3 digest of Lean-proved `os_virtio_blk_ring_exec` (`NOS-2 Part A`).
pub const EXPECTED_OS_VIRTIO_BLK_RING_LEN: usize = 3_428;
pub const EXPECTED_OS_VIRTIO_BLK_RING_RAW_TEXT_BLAKE3: &str =
    "bf77bebfa233c9f225bf4484e2d37614e70ba35e7df2763c845ec780c5f5e708";

/// Combined Lean-proved machine-code bytes in NOS-4 (`41,219 + 3,797 + 3,428 = 48,444 B`, 10 kernels).
pub const EXPECTED_NOS4_VERIFIED_BYTES: usize =
    EXPECTED_PURE_OS_KERNEL_LEN + EXPECTED_OS_NET_FRAME_LEN + EXPECTED_OS_VIRTIO_BLK_RING_LEN;

/// Exact byte length and BLAKE3 digest of Lean-proved `os_blake3_auth_exec` (`NOS-5`).
pub const EXPECTED_OS_BLAKE3_AUTH_LEN: usize = 4_060;
pub const EXPECTED_OS_BLAKE3_AUTH_RAW_TEXT_BLAKE3: &str =
    "217e840ec04b6ab47ffb8df0fe87c5198f1dddca5115d8b160760fbc54ea07db";

/// Exact byte length and BLAKE3 digest of Lean-proved `os_cap_policy_exec` (`Noble Core` Track 4).
pub const EXPECTED_OS_CAP_POLICY_LEN: usize = 3_833;
pub const EXPECTED_OS_CAP_POLICY_RAW_TEXT_BLAKE3: &str =
    "4952e332b5b37a3db14c688bf38bd963f8c016154d42140c7ed5eda0fe3fa7e4";

/// Exact byte length and BLAKE3 digest of Lean-proved `os_smp_sched_exec` (`NOS-6`).
pub const EXPECTED_OS_SMP_SCHED_LEN: usize = 6_651;
pub const EXPECTED_OS_SMP_SCHED_RAW_TEXT_BLAKE3: &str =
    "4598ee1d9ec1f72c631d10e49e89a2eba4662655b9ac95bd4bbac6eb6dfa0a4d";

/// Combined Lean-proved machine-code bytes in NOS-7 (`48,444 + 4,060 + 3,833 + 6,651 = 62,988 B`, 13 kernels).
pub const EXPECTED_NOS7_VERIFIED_BYTES: usize = EXPECTED_NOS4_VERIFIED_BYTES
    + EXPECTED_OS_BLAKE3_AUTH_LEN
    + EXPECTED_OS_CAP_POLICY_LEN
    + EXPECTED_OS_SMP_SCHED_LEN;

/// Exact byte length and BLAKE3 digest of Lean-proved `os_aead_chacha_exec` (`NOS-9` / `NOS-10`).
pub const EXPECTED_OS_AEAD_CHACHA_LEN: usize = 4_027;
pub const EXPECTED_OS_AEAD_CHACHA_RAW_TEXT_BLAKE3: &str =
    "47b1240e77365627ab37447d453a6f5b5d14408fed275c285742dd835b436e83";

/// Exact byte length and BLAKE3 digest of Lean-proved `os_merkle_cafs_exec` (`NOS-9` / `NOS-10`).
pub const EXPECTED_OS_MERKLE_CAFS_LEN: usize = 4_094;
pub const EXPECTED_OS_MERKLE_CAFS_RAW_TEXT_BLAKE3: &str =
    "4418eea842305fd14c8af5cb70e1a371ae57b83bb725d99ae5a34040bb727c54";

/// Exact byte length and BLAKE3 digest of Lean-proved `os_gossip_peer_exec` (`NOS-8` / `NOS-10`).
pub const EXPECTED_OS_GOSSIP_PEER_LEN: usize = 4_096;
pub const EXPECTED_OS_GOSSIP_PEER_RAW_TEXT_BLAKE3: &str =
    "87ece83f291c6c7fae51c9694d3ab3f31cdc32fc75b0eec0166731ea569d5d62";

/// Combined Lean-proved machine-code bytes in NOS-10 (`62,988 + 4,027 + 4,094 + 4,096 = 75,205 B`, 16 kernels).
pub const EXPECTED_NOS10_VERIFIED_BYTES: usize = EXPECTED_NOS7_VERIFIED_BYTES
    + EXPECTED_OS_AEAD_CHACHA_LEN
    + EXPECTED_OS_MERKLE_CAFS_LEN
    + EXPECTED_OS_GOSSIP_PEER_LEN;

/// Exact byte length and BLAKE3 digest of Lean-proved `os_nvme_queue_exec` (`R4 Track 2` / `R5-HW`).
pub const EXPECTED_OS_NVME_QUEUE_LEN: usize = 3_433;
pub const EXPECTED_OS_NVME_QUEUE_RAW_TEXT_BLAKE3: &str =
    "b9d99c816340bf449765849a1f5cbdc52d58bc3d18d6dd8b896f65e09cb61c2c";

/// Exact byte length and BLAKE3 digest of Lean-proved `os_gpu_compositor_exec` (`R4 Track 1` / `R5-HW`).
pub const EXPECTED_OS_GPU_COMPOSITOR_LEN: usize = 4_070;
pub const EXPECTED_OS_GPU_COMPOSITOR_RAW_TEXT_BLAKE3: &str =
    "f538faa64e03f46d82b658e5f4bc0c7a42e6fa91a14c5e92b32cc0f251ff4010";

/// Exact byte length and BLAKE3 digest of Lean-proved capability-authenticated
/// `os_gpu_compositor_auth_exec` (`P3B Track 3`, composed into `os_step_root_exec`).
pub const EXPECTED_OS_GPU_COMPOSITOR_AUTH_LEN: usize = 4_072;
pub const EXPECTED_OS_GPU_COMPOSITOR_AUTH_RAW_TEXT_BLAKE3: &str =
    "0831b5144b36eae8ee10bac57e1e9eba047f8f021ef5f6dc49d79e2b8ecd178b";

/// Combined Lean-proved machine-code bytes in R5-HW (`41,219 + 4,060 + 3,433 + 4,070 = 52,782 B`, 11 kernels).
pub const EXPECTED_R5_HW_VERIFIED_BYTES: usize = EXPECTED_PURE_OS_KERNEL_LEN
    + EXPECTED_OS_BLAKE3_AUTH_LEN
    + EXPECTED_OS_NVME_QUEUE_LEN
    + EXPECTED_OS_GPU_COMPOSITOR_LEN;

/// Number of 64-bit IDT vectors wired in R5-HW (`0..31` exceptions + `32` PIT IRQ0 + `33..47` PIC IRQs).
pub const R5_IDT_VECTORS: usize = 48;

/// Maximum permitted raw trampoline size in bytes (NOS-3).
pub const MAX_TRAMPOLINE_BYTES: usize = 511;

/// Maximum permitted raw hardware-bridge trampoline size in bytes (NOS-4: IDT + VirtIO-blk + VirtIO-net).
pub const MAX_NOS4_TRAMPOLINE_BYTES: usize = 2_500;

/// Maximum permitted raw hardware-bridge trampoline size in bytes (NOS-7: must fit before PVH note at 0x0F00
/// and maintain `> 94%` verified executable machine-code ratio over `62,988 B`).
pub const MAX_NOS7_TRAMPOLINE_BYTES: usize = 3_840;

/// Number of 64-bit IDT exception vectors wired in NOS-4 / NOS-7 (`0..31`).
pub const NOS4_IDT_VECTORS: usize = 32;

// ============================================================================
// Fixed 4 KiB Page-Aligned Hardware W^X Memory Map
// ============================================================================

pub const PAGE_SIZE: usize = 4096;

/// `PT_LOAD[0]` (`PF_R | PF_X`): 12 pages = 49,152 B (`0x0020_0000..0x0020_C000`).
pub const RX_LOAD_VADDR: u64 = 0x0020_0000;
pub const RX_LOAD_FILE_OFFSET: u64 = 0x0000_1000;
pub const RX_LOAD_PAGES: usize = 12;
pub const RX_LOAD_SIZE: usize = RX_LOAD_PAGES * PAGE_SIZE; // 49,152 B

/// Entry point of the Lean-proved 41,219 B Pure Noble OS kernel inside `PT_LOAD[0]`.
pub const KERNEL_TEXT_VADDR: u64 = 0x0020_1000;
pub const KERNEL_TEXT_OFFSET_IN_RX: usize = PAGE_SIZE;

/// `XEN_ELFNOTE_PHYS32_ENTRY` placement inside Page 0 of `PT_LOAD[0]` (well past trampoline).
pub const PVH_NOTE_OFFSET_IN_RX: usize = 0x0F00;
pub const PVH_NOTE_VADDR: u64 = RX_LOAD_VADDR + PVH_NOTE_OFFSET_IN_RX as u64;
pub const PVH_NOTE_FILE_OFFSET: u64 = RX_LOAD_FILE_OFFSET + PVH_NOTE_OFFSET_IN_RX as u64;
pub const PVH_NOTE_SIZE: usize = 20;

/// `PT_LOAD[1]` (`PF_R | PF_W`, non-executable `NX`):
/// - `0x0020_C000..0x0021_0000` (4 pages): Static 4-level 4 KiB W^X page tables (`PML4`, `PDPT`, `PD`, `PT`)
/// - `0x0021_0000..0x0021_1000` (1 page):  64-bit GDT + GDTR descriptor
/// - `0x0021_1000..0x0021_5000` (4 pages): `os_world` (16,384 B zero-initialized)
/// - `0x0021_5000..0x0021_6000` (1 page):  `io_buf` (4,096 B page, 1,024 B used)
/// - `0x0021_6000..0x0021_B000` (5 pages): Reserved RW+NX region
/// - `0x0021_B000..0x0021_C000` (1 page):  UNMAPPED (`P=0`) hardware stack guard page
/// - `0x0021_C000..0x0022_0000` (4 pages): 16 KiB Ring-0 stack (`rsp` starts at `0x0022_0000`)
pub const RW_LOAD_VADDR: u64 = 0x0020_C000;
pub const RW_LOAD_FILE_OFFSET: u64 = RX_LOAD_FILE_OFFSET + RX_LOAD_SIZE as u64; // 0x0000_D000
pub const RW_LOAD_FILE_PAGES: usize = 5; // 4 page-table pages + 1 GDT page
pub const RW_LOAD_FILESZ: usize = RW_LOAD_FILE_PAGES * PAGE_SIZE; // 20,480 B
pub const RW_LOAD_MEM_PAGES: usize = 20; // 0x0020_C000..0x0022_0000
pub const RW_LOAD_MEMSZ: usize = RW_LOAD_MEM_PAGES * PAGE_SIZE; // 81,920 B

pub const PML4_VADDR: u64 = 0x0020_C000;
pub const PDPT_VADDR: u64 = 0x0020_D000;
pub const PD_VADDR: u64 = 0x0020_E000;
pub const PT_VADDR: u64 = 0x0020_F000;
pub const GDT_VADDR: u64 = 0x0021_0000;
pub const GDTR_VADDR: u64 = 0x0021_0018;
pub const OS_WORLD_VADDR: u64 = 0x0021_1000;
pub const IO_BUF_VADDR: u64 = 0x0021_5000;
pub const STACK_GUARD_VADDR: u64 = 0x0021_B000;
pub const STACK_TOP_VADDR: u64 = 0x0022_0000;

/// Total emitted ELF64 file size (NOS-3): `0x1000 + 0xC000 + 0x5000 = 0x12000` (`73,728 B`).
pub const PURE_OS_ELF_TOTAL_BYTES: usize =
    RX_LOAD_FILE_OFFSET as usize + RX_LOAD_SIZE + RW_LOAD_FILESZ;

// ============================================================================
// NOS-4 Fixed 4 KiB Page-Aligned Hardware W^X Memory Map (10 Kernels + VirtIO + IDT)
// ============================================================================

/// NOS-4 `PT_LOAD[0]` (`PF_R | PF_X`): 14 pages = 57,344 B (`0x0020_0000..0x0020_E000`).
/// - Page 0 (`0x0020_0000`): Pure-Rust PVH + W^X + 64-bit IDT + VirtIO-blk/net trampoline + XEN note at `+0x0F00`
/// - Pages 1..12 (`0x0020_1000..0x0020_C000`): Lean-proved `os_pure_kernel_step` + 7 callees (`41,219 B`)
/// - Page 12 (`0x0020_C000..0x0020_D000`): Lean-proved `os_net_frame_exec` (`3,797 B`)
/// - Page 13 (`0x0020_D000..0x0020_E000`): Lean-proved `os_virtio_blk_ring_exec` (`3,428 B`)
pub const NOS4_RX_LOAD_PAGES: usize = 14;
pub const NOS4_RX_LOAD_SIZE: usize = NOS4_RX_LOAD_PAGES * PAGE_SIZE; // 57,344 B
pub const NOS4_NET_FRAME_VADDR: u64 = 0x0020_C000;
pub const NOS4_NET_FRAME_OFFSET_IN_RX: usize = 12 * PAGE_SIZE;
pub const NOS4_BLK_RING_VADDR: u64 = 0x0020_D000;
pub const NOS4_BLK_RING_OFFSET_IN_RX: usize = 13 * PAGE_SIZE;

/// NOS-4 `PT_LOAD[1]` (`PF_R | PF_W`, non-executable `NX`):
/// `0x0020_E000..0x0023_B000` (45 pages = 184,320 B memsz; 5 file-backed pages = 20,480 B filesz).
pub const NOS4_RW_LOAD_VADDR: u64 = 0x0020_E000;
pub const NOS4_RW_LOAD_FILE_OFFSET: u64 = RX_LOAD_FILE_OFFSET + NOS4_RX_LOAD_SIZE as u64; // 0x0000_F000
pub const NOS4_RW_LOAD_FILE_PAGES: usize = 5; // PML4, PDPT, PD, PT, GDT+IDT
pub const NOS4_RW_LOAD_FILESZ: usize = NOS4_RW_LOAD_FILE_PAGES * PAGE_SIZE; // 20,480 B
pub const NOS4_RW_LOAD_MEM_PAGES: usize = 45; // pages 14..59 (0x0020_E000..0x0023_B000)
pub const NOS4_RW_LOAD_MEMSZ: usize = NOS4_RW_LOAD_MEM_PAGES * PAGE_SIZE; // 184,320 B
pub const NOS4_ELF_TOTAL_BYTES: usize =
    RX_LOAD_FILE_OFFSET as usize + NOS4_RX_LOAD_SIZE + NOS4_RW_LOAD_FILESZ; // 81,920 B

pub const NOS4_PML4_VADDR: u64 = 0x0020_E000;
pub const NOS4_PDPT_VADDR: u64 = 0x0020_F000;
pub const NOS4_PD_VADDR: u64 = 0x0021_0000;
pub const NOS4_PT_VADDR: u64 = 0x0021_1000;
pub const NOS4_GDT_VADDR: u64 = 0x0021_2000;
pub const NOS4_GDTR_VADDR: u64 = 0x0021_2018;
pub const NOS4_IDTR_VADDR: u64 = 0x0021_2028;
pub const NOS4_IDT_VADDR: u64 = 0x0021_2100; // 32 * 16 B = 512 B (0x0021_2100..0x0021_2300)

// BSS zeroed at boot (0x0021_3000..0x0023_6000 = 35 pages = 143,360 B = 17,920 qwords)
pub const NOS4_OS_WORLD_VADDR: u64 = 0x0021_3000; // 16 KiB (cafs_fs at 0x0021_4000)
pub const NOS4_CAFS_VADDR: u64 = 0x0021_4000;
pub const NOS4_IO_BUF_VADDR: u64 = 0x0021_7000; // 4 KiB COM1/kernel I/O mailbox
pub const NOS4_ST_VADDR: u64 = 0x0021_8000; // 4 KiB driver state + scratch
pub const NOS4_MMIO_PT_POOL_VADDR: u64 = 0x0021_9000; // 8 pages (32 KiB) for dynamic 2 MiB MMIO mapping
pub const NOS4_BLK_VQ_STATE_VADDR: u64 = 0x0022_1000; // 4 KiB `%vq` for os_virtio_blk_ring_exec
pub const NOS4_BLK_DESC_VADDR: u64 = 0x0022_2000;
pub const NOS4_BLK_AVAIL_VADDR: u64 = 0x0022_3000;
pub const NOS4_BLK_USED_VADDR: u64 = 0x0022_4000;
pub const NOS4_BLK_BOUNCE_VADDR: u64 = 0x0022_5000; // 4 KiB DMA bounce buffer
pub const NOS4_NET_RX_DESC_VADDR: u64 = 0x0022_6000;
pub const NOS4_NET_RX_AVAIL_VADDR: u64 = 0x0022_7000;
pub const NOS4_NET_RX_USED_VADDR: u64 = 0x0022_8000;
pub const NOS4_NET_TX_DESC_VADDR: u64 = 0x0022_9000;
pub const NOS4_NET_TX_AVAIL_VADDR: u64 = 0x0022_A000;
pub const NOS4_NET_TX_USED_VADDR: u64 = 0x0022_B000;
pub const NOS4_NET_RX_BUFS_VADDR: u64 = 0x0022_C000; // 16 * 2048 B = 32 KiB (8 pages)
pub const NOS4_NET_TX_BUF_VADDR: u64 = 0x0023_4000; // 4 KiB (12 B virtio_net_hdr_v1 + 2048 B frame)
pub const NOS4_NET_PKT_BUF_VADDR: u64 = 0x0023_400C; // 2048 B `%pkt` for os_net_frame_exec (zero-copy TX!)
pub const NOS4_NET_KERNEL_IO_VADDR: u64 = 0x0023_5800; // 1024 B disjoint `%io` for remote mesh dispatch
pub const NOS4_NET_IO_VADDR: u64 = 0x0023_5C00; // 64 B `%io` for os_net_frame_exec
pub const NOS4_STACK_GUARD_PAGE_IDX: usize = 54; // 0x0023_6000 UNMAPPED P=0
pub const NOS4_STACK_GUARD_VADDR: u64 = 0x0023_6000;
pub const NOS4_STACK_TOP_VADDR: u64 = 0x0023_B000; // 16 KiB stack: 0x0023_7000..0x0023_B000

// Offsets inside NOS4_ST_VADDR (accessed via [rbp + disp8] / [rbp + disp32])
const ST_MMIO_PT_NEXT: i8 = 0x00;
const ST_BLK_NOTIFY: i8 = 0x08;
const ST_NET_RX_NOTIFY: i8 = 0x10;
const ST_NET_TX_NOTIFY: i8 = 0x18;
const ST_NET_RX_LAST_USED: i8 = 0x20;
const ST_NET_MAC: i8 = 0x28;
const ST_NET_OUR_IP: i8 = 0x30;
const ST_NET_PEER_IP: i8 = 0x38;
const ST_NET_SEQ: i8 = 0x40;
const ST_NET_REPLY_READY: i8 = 0x48;
const ST_NET_REPLY_OP: i8 = 0x50;
const ST_NET_REPLY_LEN: i8 = 0x58;
const ST_PCI_COMMON: i8 = 0x60;
const ST_PCI_NOTIFY: i8 = 0x68;
const ST_PCI_DEVICE: i8 = 0x70;
const ST_PCI_NOTIFY_MUL: i8 = 0x78;
const ST_BLK_REQ_HDR_OFF: i32 = 0x80; // 16 B (+0x10 = status byte, +0x20 = 64 B io)
const ST_BLK_IO_OFF: i32 = 0xA0; // 64 B
// Compact disp8 TX control fields packed into unused bytes [0x49..0x50) right after 1-byte ST_NET_REPLY_READY (0x48)
const ST_TX_AUTH_MODE: i8 = 0x49; // u8: 0=unsigned, 1=signed, 2=signed+1bit-forged
const ST_TX_CAP_MASK: i8 = 0x4a; // u8: cap_mask (<= 0x1F)
const ST_TX_SCHEME_ID: i8 = 0x4b; // u8: scheme_id in NMSH reserved [10..12)
const ST_TX_SEQ_OVERRIDE: i8 = 0x4c; // u32: 0=auto-inc ST_NET_SEQ, nonzero=explicit seq
const ST_NET_REPLY_BUF_OFF: i32 = 0x200; // 512 B

// ============================================================================
// NOS-7 Fixed 4 KiB Page-Aligned Hardware W^X Memory Map (13 Kernels + Crypto + Policy + CoW + SMP)
// ============================================================================

/// NOS-7 `PT_LOAD[0]` (`PF_R | PF_X`): 18 pages = 73,728 B (`0x0020_0000..0x0021_2000`).
/// - Page 0 (`0x0020_0000`): Pure-Rust NOS-7 trampoline (`<= 3,840 B`) + XEN PVH note at `+0x0F00`
/// - Pages 1..12 (`0x0020_1000..0x0020_C000`): Lean-proved `os_pure_kernel_step` + 7 callees (`41,219 B`)
/// - Page 12 (`0x0020_C000..0x0020_D000`): Lean-proved `os_net_frame_exec` (`3,797 B`)
/// - Page 13 (`0x0020_D000..0x0020_E000`): Lean-proved `os_virtio_blk_ring_exec` (`3,428 B`)
/// - Page 14 (`0x0020_E000..0x0020_F000`): Lean-proved `os_blake3_auth_exec` (`4,060 B`)
/// - Page 15 (`0x0020_F000..0x0021_0000`): Lean-proved `os_cap_policy_exec` (`3,833 B`)
/// - Pages 16..18 (`0x0021_0000..0x0021_2000`): Lean-proved `os_smp_sched_exec` (`6,651 B`)
pub const NOS7_RX_LOAD_PAGES: usize = 18;
pub const NOS7_RX_LOAD_SIZE: usize = NOS7_RX_LOAD_PAGES * PAGE_SIZE; // 73,728 B
pub const NOS7_BLAKE3_AUTH_VADDR: u64 = 0x0020_E000;
pub const NOS7_BLAKE3_AUTH_OFFSET_IN_RX: usize = 14 * PAGE_SIZE;
pub const NOS7_CAP_POLICY_VADDR: u64 = 0x0020_F000;
pub const NOS7_CAP_POLICY_OFFSET_IN_RX: usize = 15 * PAGE_SIZE;
pub const NOS7_SMP_SCHED_CODE_VADDR: u64 = 0x0021_0000;
pub const NOS7_SMP_SCHED_CODE_OFFSET_IN_RX: usize = 16 * PAGE_SIZE;

/// NOS-7 `PT_LOAD[1]` (`PF_R | PF_W`, strictly `NX`):
/// `0x0021_2000..0x0024_4000` (50 pages = 204,800 B memsz; 6 file-backed pages = 24,576 B filesz).
pub const NOS7_RW_LOAD_VADDR: u64 = 0x0021_2000;
pub const NOS7_RW_LOAD_FILE_OFFSET: u64 = RX_LOAD_FILE_OFFSET + NOS7_RX_LOAD_SIZE as u64; // 0x0001_3000
pub const NOS7_RW_LOAD_FILE_PAGES: usize = 6; // PML4, PDPT, PD, PT, GDT+IDT, NOS7_CONFIG
pub const NOS7_RW_LOAD_FILESZ: usize = NOS7_RW_LOAD_FILE_PAGES * PAGE_SIZE; // 24,576 B
pub const NOS7_RW_LOAD_MEM_PAGES: usize = 50; // pages 18..68 (0x0021_2000..0x0024_4000)
pub const NOS7_RW_LOAD_MEMSZ: usize = NOS7_RW_LOAD_MEM_PAGES * PAGE_SIZE; // 204,800 B
pub const NOS7_ELF_TOTAL_BYTES: usize =
    RX_LOAD_FILE_OFFSET as usize + NOS7_RX_LOAD_SIZE + NOS7_RW_LOAD_FILESZ; // 102,400 B

pub const NOS7_PML4_VADDR: u64 = 0x0021_2000;
pub const NOS7_PDPT_VADDR: u64 = 0x0021_3000;
pub const NOS7_PD_VADDR: u64 = 0x0021_4000;
pub const NOS7_PT_VADDR: u64 = 0x0021_5000;
pub const NOS7_GDT_VADDR: u64 = 0x0021_6000;
pub const NOS7_GDTR_VADDR: u64 = 0x0021_6018;
pub const NOS7_IDTR_VADDR: u64 = 0x0021_6028;
pub const NOS7_IDT_VADDR: u64 = 0x0021_6100;
pub const NOS7_CONFIG_VADDR: u64 = 0x0021_7000;

// NOS-7 BSS zeroed at boot (0x0021_8000..0x0023_F000 = 39 pages = 159,744 B = 19,968 qwords)
pub const NOS7_OS_WORLD_VADDR: u64 = 0x0021_8000;
pub const NOS7_CAFS_VADDR: u64 = 0x0021_9000;
pub const NOS7_IO_BUF_VADDR: u64 = 0x0021_C000;
pub const NOS7_ST_VADDR: u64 = 0x0021_D000;
pub const NOS7_MMIO_PT_POOL_VADDR: u64 = 0x0021_E000; // 8 pages
pub const NOS7_BLK_VQ_STATE_VADDR: u64 = 0x0022_6000;
pub const NOS7_BLK_DESC_VADDR: u64 = 0x0022_7000;
pub const NOS7_BLK_AVAIL_VADDR: u64 = 0x0022_8000;
pub const NOS7_BLK_USED_VADDR: u64 = 0x0022_9000;
pub const NOS7_BLK_BOUNCE_VADDR: u64 = 0x0022_A000;
pub const NOS7_NET_RX_DESC_VADDR: u64 = 0x0022_B000;
pub const NOS7_NET_RX_AVAIL_VADDR: u64 = 0x0022_C000;
pub const NOS7_NET_RX_USED_VADDR: u64 = 0x0022_D000;
pub const NOS7_NET_TX_DESC_VADDR: u64 = 0x0022_E000;
pub const NOS7_NET_TX_AVAIL_VADDR: u64 = 0x0022_F000;
pub const NOS7_NET_TX_USED_VADDR: u64 = 0x0023_0000;
pub const NOS7_NET_RX_BUFS_VADDR: u64 = 0x0023_1000; // 8 pages
pub const NOS7_NET_TX_BUF_VADDR: u64 = 0x0023_9000;
pub const NOS7_NET_PKT_BUF_VADDR: u64 = 0x0023_900C;
pub const NOS7_NET_KERNEL_IO_VADDR: u64 = 0x0023_A000; // 1024 B
pub const NOS7_NET_IO_VADDR: u64 = 0x0023_A400; // 64 B
pub const NOS7_SMP_IO_VADDR: u64 = 0x0023_A600; // 64 B
pub const NOS7_TX_PAYLOAD_SCRATCH_VADDR: u64 = 0x0023_A800; // 512 B
pub const NOS7_AUTH_CTX_VADDR: u64 = 0x0023_B000; // 2048 B `%ctx`
pub const NOS7_AUTH_PKT_VADDR: u64 = 0x0023_B800; // 1024 B `%pkt`
pub const NOS7_POLICY_TABLE_VADDR: u64 = 0x0023_C000; // 1024 B `%table`
pub const NOS7_POLICY_IO_VADDR: u64 = 0x0023_C800; // 64 B `%io`
pub const NOS7_SMP_SCHED_STATE_VADDR: u64 = 0x0023_D000; // 4096 B `%sched`
pub const NOS7_CODE_STAGE_PAGE_IDX: usize = 62; // 0x0023_E000: RW+NX -> verified -> R+X + invlpg!
pub const NOS7_CODE_STAGE_VADDR: u64 = 0x0023_E000;
pub const NOS7_STACK_GUARD_PAGE_IDX: usize = 63; // 0x0023_F000 UNMAPPED P=0
pub const NOS7_STACK_GUARD_VADDR: u64 = 0x0023_F000;
pub const NOS7_STACK_TOP_VADDR: u64 = 0x0024_4000; // 16 KiB stack: 0x0024_0000..0x0024_4000

/// Unseen x86-64 Code-Over-Wire capsule machine code (`imul rax, rdi, 7; add rax, 13; ret; int3*7`).
/// NEVER placed in `PT_LOAD[0]`; transmitted over UDP 4242 (`NMSH` opcode `0x08`) and verified by
/// Lean-proved `os_blake3_auth_exec` (`op=3`) before flipping `PT[62]` from `RW+NX` to `R+X` + `invlpg`.
/// For `rdi = 6`, computes `6 * 7 + 13 = 55`.
pub const NOS7_UNSEEN_CAPSULE_CODE: [u8; 16] = [
    0x48, 0x6b, 0xc7, 0x07, // imul rax, rdi, 7
    0x48, 0x83, 0xc0, 0x0d, // add rax, 13
    0xc3, // ret
    0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc, 0xcc,
];

/// Shared 256-bit mesh authentication secret key (`k0..k3`) for NOS-7 `os_blake3_auth_exec`.
const NOS7_MESH_SHARED_KEY: [u64; 4] = [
    0x4e4f_424c_455f_4b30,
    0x4e4f_424c_455f_4b31,
    0x4e4f_424c_455f_4b32,
    0x4e4f_424c_455f_4b33,
];

/// Byte length of the `os_pure_kernel_step` RX prefix self-hashed at boot via `os_blake3_auth_exec(op=3)`.
pub const NOS7_BOOT_RX_HASH_LEN: usize = 960;

// Fixed offsets inside `NOS7_CONFIG_VADDR` (Page 23, `0x0021_7000`, strictly `RW+NX`)
const NOS7_CFG_BOOT_DIGEST_OFF: usize = 0x000; // 32 B
const NOS7_CFG_MESH_KEY_OFF: usize = 0x020; // 32 B
const NOS7_CFG_CAPSULE_OFF: usize = 0x040; // 80 B: [32 B digest | sel=1 | arg=6 | len=16 | 0 | 16 B code]
const NOS7_CFG_POLICY_RULES_OFF: usize = 0x090; // 3 * 40 B = 120 B
const NOS7_CFG_SMP_OPS_OFF: usize = 0x110; // 8 * 72 B = 576 B
const NOS7_CFG_STRINGS_OFF: usize = 0x360;

/// Internal hardware-bridge address layout shared cleanly between NOS-4 and NOS-7 emitters.
#[derive(Clone, Copy)]
struct HwLayout {
    pml4: u64,
    io_buf: u64,
    cafs: u64,
    mmio_pt_pool: u64,
    blk_vq_state: u64,
    blk_desc: u64,
    blk_avail: u64,
    blk_used: u64,
    blk_bounce: u64,
    net_rx_desc: u64,
    net_rx_avail: u64,
    net_rx_bufs: u64,
    net_tx_desc: u64,
}

const NOS4_HW_LAYOUT: HwLayout = HwLayout {
    pml4: NOS4_PML4_VADDR,
    io_buf: NOS4_IO_BUF_VADDR,
    cafs: NOS4_CAFS_VADDR,
    mmio_pt_pool: NOS4_MMIO_PT_POOL_VADDR,
    blk_vq_state: NOS4_BLK_VQ_STATE_VADDR,
    blk_desc: NOS4_BLK_DESC_VADDR,
    blk_avail: NOS4_BLK_AVAIL_VADDR,
    blk_used: NOS4_BLK_USED_VADDR,
    blk_bounce: NOS4_BLK_BOUNCE_VADDR,
    net_rx_desc: NOS4_NET_RX_DESC_VADDR,
    net_rx_avail: NOS4_NET_RX_AVAIL_VADDR,
    net_rx_bufs: NOS4_NET_RX_BUFS_VADDR,
    net_tx_desc: NOS4_NET_TX_DESC_VADDR,
};

const NOS7_HW_LAYOUT: HwLayout = HwLayout {
    pml4: NOS7_PML4_VADDR,
    io_buf: NOS7_IO_BUF_VADDR,
    cafs: NOS7_CAFS_VADDR,
    mmio_pt_pool: NOS7_MMIO_PT_POOL_VADDR,
    blk_vq_state: NOS7_BLK_VQ_STATE_VADDR,
    blk_desc: NOS7_BLK_DESC_VADDR,
    blk_avail: NOS7_BLK_AVAIL_VADDR,
    blk_used: NOS7_BLK_USED_VADDR,
    blk_bounce: NOS7_BLK_BOUNCE_VADDR,
    net_rx_desc: NOS7_NET_RX_DESC_VADDR,
    net_rx_avail: NOS7_NET_RX_AVAIL_VADDR,
    net_rx_bufs: NOS7_NET_RX_BUFS_VADDR,
    net_tx_desc: NOS7_NET_TX_DESC_VADDR,
};

// ============================================================================
// NOS-10 Fixed 4 KiB Page-Aligned Hardware W^X Memory Map (16 Kernels = 75,205 B)
// ============================================================================

/// NOS-10 `PT_LOAD[0]` (`PF_R | PF_X`): 21 pages = 86,016 B (`0x0020_0000..0x0021_5000`).
/// - Page 0 (`0x0020_0000`): Pure-Rust NOS-10 trampoline (`<= 3,840 B`) + XEN PVH note at `+0x0F00`
/// - Pages 1..18 (`0x0020_1000..0x0021_2000`): All 13 NOS-7 Lean-proved kernels (`62,988 B`)
/// - Page 18 (`0x0021_2000..0x0021_3000`): Lean-proved `os_aead_chacha_exec` (`4,027 B`)
/// - Page 19 (`0x0021_3000..0x0021_4000`): Lean-proved `os_merkle_cafs_exec` (`4,094 B`)
/// - Page 20 (`0x0021_4000..0x0021_5000`): Lean-proved `os_gossip_peer_exec` (`4,096 B`)
pub const NOS10_RX_LOAD_PAGES: usize = 21;
pub const NOS10_RX_LOAD_SIZE: usize = NOS10_RX_LOAD_PAGES * PAGE_SIZE; // 86,016 B
pub const NOS10_AEAD_CHACHA_VADDR: u64 = 0x0021_2000;
pub const NOS10_AEAD_CHACHA_OFFSET_IN_RX: usize = 18 * PAGE_SIZE;
pub const NOS10_MERKLE_CAFS_VADDR: u64 = 0x0021_3000;
pub const NOS10_MERKLE_CAFS_OFFSET_IN_RX: usize = 19 * PAGE_SIZE;
pub const NOS10_GOSSIP_PEER_VADDR: u64 = 0x0021_4000;
pub const NOS10_GOSSIP_PEER_OFFSET_IN_RX: usize = 20 * PAGE_SIZE;

/// NOS-10 `PT_LOAD[1]` (`PF_R | PF_W`, strictly `NX`):
/// `0x0021_5000..0x0022_A000` (21 pages = 86,016 B memsz; 6 file-backed pages = 24,576 B filesz).
pub const NOS10_RW_LOAD_VADDR: u64 = 0x0021_5000;
pub const NOS10_RW_LOAD_FILE_OFFSET: u64 = RX_LOAD_FILE_OFFSET + NOS10_RX_LOAD_SIZE as u64; // 0x0001_6000
pub const NOS10_RW_LOAD_FILE_PAGES: usize = 6; // PML4, PDPT, PD, PT, GDT+IDT, NOS10_CONFIG
pub const NOS10_RW_LOAD_FILESZ: usize = NOS10_RW_LOAD_FILE_PAGES * PAGE_SIZE; // 24,576 B
pub const NOS10_RW_LOAD_MEM_PAGES: usize = 21; // pages 21..42 (0x0021_5000..0x0022_A000)
pub const NOS10_RW_LOAD_MEMSZ: usize = NOS10_RW_LOAD_MEM_PAGES * PAGE_SIZE; // 86,016 B
pub const NOS10_ELF_TOTAL_BYTES: usize =
    RX_LOAD_FILE_OFFSET as usize + NOS10_RX_LOAD_SIZE + NOS10_RW_LOAD_FILESZ; // 114,688 B

pub const NOS10_PML4_VADDR: u64 = 0x0021_5000;
pub const NOS10_PDPT_VADDR: u64 = 0x0021_6000;
pub const NOS10_PD_VADDR: u64 = 0x0021_7000;
pub const NOS10_PT_VADDR: u64 = 0x0021_8000;
pub const NOS10_GDT_VADDR: u64 = 0x0021_9000;
pub const NOS10_GDTR_VADDR: u64 = 0x0021_9018;
pub const NOS10_IDTR_VADDR: u64 = 0x0021_9028;
pub const NOS10_IDT_VADDR: u64 = 0x0021_9100;
pub const NOS10_CONFIG_VADDR: u64 = 0x0021_A000;

// NOS-10 BSS zeroed at boot (0x0021_B000..0x0022_5000 = 10 pages = 40,960 B = 5,120 qwords)
pub const NOS10_OS_WORLD_VADDR: u64 = 0x0021_B000; // 16 KiB (pages 27..30)
pub const NOS10_IO_BUF_VADDR: u64 = 0x0021_F000; // 4 KiB COM1/kernel I/O mailbox (page 31)
pub const NOS10_AUTH_CTX_VADDR: u64 = 0x0022_0000; // 2048 B `%ctx` for os_blake3_auth_exec
pub const NOS10_AUTH_PKT_VADDR: u64 = 0x0022_0800; // 1024 B `%pkt` for os_blake3_auth_exec
pub const NOS10_SMP_IO_VADDR: u64 = 0x0022_0C00; // 64 B `%io` for os_smp_sched_exec
pub const NOS10_POLICY_IO_VADDR: u64 = 0x0022_0C40; // 64 B `%io` for os_cap_policy_exec
pub const NOS10_MERKLE_IO_VADDR: u64 = 0x0022_0C80; // 64 B `%io` for os_merkle_cafs_exec
pub const NOS10_GOSSIP_IO_VADDR: u64 = 0x0022_0CC0; // 64 B `%io` for os_gossip_peer_exec
pub const NOS10_POLICY_TABLE_VADDR: u64 = 0x0022_1000; // 1024 B `%table` for os_cap_policy_exec
pub const NOS10_GOSSIP_TBL_VADDR: u64 = 0x0022_1800; // 2048 B `%tbl` for os_gossip_peer_exec
pub const NOS10_SMP_SCHED_STATE_VADDR: u64 = 0x0022_2000; // 4096 B `%sched` for os_smp_sched_exec
pub const NOS10_AEAD_CTX_VADDR: u64 = 0x0022_3000; // 2048 B `%ctx` for os_aead_chacha_exec
pub const NOS10_AEAD_PKT_VADDR: u64 = 0x0022_3800; // 1024 B `%pkt` for os_aead_chacha_exec
pub const NOS10_AEAD_SAVED_CT_VADDR: u64 = 0x0022_3C00; // 128 B saved ciphertext copy for replay/decrypt
pub const NOS10_MERKLE_FS_VADDR: u64 = 0x0022_4000; // 4096 B `%fs` for os_merkle_cafs_exec
pub const NOS10_STACK_GUARD_PAGE_IDX: usize = 37; // 0x0022_5000 UNMAPPED P=0
pub const NOS10_STACK_GUARD_VADDR: u64 = 0x0022_5000;
pub const NOS10_STACK_TOP_VADDR: u64 = 0x0022_A000; // 16 KiB stack: 0x0022_6000..0x0022_A000

const NOS10_CFG_GOSSIP_PEERS_OFF: usize = 0x350; // 3 * 48 B = 144 B (0x350..0x3E0)
const NOS10_CFG_AEAD_PT_OFF: usize = 0x3E0; // 32 B plaintext (0x3E0..0x400)
const NOS10_CFG_STRINGS_OFF: usize = 0x400; // NUL-terminated static strings

const NOS10_HW_LAYOUT: HwLayout = HwLayout {
    pml4: NOS10_PML4_VADDR,
    io_buf: NOS10_IO_BUF_VADDR,
    cafs: NOS10_OS_WORLD_VADDR + 0x1000,
    mmio_pt_pool: 0,
    blk_vq_state: 0,
    blk_desc: 0,
    blk_avail: 0,
    blk_used: 0,
    blk_bounce: 0,
    net_rx_desc: 0,
    net_rx_avail: 0,
    net_rx_bufs: 0,
    net_tx_desc: 0,
};

// ============================================================================
// Bare-Metal UEFI PE32+ Constants (Zero C11, Zero Clang, Zero `lld-link`)
// ============================================================================

pub const UEFI_PE_DOS_MAGIC: u16 = 0x5A4D; // "MZ"
pub const UEFI_PE_LFANEW: u32 = 0x0000_0080;
pub const UEFI_PE_SIGNATURE: [u8; 4] = [b'P', b'E', 0, 0];
pub const UEFI_COFF_MACHINE_AMD64: u16 = 0x8664;
pub const UEFI_COFF_CHARACTERISTICS: u16 = 0x0022; // EXECUTABLE_IMAGE | LARGE_ADDRESS_AWARE
pub const UEFI_OPT_MAGIC_PE32_PLUS: u16 = 0x020B;
pub const UEFI_SUBSYSTEM_EFI_APPLICATION: u16 = 10;
pub const UEFI_SECTION_ALIGNMENT: u32 = 4096;
pub const UEFI_FILE_ALIGNMENT: u32 = 512;
pub const UEFI_IMAGE_BASE: u64 = 0x0000_0001_4000_0000;
pub const UEFI_SIZE_OF_HEADERS: u32 = 512;
pub const UEFI_TEXT_RVA: u32 = 0x1000;
pub const UEFI_KERNEL_OFFSET_IN_TEXT: usize = 0x100;
pub const UEFI_KERNEL_RVA: u32 = UEFI_TEXT_RVA + UEFI_KERNEL_OFFSET_IN_TEXT as u32;
pub const UEFI_TEXT_RAW_OFFSET: u32 = UEFI_SIZE_OF_HEADERS; // 0x200
pub const UEFI_TEXT_VSIZE: u32 = (UEFI_KERNEL_OFFSET_IN_TEXT + EXPECTED_PURE_OS_KERNEL_LEN) as u32; // 41,475 B
pub const UEFI_TEXT_RAW_SIZE: u32 = (UEFI_TEXT_VSIZE + (UEFI_FILE_ALIGNMENT - 1)) & !(UEFI_FILE_ALIGNMENT - 1); // 41,984 B (0xA400)
pub const UEFI_DATA_RVA: u32 =
    UEFI_TEXT_RVA + ((UEFI_TEXT_VSIZE + (UEFI_SECTION_ALIGNMENT - 1)) & !(UEFI_SECTION_ALIGNMENT - 1)); // 0xC000
pub const UEFI_DATA_VSIZE: u32 = 16_384 + 4_096; // os_world (16 KiB) + io_buf (4 KiB) = 20,480 B
pub const UEFI_DATA_RAW_SIZE: u32 = UEFI_DATA_VSIZE; // 20,480 B (multiple of 512)
pub const UEFI_DATA_RAW_OFFSET: u32 = UEFI_TEXT_RAW_OFFSET + UEFI_TEXT_RAW_SIZE; // 0xA600
pub const UEFI_SIZE_OF_IMAGE: u32 =
    UEFI_DATA_RVA + ((UEFI_DATA_VSIZE + (UEFI_SECTION_ALIGNMENT - 1)) & !(UEFI_SECTION_ALIGNMENT - 1)); // 0x11000
pub const UEFI_PE_TOTAL_BYTES: usize = (UEFI_DATA_RAW_OFFSET + UEFI_DATA_RAW_SIZE) as usize; // 62,976 B
pub const UEFI_SCN_TEXT_CHARS: u32 = 0x6000_0020; // CODE | EXECUTE | READ (NO WRITE!)
pub const UEFI_SCN_DATA_CHARS: u32 = 0xC000_0040; // INITIALIZED_DATA | READ | WRITE (NO EXECUTE!)
pub const UEFI_SCN_MEM_EXECUTE: u32 = 0x2000_0000;
pub const UEFI_SCN_MEM_WRITE: u32 = 0x8000_0000;

const NOS4_VIRTIO_QSZ: u16 = 16;
const NOS4_MESH_UDP_PORT: u16 = 4242;
const NOS4_CAFS_MAGIC: u64 = 0x5346_4143_4C42_4F4E; // "NOBLCAFS" LE
const NOS4_NMSH_MAGIC: u32 = 0x4853_4D4E; // "NMSH" LE
const PTE_PWT_PCD: u64 = (1 << 3) | (1 << 4);

// ELF64 constants
const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
const ELFCLASS64: u8 = 2;
const ELFDATA2LSB: u8 = 1;
const EV_CURRENT: u8 = 1;
const ET_EXEC: u16 = 2;
const EM_X86_64: u16 = 62;
const PT_LOAD: u32 = 1;
const PT_NOTE: u32 = 4;
const PF_X: u32 = 1;
const PF_W: u32 = 2;
const PF_R: u32 = 4;
const XEN_ELFNOTE_PHYS32_ENTRY: u32 = 18;
const XEN_NOTE_OWNER: &[u8; 4] = b"Xen\0";

// x86-64 Page Table Flags
const PTE_PRESENT: u64 = 1 << 0;
const PTE_WRITABLE: u64 = 1 << 1;
const PTE_PS_2M: u64 = 1 << 7;
const PTE_NX: u64 = 1 << 63;

// ============================================================================
// Round 5 Track 3 (`--r5-hw`) Fixed 4 KiB W^X Memory Map
// (11 Lean-Proved Kernels = 52,610 B + PCIe NVMe + Bochs VGA LFB + PIT/PIC IRQ0)
// ============================================================================

/// R5-HW `PT_LOAD[0]` (`PF_R | PF_X`): 15 pages = 61,440 B (`0x0020_0000..0x0020_F000`).
/// - Page 0 (`0x0020_0000`): Pure-Rust PVH + W^X + 48-vector IDT (IRQ0) + PCIe NVMe + Bochs VGA trampoline + XEN note at `+0x0F00`
/// - Pages 1..12 (`0x0020_1000..0x0020_C000`): Lean-proved `os_pure_kernel_step` + 7 callees (`41,219 B`)
/// - Page 12 (`0x0020_C000..0x0020_D000`): Lean-proved `os_blake3_auth_exec` (`4,060 B`)
/// - Page 13 (`0x0020_D000..0x0020_E000`): Lean-proved `os_nvme_queue_exec` (`3,288 B`)
/// - Page 14 (`0x0020_E000..0x0020_F000`): Lean-proved `os_gpu_compositor_exec` (`4,043 B`)
pub const R5_RX_LOAD_PAGES: usize = 15;
pub const R5_RX_LOAD_SIZE: usize = R5_RX_LOAD_PAGES * PAGE_SIZE; // 61,440 B
pub const R5_BLAKE3_AUTH_VADDR: u64 = 0x0020_C000;
pub const R5_BLAKE3_AUTH_OFFSET_IN_RX: usize = 12 * PAGE_SIZE;
pub const R5_NVME_QUEUE_VADDR: u64 = 0x0020_D000;
pub const R5_NVME_QUEUE_OFFSET_IN_RX: usize = 13 * PAGE_SIZE;
pub const R5_GPU_COMPOSITOR_VADDR: u64 = 0x0020_E000;
pub const R5_GPU_COMPOSITOR_OFFSET_IN_RX: usize = 14 * PAGE_SIZE;

/// R5-HW `PT_LOAD[1]` (`PF_R | PF_W`, non-executable `NX`):
/// `0x0020_F000..0x0023_5000` (38 pages = 155,648 B memsz; 6 file-backed pages = 24,576 B filesz).
pub const R5_RW_LOAD_VADDR: u64 = 0x0020_F000;
pub const R5_RW_LOAD_FILE_OFFSET: u64 = RX_LOAD_FILE_OFFSET + R5_RX_LOAD_SIZE as u64; // 0x0001_0000
pub const R5_RW_LOAD_FILE_PAGES: usize = 6; // PML4, PDPT, PD, PT, GDT+IDT, Config
pub const R5_RW_LOAD_FILESZ: usize = R5_RW_LOAD_FILE_PAGES * PAGE_SIZE; // 24,576 B
pub const R5_RW_LOAD_MEM_PAGES: usize = 38; // pages 15..53
pub const R5_RW_LOAD_MEMSZ: usize = R5_RW_LOAD_MEM_PAGES * PAGE_SIZE; // 155,648 B
pub const R5_ELF_TOTAL_BYTES: usize =
    RX_LOAD_FILE_OFFSET as usize + R5_RX_LOAD_SIZE + R5_RW_LOAD_FILESZ; // 90,112 B

pub const R5_PML4_VADDR: u64 = 0x0020_F000;
pub const R5_PDPT_VADDR: u64 = 0x0021_0000;
pub const R5_PD_VADDR: u64 = 0x0021_1000;
pub const R5_PT_VADDR: u64 = 0x0021_2000;
pub const R5_GDT_VADDR: u64 = 0x0021_3000;
pub const R5_GDTR_VADDR: u64 = 0x0021_3018;
pub const R5_IDTR_VADDR: u64 = 0x0021_3028;
pub const R5_IDT_VADDR: u64 = 0x0021_3100; // 48 * 16 B = 768 B (0x0021_3100..0x0021_3400)
pub const R5_CONFIG_VADDR: u64 = 0x0021_4000;
pub const R5_OS_WORLD_VADDR: u64 = 0x0021_5000; // 4 pages (16 KiB)
pub const R5_IO_BUF_VADDR: u64 = 0x0021_9000; // 1 page
pub const R5_AUTH_CTX_VADDR: u64 = 0x0021_A000; // 1 page
pub const R5_AUTH_PKT_VADDR: u64 = 0x0021_B000; // 1 page
pub const R5_STATE_VADDR: u64 = 0x0021_C000; // 1 page (rbp points here)
pub const R5_NVME_STATE_VADDR: u64 = 0x0021_D000; // 1 page (os_nvme_queue_exec %nvme)
pub const R5_NVME_IO_VADDR: u64 = 0x0021_E000; // 1 page (os_nvme_queue_exec %io)
pub const R5_NVME_ASQ_VADDR: u64 = 0x0021_F000; // 1 page (NVMe Admin SQ)
pub const R5_NVME_ACQ_VADDR: u64 = 0x0022_0000; // 1 page (NVMe Admin CQ)
pub const R5_NVME_IOSQ_VADDR: u64 = 0x0022_1000; // 1 page (NVMe I/O SQ 1)
pub const R5_NVME_IOCQ_VADDR: u64 = 0x0022_2000; // 1 page (NVMe I/O CQ 1)
pub const R5_NVME_DMA_BUF0_VADDR: u64 = 0x0022_3000; // 1 page (DMA window start)
pub const R5_NVME_DMA_BUF1_VADDR: u64 = 0x0022_4000; // 1 page
pub const R5_DMA_WIN_START: u64 = R5_NVME_DMA_BUF0_VADDR;
pub const R5_DMA_WIN_END: u64 = 0x0022_5000; // exclusive (2 pages = 8 KiB DMA window)
pub const R5_GPU_DISP_VADDR: u64 = 0x0022_5000; // 1 page (os_gpu_compositor_exec %disp)
pub const R5_GPU_IO_VADDR: u64 = 0x0022_6000; // 1 page (os_gpu_compositor_exec %io)
pub const R5_MMIO_PT_POOL_VADDR: u64 = 0x0022_7000; // 9 pages (0x0022_7000..0x0023_0000)
pub const R5_STACK_GUARD_VADDR: u64 = 0x0023_0000; // UNMAPPED P=0 guard page
pub const R5_STACK_GUARD_PAGE_IDX: usize = 48;
pub const R5_STACK_TOP_VADDR: u64 = 0x0023_5000; // 16 KiB Ring-0 stack

// Offsets inside `R5_STATE_VADDR` (`rbp`-relative; 0x00 MUST match `ST_MMIO_PT_NEXT`!)
const R5_ST_NVME_BAR0: i8 = 0x08;
const R5_ST_NVME_DB_STRIDE: i8 = 0x10;
const R5_ST_NVME_CUR_GEN: i8 = 0x18;
const R5_ST_GPU_FB_BAR0: i8 = 0x20;
const R5_ST_IRQ0_TICKS: i8 = 0x28;
const R5_ST_NVME_READY: i8 = 0x30;
const R5_ST_GPU_READY: i8 = 0x38;

// Crash-safe A/B NVMe record constants
const R5_NVME_REC_MAGIC: u64 = 0x4E4F_424C_4535_5235; // "NOBLE5R5"
const R5_NVME_REC_SEAL: u64 = 0x5A5A_A5A5_1234_5678;
const R5_NVME_PAYLOAD_BASE: u64 = 0x1337_0000;

// Fixed offsets inside `R5_CONFIG_VADDR`
const R5_CFG_BOOT_DIGEST_OFF: usize = 0x000; // 32 B
const R5_CFG_MESH_KEY_OFF: usize = 0x020; // 32 B
const R5_CFG_SURFACES_OFF: usize = 0x040; // 4 * 64 B = 256 B (0x040..0x140)
const R5_CFG_STRINGS_OFF: usize = 0x160;

const R5_HW_LAYOUT: HwLayout = HwLayout {
    pml4: R5_PML4_VADDR,
    io_buf: R5_IO_BUF_VADDR,
    cafs: 0,
    mmio_pt_pool: R5_MMIO_PT_POOL_VADDR,
    blk_vq_state: 0,
    blk_desc: 0,
    blk_avail: 0,
    blk_used: 0,
    blk_bounce: 0,
    net_rx_desc: 0,
    net_rx_avail: 0,
    net_rx_bufs: 0,
    net_tx_desc: 0,
};

// ============================================================================
// Public Arguments, Receipts & Error Types
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuildPureNobleOsArgs {
    pub output_path: PathBuf,
    pub nvme_queue_ssa: Option<PathBuf>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PureNobleOsCalleeSummary {
    pub name: String,
    pub fn_name: String,
    pub byte_len: usize,
    pub raw_text_blake3: String,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct PureNobleOsBuildReceipt {
    pub status: String,
    pub built: bool,
    pub output_path: String,
    pub c_lines: usize,
    pub clang_invocations: usize,
    pub lld_invocations: usize,
    pub trampoline_bytes: usize,
    pub verified_noble_os_bytes: usize,
    pub verified_code_pct: f64,
    pub verified_kernels_count: usize,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub elf_size_bytes: usize,
    pub elf_blake3: String,
    pub pvh_phys32_entry_hex: String,
    pub kernel_entry_vaddr_hex: String,
    pub wx_enforced: bool,
    pub zero_wx_segments: bool,
    pub stack_guard_unmapped: bool,
    pub virtio_blk_driver_enabled: bool,
    pub virtio_net_mesh_enabled: bool,
    pub boot_rx_self_verify_enabled: bool,
    pub crypto_mesh_auth_enabled: bool,
    pub noble_core_policy_enabled: bool,
    pub code_over_wire_wx_enabled: bool,
    pub smp_sched_enabled: bool,
    #[serde(default)]
    pub nvme_driver_enabled: bool,
    #[serde(default)]
    pub gpu_framebuffer_enabled: bool,
    #[serde(default)]
    pub timer_irq_preemption_enabled: bool,
    pub idt_vectors: usize,
    pub callees: Vec<PureNobleOsCalleeSummary>,
}

/// Complete in-memory compiled Pure Noble OS image + metadata (before/after disk write).
#[derive(Clone, Debug)]
pub struct CompiledPureNobleOsImage {
    pub elf_bytes: Vec<u8>,
    pub trampoline_bytes: Vec<u8>,
    pub verified_kernel_bytes: Vec<u8>,
    pub net_frame_kernel_bytes: Option<Vec<u8>>,
    pub blk_ring_kernel_bytes: Option<Vec<u8>>,
    pub blake3_auth_kernel_bytes: Option<Vec<u8>>,
    pub cap_policy_kernel_bytes: Option<Vec<u8>>,
    pub smp_sched_kernel_bytes: Option<Vec<u8>>,
    pub aead_chacha_kernel_bytes: Option<Vec<u8>>,
    pub merkle_cafs_kernel_bytes: Option<Vec<u8>>,
    pub gossip_peer_kernel_bytes: Option<Vec<u8>>,
    pub nvme_queue_kernel_bytes: Option<Vec<u8>>,
    pub gpu_compositor_kernel_bytes: Option<Vec<u8>>,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub elf_blake3: String,
    pub virtio_blk_driver_enabled: bool,
    pub virtio_net_mesh_enabled: bool,
    pub boot_rx_self_verify_enabled: bool,
    pub crypto_mesh_auth_enabled: bool,
    pub noble_core_policy_enabled: bool,
    pub code_over_wire_wx_enabled: bool,
    pub smp_sched_enabled: bool,
    pub nvme_driver_enabled: bool,
    pub gpu_framebuffer_enabled: bool,
    pub timer_irq_preemption_enabled: bool,
    pub idt_vectors: usize,
    pub callees: Vec<PureNobleOsCalleeSummary>,
}

// ============================================================================
// 1. Pure Noble SSA Compilation of All 8 Verified OS Kernels
// ============================================================================

fn compile_pure_os_kernel_bytes(
) -> Result<(Vec<u8>, String, String, Vec<PureNobleOsCalleeSummary>), CallError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut link_table = SwLinkInputTable::new();
    let mut callee_summaries = Vec::with_capacity(PURE_OS_CALLEE_SOURCES.len());

    for (module_label, src) in PURE_OS_CALLEE_SOURCES {
        let parsed = parse_store_world_ssa(src, &reg)?;
        let art = compile_store_world_ssa_to_linked_elf(src, None)?;
        let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
            parsed_prog: &parsed,
            text_bytes: art.linked_text_bytes.clone(),
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: art.linked_text_bytes.len() as u64,
            }],
            callee_target_offsets: Vec::new(),
            import_id_hex: None,
        })?;

        callee_summaries.push(PureNobleOsCalleeSummary {
            name: module_label.to_string(),
            fn_name: parsed.fn_name().to_string(),
            byte_len: art.linked_text_bytes.len(),
            raw_text_blake3: art.raw_linked_text_blake3.clone(),
        });

        link_table.register(link_in)?;
    }

    let kernel_art =
        compile_store_world_ssa_with_link_inputs(OS_PURE_KERNEL_SSA, None, &link_table)?;

    if kernel_art.linked_text_bytes.len() != EXPECTED_PURE_OS_KERNEL_LEN {
        return Err(CallError::new(
            "E_PURE_OS_KERNEL_LEN_DRIFT",
            format!(
                "compiled os_pure_kernel linked_text_bytes len {} != Lean-proved expected {}",
                kernel_art.linked_text_bytes.len(),
                EXPECTED_PURE_OS_KERNEL_LEN
            ),
        ));
    }
    if kernel_art.raw_linked_text_blake3 != EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3 {
        return Err(CallError::new(
            "E_PURE_OS_KERNEL_HASH_DRIFT",
            format!(
                "compiled os_pure_kernel raw_linked_text_blake3 `{}` != Lean-proved expected `{}`",
                kernel_art.raw_linked_text_blake3, EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3
            ),
        ));
    }

    Ok((
        kernel_art.linked_text_bytes,
        kernel_art.raw_linked_text_blake3,
        kernel_art.linked_text_blake3,
        callee_summaries,
    ))
}

/// Compile and fail-closed BLAKE3-check the two additional Lean-proved NOS-4 Pure Noble SSA
/// hardware/network kernels (`os_net_frame_exec` = 3,797 B, `os_virtio_blk_ring_exec` = 3,428 B).
fn compile_nos4_extra_kernels() -> Result<
    (
        Vec<u8>,
        PureNobleOsCalleeSummary,
        Vec<u8>,
        PureNobleOsCalleeSummary,
    ),
    CallError,
> {
    let net_art = compile_store_world_ssa_to_linked_elf(OS_NET_FRAME_SSA, None)?;
    if net_art.linked_text_bytes.len() != EXPECTED_OS_NET_FRAME_LEN {
        return Err(CallError::new(
            "E_PURE_OS_NET_FRAME_LEN_DRIFT",
            format!(
                "compiled os_net_frame_exec len {} != Lean-proved expected {}",
                net_art.linked_text_bytes.len(),
                EXPECTED_OS_NET_FRAME_LEN
            ),
        ));
    }
    if net_art.raw_linked_text_blake3 != EXPECTED_OS_NET_FRAME_RAW_TEXT_BLAKE3 {
        return Err(CallError::new(
            "E_PURE_OS_NET_FRAME_HASH_DRIFT",
            format!(
                "compiled os_net_frame_exec raw_linked_text_blake3 `{}` != Lean-proved expected `{}`",
                net_art.raw_linked_text_blake3, EXPECTED_OS_NET_FRAME_RAW_TEXT_BLAKE3
            ),
        ));
    }
    let net_summary = PureNobleOsCalleeSummary {
        name: "os_net_frame".to_string(),
        fn_name: "os_net_frame_exec".to_string(),
        byte_len: net_art.linked_text_bytes.len(),
        raw_text_blake3: net_art.raw_linked_text_blake3,
    };

    let blk_art = compile_store_world_ssa_to_linked_elf(OS_VIRTIO_BLK_RING_SSA, None)?;
    if blk_art.linked_text_bytes.len() != EXPECTED_OS_VIRTIO_BLK_RING_LEN {
        return Err(CallError::new(
            "E_PURE_OS_BLK_RING_LEN_DRIFT",
            format!(
                "compiled os_virtio_blk_ring_exec len {} != Lean-proved expected {}",
                blk_art.linked_text_bytes.len(),
                EXPECTED_OS_VIRTIO_BLK_RING_LEN
            ),
        ));
    }
    if blk_art.raw_linked_text_blake3 != EXPECTED_OS_VIRTIO_BLK_RING_RAW_TEXT_BLAKE3 {
        return Err(CallError::new(
            "E_PURE_OS_BLK_RING_HASH_DRIFT",
            format!(
                "compiled os_virtio_blk_ring_exec raw_linked_text_blake3 `{}` != Lean-proved expected `{}`",
                blk_art.raw_linked_text_blake3, EXPECTED_OS_VIRTIO_BLK_RING_RAW_TEXT_BLAKE3
            ),
        ));
    }
    let blk_summary = PureNobleOsCalleeSummary {
        name: "os_virtio_blk_ring".to_string(),
        fn_name: "os_virtio_blk_ring_exec".to_string(),
        byte_len: blk_art.linked_text_bytes.len(),
        raw_text_blake3: blk_art.raw_linked_text_blake3,
    };

    Ok((
        net_art.linked_text_bytes,
        net_summary,
        blk_art.linked_text_bytes,
        blk_summary,
    ))
}

/// Pure-Rust implementation of the exact 256-bit ARX capsule sponge inside Lean-proved
/// `kernels/os/os_blake3_auth.nssa` (`op=3 HASH_AND_CHECK_CAPSULE`), used at build time to
/// compute the expected boot RX digest and deployable capsule digest baked into `NOS7_CONFIG_VADDR`.
pub fn compute_arx_capsule_digest(bytes: &[u8]) -> [u64; 4] {
    const IV0: u64 = 0x244A_A737_BBD8_9A40;
    const IV1: u64 = 0xF52A_FDBD_C98B_E40A;
    let ml_m = (bytes.len() as u64) & 1023;
    let mut v0 = IV0;
    let mut v1 = IV1 ^ ml_m;
    let mut v2 = IV0;
    let mut v3 = IV1;

    for step in 0..(ml_m + 16) {
        if step < ml_m {
            v0 ^= u64::from(bytes[step as usize]);
        } else {
            v2 ^= 0x1f;
        }
        v3 ^= step;
        v0 = v0.wrapping_add(v1);
        v3 ^= v0;
        v3 = v3.rotate_right(32);
        v2 = v2.wrapping_add(v3);
        v1 ^= v2;
        v1 = v1.rotate_right(61);
        std::mem::swap(&mut v1, &mut v3);
    }

    [v0, v1, v2, v3]
}

/// Compile and fail-closed BLAKE3-check a single Lean-proved StoreWorld kernel.
fn compile_checked_extra_kernel(
    module_name: &str,
    fn_name: &str,
    src: &str,
    expected_len: usize,
    expected_raw_b3: &str,
    err_prefix: &str,
) -> Result<(Vec<u8>, PureNobleOsCalleeSummary), CallError> {
    let art = compile_store_world_ssa_to_linked_elf(src, None)?;
    if art.linked_text_bytes.len() != expected_len {
        return Err(CallError::new(
            format!("{err_prefix}_LEN_DRIFT"),
            format!(
                "compiled {fn_name} len {} != Lean-proved expected {expected_len}",
                art.linked_text_bytes.len()
            ),
        ));
    }
    if art.raw_linked_text_blake3 != expected_raw_b3 {
        return Err(CallError::new(
            format!("{err_prefix}_HASH_DRIFT"),
            format!(
                "compiled {fn_name} raw_linked_text_blake3 `{}` != Lean-proved expected `{expected_raw_b3}`",
                art.raw_linked_text_blake3
            ),
        ));
    }
    let summary = PureNobleOsCalleeSummary {
        name: module_name.to_string(),
        fn_name: fn_name.to_string(),
        byte_len: art.linked_text_bytes.len(),
        raw_text_blake3: art.raw_linked_text_blake3,
    };
    Ok((art.linked_text_bytes, summary))
}

/// Compiled NOS-7 extra Lean-proved kernels (`os_blake3_auth_exec`, `os_cap_policy_exec`, `os_smp_sched_exec`).
struct Nos7ExtraKernels {
    blake3_auth: Vec<u8>,
    blake3_auth_summary: PureNobleOsCalleeSummary,
    cap_policy: Vec<u8>,
    cap_policy_summary: PureNobleOsCalleeSummary,
    smp_sched: Vec<u8>,
    smp_sched_summary: PureNobleOsCalleeSummary,
}

/// Compile and fail-closed BLAKE3-check all 3 additional Lean-proved NOS-7 Pure Noble SSA kernels
/// (`4,060 + 3,833 + 6,651 = 14,544 B`, bringing total verified code to `62,988 B` across 13 kernels).
fn compile_nos7_extra_kernels() -> Result<Nos7ExtraKernels, CallError> {
    let (blake3_auth, blake3_auth_summary) = compile_checked_extra_kernel(
        "os_blake3_auth",
        "os_blake3_auth_exec",
        OS_BLAKE3_AUTH_SSA,
        EXPECTED_OS_BLAKE3_AUTH_LEN,
        EXPECTED_OS_BLAKE3_AUTH_RAW_TEXT_BLAKE3,
        "E_PURE_OS_BLAKE3_AUTH",
    )?;
    let (cap_policy, cap_policy_summary) = compile_checked_extra_kernel(
        "os_cap_policy",
        "os_cap_policy_exec",
        OS_CAP_POLICY_SSA,
        EXPECTED_OS_CAP_POLICY_LEN,
        EXPECTED_OS_CAP_POLICY_RAW_TEXT_BLAKE3,
        "E_PURE_OS_CAP_POLICY",
    )?;
    let (smp_sched, smp_sched_summary) = compile_checked_extra_kernel(
        "os_smp_sched",
        "os_smp_sched_exec",
        OS_SMP_SCHED_SSA,
        EXPECTED_OS_SMP_SCHED_LEN,
        EXPECTED_OS_SMP_SCHED_RAW_TEXT_BLAKE3,
        "E_PURE_OS_SMP_SCHED",
    )?;

    Ok(Nos7ExtraKernels {
        blake3_auth,
        blake3_auth_summary,
        cap_policy,
        cap_policy_summary,
        smp_sched,
        smp_sched_summary,
    })
}

/// Compiled NOS-10 extra Lean-proved kernels (`os_aead_chacha_exec`, `os_merkle_cafs_exec`, `os_gossip_peer_exec`).
struct Nos10ExtraKernels {
    aead_chacha: Vec<u8>,
    aead_chacha_summary: PureNobleOsCalleeSummary,
    merkle_cafs: Vec<u8>,
    merkle_cafs_summary: PureNobleOsCalleeSummary,
    gossip_peer: Vec<u8>,
    gossip_peer_summary: PureNobleOsCalleeSummary,
}

/// Compile and fail-closed BLAKE3-check all 3 additional Lean-proved NOS-10 Pure Noble SSA kernels
/// (`4,027 + 4,094 + 4,096 = 12,217 B`, bringing total verified code to `75,205 B` across 16 kernels).
fn compile_nos10_extra_kernels() -> Result<Nos10ExtraKernels, CallError> {
    let (aead_chacha, aead_chacha_summary) = compile_checked_extra_kernel(
        "os_aead_chacha",
        "os_aead_chacha_exec",
        OS_AEAD_CHACHA_SSA,
        EXPECTED_OS_AEAD_CHACHA_LEN,
        EXPECTED_OS_AEAD_CHACHA_RAW_TEXT_BLAKE3,
        "E_PURE_OS_AEAD_CHACHA",
    )?;
    let (merkle_cafs, merkle_cafs_summary) = compile_checked_extra_kernel(
        "os_merkle_cafs",
        "os_merkle_cafs_exec",
        OS_MERKLE_CAFS_SSA,
        EXPECTED_OS_MERKLE_CAFS_LEN,
        EXPECTED_OS_MERKLE_CAFS_RAW_TEXT_BLAKE3,
        "E_PURE_OS_MERKLE_CAFS",
    )?;
    let (gossip_peer, gossip_peer_summary) = compile_checked_extra_kernel(
        "os_gossip_peer",
        "os_gossip_peer_exec",
        OS_GOSSIP_PEER_SSA,
        EXPECTED_OS_GOSSIP_PEER_LEN,
        EXPECTED_OS_GOSSIP_PEER_RAW_TEXT_BLAKE3,
        "E_PURE_OS_GOSSIP_PEER",
    )?;

    Ok(Nos10ExtraKernels {
        aead_chacha,
        aead_chacha_summary,
        merkle_cafs,
        merkle_cafs_summary,
        gossip_peer,
        gossip_peer_summary,
    })
}

/// Compiled R5-HW extra Lean-proved kernels (`os_blake3_auth_exec`, `os_nvme_queue_exec`, `os_gpu_compositor_exec`).
struct R5HwExtraKernels {
    blake3_auth: Vec<u8>,
    blake3_auth_summary: PureNobleOsCalleeSummary,
    nvme_queue: Vec<u8>,
    nvme_queue_summary: PureNobleOsCalleeSummary,
    gpu_compositor: Vec<u8>,
    gpu_compositor_summary: PureNobleOsCalleeSummary,
}

/// Compile and fail-closed BLAKE3-check all 3 additional Lean-proved R5-HW Pure Noble SSA kernels
/// (`4,060 + 3,288 + 4,043 = 11,391 B`, bringing total verified code to `52,610 B` across 11 kernels).
fn compile_r5_hw_extra_kernels() -> Result<R5HwExtraKernels, CallError> {
    let (blake3_auth, blake3_auth_summary) = compile_checked_extra_kernel(
        "os_blake3_auth",
        "os_blake3_auth_exec",
        OS_BLAKE3_AUTH_SSA,
        EXPECTED_OS_BLAKE3_AUTH_LEN,
        EXPECTED_OS_BLAKE3_AUTH_RAW_TEXT_BLAKE3,
        "E_PURE_OS_BLAKE3_AUTH",
    )?;
    let (nvme_queue, nvme_queue_summary) = compile_checked_extra_kernel(
        "os_nvme_queue",
        "os_nvme_queue_exec",
        OS_NVME_QUEUE_SSA,
        EXPECTED_OS_NVME_QUEUE_LEN,
        EXPECTED_OS_NVME_QUEUE_RAW_TEXT_BLAKE3,
        "E_PURE_OS_NVME_QUEUE",
    )?;
    let (gpu_compositor, gpu_compositor_summary) = compile_checked_extra_kernel(
        "os_gpu_compositor",
        "os_gpu_compositor_exec",
        OS_GPU_COMPOSITOR_SSA,
        EXPECTED_OS_GPU_COMPOSITOR_LEN,
        EXPECTED_OS_GPU_COMPOSITOR_RAW_TEXT_BLAKE3,
        "E_PURE_OS_GPU_COMPOSITOR",
    )?;

    Ok(R5HwExtraKernels {
        blake3_auth,
        blake3_auth_summary,
        nvme_queue,
        nvme_queue_summary,
        gpu_compositor,
        gpu_compositor_summary,
    })
}

// ============================================================================
// 2. Tiny Pure-Rust x86-64 PVH + 4 KiB W^X + COM1 + Poweroff Trampoline
// ============================================================================

/// Minimal, self-checking pure-Rust x86/x86-64 byte emitter with checked label patching.
struct TrampolineAsm {
    code: Vec<u8>,
}

impl TrampolineAsm {
    fn new() -> Self {
        Self {
            code: Vec::with_capacity(384),
        }
    }

    fn with_capacity(cap: usize) -> Self {
        Self {
            code: Vec::with_capacity(cap),
        }
    }

    fn pos(&self) -> usize {
        self.code.len()
    }

    fn emit(&mut self, bytes: &[u8]) {
        self.code.extend_from_slice(bytes);
    }

    fn emit_u16(&mut self, v: u16) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    fn emit_u32(&mut self, v: u32) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    fn emit_u64(&mut self, v: u64) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    fn emit_i32(&mut self, v: i32) {
        self.code.extend_from_slice(&v.to_le_bytes());
    }

    /// Emit `mov dx, port; mov al, val; out dx, al`.
    fn emit_outb_imm(&mut self, port: u16, val: u8) {
        self.emit(&[0x66, 0xba]); // mov dx, imm16
        self.emit_u16(port);
        self.emit(&[0xb0, val]); // mov al, imm8
        self.emit(&[0xee]); // out dx, al
    }

    /// Emit `mov dx, port; mov ax, val; out dx, ax`.
    fn emit_outw_imm(&mut self, port: u16, val: u16) {
        self.emit(&[0x66, 0xba]); // mov dx, imm16
        self.emit_u16(port);
        self.emit(&[0x66, 0xb8]); // mov ax, imm16
        self.emit_u16(val);
        self.emit(&[0x66, 0xef]); // out dx, ax
    }

    /// Emit a relative 8-bit jump placeholder and return the index of the rel8 byte.
    fn emit_jcc_rel8_placeholder(&mut self, opcode: u8) -> usize {
        self.emit(&[opcode, 0x00]);
        self.pos() - 1
    }

    /// Emit a relative 8-bit backward jump to `target_off`.
    fn emit_jcc_rel8_to(&mut self, opcode: u8, target_off: usize) -> Result<(), CallError> {
        let next_ip = self.pos() + 2;
        let delta = (target_off as isize) - (next_ip as isize);
        let rel = i8::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("rel8 branch delta {delta} out of i8 range"),
            )
        })?;
        self.emit(&[opcode, rel as u8]);
        Ok(())
    }

    /// Patch a previously emitted rel8 placeholder to jump to the current position.
    fn patch_rel8_here(&mut self, patch_idx: usize) -> Result<(), CallError> {
        let next_ip = patch_idx + 1;
        let delta = (self.pos() as isize) - (next_ip as isize);
        let rel = i8::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("rel8 forward patch delta {delta} out of i8 range"),
            )
        })?;
        self.code[patch_idx] = rel as u8;
        Ok(())
    }

    /// Emit `jmp rel32` placeholder and return displacement index.
    fn emit_jmp_rel32_placeholder(&mut self) -> usize {
        self.emit(&[0xe9, 0, 0, 0, 0]);
        self.pos() - 4
    }

    /// Emit `jmp rel32` to known `target_off`.
    fn emit_jmp_rel32_to(&mut self, target_off: usize) -> Result<(), CallError> {
        let next_ip = self.pos() + 5;
        let delta = (target_off as isize) - (next_ip as isize);
        let rel = i32::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("jmp rel32 delta {delta} out of i32 range"),
            )
        })?;
        self.emit(&[0xe9]);
        self.emit_i32(rel);
        Ok(())
    }

    /// Emit `jcc rel32` (`0F <cc> rel32`) placeholder and return displacement index.
    fn emit_jcc_rel32_placeholder(&mut self, cc: u8) -> usize {
        self.emit(&[0x0f, cc, 0, 0, 0, 0]);
        self.pos() - 4
    }

    /// Emit `jcc rel32` (`0F <cc> rel32`) to known `target_off`.
    fn emit_jcc_rel32_to(&mut self, cc: u8, target_off: usize) -> Result<(), CallError> {
        let next_ip = self.pos() + 6;
        let delta = (target_off as isize) - (next_ip as isize);
        let rel = i32::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("jcc rel32 delta {delta} out of i32 range"),
            )
        })?;
        self.emit(&[0x0f, cc]);
        self.emit_i32(rel);
        Ok(())
    }

    /// Emit `call rel32` to known `target_off` inside the trampoline.
    fn emit_call_rel32_to(&mut self, target_off: usize) -> Result<(), CallError> {
        let next_ip = self.pos() + 5;
        let delta = (target_off as isize) - (next_ip as isize);
        let rel = i32::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("call rel32 delta {delta} out of i32 range"),
            )
        })?;
        self.emit(&[0xe8]);
        self.emit_i32(rel);
        Ok(())
    }

    /// Emit `call rel32` targeting an absolute virtual address (relative to `RX_LOAD_VADDR`).
    fn emit_call_abs_vaddr(&mut self, target_vaddr: u64) -> Result<(), CallError> {
        let next_vaddr = RX_LOAD_VADDR
            .checked_add((self.pos() + 5) as u64)
            .ok_or_else(|| CallError::new("E_PURE_OS_ASM_RANGE", "call next_vaddr overflow"))?;
        let delta = (target_vaddr as i128) - (next_vaddr as i128);
        let rel = i32::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("call rel32 delta {delta} out of i32 range"),
            )
        })?;
        self.emit(&[0xe8]);
        self.emit_i32(rel);
        Ok(())
    }

    /// Emit `call rel32` placeholder and return the offset of the 4-byte displacement.
    fn emit_call_rel32_placeholder(&mut self) -> usize {
        self.emit(&[0xe8, 0, 0, 0, 0]);
        self.pos() - 4
    }

    /// Patch a previously emitted `rel32` placeholder (`call`/`jmp`/`jcc`) to target `target_off`.
    fn patch_call_rel32_to(&mut self, disp_idx: usize, target_off: usize) -> Result<(), CallError> {
        let next_ip = disp_idx + 4;
        let delta = (target_off as isize) - (next_ip as isize);
        let rel = i32::try_from(delta).map_err(|_| {
            CallError::new(
                "E_PURE_OS_ASM_RANGE",
                format!("rel32 patch delta {delta} out of i32 range"),
            )
        })?;
        self.code[disp_idx..disp_idx + 4].copy_from_slice(&rel.to_le_bytes());
        Ok(())
    }

    /// Patch a previously emitted `rel32` placeholder (`call`/`jmp`/`jcc`) to target the current position.
    fn patch_call_rel32_here(&mut self, disp_idx: usize) -> Result<(), CallError> {
        let here = self.pos();
        self.patch_call_rel32_to(disp_idx, here)
    }
}

/// Assemble the complete pure-Rust x86-64 PVH boot + 4 KiB W^X + COM1 serial + poweroff
/// trampoline placed at `0x0020_0000`.
pub fn assemble_pvh_trampoline() -> Result<Vec<u8>, CallError> {
    let mut a = TrampolineAsm::new();

    // ------------------------------------------------------------------------
    // 1. 32-bit Protected Mode PVH Entry (`_pvh_start` at 0x0020_0000)
    //    Entered with CR0.PE=1, CR0.PG=0, flat 32-bit descriptors.
    // ------------------------------------------------------------------------
    a.emit(&[0xfa]); // cli
    a.emit(&[0xfc]); // cld

    // Enable CR4.PAE (bit 5 = 0x20)
    a.emit(&[0x0f, 0x20, 0xe0]); // mov eax, cr4
    a.emit(&[0x83, 0xc8, 0x20]); // or eax, 0x20
    a.emit(&[0x0f, 0x22, 0xe0]); // mov cr4, eax

    // Load CR3 = PML4_VADDR (0x0020_C000) — static 4-level 4 KiB W^X page tables
    a.emit(&[0xb8]); // mov eax, imm32
    a.emit_u32(PML4_VADDR as u32);
    a.emit(&[0x0f, 0x22, 0xd8]); // mov cr3, eax

    // Enable IA32_EFER.LME (bit 8) | IA32_EFER.NXE (bit 11) => 0x0000_0900
    a.emit(&[0xb9]); // mov ecx, 0xC0000080
    a.emit_u32(0xc000_0080);
    a.emit(&[0x0f, 0x32]); // rdmsr
    a.emit(&[0x0d]); // or eax, 0x00000900
    a.emit_u32(0x0000_0900);
    a.emit(&[0x0f, 0x30]); // wrmsr

    // Enable CR0.PG (bit 31) | CR0.WP (bit 16) | CR0.MP (bit 1); clear CR0.EM (bit 2)
    a.emit(&[0x0f, 0x20, 0xc0]); // mov eax, cr0
    a.emit(&[0x83, 0xe0, 0xfb]); // and eax, ~0x04
    a.emit(&[0x0d]); // or eax, 0x80010002
    a.emit_u32(0x8001_0002);
    a.emit(&[0x0f, 0x22, 0xc0]); // mov cr0, eax

    // Load 64-bit GDT from GDTR_VADDR (0x0021_0018)
    a.emit(&[0x0f, 0x01, 0x15]); // lgdt [disp32]
    a.emit_u32(GDTR_VADDR as u32);

    // Far jump to 64-bit Long Mode code segment 0x08 at `_start64` (immediately following)
    let start64_vaddr = RX_LOAD_VADDR + (a.pos() as u64) + 7;
    a.emit(&[0xea]); // jmp far ptr16:32
    a.emit_u32(start64_vaddr as u32);
    a.emit_u16(0x0008);

    // ------------------------------------------------------------------------
    // 2. 64-bit Long Mode Entry (`_start64`)
    // ------------------------------------------------------------------------
    // Load 64-bit data segment selector 0x10 into ds/es/ss/fs/gs
    a.emit(&[0xb8]); // mov eax, 0x10
    a.emit_u32(0x0000_0010);
    a.emit(&[0x8e, 0xd8]); // mov ds, ax
    a.emit(&[0x8e, 0xc0]); // mov es, ax
    a.emit(&[0x8e, 0xd0]); // mov ss, ax
    a.emit(&[0x8e, 0xe0]); // mov fs, ax
    a.emit(&[0x8e, 0xe8]); // mov gs, ax

    // Set 16-byte-aligned Ring-0 stack pointer `rsp = 0x0022_0000`
    // (guarded below by unmapped P=0 page at `0x0021_B000`)
    a.emit(&[0xbc]); // mov esp, 0x00220000 (zero-extends to rsp)
    a.emit_u32(STACK_TOP_VADDR as u32);

    // Zero `os_world` (16 KiB) + `io_buf` (4 KiB) = 20,480 B = 2,560 qwords
    a.emit(&[0xbf]); // mov edi, OS_WORLD_VADDR
    a.emit_u32(OS_WORLD_VADDR as u32);
    a.emit(&[0xb9]); // mov ecx, 2560
    a.emit_u32(2560);
    a.emit(&[0x31, 0xc0]); // xor eax, eax
    a.emit(&[0xf3, 0x48, 0xab]); // rep stosq

    // Initialize COM1 UART (0x3F8, 115200 8N1, FIFO enabled)
    a.emit_outb_imm(0x03f9, 0x00); // IER = 0 (polling mode)
    a.emit_outb_imm(0x03fb, 0x80); // LCR = 0x80 (DLAB = 1)
    a.emit_outb_imm(0x03f8, 0x01); // DLL = 1 (115200 baud)
    a.emit_outb_imm(0x03f9, 0x00); // DLM = 0
    a.emit_outb_imm(0x03fb, 0x03); // LCR = 0x03 (8N1, DLAB = 0)
    a.emit_outb_imm(0x03fa, 0xc7); // FCR = 0xC7 (FIFO enable + clear)
    a.emit_outb_imm(0x03fc, 0x03); // MCR = 0x03 (DTR | RTS)

    // Boot Init Call: os_pure_kernel_step(os_world, io_buf, BOOT_INIT=0, 0)
    // `rsp` is 16-byte aligned before `call`, so callee sees `rsp % 16 == 8` (System V ABI + Lean halign).
    a.emit(&[0xbf]); // mov edi, OS_WORLD_VADDR
    a.emit_u32(OS_WORLD_VADDR as u32);
    a.emit(&[0xbe]); // mov esi, IO_BUF_VADDR
    a.emit_u32(IO_BUF_VADDR as u32);
    a.emit(&[0x31, 0xd2]); // xor edx, edx (op = 0)
    a.emit(&[0x31, 0xc9]); // xor ecx, ecx (arg = 0)
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    let call_drain_boot = a.emit_call_rel32_placeholder();

    // ------------------------------------------------------------------------
    // 3. Main Interactive Serial Loop
    // ------------------------------------------------------------------------
    let main_loop_off = a.pos();
    a.emit(&[0x31, 0xdb]); // xor ebx, ebx (rx_len = 0)
    a.emit(&[0xbe]); // mov esi, IO_BUF_VADDR
    a.emit_u32(IO_BUF_VADDR as u32);

    let rx_wait_off = a.pos();
    a.emit(&[0x66, 0xba]); // mov dx, 0x03FD (COM1 LSR)
    a.emit_u16(0x03fd);
    a.emit(&[0xec]); // in al, dx
    a.emit(&[0xa8, 0x01]); // test al, 0x01 (Data Ready)
    a.emit_jcc_rel8_to(0x74, rx_wait_off)?; // jz rx_wait

    a.emit(&[0x66, 0xba]); // mov dx, 0x03F8 (COM1 RBR)
    a.emit_u16(0x03f8);
    a.emit(&[0xec]); // in al, dx
    a.emit(&[0x3c, 0x0d]); // cmp al, '\r'
    a.emit_jcc_rel8_to(0x74, rx_wait_off)?; // je rx_wait
    a.emit(&[0x3c, 0x0a]); // cmp al, '\n'
    let je_rx_done = a.emit_jcc_rel8_placeholder(0x74); // je rx_done

    a.emit(&[0x81, 0xfb]); // cmp ebx, 255
    a.emit_u32(255);
    a.emit_jcc_rel8_to(0x73, rx_wait_off)?; // jae rx_wait (drop overflow until '\n')
    a.emit(&[0x88, 0x44, 0x1e, 0x08]); // mov [rsi + rbx + 8], al
    a.emit(&[0xff, 0xc3]); // inc ebx
    a.emit_jcc_rel8_to(0xeb, rx_wait_off)?; // jmp rx_wait

    // rx_done:
    a.patch_rel8_here(je_rx_done)?;
    a.emit(&[0x48, 0x89, 0x1e]); // mov [rsi], rbx (io_buf[0] = rx_len)
    a.emit(&[0xbf]); // mov edi, OS_WORLD_VADDR
    a.emit_u32(OS_WORLD_VADDR as u32);
    // rsi is already IO_BUF_VADDR
    a.emit(&[0xba]); // mov edx, 1 (op = 1 = SHELL_STEP)
    a.emit_u32(1);
    a.emit(&[0x48, 0x89, 0xd9]); // mov rcx, rbx (arg = rx_len)
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0x48, 0x89, 0xc3]); // mov rbx, rax (save action in callee-saved rbx)
    let call_drain_step = a.emit_call_rel32_placeholder();
    a.emit(&[0x48, 0x85, 0xdb]); // test rbx, rbx (0 = continue, 1 = poweroff)
    a.emit_jcc_rel8_to(0x74, main_loop_off)?; // jz main_loop

    // ------------------------------------------------------------------------
    // 4. Clean VM Poweroff (Cloud Hypervisor 54.0 + QEMU 11.1.2 KVM)
    // ------------------------------------------------------------------------
    // Wait until COM1 transmitter is completely empty (LSR & 0x60 == 0x60)
    a.emit(&[0x66, 0xba]); // mov dx, 0x03FD
    a.emit_u16(0x03fd);
    let flush_wait_off = a.pos();
    a.emit(&[0xec]); // in al, dx
    a.emit(&[0x24, 0x60]); // and al, 0x60
    a.emit(&[0x3c, 0x60]); // cmp al, 0x60
    a.emit_jcc_rel8_to(0x75, flush_wait_off)?; // jne flush_wait

    // ACPI S5 / hypervisor poweroff sequence:
    a.emit_outw_imm(0x0604, 0x2000); // QEMU PIIX4 / Q35 ACPI S5
    a.emit_outb_imm(0x03c0, 0x34); // Cloud Hypervisor 54.0 ACPI GED S5
    a.emit_outb_imm(0x0600, 0x34); // Cloud Hypervisor alternate PM S5
    a.emit_outw_imm(0xb004, 0x2000); // Bochs / legacy QEMU S5
    a.emit_outb_imm(0x0cf9, 0x06); // PCI reset (clean exit on QEMU -no-reboot)
    a.emit_outb_imm(0x0064, 0xfe); // i8042 reset

    let halt_off = a.pos();
    a.emit(&[0xfa, 0xf4]); // cli; hlt
    a.emit_jcc_rel8_to(0xeb, halt_off)?; // jmp halt

    // ------------------------------------------------------------------------
    // 5. `drain_tx` Helper (preserves callee-saved `rbx`)
    //    Reads `tx_len = min([io_buf + 0], 512)` and streams `[io_buf + 8..]` to COM1.
    // ------------------------------------------------------------------------
    a.patch_call_rel32_here(call_drain_boot)?;
    a.patch_call_rel32_here(call_drain_step)?;

    a.emit(&[0xbe]); // mov esi, IO_BUF_VADDR
    a.emit_u32(IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0x8b, 0x0e]); // mov rcx, [rsi]
    a.emit(&[0x48, 0x81, 0xf9]); // cmp rcx, 512
    a.emit_u32(512);
    let jbe_tx_ok = a.emit_jcc_rel8_placeholder(0x76); // jbe tx_ok
    a.emit(&[0xb9]); // mov ecx, 512
    a.emit_u32(512);

    a.patch_rel8_here(jbe_tx_ok)?;
    a.emit(&[0x48, 0x83, 0xc6, 0x08]); // add rsi, 8
    a.emit(&[0x48, 0x85, 0xc9]); // test rcx, rcx
    let jz_tx_done = a.emit_jcc_rel8_placeholder(0x74); // jz tx_done

    let tx_loop_off = a.pos();
    a.emit(&[0x66, 0xba]); // mov dx, 0x03FD (COM1 LSR)
    a.emit_u16(0x03fd);
    let tx_wait_off = a.pos();
    a.emit(&[0xec]); // in al, dx
    a.emit(&[0xa8, 0x20]); // test al, 0x20 (THRE)
    a.emit_jcc_rel8_to(0x74, tx_wait_off)?; // jz tx_wait

    a.emit(&[0x8a, 0x06]); // mov al, [rsi]
    a.emit(&[0x48, 0xff, 0xc6]); // inc rsi
    a.emit(&[0x66, 0xba]); // mov dx, 0x03F8 (COM1 THR)
    a.emit_u16(0x03f8);
    a.emit(&[0xee]); // out dx, al
    a.emit(&[0x48, 0xff, 0xc9]); // dec rcx
    a.emit_jcc_rel8_to(0x75, tx_loop_off)?; // jnz tx_loop

    a.patch_rel8_here(jz_tx_done)?;
    a.emit(&[0xc3]); // ret

    if a.code.len() > MAX_TRAMPOLINE_BYTES {
        return Err(CallError::new(
            "E_PURE_OS_TRAMPOLINE_TOO_LARGE",
            format!(
                "trampoline size {} exceeds budget {}",
                a.code.len(),
                MAX_TRAMPOLINE_BYTES
            ),
        ));
    }

    Ok(a.code)
}

// ============================================================================
// 2B. NOS-4 Pure-Rust x86-64 Hardware Bridge (IDT + VirtIO-blk + VirtIO-net)
// ============================================================================

/// Helper: emit `com1_putc(al = byte)` (clobbers `dx`; preserves `rax, rbx, rcx, rsi, rdi, rbp`).
fn emit_nos4_com1_putc(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x50, 0x66, 0xba]); // push rax; mov dx, 0x03FD
    a.emit_u16(0x03fd);
    let wait = a.pos();
    a.emit(&[0xec, 0xa8, 0x20]); // in al, dx; test al, 0x20 (THRE)
    a.emit_jcc_rel8_to(0x74, wait)?;
    a.emit(&[0x58, 0xb2, 0xf8, 0xee, 0xc3]); // pop rax; mov dl, 0xf8; out dx, al; ret
    Ok(fn_off)
}

/// Helper: emit `drain_tx` reading `tx_len = min([io_buf], 512)` to COM1.
fn emit_nos4_drain_tx(
    a: &mut TrampolineAsm,
    fn_com1_putc: usize,
    layout: &HwLayout,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0xbe]); // mov esi, io_buf
    a.emit_u32(layout.io_buf as u32);
    a.emit(&[0x48, 0xad, 0x89, 0xc1, 0x66, 0x81, 0xf9]); // lodsq; mov ecx, eax; cmp cx, 512
    a.emit_u16(512);
    let jbe_ok = a.emit_jcc_rel8_placeholder(0x76);
    a.emit(&[0x66, 0xb9]); // mov cx, 512
    a.emit_u16(512);
    a.patch_rel8_here(jbe_ok)?;
    let jrcxz_done = a.emit_jcc_rel8_placeholder(0xe3);
    let loop_off = a.pos();
    a.emit(&[0xac]); // lodsb
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit_jcc_rel8_to(0xe2, loop_off)?;
    a.patch_rel8_here(jrcxz_done)?;
    a.emit(&[0xc3]);
    Ok(fn_off)
}

/// Helper: emit shared `vring_kick(rsi=avail_vaddr, dx=desc_id, rdi=notify_addr, ax=q_idx) -> ax=new_avail_idx`.
/// Publishes `desc_id` into `avail.ring[idx & 15]`, increments `avail.idx` with `sfence`/`mfence`,
/// and rings the VirtIO MMIO queue doorbell. Clobbers `rax, rcx, r8`.
fn emit_nos4_vring_kick(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x0f, 0xb7, 0x4e, 2, 0x41, 0x89, 0xc8, 0x41, 0x83, 0xe0, 15]); // movzx ecx,[rsi+2]; r8d=ecx&15
    a.emit(&[0x66, 0x42, 0x89, 0x54, 0x46, 4]); // mov [rsi + r8*2 + 4], dx
    a.emit(&[0x0f, 0xae, 0xf8, 0xff, 0xc1, 0x66, 0x89, 0x4e, 2, 0x0f, 0xae, 0xf0]); // sfence; inc ecx; [rsi+2]=cx; mfence
    a.emit(&[0x66, 0x89, 0x07, 0x89, 0xc8, 0xc3]); // mov [rdi], ax; mov eax, ecx; ret
    Ok(fn_off)
}

/// Helper: emit clean VM poweroff sequence (Cloud Hypervisor 54.0 + QEMU 11.1.2 KVM).
fn emit_nos4_poweroff(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03fd);
    let flush_wait = a.pos();
    a.emit(&[0xec, 0x24, 0x60, 0x3c, 0x60]);
    a.emit_jcc_rel8_to(0x75, flush_wait)?;
    a.emit(&[0xb2, 0xc0, 0xb0, 0x34, 0xee]); // 0x03c0: Cloud Hypervisor ACPI GED S5 (dx=0x03xx!)
    a.emit_outw_imm(0x0604, 0x2000); // QEMU PIIX4/Q35 ACPI S5 (dx=0x0604)
    a.emit(&[0xb2, 0x00, 0xb0, 0x34, 0xee]); // 0x0600: Cloud Hypervisor 54.0 PM S5 (dx=0x06xx!)
    a.emit_outb_imm(0x0cf9, 0x06); // PCI reset (clean exit on QEMU -no-reboot)
    let halt_off = a.pos();
    a.emit(&[0xfa, 0xf4]);
    a.emit_jcc_rel8_to(0xeb, halt_off)?;
    Ok(fn_off)
}

/// Byte offset within the NOS-4 IDT stub table for exception vector `vec` (`0..31`).
/// `#UD` (6), `#GP` (13), and `#PF` (14) get dedicated stubs; all other
/// vectors `0..31` route to the shared fault stub (`'?'`) and perform clean poweroff.
const fn nos4_idt_stub_delta(vec: usize) -> usize {
    match vec {
        6 => 0,
        13 => 4,
        14 => 8,
        _ => 12,
    }
}

/// Helper: emit compact 64-bit IDT exception stubs (`#UD='6'`, `#GP='G'`, `#PF='P'`, `other='?'`)
/// + `fault_common` (logs `!<tag>\n` to COM1 and triggers clean ACPI S5 poweroff).
fn emit_nos4_idt_stubs(
    a: &mut TrampolineAsm,
    fn_com1_putc: usize,
    fn_poweroff: usize,
) -> Result<usize, CallError> {
    let stubs_off = a.pos();
    a.emit(&[0x6a, b'6', 0xeb, 10]); // +0: #UD (6)
    a.emit(&[0x6a, b'G', 0xeb, 6]); // +4: #GP (13)
    a.emit(&[0x6a, b'P', 0xeb, 2]); // +8: #PF (14)
    a.emit(&[0x6a, b'?']); // +12: other vectors 0..31 (falls into common!)
    a.emit(&[0x5b, 0xb0, b'!']); // pop rbx; putc('!')
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit(&[0x88, 0xd8]); // putc(tag)
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit(&[0xb0, b'\n']); // putc('\n')
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;
    Ok(stubs_off)
}

/// Helper: emit compact `map_mmio_2m(rdi = phys_addr)` dynamic 2 MiB UC RW+NX page-table mapper.
/// Single unified loop over PML4 (shift 39) -> PDPT (shift 30) -> PD (shift 21).
/// Requires `rbp = NOS4_ST_VADDR`. Clobbers `rax, rcx, rdx, r8, r9`.
fn emit_nos4_map_mmio_2m(a: &mut TrampolineAsm, layout: &HwLayout) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x48, 0x89, 0xf8, 0x48, 0x25]); // mov rax, rdi; and rax, ~0x1fffff
    a.emit_u32(0xffe0_0000);
    a.emit(&[0x41, 0xb8]); // mov r8d, pml4
    a.emit_u32(layout.pml4 as u32);
    a.emit(&[0x41, 0xb1, 39]); // r9b = shift (39 -> 30 -> 21)

    let lvl_loop = a.pos();
    a.emit(&[0x48, 0x89, 0xc2, 0x44, 0x88, 0xc9, 0x48, 0xd3, 0xea, 0x81, 0xe2]);
    a.emit_u32(0x1ff);
    a.emit(&[0x41, 0x80, 0xf9, 21]);
    let je_pde = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x49, 0x8b, 0x0c, 0xd0, 0xf6, 0xc1, 1]);
    let jnz_pres = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x48, 0x8b, 0x4d, ST_MMIO_PT_NEXT as u8, 0x81, 0x45, ST_MMIO_PT_NEXT as u8]);
    a.emit_u32(0x1000);
    a.emit(&[0x48, 0x83, 0xc9, 3, 0x49, 0x89, 0x0c, 0xd0]);
    a.patch_rel8_here(jnz_pres)?;
    a.emit(&[0x66, 0x81, 0xe1, 0x00, 0xf0, 0x49, 0x89, 0xc8, 0x41, 0x80, 0xe9, 9]);
    a.emit_jcc_rel8_to(0xeb, lvl_loop)?;

    a.patch_rel8_here(je_pde)?;
    a.emit(&[0x0c, (PTE_PRESENT | PTE_WRITABLE | PTE_PWT_PCD | PTE_PS_2M) as u8]); // or al, 0x9b (2 MiB aligned!)
    a.emit(&[0x48, 0x0f, 0xba, 0xe8, 63, 0x49, 0x89, 0x04, 0xd0, 0x0f, 0x20, 0xd8, 0x0f, 0x22, 0xd8, 0xc3]);
    Ok(fn_off)
}

/// Helper: emit compact PCI config helpers using implicit `r12d = 0x8000_0000 | (slot << 11)`:
/// - `pci_read32_r12(al = reg) -> eax` (clobbers `eax, edx`)
/// - `pci_write32_r12(al = reg, edx = val)` (clobbers `eax, edx, r8d`)
fn emit_nos4_pci_helpers(a: &mut TrampolineAsm) -> Result<(usize, usize), CallError> {
    let fn_addr = a.pos();
    a.emit(&[0x0f, 0xb6, 0xc0, 0x24, 0xfc, 0x44, 0x09, 0xe0, 0x66, 0xba]); // movzx; and 0xfc; or eax, r12d; mov dx, 0x0cf8
    a.emit_u16(0x0cf8);
    a.emit(&[0xef, 0xb2, 0xfc, 0xc3]); // out dx, eax; mov dl, 0xfc; ret

    let fn_read32 = a.pos();
    a.emit_call_rel32_to(fn_addr)?;
    a.emit(&[0xed, 0xc3]);

    let fn_write32 = a.pos();
    a.emit(&[0x41, 0x89, 0xd0]);
    a.emit_call_rel32_to(fn_addr)?;
    a.emit(&[0x44, 0x89, 0xc0, 0xef, 0xc3]);

    Ok((fn_read32, fn_write32))
}

/// Helper: emit compact `virtio_setup_queue(r14=common, esi=q_idx, edx=desc_pa) -> rax=notify_addr`.
/// Also sets `avail.flags = 1` (`NO_INT`). Uses consecutive 4 KiB layout (`desc/+0x1000/+0x2000`).
/// Pushes 1 reg (`rbx`) -> 16-byte stack aligned.
fn emit_nos4_virtio_setup_queue(
    a: &mut TrampolineAsm,
    fn_map_mmio: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x4c, 0x89, 0xf3]);
    a.emit(&[0x66, 0x89, 0x73, 0x16]);
    a.emit(&[0x66, 0xc7, 0x43, 0x18]);
    a.emit_u16(NOS4_VIRTIO_QSZ);
    a.emit(&[0xc6, 0x82]); // mov byte ptr [rdx + 0x1000], 1 (avail.flags = NO_INT)
    a.emit_u32(0x1000);
    a.emit(&[1, 0x31, 0xc0, 0x48, 0x8d, 0x7b, 0x20, 0x6a, 3, 0x59]);
    let q_lp = a.pos();
    a.emit(&[0x92, 0xab, 0x92, 0xab, 0x81, 0xc2]);
    a.emit_u32(0x1000);
    a.emit_jcc_rel8_to(0xe2, q_lp)?;
    a.emit(&[0x0f, 0xb7, 0x43, 0x1e, 0x48, 0x0f, 0xaf, 0x45, ST_PCI_NOTIFY_MUL as u8]);
    a.emit(&[0x48, 0x03, 0x45, ST_PCI_NOTIFY as u8, 0x48, 0x97, 0x48, 0x89, 0xfe]); // xchg rax,rdi; mov rsi,rdi
    a.emit_call_rel32_to(fn_map_mmio)?;
    a.emit(&[0x66, 0xc7, 0x43, 0x1c, 1, 0, 0x0f, 0xae, 0xf0, 0x48, 0x89, 0xf0, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Helper: emit compact `virtio_init_all()` — scans PCI bus 0 slots `0..31` (func 0) for VirtIO-blk
/// (`1AF4:1042/1001`) and VirtIO-net (`1AF4:1041/1000`), maps 64-bit MMIO BARs, and initializes queues.
/// `r12d = 0x8000_0000 | (slot << 11)`, `r13b = kind` (`0 = net`, `1 = blk`), `r13d >> 8 = 64` cap-walk limit.
/// Pushes 5 regs (`rbx, r12, r13, r14, r15`) -> 16-byte stack aligned.
fn emit_nos4_virtio_init_all(
    a: &mut TrampolineAsm,
    fn_pci_read32: usize,
    fn_pci_write32: usize,
    fn_map_mmio: usize,
    fn_setup_q: usize,
    layout: &HwLayout,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57]);
    a.emit(&[0x48, 0xc7, 0x45, ST_MMIO_PT_NEXT as u8]);
    a.emit_u32(layout.mmio_pt_pool as u32);

    a.emit(&[0x41, 0xbc]); // mov r12d, 0x8000_0000 (step r12w by 0x0800 -> slots 0..31!)
    a.emit_u32(0x8000_0000);
    let dev_loop = a.pos();

    // Vendor 0x1AF4 + Device 0x1000/1041 (kind=0 net) or 0x1001/1042 (kind=1 blk)
    a.emit(&[0xb0, 0x00]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x66, 0x3d]);
    a.emit_u16(0x1af4);
    let jne_n0 = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0xc1, 0xe8, 16, 0x66, 0x2d]);
    a.emit_u16(0x1000);
    a.emit(&[0x66, 0x83, 0xf8, 1]);
    let jbe_ok = a.emit_jcc_rel8_placeholder(0x76);
    a.emit(&[0x66, 0x83, 0xe8, 0x41, 0x66, 0x83, 0xf8, 1]);
    let ja_n1 = a.emit_jcc_rel32_placeholder(0x87);

    a.patch_rel8_here(jbe_ok)?;
    a.emit(&[0xb4, 64, 0x41, 0x89, 0xc5]);

    // Enable PCI I/O + Mem + BusMaster + IntDisable (0x0407) & clear ST_PCI_COMMON
    a.emit(&[0xba]);
    a.emit_u32(0x0407);
    a.emit(&[0xb0, 0x04]);
    a.emit_call_rel32_to(fn_pci_write32)?;
    a.emit(&[0x48, 0x83, 0x65, ST_PCI_COMMON as u8, 0, 0xb0, 0x34]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x24, 0xfc, 0x0f, 0xb6, 0xf0]);

    let cap_loop = a.pos();
    a.emit(&[0x83, 0xfe, 0x40]);
    let jb_cap_done = a.emit_jcc_rel32_placeholder(0x82);

    a.emit(&[0x89, 0xf0]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x41, 0x89, 0xc7, 0x3c, 0x09]);
    let jne_cn0 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xc1, 0xe8, 24, 0x3c, 4]);
    let ja_cn1 = a.emit_jcc_rel8_placeholder(0x77);
    a.emit(&[0x6a, 0x16, 0x59, 0x0f, 0xa3, 0xc1]);
    let jnc_cn2 = a.emit_jcc_rel8_placeholder(0x73);

    a.emit(&[0x8d, 0x46, 4]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0xc0, 0xe0, 2, 0x04, 0x10, 0x89, 0xc3]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0xa8, 1]);
    let jnz_cn4 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x89, 0xc1, 0x24, 0xf0, 0x50, 0xf6, 0xc1, 4]); // and al, 0xf0; push rax; test cl, 4 (64-bit BAR?)
    let jz_b32 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x8d, 0x43, 4]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x48, 0xc1, 0xe0, 32, 0x48, 0x09, 0x04, 0x24]);
    a.patch_rel8_here(jz_b32)?;
    a.emit(&[0x5b, 0x48, 0x85, 0xdb]);
    let jz_cn5 = a.emit_jcc_rel8_placeholder(0x74);

    a.emit(&[0x8d, 0x46, 8]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x48, 0x01, 0xc3, 0x48, 0x89, 0xdf]);
    a.emit_call_rel32_to(fn_map_mmio)?;
    a.emit(&[0x44, 0x89, 0xf8, 0xc1, 0xe8, 24, 0x0f, 0xbc, 0xc8, 0x48, 0x89, 0x5c, 0xcd, ST_PCI_COMMON as u8]);
    a.emit(&[0x3c, 2]);
    let jne_cn6 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x8d, 0x46, 16]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x48, 0x89, 0x45, ST_PCI_NOTIFY_MUL as u8]);

    for p in [jne_cn0, ja_cn1, jnc_cn2, jnz_cn4, jz_cn5, jne_cn6] {
        a.patch_rel8_here(p)?;
    }
    a.emit(&[0x41, 0xc1, 0xef, 8, 0x41, 0x0f, 0xb6, 0xf7, 0x83, 0xe6, 0xfc, 0x41, 0x81, 0xed, 0, 1, 0, 0]);
    a.emit_jcc_rel32_to(0x83, cap_loop)?;

    a.patch_call_rel32_here(jb_cap_done)?;

    // VirtIO 1.0 Modern Handshake on r14 = common_cfg
    a.emit(&[0x4c, 0x8b, 0x75, ST_PCI_COMMON as u8, 0x4d, 0x85, 0xf6]);
    let jz_n2 = a.emit_jcc_rel32_placeholder(0x84);
    a.emit(&[0x31, 0xc0, 0x41, 0x88, 0x46, 0x14, 0x0f, 0xae, 0xf0]);
    a.emit(&[0x41, 0xc6, 0x46, 0x14, 1, 0x41, 0xc6, 0x46, 0x14, 3]);
    a.emit(&[0x6a, 1, 0x5a, 0x41, 0x89, 0x06, 0x41, 0x8b, 0x5e, 4]);
    a.emit(&[0x41, 0x89, 0x16, 0x41, 0x8b, 0x4e, 4, 0xf6, 0xc1, 1]); // 32-bit MMIO read of device_feature!
    let jz_n3 = a.emit_jcc_rel32_placeholder(0x84);

    a.emit(&[0x45, 0x84, 0xed]); // test r13b, r13b (REX.R|REX.B = 0x45!)
    let jz_nf = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x31, 0xdb]);
    a.patch_rel8_here(jz_nf)?;
    a.emit(&[0x83, 0xe3, 0x20]);
    a.emit(&[0x41, 0x89, 0x46, 8, 0x41, 0x89, 0x5e, 12, 0x41, 0x89, 0x56, 8, 0x41, 0x89, 0x56, 12]);
    a.emit(&[0x41, 0xc6, 0x46, 0x14, 0x0b, 0x41, 0xf6, 0x46, 0x14, 8]);
    let jz_n4 = a.emit_jcc_rel32_placeholder(0x84);

    a.emit(&[0x45, 0x84, 0xed]); // test r13b, r13b (0=net, 1=blk)
    let jz_net = a.emit_jcc_rel8_placeholder(0x74);

    // ---- VirtIO-Blk Queue 0 ----
    a.emit(&[0xb8]);
    a.emit_u32(layout.blk_vq_state as u32);
    a.emit(&[0xc6, 0x00, NOS4_VIRTIO_QSZ as u8, 0x31, 0xf6, 0xba]);
    a.emit_u32(layout.blk_desc as u32);
    a.emit_call_rel32_to(fn_setup_q)?;
    a.emit(&[0x48, 0x89, 0x45, ST_BLK_NOTIFY as u8]);
    let jmp_drv_ok = a.emit_jcc_rel8_placeholder(0xeb);

    // ---- VirtIO-Net Queues 0 & 1 ----
    a.patch_rel8_here(jz_net)?;
    a.emit(&[0x48, 0x8b, 0x75, ST_PCI_DEVICE as u8, 0x48, 0x8d, 0x7d, ST_NET_MAC as u8, 0x6a, 6, 0x59, 0xf3, 0xa4]);
    a.emit(&[0x0f, 0xb6, 0x45, (ST_NET_MAC + 5) as u8, 0x0d]);
    a.emit_u32(0x0a2a_0000);
    a.emit(&[0x48, 0x89, 0x45, ST_NET_OUR_IP as u8, 0x34, 3, 0x48, 0x89, 0x45, ST_NET_PEER_IP as u8]);

    // Populate 16 RX descriptors & avail ring (BSS zeroed -> byte [rdi+9]=8 sets len=2048!)
    a.emit(&[0xbf]);
    a.emit_u32(layout.net_rx_desc as u32);
    a.emit(&[0xbe]);
    a.emit_u32(layout.net_rx_bufs as u32);
    a.emit(&[0xba]);
    a.emit_u32(layout.net_rx_avail as u32);
    a.emit(&[0xc6, 0x42, 2, NOS4_VIRTIO_QSZ as u8, 0x31, 0xc9]);
    let rx_pop = a.pos();
    a.emit(&[0x48, 0x89, 0x37, 0xc6, 0x47, 9, 8, 0xc6, 0x47, 12, 2, 0x66, 0x89, 0x4c, 0x4a, 4]);
    a.emit(&[0x48, 0x83, 0xc7, 16, 0x81, 0xc6]);
    a.emit_u32(2048);
    a.emit(&[0xff, 0xc1, 0x80, 0xf9, NOS4_VIRTIO_QSZ as u8]);
    a.emit_jcc_rel8_to(0x72, rx_pop)?;

    a.emit(&[0x31, 0xf6, 0xba]);
    a.emit_u32(layout.net_rx_desc as u32);
    a.emit_call_rel32_to(fn_setup_q)?;
    a.emit(&[0x48, 0x89, 0x45, ST_NET_RX_NOTIFY as u8, 0x6a, 1, 0x5e, 0xba]);
    a.emit_u32(layout.net_tx_desc as u32);
    a.emit_call_rel32_to(fn_setup_q)?;
    a.emit(&[0x48, 0x89, 0x45, ST_NET_TX_NOTIFY as u8]);

    // Shared DRIVER_OK (+ ring RX doorbell if net!)
    a.patch_rel8_here(jmp_drv_ok)?;
    a.emit(&[0x41, 0xc6, 0x46, 0x14, 0x0f, 0x0f, 0xae, 0xf0, 0x45, 0x84, 0xed]);
    let jnz_no_rxdb = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x48, 0x8b, 0x45, ST_NET_RX_NOTIFY as u8, 0x66, 0xc7, 0x00, 0, 0]);
    a.patch_rel8_here(jnz_no_rxdb)?;

    for p in [jne_n0, ja_n1, jz_n2, jz_n3, jz_n4] {
        a.patch_call_rel32_here(p)?;
    }
    a.emit(&[0x66, 0x41, 0x81, 0xc4, 0x00, 0x08]); // add r12w, 0x0800 -> CF=1 after slot 31!
    a.emit_jcc_rel32_to(0x83, dev_loop)?;

    a.emit(&[0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Helper: emit compact `blk_xfer_4k(rdi = is_write: 0=READ / 1=WRITE) -> rax (0 OK, -1 err/absent)`.
/// Uses zero-copy WRITE from `NOS4_CAFS_VADDR` and safe READ via `NOS4_BLK_BOUNCE_VADDR` + magic check.
/// Calls Lean-proved `os_virtio_blk_ring_exec` (`BUILD_3DESC_CHAIN` + `VALIDATE_USED`).
/// Pushes 1 reg (`rbx`) -> 16-byte stack aligned before every `call`.
fn emit_nos4_blk_xfer_4k(
    a: &mut TrampolineAsm,
    fn_vring_kick: usize,
    layout: &HwLayout,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x89, 0xfb, 0x48, 0x83, 0x7d, ST_BLK_NOTIFY as u8, 0]);
    let jnz_pres = a.emit_jcc_rel8_placeholder(0x75);
    let ret_m1 = a.pos();
    a.emit(&[0x6a, 0xff, 0x58, 0x5b, 0xc3]); // push -1; pop rax; pop rbx; ret

    a.patch_rel8_here(jnz_pres)?;
    a.emit(&[0x48, 0x8d, 0x95]);
    a.emit_i32(ST_BLK_REQ_HDR_OFF);
    a.emit(&[0x31, 0xc0, 0x89, 0x1a, 0x89, 0x42, 4, 0x48, 0x89, 0x42, 8, 0xc6, 0x42, 16, 0xff]);

    a.emit(&[0x48, 0x8d, 0x7a, 32, 0x48, 0xab, 0x48, 0x89, 0xd0, 0x48, 0xab]); // io[0]=0, io[8]=hdr_gpa
    a.emit(&[0xb8]);
    a.emit_u32(layout.blk_bounce as u32);
    a.emit(&[0x85, 0xdb]);
    let jz_rd_buf = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xb8]);
    a.emit_u32(layout.cafs as u32);
    a.patch_rel8_here(jz_rd_buf)?;
    a.emit(&[0x48, 0xab, 0x31, 0xc0, 0xb4, 16, 0x48, 0xab, 0x48, 0x8d, 0x42, 16, 0x48, 0xab, 0x89, 0xd8, 0x48, 0xab]);

    a.emit(&[0xbf]);
    a.emit_u32(layout.blk_vq_state as u32);
    a.emit(&[0x48, 0x8d, 0x72, 32, 0x6a, 1, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS4_BLK_RING_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    a.emit_jcc_rel8_to(0x78, ret_m1)?;

    a.emit(&[0xbe]);
    a.emit_u32((layout.blk_vq_state + 64) as u32);
    a.emit(&[0xbf]);
    a.emit_u32(layout.blk_desc as u32);
    a.emit(&[0x6a, 6, 0x59, 0xf3, 0x48, 0xa5, 0xbe]);
    a.emit_u32(layout.blk_avail as u32);
    a.emit(&[0x31, 0xd2, 0x48, 0x8b, 0x7d, ST_BLK_NOTIFY as u8, 0x31, 0xc0]);
    a.emit_call_rel32_to(fn_vring_kick)?;

    a.emit(&[0xb8]);
    a.emit_u32((layout.blk_vq_state + 16) as u32);
    a.emit(&[0x48, 0x8b, 0x30, 0xbf]);
    a.emit_u32(layout.blk_used as u32);
    a.emit(&[0x31, 0xc9, 0xff, 0xc9]); // rcx = 0xFFFF_FFFF timeout
    let poll_used = a.pos();
    a.emit(&[0x0f, 0xb7, 0x47, 2, 0x66, 0x39, 0xf0]);
    let jne_used = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xf3, 0x90]);
    a.emit_jcc_rel8_to(0xe2, poll_used)?;
    let jmp_f2 = a.emit_jcc_rel8_placeholder(0xeb);

    a.patch_rel8_here(jne_used)?;
    a.emit(&[0x0f, 0xae, 0xe8, 0x89, 0xf2, 0x83, 0xe2, 15, 0x48, 0x8b, 0x4c, 0xd7, 4, 0xbf]);
    a.emit_u32((layout.blk_vq_state + 1280) as u32);
    a.emit(&[0x48, 0x89, 0x0c, 0xd7, 0x29, 0xf0, 0x0f, 0xb7, 0xc0, 0x48, 0x01, 0xf0]);
    a.emit(&[0x48, 0x8d, 0xb5]);
    a.emit_i32(ST_BLK_IO_OFF);
    a.emit(&[0x48, 0x89, 0x06, 0x0f, 0xb6, 0x46, 0xf0, 0x48, 0x89, 0x46, 8]);

    a.emit(&[0xbf]);
    a.emit_u32(layout.blk_vq_state as u32);
    a.emit(&[0x6a, 2, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS4_BLK_RING_VADDR)?;
    a.emit(&[0x85, 0xc0]);
    let jnz_f3 = a.emit_jcc_rel8_placeholder(0x75);

    a.emit(&[0x85, 0xdb]);
    let jnz_ok = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xbe]);
    a.emit_u32(layout.blk_bounce as u32);
    a.emit(&[0x48, 0xb8]);
    a.emit_u64(NOS4_CAFS_MAGIC);
    a.emit(&[0x48, 0x39, 0x06]);
    let jne_ok = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xbf]);
    a.emit_u32(layout.cafs as u32);
    a.emit(&[0x31, 0xc9, 0xb5, 2, 0xf3, 0x48, 0xa5]);

    a.patch_rel8_here(jnz_ok)?;
    a.patch_rel8_here(jne_ok)?;
    a.emit(&[0x31, 0xc0, 0x5b, 0xc3]);

    a.patch_rel8_here(jmp_f2)?;
    a.patch_rel8_here(jnz_f3)?;
    a.emit(&[0x6a, 0xff, 0x58, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Helper: emit zero-copy `net_tx_nmsh(rdi=op, rsi=pay, rdx=len, rcx=dst_ip_or_0, r8=dst_mac_or_0, r9=seq_or_0)`.
/// Builds Eth+IPv4+UDP 4242 header directly at `NOS4_NET_PKT_BUF_VADDR` (`NET_TX_BUF + 12`) via
/// Lean-proved `os_net_frame_exec` (`BUILD_UDP_ETH_IP_HDR`), patches RFC 1071 IPv4 checksum, and
/// transmits synchronously on VirtIO-net TX queue 1. Pushes 3 regs (`rbx, r12, r13`) -> 16B aligned.
fn emit_nos4_net_tx_nmsh(a: &mut TrampolineAsm, fn_vring_kick: usize) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55, 0x48, 0x83, 0x7d, ST_NET_TX_NOTIFY as u8, 0]);
    let jnz_tx = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);

    a.patch_rel8_here(jnz_tx)?;
    a.emit(&[0x49, 0x89, 0xfd, 0x49, 0x89, 0xd4, 0x48, 0x89, 0xf3, 0x85, 0xc9]);
    let jnz_ip = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x48, 0x8b, 0x4d, ST_NET_PEER_IP as u8]);
    a.patch_rel8_here(jnz_ip)?;

    // Fill NET_IO via stosq (src_ip, dst_ip, 4242, 4242, len+24, 0)
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_NET_IO_VADDR as u32);
    a.emit(&[0x48, 0x8b, 0x45, ST_NET_OUR_IP as u8, 0x48, 0xab, 0x48, 0x89, 0xc8, 0x48, 0xab]);
    a.emit(&[0xb8]);
    a.emit_u32(u32::from(NOS4_MESH_UDP_PORT));
    a.emit(&[0x48, 0xab, 0x48, 0xab, 0x49, 0x8d, 0x44, 0x24, 24, 0x48, 0xab, 0x31, 0xc0, 0x48, 0xab]);

    // Zero 12 B virtio_net_hdr_v1 + write MACs & NMSH v1 at rdi = NET_PKT_BUF
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_NET_PKT_BUF_VADDR as u32);
    a.emit(&[0x48, 0x89, 0x47, 0xf4, 0x89, 0x47, 0xfc, 0x4d, 0x85, 0xc0]);
    let jnz_uc = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x6a, 0xff, 0x58, 0xab, 0x66, 0xab]);
    let jmp_sm = a.emit_jcc_rel8_placeholder(0xeb);
    a.patch_rel8_here(jnz_uc)?;
    a.emit(&[0x4c, 0x89, 0xc6, 0xa5, 0x66, 0xa5]);
    a.patch_rel8_here(jmp_sm)?;
    a.emit(&[0x48, 0x8d, 0x75, ST_NET_MAC as u8, 0xa5, 0x66, 0xa5]);

    // Jump rdi to NMSH payload at PKT+42 (rdi += 30) and fill 24 B NMSH v1 via stos*
    a.emit(&[0x48, 0x83, 0xc7, 30, 0xb8]);
    a.emit_u32(NOS4_NMSH_MAGIC);
    a.emit(&[0xab, 0xb0, 1, 0xaa, 0x44, 0x89, 0xe8, 0xaa, 0x6a, 0x1f, 0x58, 0x66, 0xab, 0x31, 0xc0, 0xab]);
    a.emit(&[0x4d, 0x85, 0xc9]);
    let jnz_sq = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x48, 0xff, 0x45, ST_NET_SEQ as u8, 0x4c, 0x8b, 0x4d, ST_NET_SEQ as u8]);
    a.patch_rel8_here(jnz_sq)?;
    a.emit(&[0x44, 0x89, 0xc8, 0xab, 0x44, 0x89, 0xe0, 0xab]);
    a.emit(&[0x0f, 0xb6, 0x45, (ST_NET_MAC + 5) as u8, 0xab, 0x48, 0x89, 0xde, 0x4c, 0x89, 0xe1, 0xf3, 0xa4]);

    // Call Lean-proved os_net_frame_exec(BUILD_UDP_ETH_IP_HDR, cksum=0)
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_NET_PKT_BUF_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_NET_IO_VADDR as u32);
    a.emit(&[0x6a, 2, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS4_NET_FRAME_VADDR)?;

    // Exact RFC 1071 IPv4 header checksum over pkt[14..34] -> patch [rsi-10] (pkt[24..26])
    a.emit(&[0xbe]);
    a.emit_u32((NOS4_NET_PKT_BUF_VADDR + 14) as u32);
    a.emit(&[0x31, 0xc0, 0x31, 0xd2, 0x6a, 10, 0x59]);
    let ck_lp = a.pos();
    a.emit(&[0x66, 0xad, 0x86, 0xc4, 0x01, 0xc2]);
    a.emit_jcc_rel8_to(0xe2, ck_lp)?;
    a.emit(&[0x89, 0xd0, 0xc1, 0xe8, 16, 0x66, 0x01, 0xc2, 0x66, 0x83, 0xd2, 0]);
    a.emit(&[0x66, 0xf7, 0xd2, 0x86, 0xd6, 0x66, 0x89, 0x56, 0xf6]);

    // Submit synchronous VirtIO-net TX desc 0 via shared vring_kick (zero-copy from NET_TX_BUF)
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_NET_TX_DESC_VADDR as u32);
    a.emit(&[0xb8]);
    a.emit_u32(NOS4_NET_TX_BUF_VADDR as u32);
    a.emit(&[0x48, 0xab, 0x41, 0x8d, 0x44, 0x24, 78, 0xab, 0x31, 0xc0, 0xab, 0xbe]);
    a.emit_u32(NOS4_NET_TX_AVAIL_VADDR as u32);
    a.emit(&[0x31, 0xd2, 0x48, 0x8b, 0x7d, ST_NET_TX_NOTIFY as u8, 0xb0, 1]);
    a.emit_call_rel32_to(fn_vring_kick)?;
    a.emit(&[0x81, 0xc6]);
    a.emit_u32(0x1000); // esi = NET_TX_USED
    a.emit(&[0x31, 0xc9, 0xff, 0xc9]);
    let tx_w = a.pos();
    a.emit(&[0x66, 0x39, 0x46, 2]);
    let je_tx = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xf3, 0x90]);
    a.emit_jcc_rel8_to(0xe2, tx_w)?;
    a.patch_rel8_here(je_tx)?;

    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Helper: emit zero-copy `net_poll_rx()` — consumes 1 VirtIO-net RX frame directly from
/// `RX_BUFS[desc] + 12`, classifies via Lean-proved `os_net_frame_exec` (`CLASSIFY_RX`),
/// dispatches UDP 4242 `NMSH v1` requests into `os_pure_kernel_step` (PING/KV_GET/KV_SET/MIGRATE)
/// and replies (or latches replies `opcode & 0x80`), then recycles descriptor via `vring_kick`.
/// Pushes 3 regs (`rbx, r12, r13`) -> 16B aligned.
fn emit_nos4_net_poll_rx(
    a: &mut TrampolineAsm,
    fn_vring_kick: usize,
    fn_net_tx_nmsh: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]);

    a.emit(&[0x48, 0x83, 0x7d, ST_NET_RX_NOTIFY as u8, 0]);
    let jz_r0 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_NET_RX_USED_VADDR as u32);
    a.emit(&[0x0f, 0xb7, 0x46, 2, 0x48, 0x8b, 0x55, ST_NET_RX_LAST_USED as u8, 0x66, 0x39, 0xd0]);
    let je_r1 = a.emit_jcc_rel8_placeholder(0x74);

    a.emit(&[0x0f, 0xae, 0xe8, 0x48, 0xff, 0x45, ST_NET_RX_LAST_USED as u8, 0x83, 0xe2, 15]);
    a.emit(&[0x44, 0x8b, 0x64, 0xd6, 4, 0x8b, 0x4c, 0xd6, 8, 0x41, 0x83, 0xfc, NOS4_VIRTIO_QSZ as u8]);
    let jb_valid_desc = a.emit_jcc_rel8_placeholder(0x72);

    a.patch_rel8_here(jz_r0)?;
    a.patch_rel8_here(je_r1)?;
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);

    // Zero-copy RX pointer: rbx = RX_BUFS + (r12d << 11) + 12; rcx = used_len - 12
    a.patch_rel8_here(jb_valid_desc)?;
    a.emit(&[0x44, 0x89, 0xe3, 0xc1, 0xe3, 11, 0x81, 0xc3]);
    a.emit_u32((NOS4_NET_RX_BUFS_VADDR + 12) as u32);
    a.emit(&[0x83, 0xe9, 12]);
    let jb_rec0 = a.emit_jcc_rel8_placeholder(0x72);
    a.emit(&[0x81, 0xf9]);
    a.emit_u32(1520);
    let ja_rec1 = a.emit_jcc_rel8_placeholder(0x77);

    // Lean-proved os_net_frame_exec(CLASSIFY_RX, pkt=rbx, io=NET_IO, len=rcx)
    a.emit(&[0x48, 0x89, 0xdf, 0xbe]);
    a.emit_u32(NOS4_NET_IO_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a]);
    a.emit_call_abs_vaddr(NOS4_NET_FRAME_VADDR)?;

    // Validate UDP (al==4), dst_port==4242, udp_len>=24, NMSH v1, 24+plen<=udp_len, plen<=255
    a.emit(&[0x3c, 4]);
    let jne_rec2 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_NET_IO_VADDR as u32);
    a.emit(&[0x66, 0x81, 0x7e, 32]);
    a.emit_u16(NOS4_MESH_UDP_PORT);
    let jne_rec3 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x83, 0x7e, 48, 24]);
    let jb_rec4 = a.emit_jcc_rel8_placeholder(0x72);
    a.emit(&[0x81, 0x7b, 42]);
    a.emit_u32(NOS4_NMSH_MAGIC);
    let jne_rec5 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x80, 0x7b, 46, 1]);
    let jne_rec6 = a.emit_jcc_rel8_placeholder(0x75);

    a.emit(&[0x44, 0x0f, 0xb6, 0x6b, 47, 0x8b, 0x4b, 58, 0x8d, 0x41, 24, 0x3b, 0x46, 48]);
    let ja_rec7 = a.emit_jcc_rel8_placeholder(0x77);
    a.emit(&[0x81, 0xf9]);
    a.emit_u32(255);
    let ja_rec8 = a.emit_jcc_rel8_placeholder(0x77);
    let jmp_valid = a.emit_jcc_rel8_placeholder(0xeb);

    // Mid-function recycle + return pad (keeps ALL rel8 jumps within +-127 B!)
    let recycle_pad = a.pos();
    for p in [
        jb_rec0, ja_rec1, jne_rec2, jne_rec3, jb_rec4, jne_rec5, jne_rec6, ja_rec7, ja_rec8,
    ] {
        a.patch_rel8_here(p)?;
    }
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_NET_RX_AVAIL_VADDR as u32);
    a.emit(&[0x44, 0x89, 0xe2, 0x48, 0x8b, 0x7d, ST_NET_RX_NOTIFY as u8, 0x31, 0xc0]);
    a.emit_call_rel32_to(fn_vring_kick)?;
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);

    // ---- Valid NMSH v1 packet: reply vs request ----
    a.patch_rel8_here(jmp_valid)?;
    a.emit(&[0x41, 0xf6, 0xc5, 0x80]);
    let jz_req = a.emit_jcc_rel8_placeholder(0x74);

    // REPLY: latch into ST_NET_REPLY_* and jump back to recycle_pad
    a.emit(&[0x4c, 0x89, 0x6d, ST_NET_REPLY_OP as u8, 0x48, 0x89, 0x4d, ST_NET_REPLY_LEN as u8]);
    a.emit(&[0x48, 0x8d, 0x73, 66, 0x48, 0x8d, 0xbd]);
    a.emit_i32(ST_NET_REPLY_BUF_OFF);
    a.emit(&[0xf3, 0xa4, 0xfe, 0x45, ST_NET_REPLY_READY as u8]);
    a.emit_jcc_rel8_to(0xeb, recycle_pad)?;

    // REQUEST: PING(1), KV_GET(2), KV_SET(3), MIGRATE(7)
    a.patch_rel8_here(jz_req)?;
    a.emit(&[0xba]);
    a.emit_u32(NOS4_NET_KERNEL_IO_VADDR as u32);
    a.emit(&[0x44, 0x89, 0xe8, 0x3c, 1]);
    let jne_kv = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xc7, 0x42, 8]);
    a.emit_u32(0x474e_4f50); // "PONG"
    a.emit(&[0x48, 0x8d, 0x72, 8, 0x6a, 4, 0x5a]); // rsi=IO+8, rdx=4
    let jmp_tx_rep = a.emit_jcc_rel8_placeholder(0xeb);

    a.patch_rel8_here(jne_kv)?;
    a.emit(&[0x2c, 2, 0x3c, 1]);
    let jbe_kv = a.emit_jcc_rel8_placeholder(0x76);
    a.emit(&[0x3c, 5]);
    a.emit_jcc_rel8_to(0x75, recycle_pad)?;
    a.emit(&[0x48, 0xb8]);
    a.emit_u64(0x0000_006e_7761_7073); // "spawn"
    a.emit(&[0x48, 0x89, 0x42, 8, 0x48, 0xc7, 0x02, 5, 0, 0, 0]);
    let jmp_kern = a.emit_jcc_rel8_placeholder(0xeb);

    a.patch_rel8_here(jbe_kv)?;
    a.emit(&[0x48, 0x89, 0x0a, 0x48, 0x8d, 0x73, 66, 0x48, 0x8d, 0x7a, 8, 0xf3, 0xa4]);

    a.patch_rel8_here(jmp_kern)?;
    a.emit(&[0x48, 0x89, 0xd6, 0x48, 0x8b, 0x0e, 0xbf]);
    a.emit_u32(NOS4_OS_WORLD_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_NET_KERNEL_IO_VADDR as u32);
    a.emit(&[0x48, 0xad, 0x89, 0xc2, 0x83, 0xea, 7]);
    let jae_ns = a.emit_jcc_rel8_placeholder(0x73);
    a.emit(&[0x31, 0xd2]);
    a.patch_rel8_here(jae_ns)?;

    // Reply directly using rx_src_ip=[NET_IO+8], rx_src_mac=rbx+6, rx_seq=[rbx+54]!
    a.patch_rel8_here(jmp_tx_rep)?;
    a.emit(&[0x44, 0x89, 0xe8, 0x0c, 0x80, 0x89, 0xc7, 0xb8]);
    a.emit_u32(NOS4_NET_IO_VADDR as u32);
    a.emit(&[0x48, 0x8b, 0x48, 8, 0x4c, 0x8d, 0x43, 6, 0x44, 0x8b, 0x4b, 54]);
    a.emit_call_rel32_to(fn_net_tx_nmsh)?;
    a.emit_jmp_rel32_to(recycle_pad)?;
    Ok(fn_off)
}

/// Helper: emit compact `net_rpc_and_format(rdi=op, rsi=pay, rdx=len, rcx=prefix_mesh_ok)`.
/// Uses inline 36-byte ASCII template (`MESH_OK MESH_NET_RX op=0x80 \nnoble> `).
/// Pushes 3 regs (`rbx, r12, r13`) -> 16B aligned.
fn emit_nos4_net_rpc_and_format(
    a: &mut TrampolineAsm,
    fn_net_tx_nmsh: usize,
    fn_net_poll_rx: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]);
    a.emit(&[0x89, 0xcb, 0x31, 0xc9, 0x88, 0x4d, ST_NET_REPLY_READY as u8, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9]);
    a.emit_call_rel32_to(fn_net_tx_nmsh)?;

    a.emit(&[0x41, 0xbc]);
    a.emit_u32(20_000_000);
    let wait_rep = a.pos();
    a.emit_call_rel32_to(fn_net_poll_rx)?;
    a.emit(&[0x80, 0x7d, ST_NET_REPLY_READY as u8, 0]);
    let jnz_got = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xf3, 0x90, 0x41, 0xff, 0xcc]);
    a.emit_jcc_rel8_to(0x75, wait_rep)?;

    a.patch_rel8_here(jnz_got)?;
    // Inline 36-byte template via `call after_str; .ascii "..."; pop rsi`
    let call_str = a.pos();
    a.emit(&[0xe8]);
    a.emit_u32(36);
    a.emit(b"MESH_OK MESH_NET_RX op=0x80 \nnoble> ");
    debug_assert_eq!(a.pos() - call_str, 5 + 36);
    a.emit(&[0x5e, 0xbf]); // pop rsi; mov edi, IO_BUF + 8
    a.emit_u32((NOS4_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0x6a, 28, 0x59, 0x85, 0xdb]); // rcx=28; test ebx, ebx
    let jnz_pref = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x48, 0x83, 0xc6, 8, 0x80, 0xe9, 8]); // skip "MESH_OK " -> rcx=20
    a.patch_rel8_here(jnz_pref)?;
    a.emit(&[0xf3, 0xa4, 0x49, 0x89, 0xf4]); // rep movsb; r12 = &"\nnoble> "!

    a.emit(&[0x80, 0x7d, ST_NET_REPLY_READY as u8, 0]);
    let jnz_ok = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xc7, 0x47, 0xf4]); // overwrite "_RX " at [rdi-12] with "_ERR", rdi -= 8
    a.emit_u32(0x5252_455f);
    a.emit(&[0x48, 0x83, 0xef, 8]);
    let jmp_tail = a.emit_jcc_rel8_placeholder(0xeb);

    a.patch_rel8_here(jnz_ok)?;
    a.emit(&[0x0f, 0xb6, 0x45, ST_NET_REPLY_OP as u8, 0x24, 0x0f, 0x04, b'0', 0x88, 0x47, 0xfe]);
    a.emit(&[0x8b, 0x4d, ST_NET_REPLY_LEN as u8, 0x48, 0x8d, 0xb5]);
    a.emit_i32(ST_NET_REPLY_BUF_OFF);
    a.emit(&[0xf3, 0xa4]);

    a.patch_rel8_here(jmp_tail)?;
    a.emit(&[0x4c, 0x89, 0xe6, 0x48, 0xa5, 0xbe]); // mov rsi, r12; movsq ("\nnoble> "); mov esi, IO_BUF
    a.emit_u32(NOS4_IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0x8d, 0x46, 8, 0x48, 0x29, 0xc7, 0x48, 0x89, 0x3e]);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Assemble the complete NOS-4 zero-C11, zero-Clang, zero-`ld.lld` pure-Rust x86-64 hardware
/// bridge trampoline (`< 2,500 B`):
/// - 32-bit PVH entry -> 64-bit Long Mode + 4 KiB W^X + 64-bit IDT (32 vectors `0..31`)
/// - VirtIO 1.0 PCI MMIO discovery (`0x1AF4`: blk `0x1042/1001`, net `0x1041/1000`) + dynamic 2 MiB MMIO mapper
/// - VirtIO-blk persistent CAFS (`os_world[4096..8192)`) via Lean-proved `os_virtio_blk_ring_exec`
/// - VirtIO-net UDP `4242` `NMSH v1` 2-node live mesh via Lean-proved `os_net_frame_exec` + `os_pure_kernel_step`
/// - COM1 serial loop + clean ACPI S5 poweroff
///
/// Returns `(trampoline_bytes, idt_stubs_offset_in_rx)`.
pub fn assemble_nos4_trampoline() -> Result<(Vec<u8>, usize), CallError> {
    let mut a = TrampolineAsm::with_capacity(2450);

    // 1. 32-bit Protected Mode PVH Entry (`_pvh_start` at 0x0020_0000)
    a.emit(&[0xfa, 0xfc, 0x0f, 0x20, 0xe0, 0x83, 0xc8, 0x20, 0x0f, 0x22, 0xe0, 0xb8]);
    a.emit_u32(NOS4_PML4_VADDR as u32);
    a.emit(&[0x0f, 0x22, 0xd8, 0xb9]);
    a.emit_u32(0xc000_0080);
    a.emit(&[0x0f, 0x32, 0x0d]);
    a.emit_u32(0x0000_0900);
    a.emit(&[0x0f, 0x30, 0x0f, 0x20, 0xc0, 0x83, 0xe0, 0xfb, 0x0d]);
    a.emit_u32(0x8001_0002);
    a.emit(&[0x0f, 0x22, 0xc0, 0x0f, 0x01, 0x15]);
    a.emit_u32(NOS4_GDTR_VADDR as u32);
    let start64_vaddr = RX_LOAD_VADDR + (a.pos() as u64) + 7;
    a.emit(&[0xea]);
    a.emit_u32(start64_vaddr as u32);
    a.emit_u16(0x0008);

    // 2. 64-bit Long Mode Entry (set RSP FIRST before any push!) + 64-bit IDT Load + BSS Zero + COM1 Init
    a.emit(&[0xbc]); // mov esp, NOS4_STACK_TOP_VADDR
    a.emit_u32(NOS4_STACK_TOP_VADDR as u32);
    a.emit(&[0x6a, 0x10, 0x58, 0x8e, 0xd8, 0x8e, 0xc0, 0x8e, 0xd0]);
    a.emit(&[0xb8]);
    a.emit_u32(NOS4_IDTR_VADDR as u32);
    a.emit(&[0x0f, 0x01, 0x18, 0xbf]);
    a.emit_u32(NOS4_OS_WORLD_VADDR as u32);
    a.emit(&[0xb9]);
    a.emit_u32(((NOS4_STACK_GUARD_VADDR - NOS4_OS_WORLD_VADDR) / 8) as u32);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab, 0xbd]);
    a.emit_u32(NOS4_ST_VADDR as u32);

    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03f9);
    for (dl, val) in [(0xf9u8, 0x00u8), (0xfb, 0x03), (0xfa, 0xc7), (0xfc, 0x03)] {
        a.emit(&[0xb2, dl, 0xb0, val, 0xee]);
    }

    let jmp_boot_main = a.emit_jmp_rel32_placeholder();

    // 3. Hardware Bridge Subroutines
    let fn_com1_putc = emit_nos4_com1_putc(&mut a)?;
    let fn_drain_tx = emit_nos4_drain_tx(&mut a, fn_com1_putc, &NOS4_HW_LAYOUT)?;
    let fn_vring_kick = emit_nos4_vring_kick(&mut a)?;
    let fn_poweroff = emit_nos4_poweroff(&mut a)?;
    let idt_stubs_off = emit_nos4_idt_stubs(&mut a, fn_com1_putc, fn_poweroff)?;
    let fn_map_mmio = emit_nos4_map_mmio_2m(&mut a, &NOS4_HW_LAYOUT)?;
    let (fn_pci_read32, fn_pci_write32) = emit_nos4_pci_helpers(&mut a)?;
    let fn_setup_q = emit_nos4_virtio_setup_queue(&mut a, fn_map_mmio)?;
    let fn_virtio_init = emit_nos4_virtio_init_all(
        &mut a,
        fn_pci_read32,
        fn_pci_write32,
        fn_map_mmio,
        fn_setup_q,
        &NOS4_HW_LAYOUT,
    )?;
    let fn_blk_xfer_4k = emit_nos4_blk_xfer_4k(&mut a, fn_vring_kick, &NOS4_HW_LAYOUT)?;
    let fn_net_tx_nmsh = emit_nos4_net_tx_nmsh(&mut a, fn_vring_kick)?;
    let fn_net_poll_rx = emit_nos4_net_poll_rx(&mut a, fn_vring_kick, fn_net_tx_nmsh)?;
    let fn_net_rpc = emit_nos4_net_rpc_and_format(&mut a, fn_net_tx_nmsh, fn_net_poll_rx)?;

    // 4. `_boot_main`: VirtIO Discovery -> BOOT_INIT -> CAFS Restore -> Main Loop
    a.patch_call_rel32_here(jmp_boot_main)?;
    a.emit_call_rel32_to(fn_virtio_init)?;
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_OS_WORLD_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_IO_BUF_VADDR as u32);
    a.emit(&[0x31, 0xd2, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0x31, 0xff]);
    a.emit_call_rel32_to(fn_blk_xfer_4k)?;
    a.emit_call_rel32_to(fn_drain_tx)?;

    // 5. Main Interactive Serial + VirtIO-Net Live Mesh Loop
    let main_loop = a.pos();
    a.emit(&[0x31, 0xdb]);

    let rx_wait = a.pos();
    a.emit_call_rel32_to(fn_net_poll_rx)?;
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_IO_BUF_VADDR as u32);
    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03fd);
    a.emit(&[0xec, 0xa8, 1]);
    a.emit_jcc_rel8_to(0x74, rx_wait)?;
    a.emit(&[0xb2, 0xf8, 0xec, 0x3c, 0x0d]);
    a.emit_jcc_rel8_to(0x74, rx_wait)?;
    a.emit(&[0x3c, 0x0a]);
    let je_rx_done = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x80, 0xfb, 255]);
    a.emit_jcc_rel8_to(0x73, rx_wait)?;
    a.emit(&[0x88, 0x44, 0x1e, 8, 0xff, 0xc3]);
    a.emit_jcc_rel8_to(0xeb, rx_wait)?;

    a.patch_rel8_here(je_rx_done)?;
    a.emit(&[0x48, 0x89, 0x1e]); // [IO_BUF] = rx_len

    // Unified live network mesh dispatcher (`mesh <op>` / `mesh-tx <op>` when VirtIO-net is active)
    a.emit(&[0x48, 0x83, 0x7d, ST_NET_TX_NOTIFY as u8, 0]);
    let jz_sh0 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x83, 0xfb, 9]);
    let jb_sh1 = a.emit_jcc_rel8_placeholder(0x72);
    a.emit(&[0x81, 0x7e, 8]);
    a.emit_u32(0x6873_656d); // "mesh"
    let jne_sh2 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x6a, 5, 0x5a, 0x80, 0x7e, 12, b' ']);
    let je_pfx = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x80, 0x7e, 12, b'-']);
    let jne_sh4 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xb2, 8]);

    a.patch_rel8_here(je_pfx)?;
    a.emit(&[0x66, 0x8b, 0x44, 0x16, 8, 0x6a, 1, 0x5f, 0x66, 0x3d]); // ax=2B subcmd, edi=1
    a.emit_u16(0x6970); // "pi"
    let je_rpc0 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xff, 0xc7, 0x66, 0x3d]); // edi=2, "ge"
    a.emit_u16(0x6567);
    let je_rpc1 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xff, 0xc7, 0x66, 0x3d]); // edi=3, "se"
    a.emit_u16(0x6573);
    let je_rpc2 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x66, 0x3d]); // "mi"
    a.emit_u16(0x696d);
    let je_mig = a.emit_jcc_rel8_placeholder(0x74);

    for p in [jz_sh0, jb_sh1, jne_sh2, jne_sh4] {
        a.patch_rel8_here(p)?;
    }
    let jmp_shell = a.emit_jcc_rel8_placeholder(0xeb);

    // Live 2-node SIP migration: normalize to "mesh migrate", execute locally, then UDP 4242 MIGRATE (op=7)
    a.patch_rel8_here(je_mig)?;
    a.emit(&[0x48, 0x8b, 0x44, 0x16, 8, 0xc6, 0x46, 12, b' ', 0x48, 0x89, 0x46, 13, 0xbf]);
    a.emit_u32(NOS4_OS_WORLD_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x6a, 12, 0x59, 0x48, 0x89, 0x0e]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0xbe]);
    a.emit_u32(NOS4_IO_BUF_VADDR as u32);
    a.emit(&[0x80, 0x7e, 8, b'M']);
    let jne_mig_done = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x6a, 7, 0x5f, 0x31, 0xd2, 0x6a, 1, 0x59]);
    let jmp_rpc_go = a.emit_jcc_rel8_placeholder(0xeb);

    a.patch_rel8_here(je_rpc0)?;
    a.patch_rel8_here(je_rpc1)?;
    a.patch_rel8_here(je_rpc2)?;
    a.emit(&[0x48, 0x8d, 0x74, 0x16, 8, 0x29, 0xd3, 0x89, 0xda, 0x31, 0xc9]);
    a.patch_rel8_here(jmp_rpc_go)?;
    a.emit_call_rel32_to(fn_net_rpc)?;
    a.patch_rel8_here(jne_mig_done)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit_jmp_rel32_to(main_loop)?;

    // Normal shell dispatch into Lean-proved `os_pure_kernel_step`
    a.patch_rel8_here(jmp_shell)?;
    a.emit(&[0xbf]);
    a.emit_u32(NOS4_OS_WORLD_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x89, 0xd9]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0x93, 0xbe]); // xchg eax, ebx; mov esi, IO_BUF
    a.emit_u32(NOS4_IO_BUF_VADDR as u32);

    // Persist CAFS 4 KiB snapshot to VirtIO-blk on "WRITE_OK" ("WR") or "MKFS_OK" ("MK")
    // (blk_xfer_4k returns immediately if ST_BLK_NOTIFY == 0!)
    a.emit(&[0x66, 0x8b, 0x46, 8, 0x66, 0x3d]);
    a.emit_u16(0x5257); // "WR"
    let je_fl = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x66, 0x3d]);
    a.emit_u16(0x4b4d); // "MK"
    let jne_no_fl2 = a.emit_jcc_rel8_placeholder(0x75);
    a.patch_rel8_here(je_fl)?;
    a.emit(&[0x6a, 1, 0x5f]);
    a.emit_call_rel32_to(fn_blk_xfer_4k)?;

    a.patch_rel8_here(jne_no_fl2)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit(&[0x85, 0xdb]);
    a.emit_jcc_rel32_to(0x84, main_loop)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;

    if a.code.len() > MAX_NOS4_TRAMPOLINE_BYTES {
        return Err(CallError::new(
            "E_PURE_OS_TRAMPOLINE_TOO_LARGE",
            format!(
                "NOS-4 trampoline size {} exceeds budget {} (putc={}, drain={}, kick={}, pwr={}, idt={}, mmio={}, pci={}, q={}, init={}, blk={}, tx={}, rx={}, rpc={}, main={})",
                a.code.len(),
                MAX_NOS4_TRAMPOLINE_BYTES,
                fn_com1_putc,
                fn_drain_tx,
                fn_vring_kick,
                fn_poweroff,
                idt_stubs_off,
                fn_map_mmio,
                fn_pci_read32,
                fn_setup_q,
                fn_virtio_init,
                fn_blk_xfer_4k,
                fn_net_tx_nmsh,
                fn_net_poll_rx,
                fn_net_rpc,
                main_loop,
            ),
        ));
    }

    Ok((a.code, idt_stubs_off))
}

// ============================================================================
// 2C. NOS-7 Pure-Rust Config Page & x86-64 Hardware Bridge
//     (Boot RX Self-Hash + Crypto Mesh Auth + Noble Core Firewall + CoW W^X + 4-Core SMP)
// ============================================================================

/// Exact virtual addresses of NUL-terminated static strings inside `NOS7_CONFIG_VADDR` (Page 23).
#[derive(Clone, Copy)]
struct Nos7StrAddrs {
    boot_ok: u32,
    boot_tamper: u32,
    auth_pong: u32,
    err_mac: u32,
    err_replay: u32,
    err_auth: u32,
    err_cap: u32,
    err_rate: u32,
    err_capsule: u32,
    deploy_ok: u32,
    smp_prefix: u32,
    smp_preempts: u32,
    smp_msgs: u32,
    smp_mig: u32,
    smp_neg: u32,
    smp_err: u32,
    prompt: u32,
    mesh_ok_pfx: u32,
    mesh_rx_pfx: u32,
    mesh_err: u32,
}

/// Build the 4 KiB static `RW+NX` NOS-7 config page (`NOS7_CONFIG_VADDR`) and return its exact
/// string virtual addresses so the trampoline assembler never hardcodes string offsets.
fn build_nos7_config_page(verified_kernel: &[u8]) -> Result<([u8; PAGE_SIZE], Nos7StrAddrs), CallError> {
    if verified_kernel.len() < NOS7_BOOT_RX_HASH_LEN {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "verified kernel shorter than 960 B boot RX hash slice",
        ));
    }
    let mut page = [0u8; PAGE_SIZE];

    // 1. Baked 256-bit expected ARX digest of `os_pure_kernel_step[0..960)` at +0x000
    let boot_digest = compute_arx_capsule_digest(&verified_kernel[..NOS7_BOOT_RX_HASH_LEN]);
    for (i, w) in boot_digest.iter().enumerate() {
        write_u64_le(&mut page, NOS7_CFG_BOOT_DIGEST_OFF + i * 8, *w);
    }

    // 2. Shared 256-bit mesh secret key at +0x020
    for (i, w) in NOS7_MESH_SHARED_KEY.iter().enumerate() {
        write_u64_le(&mut page, NOS7_CFG_MESH_KEY_OFF + i * 8, *w);
    }

    // 3. Deployable unseen PCC Code Capsule template (80 B) at +0x040 (TX-only data in PT_LOAD[1] NX!)
    //    [0..32) expected digest | [32..40) selector=1 | [40..48) input_arg=6 | [48..56) code_len=16
    //    [56..64) reserved=0 | [64..80) 16 B machine code (`imul rax,rdi,7; add rax,13; ret; int3*7`)
    let cap_digest = compute_arx_capsule_digest(&NOS7_UNSEEN_CAPSULE_CODE);
    for (i, w) in cap_digest.iter().enumerate() {
        write_u64_le(&mut page, NOS7_CFG_CAPSULE_OFF + i * 8, *w);
    }
    write_u64_le(&mut page, NOS7_CFG_CAPSULE_OFF + 32, 1);
    write_u64_le(&mut page, NOS7_CFG_CAPSULE_OFF + 40, 6);
    write_u64_le(
        &mut page,
        NOS7_CFG_CAPSULE_OFF + 48,
        NOS7_UNSEEN_CAPSULE_CODE.len() as u64,
    );
    write_u64_le(&mut page, NOS7_CFG_CAPSULE_OFF + 56, 0);
    page[NOS7_CFG_CAPSULE_OFF + 64..NOS7_CFG_CAPSULE_OFF + 80]
        .copy_from_slice(&NOS7_UNSEEN_CAPSULE_CODE);

    // 4. Default Noble Core `os_cap_policy_exec` rules (3 * 40 B = 120 B) at +0x090:
    //    [slot_idx, scheme_id, max_caps, max_hops, quota_limit]
    let policy_rules: [[u64; 5]; 3] = [
        [0, 1, 0x07, 4, 10], // scheme 1 (auth-ping / auth-set): caps <= 0x07, quota 10 (denies 0x1F -> -30)
        [1, 2, 0x07, 4, 2],  // scheme 2 (auth-quota): quota 2 (3rd call -> -36 RATE_LIMIT)
        [2, 8, 0x0f, 2, 4],  // scheme 8 (DEPLOY_CAPSULE): caps <= 0x0F, hops <= 2, quota 4
    ];
    for (r_idx, rule) in policy_rules.iter().enumerate() {
        let base = NOS7_CFG_POLICY_RULES_OFF + r_idx * 40;
        for (w_idx, w) in rule.iter().enumerate() {
            write_u64_le(&mut page, base + w_idx * 8, *w);
        }
    }

    // 5. Table-driven SMP verification script (8 * 72 B = 576 B) at +0x110:
    //    Each entry: [io0, io1, io2, io3, io4, io5, op, arg, expected_rc]
    let smp_ops: [[u64; 9]; 8] = [
        // 0: Reject capability escalation (actor 0 has caps=0x07, requests 0x0F -> -30 ERR_CAP_DENIED)
        [0, 1, 0x42, 111, 222, 0x0f, 3, 0, (-30i64) as u64],
        // 1: Cross-core linear send: actor 0 (core 0) -> actor 1 (core 1), caps=0x03 -> 0
        [0, 1, 0x10, 0xcafe, 0xbeef, 0x03, 3, 0, 0],
        // 2: Cross-core linear send: actor 2 (core 2) -> actor 3 (core 3), caps=0x01 -> 0
        [2, 3, 0x20, 42, 99, 0x01, 3, 0, 0],
        // 3: Cross-core linear recv on running actor 1 -> 0
        [0, 0, 0, 0, 0, 0, 4, 1, 0],
        // 4: Verify linear single-delivery (second recv on actor 1 -> -53 ERR_SMP_NO_MSG)
        [0, 0, 0, 0, 0, 0, 4, 1, (-53i64) as u64],
        // 5: Cross-core linear recv on running actor 3 -> 0
        [0, 0, 0, 0, 0, 0, 4, 3, 0],
        // 6: Reject migrating RUNNING actor 0 -> -54 ERR_SMP_ACTOR_RUNNING
        [0, 3, 0, 0, 0, 0, 5, 0, (-54i64) as u64],
        // 7: Migrate READY actor 4 from core 0 -> core 1 -> 0
        [4, 1, 0, 0, 0, 0, 5, 0, 0],
    ];
    for (idx, op) in smp_ops.iter().enumerate() {
        let base = NOS7_CFG_SMP_OPS_OFF + idx * 72;
        for (w_idx, w) in op.iter().enumerate() {
            write_u64_le(&mut page, base + w_idx * 8, *w);
        }
    }

    // 6. NUL-terminated static ASCII strings starting at +0x360
    let mut cursor = NOS7_CFG_STRINGS_OFF;
    let mut push_str = |s: &[u8]| -> Result<u32, CallError> {
        let off = cursor;
        let end = off + s.len() + 1;
        if end > PAGE_SIZE {
            return Err(CallError::new(
                "E_PURE_OS_LAYOUT",
                "NOS-7 config string table overflow",
            ));
        }
        page[off..off + s.len()].copy_from_slice(s);
        page[off + s.len()] = 0;
        cursor = end;
        Ok((NOS7_CONFIG_VADDR + off as u64) as u32)
    };

    let addrs = Nos7StrAddrs {
        boot_ok: push_str(b"BOOT_RX_OK\n")?,
        boot_tamper: push_str(b"BOOT_RX_TAMPER\n")?,
        auth_pong: push_str(b"AUTH_PONG")?,
        err_mac: push_str(b"ERR_MESH_BAD_MAC -33")?,
        err_replay: push_str(b"ERR_MESH_REPLAY -34")?,
        err_auth: push_str(b"ERR_MESH_AUTH")?,
        err_cap: push_str(b"ERR_CAP_DENIED -30")?,
        err_rate: push_str(b"ERR_RATE_LIMIT -36")?,
        err_capsule: push_str(b"ERR_CAPSULE_TAMPER -35")?,
        deploy_ok: push_str(b"DEPLOY_EXEC_OK val=")?,
        smp_prefix: push_str(b"SMP_OK cores=")?,
        smp_preempts: push_str(b" preempts=")?,
        smp_msgs: push_str(b" msgs=")?,
        smp_mig: push_str(b" mig=")?,
        smp_neg: push_str(b" neg_run=-54 neg_cap=-30")?,
        smp_err: push_str(b"SMP_ERR")?,
        prompt: push_str(b"\nnoble> ")?,
        mesh_ok_pfx: push_str(b"MESH_OK ")?,
        mesh_rx_pfx: push_str(b"MESH_NET_RX op=0x")?,
        mesh_err: push_str(b"MESH_NET_ERR")?,
    };

    Ok((page, addrs))
}

/// Emit NOS-7 compact string/number formatting helpers:
/// `(fn_print_cstr, fn_append_cstr, fn_append_u64_dec, fn_append_hex_byte)`.
fn emit_nos7_str_helpers(
    a: &mut TrampolineAsm,
    fn_com1_putc: usize,
) -> Result<(usize, usize, usize, usize), CallError> {
    // 1. print_cstr(rsi = NUL-terminated ptr)
    let fn_print_cstr = a.pos();
    a.emit(&[0xac, 0x84, 0xc0]); // lodsb; test al, al
    let jz_p = a.emit_jcc_rel8_placeholder(0x74);
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit_jcc_rel8_to(0xeb, fn_print_cstr)?;
    a.patch_rel8_here(jz_p)?;
    a.emit(&[0xc3]);

    // 2. append_cstr(rsi = NUL-terminated ptr, rdi = dst) -> rdi = new_dst
    let fn_append_cstr = a.pos();
    a.emit(&[0xac, 0x84, 0xc0]); // lodsb; test al, al
    let jz_a = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xaa]); // stosb
    a.emit_jcc_rel8_to(0xeb, fn_append_cstr)?;
    a.patch_rel8_here(jz_a)?;
    a.emit(&[0xc3]);

    // 3. append_u64_dec(rax = val, rdi = dst) -> rdi = new_dst (clobbers rax, rcx, rdx, r8)
    let fn_append_u64_dec = a.pos();
    a.emit(&[0x31, 0xc9, 0x41, 0xb8]); // xor ecx, ecx; mov r8d, 10
    a.emit_u32(10);
    let div_lp = a.pos();
    a.emit(&[0x31, 0xd2, 0x49, 0xf7, 0xf0, 0x80, 0xc2, b'0', 0x52, 0xff, 0xc1, 0x48, 0x85, 0xc0]);
    a.emit_jcc_rel8_to(0x75, div_lp)?;
    let pop_lp = a.pos();
    a.emit(&[0x58, 0xaa]); // pop rax; stosb
    a.emit_jcc_rel8_to(0xe2, pop_lp)?;
    a.emit(&[0xc3]);

    // 4. append_hex_byte(al = byte, rdi = dst) -> rdi = new_dst (clobbers rax, rdx)
    let fn_append_hex_byte = a.pos();
    a.emit(&[0x89, 0xc2, 0xc0, 0xe8, 4]); // mov edx, eax; shr al, 4
    let call_nib = a.emit_call_rel32_placeholder();
    a.emit(&[0x89, 0xd0]); // mov eax, edx
    a.patch_call_rel32_here(call_nib)?;
    a.emit(&[0x24, 0x0f, 0x04, b'0', 0x3c, b'9', 0x76, 2, 0x04, 39, 0xaa, 0xc3]);

    Ok((
        fn_print_cstr,
        fn_append_cstr,
        fn_append_u64_dec,
        fn_append_hex_byte,
    ))
}

/// Emit NOS-7 boot self-verification (`os_blake3_auth_exec` `op=3` over 960 B of `os_pure_kernel_step`)
/// plus fail-closed `BOOT_RX_TAMPER` poweroff and default `Noble Core` `os_cap_policy_exec` rule seeding.
///
/// Pushes 1 reg (`rbx`) -> 16-byte stack aligned before every `call`.
fn emit_nos7_boot_verify_and_policy_init(
    a: &mut TrampolineAsm,
    fn_print_cstr: usize,
    fn_poweroff: usize,
    strs: &Nos7StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53]); // push rbx

    // Copy 32 B mesh key (NOS7_CONFIG + 0x20) -> NOS7_AUTH_CTX + 0x00
    a.emit(&[0xbe]);
    a.emit_u32((NOS7_CONFIG_VADDR + NOS7_CFG_MESH_KEY_OFF as u64) as u32);
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_AUTH_CTX_VADDR as u32);
    a.emit(&[0x6a, 4, 0x59, 0xf3, 0x48, 0xa5]);

    // Copy 32 B expected boot RX digest (NOS7_CONFIG + 0x00) -> NOS7_AUTH_CTX + 0x60
    a.emit(&[0xbe]);
    a.emit_u32((NOS7_CONFIG_VADDR + NOS7_CFG_BOOT_DIGEST_OFF as u64) as u32);
    a.emit(&[0xbf]);
    a.emit_u32((NOS7_AUTH_CTX_VADDR + 96) as u32);
    a.emit(&[0x6a, 4, 0x59, 0xf3, 0x48, 0xa5]);

    // Copy 960 B (120 qwords) of `os_pure_kernel_step` (0x0020_1000) -> NOS7_AUTH_PKT + 64
    // (NOS7_AUTH_PKT[0..64) is zero from BSS clear, so selector=0 => compares against ctx[96..128)!)
    a.emit(&[0xbe]);
    a.emit_u32(KERNEL_TEXT_VADDR as u32);
    a.emit(&[0xbf]);
    a.emit_u32((NOS7_AUTH_PKT_VADDR + 64) as u32);
    a.emit(&[0x6a, (NOS7_BOOT_RX_HASH_LEN / 8) as u8, 0x59, 0xf3, 0x48, 0xa5]);

    // Call Lean-proved `os_blake3_auth_exec(AUTH_CTX, AUTH_PKT, op=3, arg=960)`
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_AUTH_CTX_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_AUTH_PKT_VADDR as u32);
    a.emit(&[0x6a, 3, 0x5a, 0xb9]);
    a.emit_u32(NOS7_BOOT_RX_HASH_LEN as u32);
    a.emit_call_abs_vaddr(NOS7_BLAKE3_AUTH_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jz_ok = a.emit_jcc_rel8_placeholder(0x74);

    // Fail-closed tamper halt!
    a.emit(&[0xbe]);
    a.emit_u32(strs.boot_tamper);
    a.emit_call_rel32_to(fn_print_cstr)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;

    // Print BOOT_RX_OK\n and seed 3 Noble Core `os_cap_policy_exec` rules via OP_ADD_RULE=1
    a.patch_rel8_here(jz_ok)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.boot_ok);
    a.emit_call_rel32_to(fn_print_cstr)?;

    a.emit(&[0xbb]); // mov ebx, NOS7_CONFIG + CFG_POLICY_RULES_OFF
    a.emit_u32((NOS7_CONFIG_VADDR + NOS7_CFG_POLICY_RULES_OFF as u64) as u32);
    let rule_lp = a.pos();
    a.emit(&[0x48, 0x89, 0xde, 0xbf]); // mov rsi, rbx; mov edi, NOS7_POLICY_IO
    a.emit_u32(NOS7_POLICY_IO_VADDR as u32);
    a.emit(&[0x6a, 5, 0x59, 0xf3, 0x48, 0xa5, 0x48, 0x89, 0xf3]); // rep movsq; mov rbx, rsi
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_POLICY_TABLE_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_POLICY_IO_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x31, 0xc9]); // op=1 ADD_RULE, arg=0
    a.emit_call_abs_vaddr(NOS7_CAP_POLICY_VADDR)?;
    a.emit(&[0x81, 0xfb]); // cmp ebx, end_of_rules
    a.emit_u32((NOS7_CONFIG_VADDR + (NOS7_CFG_POLICY_RULES_OFF + 120) as u64) as u32);
    a.emit_jcc_rel8_to(0x72, rule_lp)?;

    a.emit(&[0x5b, 0xc3]); // pop rbx; ret
    Ok(fn_off)
}

/// Emit NOS-7 `run_smp_command()` exercising Lean-proved `os_smp_sched_exec` across all 4 cores:
/// spawns 8 actors (2/core), runs 20 preemptive APIC ticks (8 preemptions across 4 cores),
/// verifies cap-escalation denial (-30), cross-core linear message send/recv + no double delivery (-53),
/// running-actor migration refusal (-54), and ready-actor migration (0).
/// Writes `"SMP_OK cores=4 preempts=8 msgs=2 mig=1 neg_run=-54 neg_cap=-30\nnoble> "` into `NOS7_IO_BUF_VADDR`.
/// Pushes 3 regs (`rbx, r12, r13`) -> 16-byte stack aligned before every `call`.
fn emit_nos7_run_smp_command(
    a: &mut TrampolineAsm,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &Nos7StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]); // push rbx, r12, r13

    // Zero 4096 B `NOS7_SMP_SCHED_STATE_VADDR` (512 qwords)
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_SMP_SCHED_STATE_VADDR as u32);
    a.emit(&[0xb9]);
    a.emit_u32(512);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab]);

    // sched[0] = 4 (num_cores = 4); core[0..4].current_actor_id = 0xFFFF (IDLE)
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_SMP_SCHED_STATE_VADDR as u32);
    a.emit(&[0x48, 0xc7, 0x07]);
    a.emit_u32(4);
    a.emit(&[0x48, 0x83, 0xc7, 64, 0xb8]);
    a.emit_u32(0xffff);
    a.emit(&[0x6a, 4, 0x59]);
    let init_c = a.pos();
    a.emit(&[0x48, 0x89, 0x07, 0x48, 0x83, 0xc7, 64]);
    a.emit_jcc_rel8_to(0xe2, init_c)?;

    // Spawn 8 actors (`r12 = 0..8`) across cores `0..3` (`home_core = r12 & 3`)
    a.emit(&[0x45, 0x31, 0xe4]); // xor r12d, r12d
    let sp_lp = a.pos();
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_SMP_IO_VADDR as u32);
    a.emit(&[
        0x4c, 0x89, 0xe0, 0x48, 0xab, // io[0] = actor_id (r12)
        0x83, 0xe0, 3, 0x48, 0xab, // io[8] = home_core (r12 & 3)
        0x31, 0xc0, 0xff, 0xc0, 0x48, 0xab, // io[16] = priority (1)
        0xff, 0xc0, 0x48, 0xab, // io[24] = quantum_budget (2)
        0xb0, 100, 0x48, 0xab, // io[32] = step_limit (100)
        0xb0, 7, 0x48, 0xab, // io[40] = cap_mask (0x07)
    ]);
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_SMP_SCHED_STATE_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_SMP_IO_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x31, 0xc9]); // op=1 SPAWN_ACTOR
    a.emit_call_abs_vaddr(NOS7_SMP_SCHED_CODE_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jnz_err0 = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0x41, 0xff, 0xc4, 0x41, 0x83, 0xfc, 8]);
    a.emit_jcc_rel8_to(0x72, sp_lp)?;

    // Run 5 rounds x 4 cores = 20 `APIC_TICK_PREEMPT` (`op=2`) ticks across cores 0..3
    a.emit(&[0x45, 0x31, 0xe4]); // xor r12d, r12d
    let tk_lp = a.pos();
    a.emit(&[0x44, 0x89, 0xe1, 0x83, 0xe1, 3]); // ecx = r12d & 3 (core_id)
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_SMP_SCHED_STATE_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_SMP_IO_VADDR as u32);
    a.emit(&[0x6a, 2, 0x5a]); // op=2 APIC_TICK_PREEMPT
    a.emit_call_abs_vaddr(NOS7_SMP_SCHED_CODE_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jnz_err1 = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0x41, 0xff, 0xc4, 0x41, 0x83, 0xfc, 20]);
    a.emit_jcc_rel8_to(0x72, tk_lp)?;

    // Execute 8-entry table-driven SMP checks from `NOS7_CONFIG_VADDR + NOS7_CFG_SMP_OPS_OFF`
    a.emit(&[0xbb]);
    a.emit_u32((NOS7_CONFIG_VADDR + NOS7_CFG_SMP_OPS_OFF as u64) as u32);
    let op_lp = a.pos();
    a.emit(&[0x48, 0x89, 0xde, 0xbf]); // mov rsi, rbx; mov edi, NOS7_SMP_IO
    a.emit_u32(NOS7_SMP_IO_VADDR as u32);
    a.emit(&[0x6a, 6, 0x59, 0xf3, 0x48, 0xa5]); // copy 6 qwords -> NOS7_SMP_IO
    a.emit(&[0x48, 0x8b, 0x16, 0x48, 0x8b, 0x4e, 8, 0x4c, 0x8b, 0x6e, 16]); // rdx=op, rcx=arg, r13=expected_rc
    a.emit(&[0x48, 0x8d, 0x5e, 24]); // rbx = next table entry
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_SMP_SCHED_STATE_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_SMP_IO_VADDR as u32);
    a.emit_call_abs_vaddr(NOS7_SMP_SCHED_CODE_VADDR)?;
    a.emit(&[0x4c, 0x39, 0xe8]); // cmp rax, r13
    let jne_err2 = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0x81, 0xfb]);
    a.emit_u32((NOS7_CONFIG_VADDR + (NOS7_CFG_SMP_OPS_OFF + 8 * 72) as u64) as u32);
    a.emit_jcc_rel8_to(0x72, op_lp)?;

    // Format `SMP_OK cores=<num_cores> preempts=<preempts> msgs=<msgs> mig=<mig> neg_run=-54 neg_cap=-30\nnoble> `
    a.emit(&[0xbb]); // rbx = NOS7_SMP_SCHED_STATE_VADDR
    a.emit_u32(NOS7_SMP_SCHED_STATE_VADDR as u32);
    a.emit(&[0xbf]); // rdi = NOS7_IO_BUF_VADDR + 8
    a.emit_u32((NOS7_IO_BUF_VADDR + 8) as u32);

    for (str_vaddr, sched_off) in [
        (strs.smp_prefix, 0u8),
        (strs.smp_preempts, 16u8),
        (strs.smp_msgs, 24u8),
        (strs.smp_mig, 32u8),
    ] {
        a.emit(&[0xbe]);
        a.emit_u32(str_vaddr);
        a.emit_call_rel32_to(fn_append_cstr)?;
        a.emit(&[0x48, 0x8b, 0x43, sched_off]); // mov rax, [rbx + sched_off]
        a.emit_call_rel32_to(fn_append_u64_dec)?;
    }
    a.emit(&[0xbe]);
    a.emit_u32(strs.smp_neg);
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_prompt = a.emit_jcc_rel8_placeholder(0xeb);

    // Error path: `SMP_ERR\nnoble> `
    for p in [jnz_err0, jnz_err1, jne_err2] {
        a.patch_call_rel32_here(p)?;
    }
    a.emit(&[0xbf]);
    a.emit_u32((NOS7_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.smp_err);
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_rel8_here(jmp_prompt)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.prompt);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0x8d, 0x46, 8, 0x48, 0x29, 0xc7, 0x48, 0x89, 0x3e]);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Emit NOS-7 zero-copy `net_tx_nmsh(rdi=op, rsi=pay, rdx=len, rcx=dst_ip_or_0, r8=dst_mac_or_0, r9=seq_or_0)`.
/// Supports both unsigned replies/legacy frames (`ST_TX_AUTH_MODE == 0`) and Lean-proved
/// `os_blake3_auth_exec` (`op=1 SIGN_NMSH_CAP`) signed frames (`ST_TX_AUTH_MODE == 1`, or `== 2`
/// for 1-bit MAC forgery negative control). Pushes 3 regs (`rbx, r12, r13`) -> 16B aligned.
fn emit_nos7_net_tx_nmsh(a: &mut TrampolineAsm, fn_vring_kick: usize) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55, 0x48, 0x83, 0x7d, ST_NET_TX_NOTIFY as u8, 0]);
    let jnz_tx = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);

    a.patch_rel8_here(jnz_tx)?;
    a.emit(&[0x49, 0x89, 0xfd, 0x49, 0x89, 0xd4, 0x48, 0x89, 0xf3, 0x85, 0xc9]); // r13=op, r12=len, rbx=pay
    let jnz_ip = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x48, 0x8b, 0x4d, ST_NET_PEER_IP as u8]);
    a.patch_rel8_here(jnz_ip)?;

    // Fill NET_IO[0..32] (src_ip, dst_ip, 4242, 4242); NET_IO[32] (udp_len) filled AFTER optional signing!
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_NET_IO_VADDR as u32);
    a.emit(&[0x48, 0x8b, 0x45, ST_NET_OUR_IP as u8, 0x48, 0xab, 0x48, 0x89, 0xc8, 0x48, 0xab]);
    a.emit(&[0xb8]);
    a.emit_u32(u32::from(NOS4_MESH_UDP_PORT));
    a.emit(&[0x48, 0xab, 0x48, 0xab]);

    // Zero 12 B virtio_net_hdr_v1 + write dst/src MACs at NET_PKT_BUF
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_NET_PKT_BUF_VADDR as u32);
    a.emit(&[0x31, 0xc0, 0x48, 0x89, 0x47, 0xf4, 0x89, 0x47, 0xfc, 0x4d, 0x85, 0xc0]);
    let jnz_uc = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x6a, 0xff, 0x58, 0xab, 0x66, 0xab]);
    let jmp_sm = a.emit_jcc_rel8_placeholder(0xeb);
    a.patch_rel8_here(jnz_uc)?;
    a.emit(&[0x4c, 0x89, 0xc6, 0xa5, 0x66, 0xa5]);
    a.patch_rel8_here(jmp_sm)?;
    a.emit(&[0x48, 0x8d, 0x75, ST_NET_MAC as u8, 0xa5, 0x66, 0xa5]);

    // Write 24 B NMSH v1 header at NET_PKT_BUF + 42 (`rdi += 30`):
    // magic(4), version=1(1), op(1), cap_mask(2), hop_count=0(2), scheme_id(2), seq(4), plen(4), src_id(4)
    a.emit(&[0x48, 0x83, 0xc7, 30, 0xb8]);
    a.emit_u32(NOS4_NMSH_MAGIC);
    a.emit(&[0xab, 0xb0, 1, 0xaa, 0x44, 0x89, 0xe8, 0xaa]); // magic, ver=1, op=r13b
    // cap_mask: if ST_TX_AUTH_MODE == 0 use 0x1F else u8 [rbp + ST_TX_CAP_MASK]
    a.emit(&[0x6a, 0x1f, 0x58, 0x80, 0x7d, ST_TX_AUTH_MODE as u8, 0]);
    let jz_defcap = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x0f, 0xb6, 0x45, ST_TX_CAP_MASK as u8]);
    a.patch_rel8_here(jz_defcap)?;
    a.emit(&[0x66, 0xab, 0x31, 0xc0, 0x66, 0xab]); // cap_mask (2 B), hop_count = 0 (2 B)
    a.emit(&[0x0f, 0xb6, 0x45, ST_TX_SCHEME_ID as u8, 0x66, 0xab]); // scheme_id in reserved [10..12)

    // Sequence number: check r9, then u32 ST_TX_SEQ_OVERRIDE, else auto-inc ST_NET_SEQ
    a.emit(&[0x4d, 0x85, 0xc9]);
    let jnz_sq = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x44, 0x8b, 0x4d, ST_TX_SEQ_OVERRIDE as u8, 0x83, 0x65, ST_TX_SEQ_OVERRIDE as u8, 0, 0x4d, 0x85, 0xc9]);
    let jnz_sq2 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x48, 0xff, 0x45, ST_NET_SEQ as u8, 0x4c, 0x8b, 0x4d, ST_NET_SEQ as u8]);
    a.patch_rel8_here(jnz_sq)?;
    a.patch_rel8_here(jnz_sq2)?;
    a.emit(&[0x44, 0x89, 0xc8, 0xab, 0x44, 0x89, 0xe0, 0xab]); // seq(4), orig_plen(4)
    a.emit(&[0x0f, 0xb6, 0x45, (ST_NET_MAC + 5) as u8, 0xab]); // src_node_id(4)
    a.emit(&[0x48, 0x89, 0xde, 0x4c, 0x89, 0xe1, 0xf3, 0xa4]); // copy payload (r12 B)

    // Optional Lean-proved `os_blake3_auth_exec` (`op=1 SIGN_NMSH_CAP`)
    a.emit(&[0x0f, 0xb6, 0x5d, ST_TX_AUTH_MODE as u8, 0xc6, 0x45, ST_TX_AUTH_MODE as u8, 0, 0x85, 0xdb]);
    let jz_nosign = a.emit_jcc_rel8_placeholder(0x74);

    // Copy `24 + r12` bytes from NET_PKT_BUF + 42 -> NOS7_AUTH_PKT
    a.emit(&[0xbe]);
    a.emit_u32((NOS7_NET_PKT_BUF_VADDR + 42) as u32);
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_AUTH_PKT_VADDR as u32);
    a.emit(&[0x49, 0x8d, 0x4c, 0x24, 24, 0xf3, 0xa4]); // lea rcx, [r12 + 24]; rep movsb

    // Call `os_blake3_auth_exec(AUTH_CTX, AUTH_PKT, op=1, arg=r12)`
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_AUTH_CTX_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_AUTH_PKT_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x4c, 0x89, 0xe1]); // op=1, rcx=orig_plen
    a.emit_call_abs_vaddr(NOS7_BLAKE3_AUTH_VADDR)?;

    // If auth_mode == 2 (`auth-forged`), flip 1 bit in MAC byte 0 at AUTH_PKT[24 + r12]
    a.emit(&[0xbe]);
    a.emit_u32((NOS7_AUTH_PKT_VADDR + 24) as u32);
    a.emit(&[0x4c, 0x01, 0xe6]); // rsi = AUTH_PKT + 24 + r12
    a.emit(&[0x83, 0xfb, 2]);
    let jne_noforge = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x80, 0x36, 0x01]); // xor byte ptr [rsi], 1
    a.patch_rel8_here(jne_noforge)?;

    // Copy 32 B MAC from AUTH_PKT + 24 + r12 -> NET_PKT_BUF + 66 + r12; add r12, 32
    a.emit(&[0xbf]);
    a.emit_u32((NOS7_NET_PKT_BUF_VADDR + 66) as u32);
    a.emit(&[0x4c, 0x01, 0xe7, 0x6a, 4, 0x59, 0xf3, 0x48, 0xa5, 0x49, 0x83, 0xc4, 32]);

    a.patch_rel8_here(jz_nosign)?;

    // Finish NET_IO[32..48]: udp_payload_len = r12 + 24, zero = 0
    a.emit(&[0xbf]);
    a.emit_u32((NOS7_NET_IO_VADDR + 32) as u32);
    a.emit(&[0x49, 0x8d, 0x44, 0x24, 24, 0x48, 0xab, 0x31, 0xc0, 0x48, 0xab]);

    // Call Lean-proved os_net_frame_exec(BUILD_UDP_ETH_IP_HDR)
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_NET_PKT_BUF_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_NET_IO_VADDR as u32);
    a.emit(&[0x6a, 2, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS4_NET_FRAME_VADDR)?;

    // Exact RFC 1071 IPv4 header checksum over pkt[14..34] -> patch pkt[24..26]
    a.emit(&[0xbe]);
    a.emit_u32((NOS7_NET_PKT_BUF_VADDR + 14) as u32);
    a.emit(&[0x31, 0xc0, 0x31, 0xd2, 0x6a, 10, 0x59]);
    let ck_lp = a.pos();
    a.emit(&[0x66, 0xad, 0x86, 0xc4, 0x01, 0xc2]);
    a.emit_jcc_rel8_to(0xe2, ck_lp)?;
    a.emit(&[0x89, 0xd0, 0xc1, 0xe8, 16, 0x66, 0x01, 0xc2, 0x66, 0x83, 0xd2, 0]);
    a.emit(&[0x66, 0xf7, 0xd2, 0x86, 0xd6, 0x66, 0x89, 0x56, 0xf6]);

    // Submit synchronous VirtIO-net TX desc 0 (len = 78 + r12)
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_NET_TX_DESC_VADDR as u32);
    a.emit(&[0xb8]);
    a.emit_u32(NOS7_NET_TX_BUF_VADDR as u32);
    a.emit(&[0x48, 0xab, 0x41, 0x8d, 0x44, 0x24, 78, 0xab, 0x31, 0xc0, 0xab, 0xbe]);
    a.emit_u32(NOS7_NET_TX_AVAIL_VADDR as u32);
    a.emit(&[0x31, 0xd2, 0x48, 0x8b, 0x7d, ST_NET_TX_NOTIFY as u8, 0xb0, 1]);
    a.emit_call_rel32_to(fn_vring_kick)?;
    a.emit(&[0x81, 0xc6]);
    a.emit_u32(0x1000);
    a.emit(&[0x31, 0xc9, 0xff, 0xc9]);
    let tx_w = a.pos();
    a.emit(&[0x66, 0x39, 0x46, 2]);
    let je_tx = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xf3, 0x90]);
    a.emit_jcc_rel8_to(0xe2, tx_w)?;
    a.patch_rel8_here(je_tx)?;

    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Emit NOS-7 zero-copy `net_poll_rx()`:
/// - Classifies VirtIO-net RX frame via Lean-proved `os_net_frame_exec(CLASSIFY_RX)`
/// - Latches replies (`op & 0x80`) into `ST_NET_REPLY_*`
/// - Authenticates signed requests (`0x11 AUTH_PING`, `0x13 AUTH_KV_SET`, `0x08 DEPLOY_CAPSULE`)
///   via Lean-proved `os_blake3_auth_exec(op=2 VERIFY_NMSH_CAP)` (-33 forged MAC, -34 replay)
///   AND Lean-proved `Noble Core` `os_cap_policy_exec(op=2 EVAL_REQUEST)` (-30 cap denied, -36 rate limit)
/// - For `0x08 DEPLOY_CAPSULE`: verifies 256-bit capsule digest via `os_blake3_auth_exec(op=3)`
///   (-35 tamper fail-closed without ever marking page executable!), copies verified code into
///   `NOS7_CODE_STAGE_VADDR` (`RW+NX`), flips `PT[62]` strictly to `R+X` (`P=1, RW=0, NX=0`) + `invlpg`,
///   invokes deployed machine code (`call rax`), and replies `"DEPLOY_EXEC_OK val=<n>"`!
///
/// Pushes 5 regs (`rbx, r12, r13, r14, r15`) -> 16B aligned.
fn emit_nos7_net_poll_rx(
    a: &mut TrampolineAsm,
    fn_vring_kick: usize,
    fn_net_tx_nmsh: usize,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &Nos7StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57]); // push rbx, r12..r15

    a.emit(&[0x48, 0x83, 0x7d, ST_NET_RX_NOTIFY as u8, 0]);
    let jz_r0 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_NET_RX_USED_VADDR as u32);
    a.emit(&[0x0f, 0xb7, 0x46, 2, 0x48, 0x8b, 0x55, ST_NET_RX_LAST_USED as u8, 0x66, 0x39, 0xd0]);
    let je_r1 = a.emit_jcc_rel8_placeholder(0x74);

    a.emit(&[0x0f, 0xae, 0xe8, 0x48, 0xff, 0x45, ST_NET_RX_LAST_USED as u8, 0x83, 0xe2, 15]);
    a.emit(&[0x44, 0x8b, 0x64, 0xd6, 4, 0x8b, 0x4c, 0xd6, 8, 0x41, 0x83, 0xfc, NOS4_VIRTIO_QSZ as u8]);
    let jb_valid_desc = a.emit_jcc_rel8_placeholder(0x72);

    a.patch_rel8_here(jz_r0)?;
    a.patch_rel8_here(je_r1)?;
    a.emit(&[0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);

    // Zero-copy RX pointer: rbx = RX_BUFS + (r12d << 11) + 12; rcx = used_len - 12
    a.patch_rel8_here(jb_valid_desc)?;
    a.emit(&[0x44, 0x89, 0xe3, 0xc1, 0xe3, 11, 0x81, 0xc3]);
    a.emit_u32((NOS7_NET_RX_BUFS_VADDR + 12) as u32);
    a.emit(&[0x83, 0xe9, 12]);
    let jb_rec0 = a.emit_jcc_rel8_placeholder(0x72);
    a.emit(&[0x81, 0xf9]);
    a.emit_u32(1520);
    let ja_rec1 = a.emit_jcc_rel8_placeholder(0x77);

    // Lean-proved os_net_frame_exec(CLASSIFY_RX, pkt=rbx, io=NET_IO, len=rcx)
    a.emit(&[0x48, 0x89, 0xdf, 0xbe]);
    a.emit_u32(NOS7_NET_IO_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a]);
    a.emit_call_abs_vaddr(NOS4_NET_FRAME_VADDR)?;

    // Validate UDP (al==4), dst_port==4242, udp_len>=24, NMSH v1, 24+plen<=udp_len, plen<=512
    a.emit(&[0x3c, 4]);
    let jne_rec2 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_NET_IO_VADDR as u32);
    a.emit(&[0x66, 0x81, 0x7e, 32]);
    a.emit_u16(NOS4_MESH_UDP_PORT);
    let jne_rec3 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x4c, 0x8b, 0x7e, 48, 0x49, 0x83, 0xff, 24]); // r15 = udp_len; cmp r15, 24
    let jb_rec4 = a.emit_jcc_rel8_placeholder(0x72);
    a.emit(&[0x81, 0x7b, 42]);
    a.emit_u32(NOS4_NMSH_MAGIC);
    let jne_rec5 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x80, 0x7b, 46, 1]);
    let jne_rec6 = a.emit_jcc_rel8_placeholder(0x75);

    a.emit(&[0x44, 0x0f, 0xb6, 0x6b, 47]); // r13d = opcode
    a.emit(&[0x44, 0x8b, 0x73, 58]); // r14d = plen
    a.emit(&[0x49, 0x8d, 0x46, 24, 0x4c, 0x39, 0xf8]); // rax = r14 + 24; cmp rax, r15
    let ja_rec7 = a.emit_jcc_rel8_placeholder(0x77);
    a.emit(&[0x41, 0x81, 0xfe]);
    a.emit_u32(512);
    let ja_rec8 = a.emit_jcc_rel8_placeholder(0x77);
    let jmp_valid = a.emit_jcc_rel8_placeholder(0xeb);

    // Mid-function recycle + return pad
    let recycle_pad = a.pos();
    for p in [
        jb_rec0, ja_rec1, jne_rec2, jne_rec3, jb_rec4, jne_rec5, jne_rec6, ja_rec7, ja_rec8,
    ] {
        a.patch_rel8_here(p)?;
    }
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_NET_RX_AVAIL_VADDR as u32);
    a.emit(&[0x44, 0x89, 0xe2, 0x48, 0x8b, 0x7d, ST_NET_RX_NOTIFY as u8, 0x31, 0xc0]);
    a.emit_call_rel32_to(fn_vring_kick)?;
    a.emit(&[0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);

    // ---- Valid NMSH v1 packet: reply vs request ----
    a.patch_rel8_here(jmp_valid)?;
    a.emit(&[0x41, 0xf6, 0xc5, 0x80]);
    let jz_req = a.emit_jcc_rel8_placeholder(0x74);

    // REPLY: latch into ST_NET_REPLY_* and recycle
    a.emit(&[0x4c, 0x89, 0x6d, ST_NET_REPLY_OP as u8, 0x4c, 0x89, 0x75, ST_NET_REPLY_LEN as u8]);
    a.emit(&[0x48, 0x8d, 0x73, 66, 0x48, 0x8d, 0xbd]);
    a.emit_i32(ST_NET_REPLY_BUF_OFF);
    a.emit(&[0x4c, 0x89, 0xf1, 0xf3, 0xa4, 0xfe, 0x45, ST_NET_REPLY_READY as u8]);
    a.emit_jmp_rel32_to(recycle_pad)?;

    // ---- REQUEST: signed NOS-7 opcodes (0x08, 0x11, 0x13) vs legacy unsigned (0x01, 0x02, 0x03) ----
    a.patch_rel8_here(jz_req)?;
    a.emit(&[0x44, 0x89, 0xe8, 0x3c, 0x08]); // DEPLOY_CAPSULE
    let je_signed0 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x3c, 0x11]); // AUTH_PING
    let je_signed1 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x3c, 0x13]); // AUTH_KV_SET
    let je_signed2 = a.emit_jcc_rel8_placeholder(0x74);

    // Legacy unsigned PING(1), KV_GET(2), KV_SET(3)
    a.emit(&[0x3c, 1]);
    let jne_leg_kv = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xba]);
    a.emit_u32(NOS7_NET_KERNEL_IO_VADDR as u32);
    a.emit(&[0xc7, 0x42, 8]);
    a.emit_u32(0x474e_4f50); // "PONG"
    a.emit(&[0x48, 0x8d, 0x72, 8, 0x6a, 4, 0x5a]);
    let jmp_tx_rep0 = a.emit_jmp_rel32_placeholder();

    a.patch_rel8_here(jne_leg_kv)?;
    a.emit(&[0x2c, 2, 0x3c, 1]);
    let jbe_leg_kv = a.emit_jcc_rel8_placeholder(0x76);
    a.emit_jmp_rel32_to(recycle_pad)?;

    // Shared KV execution block (legacy KV_GET/KV_SET + authenticated AUTH_KV_SET)
    a.patch_rel8_here(jbe_leg_kv)?;
    let run_kv_kernel = a.pos();
    a.emit(&[0xba]);
    a.emit_u32(NOS7_NET_KERNEL_IO_VADDR as u32);
    a.emit(&[0x4c, 0x89, 0x32, 0x48, 0x8d, 0x73, 66, 0x48, 0x8d, 0x7a, 8, 0x4c, 0x89, 0xf1, 0xf3, 0xa4]);
    a.emit(&[0x48, 0x89, 0xd6, 0x4c, 0x89, 0xf1, 0xbf]);
    a.emit_u32(NOS7_OS_WORLD_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_NET_KERNEL_IO_VADDR as u32);
    a.emit(&[0x48, 0xad, 0x89, 0xc2, 0x83, 0xea, 7]);
    let jae_ns = a.emit_jcc_rel8_placeholder(0x73);
    a.emit(&[0x31, 0xd2]);
    a.patch_rel8_here(jae_ns)?;
    let jmp_tx_rep1 = a.emit_jmp_rel32_placeholder();

    // ---- SIGNED NOS-7 PATH (0x08 / 0x11 / 0x13) ----
    a.patch_rel8_here(je_signed0)?;
    a.patch_rel8_here(je_signed1)?;
    a.patch_rel8_here(je_signed2)?;

    // Require 56 + plen <= udp_len (24 B hdr + plen + 32 B MAC)
    a.emit(&[0x49, 0x8d, 0x4e, 56, 0x4c, 0x39, 0xf9]); // rcx = r14 + 56; cmp rcx, r15
    a.emit_jcc_rel32_to(0x87, recycle_pad)?; // ja recycle_pad

    // Copy `56 + r14` bytes from rx_pkt + 42 -> NOS7_AUTH_PKT
    a.emit(&[0x48, 0x8d, 0x73, 42, 0xbf]);
    a.emit_u32(NOS7_AUTH_PKT_VADDR as u32);
    a.emit(&[0xf3, 0xa4]);

    // 1. Lean-proved `os_blake3_auth_exec(AUTH_CTX, AUTH_PKT, op=2 VERIFY_NMSH_CAP, arg=r14)`
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_AUTH_CTX_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_AUTH_PKT_VADDR as u32);
    a.emit(&[0x6a, 2, 0x5a, 0x4c, 0x89, 0xf1]);
    a.emit_call_abs_vaddr(NOS7_BLAKE3_AUTH_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jz_auth_ok = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xbe]);
    a.emit_u32(strs.err_mac);
    a.emit(&[0x48, 0x83, 0xf8, (-33i8) as u8]);
    let je_rep_mac = a.emit_jcc_rel32_placeholder(0x84);
    a.emit(&[0xbe]);
    a.emit_u32(strs.err_replay);
    a.emit(&[0x48, 0x83, 0xf8, (-34i8) as u8]);
    let je_rep_rep = a.emit_jcc_rel32_placeholder(0x84);
    a.emit(&[0xbe]);
    a.emit_u32(strs.err_auth);
    let jmp_rep_auth = a.emit_jmp_rel32_placeholder();

    // 2. Lean-proved Noble Core `os_cap_policy_exec(POLICY_TABLE, POLICY_IO, op=2 EVAL_REQUEST, 0)`
    a.patch_rel8_here(jz_auth_ok)?;
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_POLICY_IO_VADDR as u32);
    a.emit(&[0x0f, 0xb7, 0x43, 52, 0x48, 0x89, 0x47, 8]); // io.scheme_id = u16 [rbx+42+10]
    a.emit(&[0x0f, 0xb7, 0x43, 48, 0x48, 0x89, 0x47, 16]); // io.caps      = u16 [rbx+42+6]
    a.emit(&[0x0f, 0xb7, 0x43, 50, 0x48, 0x89, 0x47, 24]); // io.hops      = u16 [rbx+42+8]
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_POLICY_TABLE_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_POLICY_IO_VADDR as u32);
    a.emit(&[0x6a, 2, 0x5a, 0x31, 0xc9]); // op=2 EVAL_REQUEST
    a.emit_call_abs_vaddr(NOS7_CAP_POLICY_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jz_pol_ok = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xbe]);
    a.emit_u32(strs.err_rate);
    a.emit(&[0x48, 0x83, 0xf8, (-36i8) as u8]);
    let je_rep_rate = a.emit_jcc_rel32_placeholder(0x84);
    a.emit(&[0xbe]);
    a.emit_u32(strs.err_cap);
    let jmp_rep_cap = a.emit_jmp_rel32_placeholder();

    // 3. Verified & policy-approved dispatch: 0x11 AUTH_PING, 0x13 AUTH_KV_SET, 0x08 DEPLOY_CAPSULE
    a.patch_rel8_here(jz_pol_ok)?;
    a.emit(&[0x41, 0x80, 0xfd, 0x13]); // cmp r13b, 0x13 (AUTH_KV_SET)
    a.emit_jcc_rel32_to(0x84, run_kv_kernel)?; // je run_kv_kernel
    a.emit(&[0x41, 0x80, 0xfd, 0x11]); // cmp r13b, 0x11 (AUTH_PING)
    let jne_deploy = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xbe]);
    a.emit_u32(strs.auth_pong);
    let jmp_rep_pong = a.emit_jmp_rel32_placeholder();

    // ---- 0x08 DEPLOY_CAPSULE: True Code-Over-Wire Strict W^X Execution ----
    a.patch_rel8_here(jne_deploy)?;
    a.emit(&[0x41, 0x83, 0xfe, 65]); // plen >= 65
    let jb_badcap0 = a.emit_jcc_rel8_placeholder(0x72);
    // Copy capsule payload (r14 B) from rx_pkt + 66 -> NOS7_AUTH_PKT
    a.emit(&[0x48, 0x8d, 0x73, 66, 0xbf]);
    a.emit_u32(NOS7_AUTH_PKT_VADDR as u32);
    a.emit(&[0x4c, 0x89, 0xf1, 0xf3, 0xa4]);
    // Validate code_len = [AUTH_PKT + 48]: 1 <= code_len <= 960 and 64 + code_len <= r14
    a.emit(&[0xb8]);
    a.emit_u32((NOS7_AUTH_PKT_VADDR + 48) as u32);
    a.emit(&[0x48, 0x8b, 0x08, 0x48, 0x85, 0xc9]); // rcx = code_len
    let jz_badcap1 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x48, 0x81, 0xf9]);
    a.emit_u32(NOS7_BOOT_RX_HASH_LEN as u32);
    let ja_badcap2 = a.emit_jcc_rel8_placeholder(0x77);
    a.emit(&[0x48, 0x8d, 0x41, 64, 0x4c, 0x39, 0xf0]); // cmp rcx+64, r14
    let ja_badcap3 = a.emit_jcc_rel8_placeholder(0x77);

    // Call Lean-proved `os_blake3_auth_exec(AUTH_CTX, AUTH_PKT, op=3 HASH_AND_CHECK_CAPSULE, arg=code_len)`
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_AUTH_CTX_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_AUTH_PKT_VADDR as u32);
    a.emit(&[0x6a, 3, 0x5a]); // op=3, rcx=code_len
    a.emit_call_abs_vaddr(NOS7_BLAKE3_AUTH_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jz_cap_ok = a.emit_jcc_rel8_placeholder(0x74);

    // Fail-closed capsule tamper rejection (-35) — staging page NEVER marked executable!
    for p in [jb_badcap0, jz_badcap1, ja_badcap2, ja_badcap3] {
        a.patch_rel8_here(p)?;
    }
    a.emit(&[0xbe]);
    a.emit_u32(strs.err_capsule);
    let jmp_rep_tamper = a.emit_jcc_rel8_placeholder(0xeb);

    // Capsule digest verified! Stage bytes into RW+NX page -> flip PT[62] strictly to R+X + invlpg -> call!
    a.patch_rel8_here(jz_cap_ok)?;
    // Ensure PT[62] is RW+NX before writing (`P=1, RW=1, NX=1`) + invlpg
    a.emit(&[0xba]);
    a.emit_u32((NOS7_PT_VADDR + (NOS7_CODE_STAGE_PAGE_IDX * 8) as u64) as u32);
    a.emit(&[0x48, 0xb8]);
    a.emit_u64(NOS7_CODE_STAGE_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_NX);
    a.emit(&[0x48, 0x89, 0x02, 0xb8]);
    a.emit_u32(NOS7_CODE_STAGE_VADDR as u32);
    a.emit(&[0x0f, 0x01, 0x38]); // invlpg [rax]

    // Trap-fill 128 B with 0xcc, then copy verified `code_len` bytes from AUTH_PKT + 64 -> CODE_STAGE
    a.emit(&[0x48, 0x89, 0xc7, 0xb9]); // rdi = CODE_STAGE; ecx = 128
    a.emit_u32(128);
    a.emit(&[0xb0, 0xcc, 0xf3, 0xaa]); // rep stosb (0xcc)
    a.emit(&[0xbe]);
    a.emit_u32((NOS7_AUTH_PKT_VADDR + 64) as u32);
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_CODE_STAGE_VADDR as u32);
    a.emit(&[0x8b, 0x4e, 0xf0, 0xf3, 0xa4]); // mov ecx, [rsi - 16] (AUTH_PKT + 48 = code_len); rep movsb

    // Strict W^X Flip: PT[62] = CODE_STAGE | PTE_PRESENT (P=1, RW=0, NX=0 => R+X, NEVER W+X!) + mfence + invlpg
    a.emit(&[0xba]);
    a.emit_u32((NOS7_PT_VADDR + (NOS7_CODE_STAGE_PAGE_IDX * 8) as u64) as u32);
    a.emit(&[0xb8]);
    a.emit_u32((NOS7_CODE_STAGE_VADDR | PTE_PRESENT) as u32);
    a.emit(&[0x48, 0x89, 0x02, 0x0f, 0xae, 0xf0, 0xb8]);
    a.emit_u32(NOS7_CODE_STAGE_VADDR as u32);
    a.emit(&[0x0f, 0x01, 0x38]); // invlpg [rax]

    // Execute newly deployed machine code: `rax = NOS7_CODE_STAGE_VADDR([AUTH_PKT + 40])`
    a.emit(&[0xbf]);
    a.emit_u32((NOS7_AUTH_PKT_VADDR + 40) as u32);
    a.emit(&[0x48, 0x8b, 0x3f, 0xff, 0xd0]); // mov rdi, [rdi]; call rax
    a.emit(&[0x49, 0x89, 0xc6]); // r14 = return value (e.g. 55)

    // Format `"DEPLOY_EXEC_OK val=<r14>"` into NET_KERNEL_IO + 8
    a.emit(&[0xbf]);
    a.emit_u32((NOS7_NET_KERNEL_IO_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.deploy_ok);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x4c, 0x89, 0xf0]); // mov rax, r14
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32((NOS7_NET_KERNEL_IO_VADDR + 8) as u32);
    a.emit(&[0x48, 0x89, 0xfa, 0x48, 0x29, 0xf2]); // rdx = rdi - rsi
    let jmp_tx_rep2 = a.emit_jcc_rel8_placeholder(0xeb);

    // Shared NUL-terminated string reply builder (`rsi = cstr_vaddr`)
    for p in [je_rep_mac, je_rep_rep, jmp_rep_auth, je_rep_rate, jmp_rep_cap, jmp_rep_pong] {
        a.patch_call_rel32_here(p)?;
    }
    a.patch_rel8_here(jmp_rep_tamper)?;
    a.emit(&[0xbf]);
    a.emit_u32((NOS7_NET_KERNEL_IO_VADDR + 8) as u32);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0xbe]);
    a.emit_u32((NOS7_NET_KERNEL_IO_VADDR + 8) as u32);
    a.emit(&[0x48, 0x89, 0xfa, 0x48, 0x29, 0xf2]); // rdx = rdi - rsi

    // Transmit reply `(op | 0x80, rsi=buf, rdx=len)` back to rx_src_ip / rx_src_mac / rx_seq
    a.patch_call_rel32_here(jmp_tx_rep0)?;
    a.patch_call_rel32_here(jmp_tx_rep1)?;
    a.patch_rel8_here(jmp_tx_rep2)?;
    a.emit(&[0x44, 0x89, 0xe8, 0x0c, 0x80, 0x89, 0xc7, 0xb8]);
    a.emit_u32(NOS7_NET_IO_VADDR as u32);
    a.emit(&[0x48, 0x8b, 0x48, 8, 0x4c, 0x8d, 0x43, 6, 0x44, 0x8b, 0x4b, 54]);
    a.emit_call_rel32_to(fn_net_tx_nmsh)?;
    a.emit_jmp_rel32_to(recycle_pad)?;
    Ok(fn_off)
}

/// Emit NOS-7 `net_rpc_and_format(rdi=op, rsi=pay, rdx=len, rcx=prefix_mesh_ok)` with full
/// two-hex-digit opcode formatting (`MESH_NET_RX op=0xXX <reply>\nnoble> `).
/// Pushes 3 regs (`rbx, r12, r13`) -> 16B aligned.
fn emit_nos7_net_rpc_and_format(
    a: &mut TrampolineAsm,
    fn_net_tx_nmsh: usize,
    fn_net_poll_rx: usize,
    fn_append_cstr: usize,
    fn_append_hex_byte: usize,
    strs: &Nos7StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]);
    a.emit(&[0x89, 0xcb, 0x31, 0xc9, 0x88, 0x4d, ST_NET_REPLY_READY as u8, 0x45, 0x31, 0xc0, 0x45, 0x31, 0xc9]);
    a.emit_call_rel32_to(fn_net_tx_nmsh)?;

    a.emit(&[0x41, 0xbc]);
    a.emit_u32(20_000_000);
    let wait_rep = a.pos();
    a.emit_call_rel32_to(fn_net_poll_rx)?;
    a.emit(&[0x80, 0x7d, ST_NET_REPLY_READY as u8, 0]);
    let jnz_got = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xf3, 0x90, 0x41, 0xff, 0xcc]);
    a.emit_jcc_rel8_to(0x75, wait_rep)?;

    a.patch_rel8_here(jnz_got)?;
    a.emit(&[0xbf]);
    a.emit_u32((NOS7_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0x85, 0xdb]);
    let jz_nopfx = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xbe]);
    a.emit_u32(strs.mesh_ok_pfx);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.patch_rel8_here(jz_nopfx)?;

    a.emit(&[0x80, 0x7d, ST_NET_REPLY_READY as u8, 0]);
    let jnz_ok = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xbe]);
    a.emit_u32(strs.mesh_err);
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_tail = a.emit_jcc_rel8_placeholder(0xeb);

    a.patch_rel8_here(jnz_ok)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.mesh_rx_pfx);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x0f, 0xb6, 0x45, ST_NET_REPLY_OP as u8]);
    a.emit_call_rel32_to(fn_append_hex_byte)?;
    a.emit(&[0xb0, b' ', 0xaa]); // space
    a.emit(&[0x8b, 0x4d, ST_NET_REPLY_LEN as u8, 0x48, 0x8d, 0xb5]);
    a.emit_i32(ST_NET_REPLY_BUF_OFF);
    a.emit(&[0xf3, 0xa4]);

    a.patch_rel8_here(jmp_tail)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.prompt);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0x8d, 0x46, 8, 0x48, 0x29, 0xc7, 0x48, 0x89, 0x3e]);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Assemble the complete NOS-7 zero-C11, zero-Clang, zero-`ld.lld` pure-Rust x86-64 hardware
/// bridge trampoline (`<= 3,840 B`, maintaining `> 94%` verified executable code over `62,988 B`).
///
/// Returns `(trampoline_bytes, idt_stubs_offset_in_rx)`.
fn assemble_nos7_trampoline(strs: &Nos7StrAddrs) -> Result<(Vec<u8>, usize), CallError> {
    let mut a = TrampolineAsm::with_capacity(3_600);

    // 1. 32-bit Protected Mode PVH Entry (`_pvh_start` at 0x0020_0000)
    a.emit(&[0xfa, 0xfc, 0x0f, 0x20, 0xe0, 0x83, 0xc8, 0x20, 0x0f, 0x22, 0xe0, 0xb8]);
    a.emit_u32(NOS7_PML4_VADDR as u32);
    a.emit(&[0x0f, 0x22, 0xd8, 0xb9]);
    a.emit_u32(0xc000_0080);
    a.emit(&[0x0f, 0x32, 0x0d]);
    a.emit_u32(0x0000_0900);
    a.emit(&[0x0f, 0x30, 0x0f, 0x20, 0xc0, 0x83, 0xe0, 0xfb, 0x0d]);
    a.emit_u32(0x8001_0002);
    a.emit(&[0x0f, 0x22, 0xc0, 0x0f, 0x01, 0x15]);
    a.emit_u32(NOS7_GDTR_VADDR as u32);
    let start64_vaddr = RX_LOAD_VADDR + (a.pos() as u64) + 7;
    a.emit(&[0xea]);
    a.emit_u32(start64_vaddr as u32);
    a.emit_u16(0x0008);

    // 2. 64-bit Long Mode Entry + IDT Load + BSS Zero (`0x0021_8000..0x0023_F000`) + COM1 Init
    a.emit(&[0xbc]);
    a.emit_u32(NOS7_STACK_TOP_VADDR as u32);
    a.emit(&[0x6a, 0x10, 0x58, 0x8e, 0xd8, 0x8e, 0xc0, 0x8e, 0xd0]);
    a.emit(&[0xb8]);
    a.emit_u32(NOS7_IDTR_VADDR as u32);
    a.emit(&[0x0f, 0x01, 0x18, 0xbf]);
    a.emit_u32(NOS7_OS_WORLD_VADDR as u32);
    a.emit(&[0xb9]);
    a.emit_u32(((NOS7_STACK_GUARD_VADDR - NOS7_OS_WORLD_VADDR) / 8) as u32);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab, 0xbd]);
    a.emit_u32(NOS7_ST_VADDR as u32);

    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03f9);
    for (dl, val) in [(0xf9u8, 0x00u8), (0xfb, 0x03), (0xfa, 0xc7), (0xfc, 0x03)] {
        a.emit(&[0xb2, dl, 0xb0, val, 0xee]);
    }

    let jmp_boot_main = a.emit_jmp_rel32_placeholder();

    // 3. Hardware Bridge & NOS-7 Subroutines
    let fn_com1_putc = emit_nos4_com1_putc(&mut a)?;
    let fn_drain_tx = emit_nos4_drain_tx(&mut a, fn_com1_putc, &NOS7_HW_LAYOUT)?;
    let fn_vring_kick = emit_nos4_vring_kick(&mut a)?;
    let fn_poweroff = emit_nos4_poweroff(&mut a)?;
    let idt_stubs_off = emit_nos4_idt_stubs(&mut a, fn_com1_putc, fn_poweroff)?;
    let (fn_print_cstr, fn_append_cstr, fn_append_u64_dec, fn_append_hex_byte) =
        emit_nos7_str_helpers(&mut a, fn_com1_putc)?;
    let fn_map_mmio = emit_nos4_map_mmio_2m(&mut a, &NOS7_HW_LAYOUT)?;
    let (fn_pci_read32, fn_pci_write32) = emit_nos4_pci_helpers(&mut a)?;
    let fn_setup_q = emit_nos4_virtio_setup_queue(&mut a, fn_map_mmio)?;
    let fn_virtio_init = emit_nos4_virtio_init_all(
        &mut a,
        fn_pci_read32,
        fn_pci_write32,
        fn_map_mmio,
        fn_setup_q,
        &NOS7_HW_LAYOUT,
    )?;
    let fn_blk_xfer_4k = emit_nos4_blk_xfer_4k(&mut a, fn_vring_kick, &NOS7_HW_LAYOUT)?;
    let fn_boot_verify =
        emit_nos7_boot_verify_and_policy_init(&mut a, fn_print_cstr, fn_poweroff, strs)?;
    let fn_run_smp =
        emit_nos7_run_smp_command(&mut a, fn_append_cstr, fn_append_u64_dec, strs)?;
    let fn_net_tx_nmsh = emit_nos7_net_tx_nmsh(&mut a, fn_vring_kick)?;
    let fn_net_poll_rx = emit_nos7_net_poll_rx(
        &mut a,
        fn_vring_kick,
        fn_net_tx_nmsh,
        fn_append_cstr,
        fn_append_u64_dec,
        strs,
    )?;
    let fn_net_rpc = emit_nos7_net_rpc_and_format(
        &mut a,
        fn_net_tx_nmsh,
        fn_net_poll_rx,
        fn_append_cstr,
        fn_append_hex_byte,
        strs,
    )?;

    // 4. `_boot_main`: Boot RX Self-Hash (BEFORE VirtIO/Shell!) -> Policy Init -> VirtIO -> BOOT_INIT
    a.patch_call_rel32_here(jmp_boot_main)?;
    a.emit_call_rel32_to(fn_boot_verify)?;
    a.emit_call_rel32_to(fn_virtio_init)?;
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_OS_WORLD_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_IO_BUF_VADDR as u32);
    a.emit(&[0x31, 0xd2, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0x31, 0xff]);
    a.emit_call_rel32_to(fn_blk_xfer_4k)?;
    a.emit_call_rel32_to(fn_drain_tx)?;

    // 5. Main Interactive Serial + VirtIO-Net Live Crypto/CoW/SMP Loop
    let main_loop = a.pos();
    a.emit(&[0x31, 0xdb]);

    let rx_wait = a.pos();
    a.emit_call_rel32_to(fn_net_poll_rx)?;
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_IO_BUF_VADDR as u32);
    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03fd);
    a.emit(&[0xec, 0xa8, 1]);
    a.emit_jcc_rel8_to(0x74, rx_wait)?;
    a.emit(&[0xb2, 0xf8, 0xec, 0x3c, 0x0d]);
    a.emit_jcc_rel8_to(0x74, rx_wait)?;
    a.emit(&[0x3c, 0x0a]);
    let je_rx_done = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x80, 0xfb, 255]);
    a.emit_jcc_rel8_to(0x73, rx_wait)?;
    a.emit(&[0x88, 0x44, 0x1e, 8, 0xff, 0xc3]);
    a.emit_jcc_rel8_to(0xeb, rx_wait)?;

    a.patch_rel8_here(je_rx_done)?;
    a.emit(&[0x48, 0x89, 0x1e]); // [IO_BUF] = rx_len

    // Command 1: `smp` (exact 3 bytes "smp") -> run Lean-proved 4-core `os_smp_sched_exec`
    a.emit(&[0x83, 0xfb, 3]);
    let jne_smp0 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x66, 0x81, 0x7e, 8]);
    a.emit_u16(0x6d73); // "sm"
    let jne_smp1 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x80, 0x7e, 10, b'p']);
    let jne_smp2 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit_call_rel32_to(fn_run_smp)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit_jmp_rel32_to(main_loop)?;

    for p in [jne_smp0, jne_smp1, jne_smp2] {
        a.patch_rel8_here(p)?;
    }

    // Command 2: Live VirtIO-net `mesh-tx ...` / `mesh ...` dispatcher
    a.emit(&[0x48, 0x83, 0x7d, ST_NET_TX_NOTIFY as u8, 0]);
    let jz_sh0 = a.emit_jcc_rel32_placeholder(0x84);
    a.emit(&[0x83, 0xfb, 9]);
    let jb_sh1 = a.emit_jcc_rel32_placeholder(0x82);
    a.emit(&[0x81, 0x7e, 8]);
    a.emit_u32(0x6873_656d); // "mesh"
    let jne_sh2 = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0x80, 0x7e, 12, b'-']);
    let jne_dash = a.emit_jcc_rel32_placeholder(0x85);

    // Check `mesh-tx auth-*` (`byte[16..21] == "auth-"`)
    a.emit(&[0x81, 0x7e, 16]);
    a.emit_u32(0x6874_7561); // "auth"
    let jne_auth = a.emit_jcc_rel32_placeholder(0x85);

    // Common defaults for `mesh-tx auth-*`: auth_mode=1, cap_mask=0x03, scheme=1, op=0x11, len=0
    a.emit(&[0xc7, 0x45, ST_TX_AUTH_MODE as u8, 1, 0x03, 1, 0]); // packed 3 bytes + 0
    a.emit(&[0x6a, 0x11, 0x5f, 0x31, 0xd2, 0x31, 0xc9]); // op=0x11, len=0, prefix=0

    // Dispatch on 1st char after `"auth-"` at `[rsi + 21]`: 'p','s','f','r','d','q'
    a.emit(&[0x8a, 0x46, 21]);
    a.emit(&[0x3c, b'p']); // auth-ping
    let je_go_rpc0 = a.emit_jcc_rel32_placeholder(0x84);
    a.emit(&[0x3c, b's']); // auth-set <k> <v> (`[rsi + 21]` is ALREADY `"set <k> <v>"`!)
    let jne_aset = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x6a, 0x13, 0x5f, 0x48, 0x83, 0xc6, 21, 0x8d, 0x53, (-13i8) as u8]); // op=0x13, rsi+=21, edx=ebx-13
    let jmp_go_rpc1 = a.emit_jmp_rel32_placeholder();

    a.patch_rel8_here(jne_aset)?;
    a.emit(&[0x3c, b'f']); // auth-forged: mode=2, seq_override = ST_NET_SEQ + 1 (keeps ST_NET_SEQ unchanged)
    let jne_aforge = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xc6, 0x45, ST_TX_AUTH_MODE as u8, 2]);
    a.emit(&[0x8b, 0x45, ST_NET_SEQ as u8, 0xff, 0xc0, 0x89, 0x45, ST_TX_SEQ_OVERRIDE as u8]);
    let jmp_go_rpc2 = a.emit_jmp_rel32_placeholder();

    a.patch_rel8_here(jne_aforge)?;
    a.emit(&[0x3c, b'r']); // auth-replay: seq_override = ST_NET_SEQ (replays last accepted seq!)
    let jne_arep = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x8b, 0x45, ST_NET_SEQ as u8, 0x89, 0x45, ST_TX_SEQ_OVERRIDE as u8]);
    let jmp_go_rpc3 = a.emit_jmp_rel32_placeholder();

    a.patch_rel8_here(jne_arep)?;
    a.emit(&[0x3c, b'd']); // auth-deny: cap_mask = 0x1F (exceeds Rule 0 ceiling 0x07 -> -30)
    let jne_adeny = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xc6, 0x45, ST_TX_CAP_MASK as u8, 0x1f]);
    let jmp_go_rpc4 = a.emit_jmp_rel32_placeholder();

    a.patch_rel8_here(jne_adeny)?;
    a.emit(&[0x3c, b'q']); // auth-quota: scheme_id = 2 (Rule 1 quota=2 -> 3rd call -36)
    let jne_aquota = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0xc6, 0x45, ST_TX_SCHEME_ID as u8, 2]);
    let jmp_go_rpc5 = a.emit_jmp_rel32_placeholder();

    // Check `mesh-tx deploy` / `mesh-tx deploy-tamper` (`[rsi + 16] == "depl"`)
    a.patch_call_rel32_here(jne_auth)?;
    a.emit(&[0x81, 0x7e, 16]);
    a.emit_u32(0x6c70_6564); // "depl"
    let jne_deploy_cmd = a.emit_jcc_rel32_placeholder(0x85);
    // Copy 80 B capsule template from NOS7_CONFIG + 0x40 -> NOS7_TX_PAYLOAD_SCRATCH
    // `"mesh-tx deploy"` has len 14; `"mesh-tx deploy-tamper"` has len 21 (>= 15).
    a.emit(&[0x83, 0xfb, 15, 0x0f, 0x93, 0xc3]); // cmp ebx, 15; setae bl (immune to stale IO_BUF bytes!)
    a.emit(&[0xbe]);
    a.emit_u32((NOS7_CONFIG_VADDR + NOS7_CFG_CAPSULE_OFF as u64) as u32);
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_TX_PAYLOAD_SCRATCH_VADDR as u32);
    a.emit(&[0x6a, 10, 0x59, 0xf3, 0x48, 0xa5]); // 10 qwords = 80 B
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_TX_PAYLOAD_SCRATCH_VADDR as u32);
    a.emit(&[0x84, 0xdb]); // test bl, bl
    let jz_notamper = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x80, 0x76, 64, 0x01]); // xor byte ptr [rsi + 64], 1 (1-bit tamper in capsule code!)
    a.patch_rel8_here(jz_notamper)?;
    a.emit(&[0xc7, 0x45, ST_TX_AUTH_MODE as u8, 1, 0x04, 8, 0]); // auth_mode=1, cap=0x04, scheme=8, seq_ovr_lo=0
    a.emit(&[0x6a, 0x08, 0x5f, 0x6a, 80, 0x5a, 0x31, 0xc9]); // op=0x08, rsi=SCRATCH, rdx=80, rcx=0

    // Shared RPC call + drain + loop
    for p in [
        je_go_rpc0,
        jmp_go_rpc1,
        jmp_go_rpc2,
        jmp_go_rpc3,
        jmp_go_rpc4,
        jmp_go_rpc5,
    ] {
        a.patch_call_rel32_here(p)?;
    }
    a.emit_call_rel32_to(fn_net_rpc)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit_jmp_rel32_to(main_loop)?;

    // Normal shell dispatch into Lean-proved `os_pure_kernel_step`
    for p in [jz_sh0, jb_sh1, jne_sh2, jne_dash, jne_aquota, jne_deploy_cmd] {
        a.patch_call_rel32_here(p)?;
    }
    a.emit(&[0xbe]);
    a.emit_u32(NOS7_IO_BUF_VADDR as u32);
    a.emit(&[0xbf]);
    a.emit_u32(NOS7_OS_WORLD_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x89, 0xd9]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0x93, 0xbe]); // xchg eax, ebx; mov esi, IO_BUF
    a.emit_u32(NOS7_IO_BUF_VADDR as u32);

    // Persist CAFS 4 KiB snapshot to VirtIO-blk on "WRITE_OK" ("WR") or "MKFS_OK" ("MK")
    a.emit(&[0x66, 0x8b, 0x46, 8, 0x66, 0x3d]);
    a.emit_u16(0x5257);
    let je_fl = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x66, 0x3d]);
    a.emit_u16(0x4b4d);
    let jne_no_fl = a.emit_jcc_rel8_placeholder(0x75);
    a.patch_rel8_here(je_fl)?;
    a.emit(&[0x6a, 1, 0x5f]);
    a.emit_call_rel32_to(fn_blk_xfer_4k)?;

    a.patch_rel8_here(jne_no_fl)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit(&[0x85, 0xdb]);
    a.emit_jcc_rel32_to(0x84, main_loop)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;

    if a.code.len() > MAX_NOS7_TRAMPOLINE_BYTES || a.code.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_TRAMPOLINE_TOO_LARGE",
            format!(
                "NOS-7 trampoline size {} exceeds budget {}",
                a.code.len(),
                MAX_NOS7_TRAMPOLINE_BYTES
            ),
        ));
    }

    Ok((a.code, idt_stubs_off))
}

// ============================================================================
// 2D. NOS-10 Pure-Rust Config Page & x86-64 Hardware Bridge
//     (16 Lean-Proved Kernels = 75,205 B: Boot RX + SMP + Live AEAD + Merkle CoW + Gossip)
// ============================================================================

/// Exact virtual addresses of NUL-terminated static strings inside `NOS10_CONFIG_VADDR`.
#[derive(Clone, Copy)]
struct Nos10StrAddrs {
    boot_ok: u32,
    boot_tamper: u32,
    smp_prefix: u32,
    smp_preempts: u32,
    smp_msgs: u32,
    smp_mig: u32,
    smp_neg: u32,
    smp_err: u32,
    aead_prefix: u32,
    aead_dec: u32,
    aead_tail: u32,
    aead_err: u32,
    merkle_prefix: u32,
    merkle_splits: u32,
    merkle_tail: u32,
    merkle_err: u32,
    gossip_prefix: u32,
    gossip_rv64: u32,
    gossip_wasm: u32,
    gossip_err: u32,
    prompt: u32,
}

/// Build the 4 KiB static `RW+NX` NOS-10 config page (`NOS10_CONFIG_VADDR`).
fn build_nos10_config_page(
    verified_kernel: &[u8],
) -> Result<([u8; PAGE_SIZE], Nos10StrAddrs), CallError> {
    if verified_kernel.len() < NOS7_BOOT_RX_HASH_LEN {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "verified kernel shorter than 960 B boot RX hash slice",
        ));
    }
    let mut page = [0u8; PAGE_SIZE];

    // 1. Baked 256-bit expected ARX digest of `os_pure_kernel_step[0..960)` at +0x000
    let boot_digest = compute_arx_capsule_digest(&verified_kernel[..NOS7_BOOT_RX_HASH_LEN]);
    for (i, w) in boot_digest.iter().enumerate() {
        write_u64_le(&mut page, NOS7_CFG_BOOT_DIGEST_OFF + i * 8, *w);
    }

    // 2. Shared 256-bit key at +0x020 (reused for Boot RX + AEAD)
    for (i, w) in NOS7_MESH_SHARED_KEY.iter().enumerate() {
        write_u64_le(&mut page, NOS7_CFG_MESH_KEY_OFF + i * 8, *w);
    }

    // 3. Default Noble Core `os_cap_policy_exec` rules (3 * 40 B = 120 B) at +0x090
    let policy_rules: [[u64; 5]; 3] = [
        [0, 1, 0x07, 4, 10],
        [1, 2, 0x07, 4, 2],
        [2, 8, 0x0f, 2, 4],
    ];
    for (r_idx, rule) in policy_rules.iter().enumerate() {
        let base = NOS7_CFG_POLICY_RULES_OFF + r_idx * 40;
        for (w_idx, w) in rule.iter().enumerate() {
            write_u64_le(&mut page, base + w_idx * 8, *w);
        }
    }

    // 4. Table-driven SMP verification script (8 * 72 B = 576 B) at +0x110
    let smp_ops: [[u64; 9]; 8] = [
        [0, 1, 0x42, 111, 222, 0x0f, 3, 0, (-30i64) as u64],
        [0, 1, 0x10, 0xcafe, 0xbeef, 0x03, 3, 0, 0],
        [2, 3, 0x20, 42, 99, 0x01, 3, 0, 0],
        [0, 0, 0, 0, 0, 0, 4, 1, 0],
        [0, 0, 0, 0, 0, 0, 4, 1, (-53i64) as u64],
        [0, 0, 0, 0, 0, 0, 4, 3, 0],
        [0, 3, 0, 0, 0, 0, 5, 0, (-54i64) as u64],
        [4, 1, 0, 0, 0, 0, 5, 0, 0],
    ];
    for (idx, op) in smp_ops.iter().enumerate() {
        let base = NOS7_CFG_SMP_OPS_OFF + idx * 72;
        for (w_idx, w) in op.iter().enumerate() {
            write_u64_le(&mut page, base + w_idx * 8, *w);
        }
    }

    // 5. 3 heterogeneous gossip peers (3 * 48 B = 144 B) at +0x350:
    //    [node_id, ipv4_be, udp_port, isa_kind (1=x86_64, 2=wasm32, 3=riscv64), cap_mask, free_sip_slots]
    let gossip_peers: [[u64; 6]; 3] = [
        [101, 0x0a00_0001, 4242, 1, 0x1f, 8],
        [202, 0x0a00_0002, 4242, 2, 0x1f, 12],
        [303, 0x0a00_0003, 4242, 3, 0x1f, 14],
    ];
    for (p_idx, peer) in gossip_peers.iter().enumerate() {
        let base = NOS10_CFG_GOSSIP_PEERS_OFF + p_idx * 48;
        for (w_idx, w) in peer.iter().enumerate() {
            write_u64_le(&mut page, base + w_idx * 8, *w);
        }
    }

    // 6. 32 B AEAD test plaintext at +0x3E0
    let aead_pt: &[u8; 32] = b"NOBLE_AEAD_RING0_LIVE_PLAINTEXT!";
    page[NOS10_CFG_AEAD_PT_OFF..NOS10_CFG_AEAD_PT_OFF + 32].copy_from_slice(aead_pt);

    // 7. NUL-terminated static ASCII strings starting at +0x400
    let mut cursor = NOS10_CFG_STRINGS_OFF;
    let mut push_str = |s: &[u8]| -> Result<u32, CallError> {
        let off = cursor;
        let end = off + s.len() + 1;
        if end > PAGE_SIZE {
            return Err(CallError::new(
                "E_PURE_OS_LAYOUT",
                "NOS-10 config string table overflow",
            ));
        }
        page[off..off + s.len()].copy_from_slice(s);
        page[off + s.len()] = 0;
        cursor = end;
        Ok((NOS10_CONFIG_VADDR + off as u64) as u32)
    };

    let addrs = Nos10StrAddrs {
        boot_ok: push_str(b"BOOT_RX_OK\n")?,
        boot_tamper: push_str(b"BOOT_RX_TAMPER\n")?,
        smp_prefix: push_str(b"SMP_OK cores=")?,
        smp_preempts: push_str(b" preempts=")?,
        smp_msgs: push_str(b" msgs=")?,
        smp_mig: push_str(b" mig=")?,
        smp_neg: push_str(b" neg_run=-54 neg_cap=-30")?,
        smp_err: push_str(b"SMP_ERR")?,
        aead_prefix: push_str(b"AEAD_OK enc=")?,
        aead_dec: push_str(b" dec=")?,
        aead_tail: push_str(b" tamper=-38 wiped=1 replay=-34")?,
        aead_err: push_str(b"AEAD_ERR")?,
        merkle_prefix: push_str(b"MERKLE_OK clones=")?,
        merkle_splits: push_str(b" splits=")?,
        merkle_tail: push_str(b" proof=0 tamper=-45")?,
        merkle_err: push_str(b"MERKLE_ERR")?,
        gossip_prefix: push_str(b"GOSSIP_OK peers=")?,
        gossip_rv64: push_str(b" pick_rv64=")?,
        gossip_wasm: push_str(b" pick_wasm=")?,
        gossip_err: push_str(b"GOSSIP_ERR")?,
        prompt: push_str(b"\nnoble> ")?,
    };

    Ok((page, addrs))
}

/// Emit NOS-10 boot RX self-verification (`os_blake3_auth_exec` `op=3`) + `os_cap_policy_exec` seeding.
fn emit_nos10_boot_verify_and_policy_init(
    a: &mut TrampolineAsm,
    fn_print_cstr: usize,
    fn_poweroff: usize,
    strs: &Nos10StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53]); // push rbx

    // Copy 32 B mesh key -> NOS10_AUTH_CTX + 0x00
    a.emit(&[0xbe]);
    a.emit_u32((NOS10_CONFIG_VADDR + NOS7_CFG_MESH_KEY_OFF as u64) as u32);
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_AUTH_CTX_VADDR as u32);
    a.emit(&[0x6a, 4, 0x59, 0xf3, 0x48, 0xa5]);

    // Copy 32 B expected boot RX digest -> NOS10_AUTH_CTX + 0x60
    a.emit(&[0xbe]);
    a.emit_u32((NOS10_CONFIG_VADDR + NOS7_CFG_BOOT_DIGEST_OFF as u64) as u32);
    a.emit(&[0xbf]);
    a.emit_u32((NOS10_AUTH_CTX_VADDR + 96) as u32);
    a.emit(&[0x6a, 4, 0x59, 0xf3, 0x48, 0xa5]);

    // Copy 960 B of `os_pure_kernel_step` -> NOS10_AUTH_PKT + 64
    a.emit(&[0xbe]);
    a.emit_u32(KERNEL_TEXT_VADDR as u32);
    a.emit(&[0xbf]);
    a.emit_u32((NOS10_AUTH_PKT_VADDR + 64) as u32);
    a.emit(&[0x6a, (NOS7_BOOT_RX_HASH_LEN / 8) as u8, 0x59, 0xf3, 0x48, 0xa5]);

    // Call Lean-proved `os_blake3_auth_exec(AUTH_CTX, AUTH_PKT, op=3, arg=960)`
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_AUTH_CTX_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_AUTH_PKT_VADDR as u32);
    a.emit(&[0x6a, 3, 0x5a, 0xb9]);
    a.emit_u32(NOS7_BOOT_RX_HASH_LEN as u32);
    a.emit_call_abs_vaddr(NOS7_BLAKE3_AUTH_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jz_ok = a.emit_jcc_rel8_placeholder(0x74);

    // Fail-closed tamper halt!
    a.emit(&[0xbe]);
    a.emit_u32(strs.boot_tamper);
    a.emit_call_rel32_to(fn_print_cstr)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;

    // Print BOOT_RX_OK\n and seed 3 Noble Core `os_cap_policy_exec` rules
    a.patch_rel8_here(jz_ok)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.boot_ok);
    a.emit_call_rel32_to(fn_print_cstr)?;

    a.emit(&[0xbb]);
    a.emit_u32((NOS10_CONFIG_VADDR + NOS7_CFG_POLICY_RULES_OFF as u64) as u32);
    let rule_lp = a.pos();
    a.emit(&[0x48, 0x89, 0xde, 0xbf]);
    a.emit_u32(NOS10_POLICY_IO_VADDR as u32);
    a.emit(&[0x6a, 5, 0x59, 0xf3, 0x48, 0xa5, 0x48, 0x89, 0xf3]);
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_POLICY_TABLE_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_POLICY_IO_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS7_CAP_POLICY_VADDR)?;
    a.emit(&[0x81, 0xfb]);
    a.emit_u32((NOS10_CONFIG_VADDR + (NOS7_CFG_POLICY_RULES_OFF + 120) as u64) as u32);
    a.emit_jcc_rel8_to(0x72, rule_lp)?;

    a.emit(&[0x5b, 0xc3]);
    Ok(fn_off)
}

/// Emit NOS-10 `run_smp_command()` exercising Lean-proved `os_smp_sched_exec` across 4 cores.
fn emit_nos10_run_smp_command(
    a: &mut TrampolineAsm,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &Nos10StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]); // push rbx, r12, r13

    // Zero 4096 B `NOS10_SMP_SCHED_STATE_VADDR` (512 qwords)
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_SMP_SCHED_STATE_VADDR as u32);
    a.emit(&[0xb9]);
    a.emit_u32(512);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab]);

    // sched[0] = 4; core[0..4].current_actor_id = 0xFFFF
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_SMP_SCHED_STATE_VADDR as u32);
    a.emit(&[0x48, 0xc7, 0x07]);
    a.emit_u32(4);
    a.emit(&[0x48, 0x83, 0xc7, 64, 0xb8]);
    a.emit_u32(0xffff);
    a.emit(&[0x6a, 4, 0x59]);
    let init_c = a.pos();
    a.emit(&[0x48, 0x89, 0x07, 0x48, 0x83, 0xc7, 64]);
    a.emit_jcc_rel8_to(0xe2, init_c)?;

    // Spawn 8 actors (`r12 = 0..8`) across cores `0..3`
    a.emit(&[0x45, 0x31, 0xe4]);
    let sp_lp = a.pos();
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_SMP_IO_VADDR as u32);
    a.emit(&[
        0x4c, 0x89, 0xe0, 0x48, 0xab,
        0x83, 0xe0, 3, 0x48, 0xab,
        0x31, 0xc0, 0xff, 0xc0, 0x48, 0xab,
        0xff, 0xc0, 0x48, 0xab,
        0xb0, 100, 0x48, 0xab,
        0xb0, 7, 0x48, 0xab,
    ]);
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_SMP_SCHED_STATE_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_SMP_IO_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS7_SMP_SCHED_CODE_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jnz_err0 = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0x41, 0xff, 0xc4, 0x41, 0x83, 0xfc, 8]);
    a.emit_jcc_rel8_to(0x72, sp_lp)?;

    // Run 20 `APIC_TICK_PREEMPT` (`op=2`) ticks across cores 0..3
    a.emit(&[0x45, 0x31, 0xe4]);
    let tk_lp = a.pos();
    a.emit(&[0x44, 0x89, 0xe1, 0x83, 0xe1, 3]);
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_SMP_SCHED_STATE_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_SMP_IO_VADDR as u32);
    a.emit(&[0x6a, 2, 0x5a]);
    a.emit_call_abs_vaddr(NOS7_SMP_SCHED_CODE_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jnz_err1 = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0x41, 0xff, 0xc4, 0x41, 0x83, 0xfc, 20]);
    a.emit_jcc_rel8_to(0x72, tk_lp)?;

    // Execute 8-entry table-driven SMP checks
    a.emit(&[0xbb]);
    a.emit_u32((NOS10_CONFIG_VADDR + NOS7_CFG_SMP_OPS_OFF as u64) as u32);
    let op_lp = a.pos();
    a.emit(&[0x48, 0x89, 0xde, 0xbf]);
    a.emit_u32(NOS10_SMP_IO_VADDR as u32);
    a.emit(&[0x6a, 6, 0x59, 0xf3, 0x48, 0xa5]);
    a.emit(&[0x48, 0x8b, 0x16, 0x48, 0x8b, 0x4e, 8, 0x4c, 0x8b, 0x6e, 16]);
    a.emit(&[0x48, 0x8d, 0x5e, 24]);
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_SMP_SCHED_STATE_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_SMP_IO_VADDR as u32);
    a.emit_call_abs_vaddr(NOS7_SMP_SCHED_CODE_VADDR)?;
    a.emit(&[0x4c, 0x39, 0xe8]);
    let jne_err2 = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0x81, 0xfb]);
    a.emit_u32((NOS10_CONFIG_VADDR + (NOS7_CFG_SMP_OPS_OFF + 8 * 72) as u64) as u32);
    a.emit_jcc_rel8_to(0x72, op_lp)?;

    // Format `SMP_OK cores=...`
    a.emit(&[0xbb]);
    a.emit_u32(NOS10_SMP_SCHED_STATE_VADDR as u32);
    a.emit(&[0xbf]);
    a.emit_u32((NOS10_IO_BUF_VADDR + 8) as u32);
    for (str_vaddr, sched_off) in [
        (strs.smp_prefix, 0u8),
        (strs.smp_preempts, 16u8),
        (strs.smp_msgs, 24u8),
        (strs.smp_mig, 32u8),
    ] {
        a.emit(&[0xbe]);
        a.emit_u32(str_vaddr);
        a.emit_call_rel32_to(fn_append_cstr)?;
        a.emit(&[0x48, 0x8b, 0x43, sched_off]);
        a.emit_call_rel32_to(fn_append_u64_dec)?;
    }
    a.emit(&[0xbe]);
    a.emit_u32(strs.smp_neg);
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_prompt = a.emit_jcc_rel8_placeholder(0xeb);

    for p in [jnz_err0, jnz_err1, jne_err2] {
        a.patch_call_rel32_here(p)?;
    }
    a.emit(&[0xbf]);
    a.emit_u32((NOS10_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.smp_err);
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_rel8_here(jmp_prompt)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.prompt);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0x8d, 0x46, 8, 0x48, 0x29, 0xc7, 0x48, 0x89, 0x3e]);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Emit NOS-10 `run_aead_command()` exercising Lean-proved `os_aead_chacha_exec`:
/// 1. `AEAD_ENCRYPT` (op=1, 32 B plaintext) -> 0
/// 2. 1-bit ciphertext tamper + `AEAD_DECRYPT` (op=2) -> -38 + verified 32 B zero-wiped buffer
/// 3. Valid `AEAD_DECRYPT` (op=2) -> 0 + verified exact plaintext match
/// 4. Replay `AEAD_DECRYPT` (op=2, same nonce_ctr=1) -> -34
///
/// Prints `AEAD_OK enc=1 dec=1 tamper=-38 wiped=1 replay=-34\nnoble> `.
fn emit_nos10_run_aead_command(
    a: &mut TrampolineAsm,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &Nos10StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]); // push rbx, r12, r13 (16B aligned)

    // Zero contiguous AEAD_CTX (2048 B) + AEAD_PKT (1024 B) = 384 qwords
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_AEAD_CTX_VADDR as u32);
    a.emit(&[0xb9]);
    a.emit_u32(384);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab]);

    // Copy 32 B key -> AEAD_CTX[0..32) and set 96-bit base nonce at [32..44)
    a.emit(&[0xbe]);
    a.emit_u32((NOS10_CONFIG_VADDR + NOS7_CFG_MESH_KEY_OFF as u64) as u32);
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_AEAD_CTX_VADDR as u32);
    a.emit(&[0x6a, 4, 0x59, 0xf3, 0x48, 0xa5]); // rdi now points to AEAD_CTX + 32
    a.emit(&[0x48, 0xc7, 0x07]);
    a.emit_u32(0x1122_3344);
    a.emit(&[0xc7, 0x47, 8]);
    a.emit_u32(0x5566_7788);

    // Seed AAD words at pkt[8..24) and copy 32 B plaintext -> pkt[64..96)
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_AEAD_PKT_VADDR as u32);
    a.emit(&[0x48, 0xc7, 0x47, 8]);
    a.emit_u32(1);
    a.emit(&[0x48, 0xc7, 0x47, 16]);
    a.emit_u32(2);
    a.emit(&[0xbe]);
    a.emit_u32((NOS10_CONFIG_VADDR + NOS10_CFG_AEAD_PT_OFF as u64) as u32);
    a.emit(&[0xbf]);
    a.emit_u32((NOS10_AEAD_PKT_VADDR + 64) as u32);
    a.emit(&[0x6a, 4, 0x59, 0xf3, 0x48, 0xa5]);

    // 1. AEAD_ENCRYPT (op=1, arg=32)
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_AEAD_CTX_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_AEAD_PKT_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x6a, 32, 0x59]);
    a.emit_call_abs_vaddr(NOS10_AEAD_CHACHA_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let err0 = a.emit_jcc_rel32_placeholder(0x85);

    // Save encrypted pkt[0..96) -> NOS10_AEAD_SAVED_CT_VADDR (12 qwords)
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_AEAD_PKT_VADDR as u32);
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_AEAD_SAVED_CT_VADDR as u32);
    a.emit(&[0x6a, 12, 0x59, 0xf3, 0x48, 0xa5]);

    // 2. Flip 1 bit in ciphertext pkt[64] -> AEAD_DECRYPT (op=2, arg=32) -> expect -38 + wiped=1
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_AEAD_PKT_VADDR as u32);
    a.emit(&[0x80, 0x76, 64, 1]); // xor byte ptr [rsi + 64], 1
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_AEAD_CTX_VADDR as u32);
    a.emit(&[0x6a, 2, 0x5a, 0x6a, 32, 0x59]);
    a.emit_call_abs_vaddr(NOS10_AEAD_CHACHA_VADDR)?;
    a.emit(&[0x48, 0x83, 0xf8, (-38i8) as u8]);
    let err1 = a.emit_jcc_rel32_placeholder(0x85);
    // Verify pkt[64..96) is all zeros
    a.emit(&[0xbe]);
    a.emit_u32((NOS10_AEAD_PKT_VADDR + 64) as u32);
    a.emit(&[
        0x48, 0x8b, 0x06, // mov rax, [rsi]
        0x48, 0x0b, 0x46, 8, // or rax, [rsi+8]
        0x48, 0x0b, 0x46, 16, // or rax, [rsi+16]
        0x48, 0x0b, 0x46, 24, // or rax, [rsi+24]
        0x48, 0x85, 0xc0, // test rax, rax
    ]);
    let err2 = a.emit_jcc_rel32_placeholder(0x85);

    // 3. Restore saved ciphertext -> valid AEAD_DECRYPT (op=2, arg=32) -> expect 0 + exact plaintext
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_AEAD_SAVED_CT_VADDR as u32);
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_AEAD_PKT_VADDR as u32);
    a.emit(&[0x6a, 12, 0x59, 0xf3, 0x48, 0xa5]);
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_AEAD_CTX_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_AEAD_PKT_VADDR as u32);
    a.emit(&[0x6a, 2, 0x5a, 0x6a, 32, 0x59]);
    a.emit_call_abs_vaddr(NOS10_AEAD_CHACHA_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let err3 = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0xbe]);
    a.emit_u32((NOS10_CONFIG_VADDR + NOS10_CFG_AEAD_PT_OFF as u64) as u32);
    a.emit(&[0xbf]);
    a.emit_u32((NOS10_AEAD_PKT_VADDR + 64) as u32);
    a.emit(&[0x6a, 4, 0x59, 0xf3, 0x48, 0xa7]); // repe cmpsq
    let err4 = a.emit_jcc_rel32_placeholder(0x85);

    // 4. Restore saved ciphertext (same nonce_ctr=1) -> replay AEAD_DECRYPT -> expect -34
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_AEAD_SAVED_CT_VADDR as u32);
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_AEAD_PKT_VADDR as u32);
    a.emit(&[0x6a, 12, 0x59, 0xf3, 0x48, 0xa5]);
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_AEAD_CTX_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_AEAD_PKT_VADDR as u32);
    a.emit(&[0x6a, 2, 0x5a, 0x6a, 32, 0x59]);
    a.emit_call_abs_vaddr(NOS10_AEAD_CHACHA_VADDR)?;
    a.emit(&[0x48, 0x83, 0xf8, (-34i8) as u8]);
    let err5 = a.emit_jcc_rel32_placeholder(0x85);

    // Format `AEAD_OK enc=<ctx[64]> dec=<ctx[72]> tamper=-38 wiped=1 replay=-34\nnoble> `
    a.emit(&[0xbb]);
    a.emit_u32(NOS10_AEAD_CTX_VADDR as u32);
    a.emit(&[0xbf]);
    a.emit_u32((NOS10_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.aead_prefix);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x48, 0x8b, 0x43, 64]); // enc_count
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.aead_dec);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x48, 0x8b, 0x43, 72]); // dec_ok
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.aead_tail);
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_prompt = a.emit_jcc_rel8_placeholder(0xeb);

    for p in [err0, err1, err2, err3, err4, err5] {
        a.patch_call_rel32_here(p)?;
    }
    a.emit(&[0xbf]);
    a.emit_u32((NOS10_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.aead_err);
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_rel8_here(jmp_prompt)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.prompt);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0x8d, 0x46, 8, 0x48, 0x29, 0xc7, 0x48, 0x89, 0x3e]);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Emit NOS-10 `run_merkle_command()` exercising Lean-proved `os_merkle_cafs_exec`:
/// 1. Write leaf 0 (`op=1`) -> 0
/// 2. O(1) CoW snapshot 0 (`op=2`) -> 0 (`clones=1`)
/// 3. Overwrite leaf 0 (`op=1`) triggering CoW split -> 0 (`splits=1`)
/// 4. Verify Merkle proof (`op=3`) -> 0
/// 5. 1-bit tamper Merkle proof (`op=3`) -> -45
///
/// Prints `MERKLE_OK clones=1 splits=1 proof=0 tamper=-45\nnoble> `.
fn emit_nos10_run_merkle_command(
    a: &mut TrampolineAsm,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &Nos10StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]); // push rbx, r12, r13 (16B aligned)

    // Zero 4096 B `NOS10_MERKLE_FS_VADDR` (512 qwords)
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_MERKLE_FS_VADDR as u32);
    a.emit(&[0xb9]);
    a.emit_u32(512);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab]);

    // Init header: total_frames=64, free_frames=64, all 8 leaf frame_ids=64 (unallocated)
    a.emit(&[0xbb]);
    a.emit_u32(NOS10_MERKLE_FS_VADDR as u32);
    a.emit(&[0x48, 0xc7, 0x03]);
    a.emit_u32(64);
    a.emit(&[0x48, 0xc7, 0x43, 8]);
    a.emit_u32(64);
    a.emit(&[0x48, 0x8d, 0xbb]); // lea rdi, [rbx + 576]
    a.emit_u32(576);
    a.emit(&[0x6a, 8, 0x59, 0x6a, 64, 0x58]); // ecx=8, rax=64
    let lf_lp = a.pos();
    a.emit(&[0x48, 0x89, 0x07, 0x48, 0x83, 0xc7, 16]);
    a.emit_jcc_rel8_to(0xe2, lf_lp)?;

    // Helper sequence: io[0]=0, io[8]=digest, call os_merkle_cafs_exec(fs, io, op, 0)
    // 1. ALLOC_LEAF_WRITE (op=1, leaf=0, digest=0x11223344) -> 0
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_MERKLE_IO_VADDR as u32);
    a.emit(&[0x48, 0xc7, 0x06]);
    a.emit_u32(0);
    a.emit(&[0x48, 0xc7, 0x46, 8]);
    a.emit_u32(0x1122_3344);
    a.emit(&[0x48, 0x89, 0xdf, 0x6a, 1, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS10_MERKLE_CAFS_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let err0 = a.emit_jcc_rel32_placeholder(0x85);

    // 2. COW_SNAPSHOT (op=2, snap=0) -> 0
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_MERKLE_IO_VADDR as u32);
    a.emit(&[0x48, 0xc7, 0x06]);
    a.emit_u32(0);
    a.emit(&[0x48, 0x89, 0xdf, 0x6a, 2, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS10_MERKLE_CAFS_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let err1 = a.emit_jcc_rel32_placeholder(0x85);

    // 3. Overwrite leaf 0 (op=1, leaf=0, digest=0x55667788) triggering CoW split -> 0
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_MERKLE_IO_VADDR as u32);
    a.emit(&[0x48, 0xc7, 0x06]);
    a.emit_u32(0);
    a.emit(&[0x48, 0xc7, 0x46, 8]);
    a.emit_u32(0x5566_7788);
    a.emit(&[0x48, 0x89, 0xdf, 0x6a, 1, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS10_MERKLE_CAFS_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let err2 = a.emit_jcc_rel32_placeholder(0x85);

    // 4. VERIFY_MERKLE_PROOF (op=3, leaf=0, valid digest=0x55667788) -> 0
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_MERKLE_IO_VADDR as u32);
    a.emit(&[0x48, 0xc7, 0x06]);
    a.emit_u32(0);
    a.emit(&[0x48, 0xc7, 0x46, 8]);
    a.emit_u32(0x5566_7788);
    a.emit(&[0x48, 0x89, 0xdf, 0x6a, 3, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS10_MERKLE_CAFS_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let err3 = a.emit_jcc_rel32_placeholder(0x85);

    // 5. 1-bit tamper VERIFY_MERKLE_PROOF (op=3, leaf=0, tampered digest=0x55667789) -> -45
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_MERKLE_IO_VADDR as u32);
    a.emit(&[0x48, 0xc7, 0x06]);
    a.emit_u32(0);
    a.emit(&[0x48, 0xc7, 0x46, 8]);
    a.emit_u32(0x5566_7789);
    a.emit(&[0x48, 0x89, 0xdf, 0x6a, 3, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS10_MERKLE_CAFS_VADDR)?;
    a.emit(&[0x48, 0x83, 0xf8, (-45i8) as u8]);
    let err4 = a.emit_jcc_rel32_placeholder(0x85);

    // Format `MERKLE_OK clones=<fs[32]> splits=<fs[40]> proof=0 tamper=-45\nnoble> `
    a.emit(&[0xbf]);
    a.emit_u32((NOS10_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.merkle_prefix);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x48, 0x8b, 0x43, 32]); // total_cow_clones
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.merkle_splits);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x48, 0x8b, 0x43, 40]); // total_cow_splits
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.merkle_tail);
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_prompt = a.emit_jcc_rel8_placeholder(0xeb);

    for p in [err0, err1, err2, err3, err4] {
        a.patch_call_rel32_here(p)?;
    }
    a.emit(&[0xbf]);
    a.emit_u32((NOS10_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.merkle_err);
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_rel8_here(jmp_prompt)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.prompt);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0x8d, 0x46, 8, 0x48, 0x29, 0xc7, 0x48, 0x89, 0x3e]);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Emit NOS-10 `run_gossip_command()` exercising Lean-proved `os_gossip_peer_exec`:
/// 1. Register 3 heterogeneous peers (`x86_64`=101, `wasm32`=202, `riscv64`=303) via `UPSERT_HEARTBEAT` (op=1)
/// 2. `PICK_MIGRATION_TARGET` (op=3) for `riscv64` -> `pick_rv64=303`
/// 3. `PICK_MIGRATION_TARGET` (op=3) for `wasm32` -> `pick_wasm=202`
/// 4. `EVICT_STALE` (op=2, ttl=10) -> 0 evicted, `peers=3`
///
/// Prints `GOSSIP_OK peers=3 pick_rv64=303 pick_wasm=202\nnoble> `.
fn emit_nos10_run_gossip_command(
    a: &mut TrampolineAsm,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &Nos10StrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]); // push rbx, r12, r13 (16B aligned)

    // Zero 2048 B `NOS10_GOSSIP_TBL_VADDR` (256 qwords)
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_GOSSIP_TBL_VADDR as u32);
    a.emit(&[0xb9]);
    a.emit_u32(256);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab]);

    // Init local_node_id=1, local_isa=1 (x86_64)
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_GOSSIP_TBL_VADDR as u32);
    a.emit(&[0x48, 0xc7, 0x07]);
    a.emit_u32(1);
    a.emit(&[0x48, 0xc7, 0x47, 8]);
    a.emit_u32(1);

    // 1. Register 3 peers from NOS10_CONFIG + NOS10_CFG_GOSSIP_PEERS_OFF (3 * 48 B)
    a.emit(&[0xbb]);
    a.emit_u32((NOS10_CONFIG_VADDR + NOS10_CFG_GOSSIP_PEERS_OFF as u64) as u32);
    let peer_lp = a.pos();
    a.emit(&[0x48, 0x89, 0xde, 0xbf]); // mov rsi, rbx; mov edi, GOSSIP_IO
    a.emit_u32(NOS10_GOSSIP_IO_VADDR as u32);
    a.emit(&[0x6a, 6, 0x59, 0xf3, 0x48, 0xa5, 0x48, 0x89, 0xf3]); // copy 6 qwords; rbx = next
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_GOSSIP_TBL_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_GOSSIP_IO_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x31, 0xc9]); // op=1 UPSERT_HEARTBEAT
    a.emit_call_abs_vaddr(NOS10_GOSSIP_PEER_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let err0 = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0x81, 0xfb]);
    a.emit_u32((NOS10_CONFIG_VADDR + (NOS10_CFG_GOSSIP_PEERS_OFF + 3 * 48) as u64) as u32);
    a.emit_jcc_rel8_to(0x72, peer_lp)?;

    // 2. PICK_MIGRATION_TARGET (op=3) for riscv64 (preferred_isa=3)
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_GOSSIP_IO_VADDR as u32);
    a.emit(&[0x48, 0xc7, 0x06]);
    a.emit_u32(0x07); // required_caps = 0x07
    a.emit(&[0x48, 0xc7, 0x46, 8]);
    a.emit_u32(3); // preferred_isa = 3 (riscv64)
    a.emit(&[0x48, 0xc7, 0x46, 16]);
    a.emit_u32(1); // exclude_node_id = 1
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_GOSSIP_TBL_VADDR as u32);
    a.emit(&[0x6a, 3, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS10_GOSSIP_PEER_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let err1 = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_GOSSIP_IO_VADDR as u32);
    a.emit(&[0x4c, 0x8b, 0x66, 32]); // mov r12, [rsi + 32] (pick_rv64)

    // 3. PICK_MIGRATION_TARGET (op=3) for wasm32 (preferred_isa=2)
    a.emit(&[0x48, 0xc7, 0x06]);
    a.emit_u32(0x07);
    a.emit(&[0x48, 0xc7, 0x46, 8]);
    a.emit_u32(2); // preferred_isa = 2 (wasm32)
    a.emit(&[0x48, 0xc7, 0x46, 16]);
    a.emit_u32(1);
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_GOSSIP_TBL_VADDR as u32);
    a.emit(&[0x6a, 3, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(NOS10_GOSSIP_PEER_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let err2 = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_GOSSIP_IO_VADDR as u32);
    a.emit(&[0x4c, 0x8b, 0x6e, 32]); // mov r13, [rsi + 32] (pick_wasm)

    // 4. EVICT_STALE (op=2, ttl=10) -> expect 0 evicted
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_GOSSIP_TBL_VADDR as u32);
    a.emit(&[0x6a, 2, 0x5a, 0x6a, 10, 0x59]);
    a.emit_call_abs_vaddr(NOS10_GOSSIP_PEER_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let err3 = a.emit_jcc_rel32_placeholder(0x85);

    // Format `GOSSIP_OK peers=<tbl[24]> pick_rv64=<r12> pick_wasm=<r13>\nnoble> `
    a.emit(&[0xbb]);
    a.emit_u32(NOS10_GOSSIP_TBL_VADDR as u32);
    a.emit(&[0xbf]);
    a.emit_u32((NOS10_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.gossip_prefix);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x48, 0x8b, 0x43, 24]); // live_peers
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.gossip_rv64);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x4c, 0x89, 0xe0]); // mov rax, r12
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.gossip_wasm);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x4c, 0x89, 0xe8]); // mov rax, r13
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    let jmp_prompt = a.emit_jcc_rel8_placeholder(0xeb);

    for p in [err0, err1, err2, err3] {
        a.patch_call_rel32_here(p)?;
    }
    a.emit(&[0xbf]);
    a.emit_u32((NOS10_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.gossip_err);
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_rel8_here(jmp_prompt)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.prompt);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0x8d, 0x46, 8, 0x48, 0x29, 0xc7, 0x48, 0x89, 0x3e]);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Assemble the pure-Rust NOS-10 trampoline (`<= 3,840 B`, >96% verified code ratio over `75,205 B`).
fn assemble_nos10_trampoline(strs: &Nos10StrAddrs) -> Result<(Vec<u8>, usize), CallError> {
    let mut a = TrampolineAsm::with_capacity(3_000);

    // 1. 32-bit Protected Mode PVH Entry (`_pvh_start` at 0x0020_0000)
    a.emit(&[0xfa, 0xfc, 0x0f, 0x20, 0xe0, 0x83, 0xc8, 0x20, 0x0f, 0x22, 0xe0, 0xb8]);
    a.emit_u32(NOS10_PML4_VADDR as u32);
    a.emit(&[0x0f, 0x22, 0xd8, 0xb9]);
    a.emit_u32(0xc000_0080);
    a.emit(&[0x0f, 0x32, 0x0d]);
    a.emit_u32(0x0000_0900);
    a.emit(&[0x0f, 0x30, 0x0f, 0x20, 0xc0, 0x83, 0xe0, 0xfb, 0x0d]);
    a.emit_u32(0x8001_0002);
    a.emit(&[0x0f, 0x22, 0xc0, 0x0f, 0x01, 0x15]);
    a.emit_u32(NOS10_GDTR_VADDR as u32);
    let start64_vaddr = RX_LOAD_VADDR + (a.pos() as u64) + 7;
    a.emit(&[0xea]);
    a.emit_u32(start64_vaddr as u32);
    a.emit_u16(0x0008);

    // 2. 64-bit Long Mode Entry + IDT Load + BSS Zero (`0x0021_B000..0x0022_5000`) + COM1 Init
    a.emit(&[0xbc]);
    a.emit_u32(NOS10_STACK_TOP_VADDR as u32);
    a.emit(&[0x6a, 0x10, 0x58, 0x8e, 0xd8, 0x8e, 0xc0, 0x8e, 0xd0]);
    a.emit(&[0xb8]);
    a.emit_u32(NOS10_IDTR_VADDR as u32);
    a.emit(&[0x0f, 0x01, 0x18, 0xbf]);
    a.emit_u32(NOS10_OS_WORLD_VADDR as u32);
    a.emit(&[0xb9]);
    a.emit_u32(((NOS10_STACK_GUARD_VADDR - NOS10_OS_WORLD_VADDR) / 8) as u32);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab]);

    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03f9);
    for (dl, val) in [(0xf9u8, 0x00u8), (0xfb, 0x03), (0xfa, 0xc7), (0xfc, 0x03)] {
        a.emit(&[0xb2, dl, 0xb0, val, 0xee]);
    }

    let jmp_boot_main = a.emit_jmp_rel32_placeholder();

    // 3. Hardware Bridge & NOS-10 Subroutines
    let fn_com1_putc = emit_nos4_com1_putc(&mut a)?;
    let fn_drain_tx = emit_nos4_drain_tx(&mut a, fn_com1_putc, &NOS10_HW_LAYOUT)?;
    let fn_poweroff = emit_nos4_poweroff(&mut a)?;
    let idt_stubs_off = emit_nos4_idt_stubs(&mut a, fn_com1_putc, fn_poweroff)?;
    let (fn_print_cstr, fn_append_cstr, fn_append_u64_dec, _) =
        emit_nos7_str_helpers(&mut a, fn_com1_putc)?;
    let fn_boot_verify =
        emit_nos10_boot_verify_and_policy_init(&mut a, fn_print_cstr, fn_poweroff, strs)?;
    let fn_run_smp =
        emit_nos10_run_smp_command(&mut a, fn_append_cstr, fn_append_u64_dec, strs)?;
    let fn_run_aead =
        emit_nos10_run_aead_command(&mut a, fn_append_cstr, fn_append_u64_dec, strs)?;
    let fn_run_merkle =
        emit_nos10_run_merkle_command(&mut a, fn_append_cstr, fn_append_u64_dec, strs)?;
    let fn_run_gossip =
        emit_nos10_run_gossip_command(&mut a, fn_append_cstr, fn_append_u64_dec, strs)?;

    // 4. `_boot_main`: Boot RX Self-Hash -> Policy Init -> `os_pure_kernel_step` BOOT_INIT
    a.patch_call_rel32_here(jmp_boot_main)?;
    a.emit_call_rel32_to(fn_boot_verify)?;
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_OS_WORLD_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_IO_BUF_VADDR as u32);
    a.emit(&[0x31, 0xd2, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit_call_rel32_to(fn_drain_tx)?;

    // 5. Main Interactive Ring-0 Serial Loop (`smp`, `aead`, `merkle`, `gossip`, + shell)
    let main_loop = a.pos();
    a.emit(&[0x31, 0xdb]);
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_IO_BUF_VADDR as u32);

    let rx_wait = a.pos();
    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03fd);
    a.emit(&[0xec, 0xa8, 1]);
    a.emit_jcc_rel8_to(0x74, rx_wait)?;
    a.emit(&[0xb2, 0xf8, 0xec, 0x3c, 0x0d]);
    a.emit_jcc_rel8_to(0x74, rx_wait)?;
    a.emit(&[0x3c, 0x0a]);
    let je_rx_done = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x80, 0xfb, 255]);
    a.emit_jcc_rel8_to(0x73, rx_wait)?;
    a.emit(&[0x88, 0x44, 0x1e, 8, 0xff, 0xc3]);
    a.emit_jcc_rel8_to(0xeb, rx_wait)?;

    a.patch_rel8_here(je_rx_done)?;
    a.emit(&[0x48, 0x89, 0x1e]); // [IO_BUF] = rx_len

    // Command 1: `smp` (len=3, "sm" + 'p')
    a.emit(&[0x83, 0xfb, 3]);
    let jne_smp0 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x66, 0x81, 0x7e, 8]);
    a.emit_u16(0x6d73); // "sm"
    let jne_smp1 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x80, 0x7e, 10, b'p']);
    let jne_smp2 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit_call_rel32_to(fn_run_smp)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit_jmp_rel32_to(main_loop)?;
    for p in [jne_smp0, jne_smp1, jne_smp2] {
        a.patch_rel8_here(p)?;
    }

    // Command 2: `aead` (len=4, "aead" = 0x6461_6561)
    a.emit(&[0x83, 0xfb, 4]);
    let jne_aead0 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x81, 0x7e, 8]);
    a.emit_u32(0x6461_6561); // "aead"
    let jne_aead1 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit_call_rel32_to(fn_run_aead)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit_jmp_rel32_to(main_loop)?;
    for p in [jne_aead0, jne_aead1] {
        a.patch_rel8_here(p)?;
    }

    // Command 3: `merkle` (len=6, "merk" = 0x6b72_656d + "le" = 0x656c)
    a.emit(&[0x83, 0xfb, 6]);
    let jne_mk0 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x81, 0x7e, 8]);
    a.emit_u32(0x6b72_656d); // "merk"
    let jne_mk1 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x66, 0x81, 0x7e, 12]);
    a.emit_u16(0x656c); // "le"
    let jne_mk2 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit_call_rel32_to(fn_run_merkle)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit_jmp_rel32_to(main_loop)?;
    for p in [jne_mk0, jne_mk1, jne_mk2] {
        a.patch_rel8_here(p)?;
    }

    // Command 4: `gossip` (len=6, "goss" = 0x7373_6f67 + "ip" = 0x7069)
    a.emit(&[0x83, 0xfb, 6]);
    let jne_gs0 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x81, 0x7e, 8]);
    a.emit_u32(0x7373_6f67); // "goss"
    let jne_gs1 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x66, 0x81, 0x7e, 12]);
    a.emit_u16(0x7069); // "ip"
    let jne_gs2 = a.emit_jcc_rel8_placeholder(0x75);
    a.emit_call_rel32_to(fn_run_gossip)?;
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit_jmp_rel32_to(main_loop)?;
    for p in [jne_gs0, jne_gs1, jne_gs2] {
        a.patch_rel8_here(p)?;
    }

    // Normal shell dispatch into Lean-proved `os_pure_kernel_step`
    a.emit(&[0xbe]);
    a.emit_u32(NOS10_IO_BUF_VADDR as u32);
    a.emit(&[0xbf]);
    a.emit_u32(NOS10_OS_WORLD_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x89, 0xd9]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0x93]); // xchg eax, ebx
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit(&[0x85, 0xdb]);
    a.emit_jcc_rel32_to(0x84, main_loop)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;

    if a.code.len() > MAX_NOS7_TRAMPOLINE_BYTES || a.code.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_TRAMPOLINE_TOO_LARGE",
            format!(
                "NOS-10 trampoline size {} exceeds budget {}",
                a.code.len(),
                MAX_NOS7_TRAMPOLINE_BYTES
            ),
        ));
    }

    Ok((a.code, idt_stubs_off))
}

// ============================================================================
// 2D. Round 5 Track 3 (`--r5-hw`) Hardware Bridge Trampoline
// (In-Guest BLAKE3 Boot RX + Real PCIe NVMe + Bochs VGA LFB + PIT/PIC IRQ0)
// ============================================================================

struct R5HwStrAddrs {
    boot_ok: u32,
    boot_tamper: u32,
    nvme_write_ok: u32,
    nvme_read_ok: u32,
    nvme_read_empty: u32,
    nvme_err: u32,
    nvme_partial_pfx: u32,
    dma_neg_pfx: u32,
    gpu_draw_ok: u32,
    gpu_err: u32,
    irq_stat_pfx: u32,
    s_gen: u32,
    s_payload: u32,
    s_valid: u32,
    s_after: u32,
    s_surf: u32,
    s_prompt: u32,
    s_nl: u32,
}

fn build_r5_hw_config_page(
    verified_kernel: &[u8],
) -> Result<([u8; PAGE_SIZE], R5HwStrAddrs), CallError> {
    if verified_kernel.len() < NOS7_BOOT_RX_HASH_LEN {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "verified kernel shorter than 960 B boot RX hash window",
        ));
    }
    let mut cfg = [0u8; PAGE_SIZE];

    let boot_digest = compute_arx_capsule_digest(&verified_kernel[..NOS7_BOOT_RX_HASH_LEN]);
    for (i, w) in boot_digest.iter().enumerate() {
        write_u64_le(&mut cfg, R5_CFG_BOOT_DIGEST_OFF + i * 8, *w);
    }
    for (i, w) in NOS7_MESH_SHARED_KEY.iter().enumerate() {
        write_u64_le(&mut cfg, R5_CFG_MESH_KEY_OFF + i * 8, *w);
    }

    // 4 verified RGBA32 surfaces for `os_gpu_compositor_exec` (each 8 u64s = 64 B):
    // [id, owner_sip=1, x, y, w, h, rgba32 (0x00RRGGBB for Bochs VBE 32bpp), z_order]
    let surfaces: [[u64; 8]; 4] = [
        [0, 1, 0, 0, 16, 16, 0x0010_2030, 0], // Background: dark slate (R=0x10, G=0x20, B=0x30)
        [1, 1, 1, 1, 6, 6, 0x00E0_4020, 1],   // Panel 1: red-orange (R=0xE0, G=0x40, B=0x20)
        [2, 1, 8, 2, 7, 6, 0x0020_C060, 2],   // Panel 2: emerald (R=0x20, G=0xC0, B=0x60)
        [3, 1, 2, 10, 12, 4, 0x0030_80F0, 3], // Bar 3: cobalt (R=0x30, G=0x80, B=0xF0)
    ];
    for (si, surf) in surfaces.iter().enumerate() {
        let base = R5_CFG_SURFACES_OFF + si * 64;
        for (wi, &val) in surf.iter().enumerate() {
            write_u64_le(&mut cfg, base + wi * 8, val);
        }
    }

    let mut cur = R5_CFG_STRINGS_OFF;
    let mut put_str = |s: &[u8]| -> u32 {
        let addr = (R5_CONFIG_VADDR + cur as u64) as u32;
        cfg[cur..cur + s.len()].copy_from_slice(s);
        cfg[cur + s.len()] = 0;
        cur += s.len() + 1;
        addr
    };

    let strs = R5HwStrAddrs {
        boot_ok: put_str(b"BOOT_RX_OK\n"),
        boot_tamper: put_str(b"BOOT_RX_TAMPER\n"),
        nvme_write_ok: put_str(b"NVME_WRITE_OK lba="),
        nvme_read_ok: put_str(b"NVME_READ_OK gen="),
        nvme_read_empty: put_str(b"NVME_READ_EMPTY\nnoble> "),
        nvme_err: put_str(b"NVME_ERR rc="),
        nvme_partial_pfx: put_str(b"NVME_PARTIAL_INFLIGHT lba="),
        dma_neg_pfx: put_str(b"DMA_NEG_OK rc=-99 sub_before="),
        gpu_draw_ok: put_str(b"GPU_DRAW_OK res=640x480 pixels="),
        gpu_err: put_str(b"GPU_ERR no_vga\nnoble> "),
        irq_stat_pfx: put_str(b"IRQ0_TICKS="),
        s_gen: put_str(b" gen="),
        s_payload: put_str(b" payload="),
        s_valid: put_str(b" valid_slots="),
        s_after: put_str(b" sub_after="),
        s_surf: put_str(b" surfaces=4\nnoble> "),
        s_prompt: put_str(b"\nnoble> "),
        s_nl: put_str(b"\n"),
    };

    Ok((cfg, strs))
}

/// Emit R5-HW IDT exception stubs (`0..31`) + hardware PIT IRQ0 handler (`vec 0x20`)
/// + spurious PIC IRQ handler (`vec 0x21..0x2F`).
fn emit_r5_irq_stubs(
    a: &mut TrampolineAsm,
    fn_com1_putc: usize,
    fn_poweroff: usize,
) -> Result<(usize, usize, usize), CallError> {
    let idt_stubs_off = emit_nos4_idt_stubs(a, fn_com1_putc, fn_poweroff)?;

    // Vector 0x20 (32): Hardware PIT IRQ0 handler — increments real 64-bit tick counter + EOI
    let irq0_off = a.pos();
    a.emit(&[0x50]); // push rax
    a.emit(&[0x48, 0xff, 0x04, 0x25]); // inc qword ptr [R5_STATE_VADDR + R5_ST_IRQ0_TICKS]
    a.emit_u32((R5_STATE_VADDR + R5_ST_IRQ0_TICKS as u64) as u32);
    a.emit(&[0xb0, 0x20, 0xe6, 0x20]); // mov al, 0x20; out 0x20, al (Master PIC EOI)
    a.emit(&[0x58, 0x48, 0xcf]); // pop rax; iretq

    // Vectors 0x21..0x2F (33..47): Spurious / unmasked PIC IRQ handler
    let irq_spurious_off = a.pos();
    a.emit(&[0x50, 0xb0, 0x20, 0xe6, 0xa0, 0xe6, 0x20, 0x58, 0x48, 0xcf]);

    Ok((idt_stubs_off, irq0_off, irq_spurious_off))
}

/// Emit 8259A PIC remap (`0x20`/`0x28`, unmask IRQ0 only) + 8254 PIT Channel 0 (~100 Hz).
fn emit_r5_pit_pic_init(a: &mut TrampolineAsm) -> usize {
    let fn_off = a.pos();
    for (port, val) in [
        (0x20u8, 0x11u8),
        (0xa0, 0x11),
        (0x21, 0x20),
        (0xa1, 0x28),
        (0x21, 0x04),
        (0xa1, 0x02),
        (0x21, 0x01),
        (0xa1, 0x01),
        (0x21, 0xfe), // unmask IRQ0 only
        (0xa1, 0xff), // mask all slave IRQs
        (0x43, 0x36), // PIT ch0 mode 3 lobyte/hibyte
        (0x40, 0x9c), // divisor 11932 (~100 Hz) lo
        (0x40, 0x2e), // divisor 11932 (~100 Hz) hi
    ] {
        a.emit(&[0xb0, val, 0xe6, port]);
    }
    a.emit(&[0xc3]);
    fn_off
}

/// Emit R5-HW boot RX self-verification via Lean-proved `os_blake3_auth_exec(op=3)` over 960 B
/// of `os_pure_kernel_step`. Fail-closed `BOOT_RX_TAMPER` poweroff on mismatch.
fn emit_r5_boot_verify(
    a: &mut TrampolineAsm,
    fn_print_cstr: usize,
    fn_poweroff: usize,
    strs: &R5HwStrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53]); // push rbx (16-byte stack aligned)

    // Copy 32 B mesh key -> R5_AUTH_CTX + 0x00
    a.emit(&[0xbe]);
    a.emit_u32((R5_CONFIG_VADDR + R5_CFG_MESH_KEY_OFF as u64) as u32);
    a.emit(&[0xbf]);
    a.emit_u32(R5_AUTH_CTX_VADDR as u32);
    a.emit(&[0x6a, 4, 0x59, 0xf3, 0x48, 0xa5]);

    // Copy 32 B expected boot RX digest -> R5_AUTH_CTX + 0x60
    a.emit(&[0xbe]);
    a.emit_u32((R5_CONFIG_VADDR + R5_CFG_BOOT_DIGEST_OFF as u64) as u32);
    a.emit(&[0xbf]);
    a.emit_u32((R5_AUTH_CTX_VADDR + 96) as u32);
    a.emit(&[0x6a, 4, 0x59, 0xf3, 0x48, 0xa5]);

    // Copy 960 B of `os_pure_kernel_step` -> R5_AUTH_PKT + 64
    a.emit(&[0xbe]);
    a.emit_u32(KERNEL_TEXT_VADDR as u32);
    a.emit(&[0xbf]);
    a.emit_u32((R5_AUTH_PKT_VADDR + 64) as u32);
    a.emit(&[0x6a, (NOS7_BOOT_RX_HASH_LEN / 8) as u8, 0x59, 0xf3, 0x48, 0xa5]);

    // Call Lean-proved `os_blake3_auth_exec(R5_AUTH_CTX, R5_AUTH_PKT, op=3, arg=960)`
    a.emit(&[0xbf]);
    a.emit_u32(R5_AUTH_CTX_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(R5_AUTH_PKT_VADDR as u32);
    a.emit(&[0x6a, 3, 0x5a, 0xb9]);
    a.emit_u32(NOS7_BOOT_RX_HASH_LEN as u32);
    a.emit_call_abs_vaddr(R5_BLAKE3_AUTH_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jz_ok = a.emit_jcc_rel8_placeholder(0x74);

    a.emit(&[0xbe]);
    a.emit_u32(strs.boot_tamper);
    a.emit_call_rel32_to(fn_print_cstr)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;

    a.patch_rel8_here(jz_ok)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.boot_ok);
    a.emit_call_rel32_to(fn_print_cstr)?;
    a.emit(&[0x5b, 0xc3]);
    Ok(fn_off)
}

/// Emit PCI bus 0 scanner + real PCIe NVMe Controller (BAR0 MMIO, Admin + I/O Queue setup)
/// and Bochs/QEMU standard VGA (`0x1234:0x1111`, BAR0 LFB mapping).
///
/// Requires `rbp = R5_STATE_VADDR`. Pushes `rbx, r12, r13` (16-byte stack aligned).
fn emit_r5_pci_init_nvme_and_vga(
    a: &mut TrampolineAsm,
    fn_pci_read32: usize,
    fn_pci_write32: usize,
    fn_map_mmio: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]); // push rbx, r12, r13

    // Initialize MMIO page-table pool bump pointer
    a.emit(&[0x48, 0xc7, 0x45, ST_MMIO_PT_NEXT as u8]);
    a.emit_u32(R5_MMIO_PT_POOL_VADDR as u32);

    // Scan PCI bus 0 slots 0..31 (`r12d = 0x8000_0000`, step `r12w += 0x0800`)
    a.emit(&[0x41, 0xbc]);
    a.emit_u32(0x8000_0000);
    let dev_loop = a.pos();

    a.emit(&[0xb0, 0x00]); // reg 0x00 (vendor/device)
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x83, 0xf8, 0xff]); // cmp eax, -1
    let je_next0 = a.emit_jcc_rel32_placeholder(0x84);

    // Check Bochs/QEMU standard VGA: 0x1111_1234
    a.emit(&[0x3d]);
    a.emit_u32(0x1111_1234);
    let jne_vga = a.emit_jcc_rel32_placeholder(0x85);

    // Enable PCI Memory Space (bit 1) on VGA
    a.emit(&[0xb0, 0x04]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x83, 0xc8, 0x02, 0x89, 0xc2, 0xb0, 0x04]); // or eax, 2; mov edx, eax; mov al, 4
    a.emit_call_rel32_to(fn_pci_write32)?;

    // Read VGA BAR0 (reg 0x10), mask low 4 bits, map 2 MiB UC RW+NX
    a.emit(&[0xb0, 0x10]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x83, 0xe0, 0xf0]); // and eax, ~0x0f (zero-extends to rax)
    a.emit(&[0x48, 0x89, 0x45, R5_ST_GPU_FB_BAR0 as u8]);
    a.emit(&[0x48, 0x89, 0xc7]); // mov rdi, rax
    a.emit_call_rel32_to(fn_map_mmio)?;
    a.emit(&[0x48, 0xc7, 0x45, R5_ST_GPU_READY as u8]);
    a.emit_u32(1);
    let jmp_after_vga = a.emit_jmp_rel32_placeholder();

    // Check NVMe class code: reg 0x08 >> 8 == 0x010802 (Mass Storage / NVM / NVMe)
    a.patch_call_rel32_here(jne_vga)?;
    a.emit(&[0xb0, 0x08]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0xc1, 0xe8, 8, 0x3d]); // shr eax, 8; cmp eax, 0x010802
    a.emit_u32(0x0001_0802);
    let jne_nvme = a.emit_jcc_rel32_placeholder(0x85);

    // Enable PCI Memory Space + Bus Master (0x06) on NVMe
    a.emit(&[0xb0, 0x04]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x83, 0xc8, 0x06, 0x89, 0xc2, 0xb0, 0x04]);
    a.emit_call_rel32_to(fn_pci_write32)?;

    // Read 64-bit BAR0 (reg 0x10 + 0x14) into rbx
    a.emit(&[0xb0, 0x10]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x25]); // and eax, 0xffff_f000
    a.emit_u32(0xffff_f000);
    a.emit(&[0x48, 0x89, 0xc3]); // mov rbx, rax
    a.emit(&[0xb0, 0x14]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x48, 0xc1, 0xe0, 32, 0x48, 0x09, 0xc3]); // shl rax, 32; or rbx, rax
    a.emit(&[0x48, 0x89, 0x5d, R5_ST_NVME_BAR0 as u8]);
    a.emit(&[0x48, 0x89, 0xdf]); // mov rdi, rbx
    a.emit_call_rel32_to(fn_map_mmio)?;

    // Read CAP (+0x00), compute doorbell stride = 4 << ((CAP >> 32) & 0xF)
    a.emit(&[0x48, 0x8b, 0x03, 0x48, 0xc1, 0xe8, 32, 0x83, 0xe0, 0x0f]);
    a.emit(&[0x88, 0xc1, 0xb8]); // mov cl, al; mov eax, 4
    a.emit_u32(4);
    a.emit(&[0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, R5_ST_NVME_DB_STRIDE as u8]);

    // Disable NVMe controller: CC (+0x14) = 0, wait CSTS (+0x1C).RDY == 0
    a.emit(&[0xc7, 0x43, 0x14]);
    a.emit_u32(0);
    let wait_rdy0 = a.pos();
    a.emit(&[0xf7, 0x43, 0x1c]);
    a.emit_u32(1);
    a.emit_jcc_rel8_to(0x75, wait_rdy0)?;

    // Configure AQA (+0x24) = 0x000F_000F (16 entries), ASQ (+0x28), ACQ (+0x30)
    a.emit(&[0xc7, 0x43, 0x24]);
    a.emit_u32(0x000f_000f);
    a.emit(&[0xb8]);
    a.emit_u32(R5_NVME_ASQ_VADDR as u32);
    a.emit(&[0x48, 0x89, 0x43, 0x28]);
    a.emit(&[0xb8]);
    a.emit_u32(R5_NVME_ACQ_VADDR as u32);
    a.emit(&[0x48, 0x89, 0x43, 0x30]);

    // Enable NVMe controller: CC (+0x14) = 0x0046_0001 (IOCQES=4, IOSQES=6, EN=1), wait CSTS.RDY == 1
    a.emit(&[0xc7, 0x43, 0x14]);
    a.emit_u32(0x0046_0001);
    let wait_rdy1 = a.pos();
    a.emit(&[0xf7, 0x43, 0x1c]);
    a.emit_u32(1);
    a.emit_jcc_rel8_to(0x74, wait_rdy1)?;

    // Admin Cmd 1: Create I/O CQ (qid=1, qsize=15, PC=1, PRP1=R5_NVME_IOCQ_VADDR)
    a.emit(&[0xbf]);
    a.emit_u32(R5_NVME_ASQ_VADDR as u32);
    a.emit(&[0xc7, 0x07]); // [rdi+0] = (1<<16) | 0x05
    a.emit_u32(0x0001_0005);
    a.emit(&[0xb8]);
    a.emit_u32(R5_NVME_IOCQ_VADDR as u32);
    a.emit(&[0x48, 0x89, 0x47, 24]); // [rdi+24] = PRP1
    a.emit(&[0xc7, 0x47, 40]); // [rdi+40] = (15<<16) | 1
    a.emit_u32(0x000f_0001);
    a.emit(&[0xc7, 0x47, 44]); // [rdi+44] = 1 (PC=1)
    a.emit_u32(1);
    // Ring Admin SQ0 tail DB = 1
    a.emit(&[0xc7, 0x83]);
    a.emit_u32(0x1000);
    a.emit_u32(1);
    // Poll Admin CQ0[0].status (+14) phase bit == 1
    a.emit(&[0xbe]);
    a.emit_u32((R5_NVME_ACQ_VADDR + 14) as u32);
    let wait_acq0 = a.pos();
    a.emit(&[0xf6, 0x06, 0x01]); // test byte ptr [rsi], 1
    a.emit_jcc_rel8_to(0x74, wait_acq0)?;
    // Ring Admin CQ0 head DB = 1
    a.emit(&[0x48, 0x8b, 0x4d, R5_ST_NVME_DB_STRIDE as u8]);
    a.emit(&[0xc7, 0x84, 0x0b]);
    a.emit_u32(0x1000);
    a.emit_u32(1);

    // Admin Cmd 2: Create I/O SQ (qid=1, qsize=15, cqid=1, PC=1, PRP1=R5_NVME_IOSQ_VADDR)
    a.emit(&[0xbf]);
    a.emit_u32((R5_NVME_ASQ_VADDR + 64) as u32);
    a.emit(&[0xc7, 0x07]); // [rdi+0] = (2<<16) | 0x01
    a.emit_u32(0x0002_0001);
    a.emit(&[0xb8]);
    a.emit_u32(R5_NVME_IOSQ_VADDR as u32);
    a.emit(&[0x48, 0x89, 0x47, 24]);
    a.emit(&[0xc7, 0x47, 40]); // (15<<16) | 1
    a.emit_u32(0x000f_0001);
    a.emit(&[0xc7, 0x47, 44]); // (1<<16) | 1 (CQID=1, PC=1)
    a.emit_u32(0x0001_0001);
    // Ring Admin SQ0 tail DB = 2
    a.emit(&[0xc7, 0x83]);
    a.emit_u32(0x1000);
    a.emit_u32(2);
    // Poll Admin CQ0[1].status (+30) phase bit == 1
    a.emit(&[0xbe]);
    a.emit_u32((R5_NVME_ACQ_VADDR + 30) as u32);
    let wait_acq1 = a.pos();
    a.emit(&[0xf6, 0x06, 0x01]);
    a.emit_jcc_rel8_to(0x74, wait_acq1)?;
    // Ring Admin CQ0 head DB = 2
    a.emit(&[0x48, 0x8b, 0x4d, R5_ST_NVME_DB_STRIDE as u8]);
    a.emit(&[0xc7, 0x84, 0x0b]);
    a.emit_u32(0x1000);
    a.emit_u32(2);

    // Initialize `os_nvme_queue_exec` state header: qsize=16, cq_phase=1, max_lba=2048
    a.emit(&[0xbf]);
    a.emit_u32(R5_NVME_STATE_VADDR as u32);
    a.emit(&[0x48, 0xc7, 0x07]); // [rdi+0] = 16
    a.emit_u32(16);
    a.emit(&[0x48, 0xc7, 0x47, 24]); // [rdi+24] = 1 (initial CQ phase = 1)
    a.emit_u32(1);
    a.emit(&[0x48, 0xc7, 0x47, 32]); // [rdi+32] = 2048 (max_lba)
    a.emit_u32(2048);

    a.emit(&[0x48, 0xc7, 0x45, R5_ST_NVME_READY as u8]);
    a.emit_u32(1);

    a.patch_call_rel32_here(je_next0)?;
    a.patch_call_rel32_here(jmp_after_vga)?;
    a.patch_call_rel32_here(jne_nvme)?;
    a.emit(&[0x66, 0x41, 0x81, 0xc4]); // add r12w, 0x0800
    a.emit_u16(0x0800);
    a.emit_jcc_rel32_to(0x85, dev_loop)?;

    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]); // pop r13, r12, rbx; ret
    Ok(fn_off)
}

/// Emit DMA-guarded NVMe I/O executor backed by Lean-proved `os_nvme_queue_exec`:
/// `nvme_exec_io(rdi = opcode, rsi = slba, rdx = nlb, rcx = prp1_gpa) -> rax` (`0` = ok, `-99` = DMA OOB).
/// Pushes `rbx, r12, r13` (16-byte stack aligned).
fn emit_r5_nvme_exec_io(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]); // push rbx, r12, r13

    // Check NVMe ready
    a.emit(&[0x48, 0x83, 0x7d, R5_ST_NVME_READY as u8, 1]);
    let je_ready = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x48, 0xc7, 0xc0]); // mov rax, -98
    a.emit_i32(-98);
    let jmp_done0 = a.emit_jmp_rel32_placeholder();
    a.patch_rel8_here(je_ready)?;

    // DMA Ownership Guard (fail-closed BEFORE calling `os_nvme_queue_exec` or ringing doorbell!):
    // Requires:
    //   - R5_DMA_WIN_START <= prp1_gpa (rcx) < R5_DMA_WIN_END
    //   - (prp1_gpa & 0xFFF) == 0 (4 KiB page aligned)
    //   - 1 <= nlb (rdx) <= 16 (at most 16 * 512 B = 8 KiB DMA window, preventing shift overflow)
    //   - prp1_gpa + nlb * 512 <= R5_DMA_WIN_END (strict NVMe 512 B sector extent check)
    a.emit(&[0x48, 0x81, 0xf9]); // cmp rcx, R5_DMA_WIN_START
    a.emit_u32(R5_DMA_WIN_START as u32);
    let jb_dma = a.emit_jcc_rel8_placeholder(0x72);
    a.emit(&[0x48, 0x81, 0xf9]); // cmp rcx, R5_DMA_WIN_END
    a.emit_u32(R5_DMA_WIN_END as u32);
    let jae_dma = a.emit_jcc_rel8_placeholder(0x73);
    a.emit(&[0x48, 0xf7, 0xc1]); // test rcx, 0xfff
    a.emit_u32(0xfff);
    let jnz_dma_align = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x48, 0x85, 0xd2]); // test rdx, rdx
    let jz_nlb_zero = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x48, 0x83, 0xfa, 16]); // cmp rdx, 16
    let ja_nlb_max = a.emit_jcc_rel8_placeholder(0x77);
    a.emit(&[0x48, 0x89, 0xd0]); // mov rax, rdx
    a.emit(&[0x48, 0xc1, 0xe0, 9]); // shl rax, 9 (nlb * 512 B NVMe sector size)
    a.emit(&[0x48, 0x01, 0xc8]); // add rax, rcx (prp1_gpa + nlb * 512)
    a.emit(&[0x48, 0x3d]); // cmp rax, R5_DMA_WIN_END
    a.emit_u32(R5_DMA_WIN_END as u32);
    let jbe_dma_ok = a.emit_jcc_rel8_placeholder(0x76);

    a.patch_rel8_here(jb_dma)?;
    a.patch_rel8_here(jae_dma)?;
    a.patch_rel8_here(jnz_dma_align)?;
    a.patch_rel8_here(jz_nlb_zero)?;
    a.patch_rel8_here(ja_nlb_max)?;
    a.emit(&[0x48, 0xc7, 0xc0]); // mov rax, -99 (ERR_DMA_OOB)
    a.emit_i32(-99);
    let jmp_done1 = a.emit_jmp_rel32_placeholder();

    a.patch_rel8_here(jbe_dma_ok)?;

    // Fill `R5_NVME_IO_VADDR` (r12 = R5_NVME_IO_VADDR)
    a.emit(&[0x41, 0xbc]); // mov r12d, R5_NVME_IO_VADDR
    a.emit_u32(R5_NVME_IO_VADDR as u32);
    a.emit(&[0x49, 0x89, 0x3c, 0x24]); // [r12+0] = rdi (opcode)
    a.emit(&[0x49, 0xc7, 0x44, 0x24, 8]); // [r12+8] = 1 (nsid)
    a.emit_u32(1);
    a.emit(&[0x49, 0x89, 0x74, 0x24, 16]); // [r12+16] = rsi (slba)
    a.emit(&[0x49, 0x89, 0x54, 0x24, 24]); // [r12+24] = rdx (nlb)
    a.emit(&[0x49, 0x89, 0x4c, 0x24, 32]); // [r12+32] = rcx (prp1_gpa)

    // Save old sq_tail in r13
    a.emit(&[0x4c, 0x8b, 0x2c, 0x25]); // mov r13, [R5_NVME_STATE_VADDR + 8]
    a.emit_u32((R5_NVME_STATE_VADDR + 8) as u32);

    // Call Lean-proved `os_nvme_queue_exec(R5_NVME_STATE, R5_NVME_IO, op=1 SUBMIT, arg=0)`
    a.emit(&[0xbf]);
    a.emit_u32(R5_NVME_STATE_VADDR as u32);
    a.emit(&[0x4c, 0x89, 0xe6]); // mov rsi, r12
    a.emit(&[0x6a, 1, 0x5a, 0x31, 0xc9]); // rdx=1, rcx=0
    a.emit_call_abs_vaddr(R5_NVME_QUEUE_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jnz_err = a.emit_jcc_rel32_placeholder(0x85);

    // Copy 64 B SQE from R5_NVME_STATE+64+(old_tail&15)*64 -> R5_NVME_IOSQ+(old_tail&15)*64
    a.emit(&[0x41, 0x83, 0xe5, 15, 0x41, 0xc1, 0xe5, 6]); // and r13d, 15; shl r13d, 6
    a.emit(&[0x49, 0x8d, 0xb5]); // lea rsi, [r13 + R5_NVME_STATE + 64]
    a.emit_u32((R5_NVME_STATE_VADDR + 64) as u32);
    a.emit(&[0x49, 0x8d, 0xbd]); // lea rdi, [r13 + R5_NVME_IOSQ]
    a.emit_u32(R5_NVME_IOSQ_VADDR as u32);
    a.emit(&[0x6a, 8, 0x59, 0xf3, 0x48, 0xa5]); // rep movsq (64 B)

    // Ring I/O SQ1 tail doorbell: [bar0 + 0x1000 + 2*db_stride] = new_sq_tail ([r12+48])
    a.emit(&[0x48, 0x8b, 0x5d, R5_ST_NVME_BAR0 as u8]);
    a.emit(&[0x48, 0x8b, 0x4d, R5_ST_NVME_DB_STRIDE as u8]);
    a.emit(&[0x48, 0xd1, 0xe1]); // shl rcx, 1
    a.emit(&[0x41, 0x8b, 0x44, 0x24, 48]); // mov eax, [r12+48]
    a.emit(&[0x89, 0x84, 0x0b]); // mov [rbx + rcx + 0x1000], eax
    a.emit_u32(0x1000);

    // Poll I/O CQ1 via Lean-proved `os_nvme_queue_exec(op=2 POLL)` with bounded deadline
    // (10_000_000 iterations; returns -100 ERR_NVME_TIMEOUT instead of spinning infinitely).
    a.emit(&[0xbb]); // mov ebx, 10_000_000
    a.emit_u32(10_000_000);
    let poll_lp = a.pos();
    a.emit(&[0x4c, 0x8b, 0x2c, 0x25]); // mov r13, [R5_NVME_STATE + 16] (cq_head)
    a.emit_u32((R5_NVME_STATE_VADDR + 16) as u32);
    a.emit(&[0x41, 0x83, 0xe5, 15, 0x41, 0xc1, 0xe5, 4]); // and r13d, 15; shl r13d, 4
    a.emit(&[0x49, 0x8d, 0xb5]); // lea rsi, [r13 + R5_NVME_IOCQ]
    a.emit_u32(R5_NVME_IOCQ_VADDR as u32);
    a.emit(&[0x49, 0x8d, 0xbd]); // lea rdi, [r13 + R5_NVME_STATE + 1088]
    a.emit_u32((R5_NVME_STATE_VADDR + 1088) as u32);
    a.emit(&[0x48, 0xa5, 0x48, 0xa5]); // movsq; movsq (16 B CQE)

    a.emit(&[0xbf]);
    a.emit_u32(R5_NVME_STATE_VADDR as u32);
    a.emit(&[0x4c, 0x89, 0xe6]); // mov rsi, r12
    a.emit(&[0x6a, 2, 0x5a, 0x31, 0xc9]); // rdx=2 (POLL), rcx=0
    a.emit_call_abs_vaddr(R5_NVME_QUEUE_VADDR)?;
    a.emit(&[0x48, 0x83, 0xf8, 1]); // cmp rax, 1 (NVME_NO_CQE)
    let jne_cqe = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xf3, 0x90]); // pause
    a.emit(&[0xff, 0xcb]); // dec ebx
    let jz_timeout = a.emit_jcc_rel8_placeholder(0x74);
    a.emit_jmp_rel32_to(poll_lp)?;

    a.patch_rel8_here(jz_timeout)?;
    a.emit(&[0x48, 0xc7, 0xc0]); // mov rax, -100 (ERR_NVME_TIMEOUT)
    a.emit_i32(-100);
    let jmp_timeout_done = a.emit_jmp_rel32_placeholder();

    a.patch_rel8_here(jne_cqe)?;
    // Preserve kernel return code in r13. Both 0 (OK) and -96 (ERR_NVME_IO_ERROR)
    // consumed a phase-valid CQE and wrote new_cq_head to [r12+40], so the controller
    // CQ1 head doorbell MUST be rung in both cases to keep software/device CQ heads synced.
    a.emit(&[0x49, 0x89, 0xc5]); // mov r13, rax
    a.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
    let jz_ring_cq = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x48, 0x83, 0xf8, 0xa0]); // cmp rax, -96 (ERR_NVME_IO_ERROR)
    let jne_cqe_err = a.emit_jcc_rel8_placeholder(0x75);

    a.patch_rel8_here(jz_ring_cq)?;
    // Ring I/O CQ1 head doorbell: [bar0 + 0x1000 + 3*db_stride] = new_cq_head ([r12+40])
    a.emit(&[0x48, 0x8b, 0x5d, R5_ST_NVME_BAR0 as u8]);
    a.emit(&[0x48, 0x8b, 0x4d, R5_ST_NVME_DB_STRIDE as u8]);
    a.emit(&[0x48, 0x8d, 0x0c, 0x49]); // lea rcx, [rcx + rcx*2]
    a.emit(&[0x41, 0x8b, 0x44, 0x24, 40]); // mov eax, [r12+40]
    a.emit(&[0x89, 0x84, 0x0b]); // mov [rbx + rcx + 0x1000], eax
    a.emit_u32(0x1000);
    a.emit(&[0x4c, 0x89, 0xe8]); // mov rax, r13 (preserve 0 or -96)

    a.patch_rel8_here(jne_cqe_err)?;
    a.patch_call_rel32_here(jnz_err)?;
    a.patch_call_rel32_here(jmp_done0)?;
    a.patch_call_rel32_here(jmp_done1)?;
    a.patch_call_rel32_here(jmp_timeout_done)?;
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]); // pop r13, r12, rbx; ret
    Ok(fn_off)
}

/// Emit A/B NVMe slot scanner: reads LBA 0 -> DMA_BUF0 and LBA 1 -> DMA_BUF1, validates magic + checksum,
/// returns `rax = best_gen`, `rdx = best_payload`, `rcx = valid_slots_count`.
/// Pushes `rbx, r12, r13, r14, r15` (5 regs -> 16-byte stack aligned).
fn emit_r5_nvme_scan_ab(
    a: &mut TrampolineAsm,
    fn_nvme_exec_io: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57]); // push rbx, r12, r13, r14, r15

    // Read LBA 0 -> DMA_BUF0
    a.emit(&[0x6a, 2, 0x5f, 0x31, 0xf6, 0x6a, 1, 0x5a, 0xb9]); // rdi=2(READ), rsi=0, rdx=1, rcx=DMA_BUF0
    a.emit_u32(R5_NVME_DMA_BUF0_VADDR as u32);
    a.emit_call_rel32_to(fn_nvme_exec_io)?;

    // Read LBA 1 -> DMA_BUF1
    a.emit(&[0x6a, 2, 0x5f, 0x6a, 1, 0x5e, 0x6a, 1, 0x5a, 0xb9]); // rdi=2(READ), rsi=1, rdx=1, rcx=DMA_BUF1
    a.emit_u32(R5_NVME_DMA_BUF1_VADDR as u32);
    a.emit_call_rel32_to(fn_nvme_exec_io)?;

    // Validate both slots: r12 = best_gen (0), r13 = best_payload (0), r14 = valid_slots (0)
    a.emit(&[0x45, 0x31, 0xe4, 0x45, 0x31, 0xed, 0x45, 0x31, 0xf6]);
    a.emit(&[0xbb]); // mov ebx, R5_NVME_DMA_BUF0_VADDR
    a.emit_u32(R5_NVME_DMA_BUF0_VADDR as u32);
    a.emit(&[0x41, 0xbf]); // mov r15d, 2 (loop 2 slots)
    a.emit_u32(2);

    let slot_lp = a.pos();
    a.emit(&[0x48, 0x8b, 0x03]); // mov rax, [rbx+0] (magic)
    a.emit(&[0x48, 0xba]); // mov rdx, R5_NVME_REC_MAGIC
    a.emit_u64(R5_NVME_REC_MAGIC);
    a.emit(&[0x48, 0x39, 0xd0]); // cmp rax, rdx
    let jne_bad0 = a.emit_jcc_rel8_placeholder(0x75);

    a.emit(&[0x48, 0x8b, 0x4b, 8]); // rcx = gen ([rbx+8])
    a.emit(&[0x48, 0x8b, 0x73, 16]); // rsi = payload ([rbx+16])
    a.emit(&[0x48, 0x31, 0xc8, 0x48, 0x31, 0xf0]); // rax = magic ^ gen ^ payload
    a.emit(&[0x48, 0xba]); // mov rdx, R5_NVME_REC_SEAL
    a.emit_u64(R5_NVME_REC_SEAL);
    a.emit(&[0x48, 0x31, 0xd0]); // rax ^= SEAL
    a.emit(&[0x48, 0x3b, 0x43, 24]); // cmp rax, [rbx+24] (checksum)
    let jne_bad1 = a.emit_jcc_rel8_placeholder(0x75);

    // Valid slot!
    a.emit(&[0x49, 0xff, 0xc6]); // inc r14
    a.emit(&[0x4c, 0x39, 0xe1]); // cmp rcx, r12 (gen > best_gen?)
    let jbe_keep = a.emit_jcc_rel8_placeholder(0x76);
    a.emit(&[0x49, 0x89, 0xcc, 0x49, 0x89, 0xf5]); // mov r12, rcx; mov r13, rsi

    a.patch_rel8_here(jne_bad0)?;
    a.patch_rel8_here(jne_bad1)?;
    a.patch_rel8_here(jbe_keep)?;
    a.emit(&[0x48, 0x81, 0xc3]); // add rbx, 4096 (next DMA_BUF)
    a.emit_u32(PAGE_SIZE as u32);
    a.emit(&[0x41, 0xff, 0xcf]); // dec r15d
    a.emit_jcc_rel8_to(0x75, slot_lp)?;

    a.emit(&[0x4c, 0x89, 0x65, R5_ST_NVME_CUR_GEN as u8]); // [rbp+CUR_GEN] = r12
    a.emit(&[0x4c, 0x89, 0xe0, 0x4c, 0x89, 0xea, 0x4c, 0x89, 0xf1]); // rax=r12, rdx=r13, rcx=r14
    a.emit(&[0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Emit `nvme_write`, `nvme_read`, `nvme_partial`, and `dma_neg` serial command handlers.
/// Returns `(fn_nvme_write, fn_nvme_read, fn_nvme_partial, fn_dma_neg)`.
fn emit_r5_nvme_commands(
    a: &mut TrampolineAsm,
    fn_nvme_exec_io: usize,
    fn_nvme_scan_ab: usize,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    fn_drain_tx: usize,
    strs: &R5HwStrAddrs,
) -> Result<(usize, usize, usize, usize), CallError> {
    // 1. `nvme_write`
    let fn_nvme_write = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]); // push rbx, r12, r13
    a.emit_call_rel32_to(fn_nvme_scan_ab)?;
    a.emit(&[0x48, 0xff, 0xc0, 0x49, 0x89, 0xc4]); // inc rax; mov r12, rax (next_gen)
    a.emit(&[0x48, 0xbb]); // mov rbx, R5_NVME_PAYLOAD_BASE
    a.emit_u64(R5_NVME_PAYLOAD_BASE);
    a.emit(&[0x4c, 0x01, 0xe3]); // add rbx, r12 (payload = base + next_gen)
    a.emit(&[0x4d, 0x89, 0xe5, 0x49, 0x83, 0xe5, 1]); // r13 = next_gen & 1 (lba slot)

    // Populate DMA_BUF0 record
    a.emit(&[0xbf]);
    a.emit_u32(R5_NVME_DMA_BUF0_VADDR as u32);
    a.emit(&[0x48, 0xb8]);
    a.emit_u64(R5_NVME_REC_MAGIC);
    a.emit(&[0x48, 0x89, 0x07]); // [rdi+0] = magic
    a.emit(&[0x4c, 0x89, 0x67, 8]); // [rdi+8] = next_gen
    a.emit(&[0x48, 0x89, 0x5f, 16]); // [rdi+16] = payload
    a.emit(&[0x4c, 0x31, 0xe0, 0x48, 0x31, 0xd8]); // rax = magic ^ next_gen ^ payload
    a.emit(&[0x48, 0xba]);
    a.emit_u64(R5_NVME_REC_SEAL);
    a.emit(&[0x48, 0x31, 0xd0, 0x48, 0x89, 0x47, 24]); // [rdi+24] = checksum

    // Execute NVMe WRITE(1, slba=r13, nlb=1, prp1=DMA_BUF0)
    a.emit(&[0x6a, 1, 0x5f, 0x4c, 0x89, 0xee, 0x6a, 1, 0x5a, 0xb9]);
    a.emit_u32(R5_NVME_DMA_BUF0_VADDR as u32);
    a.emit_call_rel32_to(fn_nvme_exec_io)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jz_wr_ok = a.emit_jcc_rel8_placeholder(0x74);

    // Error format: NVME_ERR rc=<neg>\nnoble>
    a.emit(&[0x48, 0xf7, 0xd8, 0x49, 0x89, 0xc4]); // neg rax; r12 = abs(rc)
    a.emit(&[0xbf]);
    a.emit_u32((R5_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.nvme_err);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x4c, 0x89, 0xe0]);
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.s_prompt);
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_wr_fin = a.emit_jmp_rel32_placeholder();

    a.patch_rel8_here(jz_wr_ok)?;
    a.emit(&[0x4c, 0x89, 0x65, R5_ST_NVME_CUR_GEN as u8]);
    a.emit(&[0xbf]);
    a.emit_u32((R5_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.nvme_write_ok);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x4c, 0x89, 0xe8]); // lba
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.s_gen);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x4c, 0x89, 0xe0]); // gen
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.s_payload);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x48, 0x89, 0xd8]); // payload
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.s_prompt);
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_call_rel32_here(jmp_wr_fin)?;
    a.emit(&[0x48, 0x81, 0xef]); // sub rdi, R5_IO_BUF_VADDR + 8
    a.emit_u32((R5_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0x48, 0x89, 0x3c, 0x25]); // mov [R5_IO_BUF_VADDR], rdi
    a.emit_u32(R5_IO_BUF_VADDR as u32);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);

    // 2. `nvme_read`
    let fn_nvme_read = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]); // push rbx, r12, r13
    a.emit_call_rel32_to(fn_nvme_scan_ab)?;
    a.emit(&[0x49, 0x89, 0xc4, 0x48, 0x89, 0xd3, 0x49, 0x89, 0xcd]); // r12=gen, rbx=payload, r13=valid_slots
    a.emit(&[0xbf]);
    a.emit_u32((R5_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0x4d, 0x85, 0xe4]); // test r12, r12
    let jnz_has = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0xbe]);
    a.emit_u32(strs.nvme_read_empty);
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_rd_fin = a.emit_jmp_rel32_placeholder();

    a.patch_rel8_here(jnz_has)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.nvme_read_ok);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x4c, 0x89, 0xe0]);
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.s_payload);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x48, 0x89, 0xd8]);
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.s_valid);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x4c, 0x89, 0xe8]);
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.s_prompt);
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_call_rel32_here(jmp_rd_fin)?;
    a.emit(&[0x48, 0x81, 0xef]);
    a.emit_u32((R5_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0x48, 0x89, 0x3c, 0x25]);
    a.emit_u32(R5_IO_BUF_VADDR as u32);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);

    // 3. `nvme_partial` (torn mid-write into inactive slot, then stalls for SIGKILL crash test!)
    let fn_nvme_partial = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]); // push rbx, r12, r13
    a.emit_call_rel32_to(fn_nvme_scan_ab)?;
    a.emit(&[0x48, 0xff, 0xc0, 0x49, 0x89, 0xc4]); // r12 = next_gen
    a.emit(&[0x4d, 0x89, 0xe5, 0x49, 0x83, 0xe5, 1]); // r13 = next_gen & 1 (inactive slot)
    a.emit(&[0xbf]);
    a.emit_u32(R5_NVME_DMA_BUF0_VADDR as u32);
    a.emit(&[0x48, 0xb8]);
    a.emit_u64(R5_NVME_REC_MAGIC);
    a.emit(&[0x48, 0x89, 0x07]); // magic
    a.emit(&[0x4c, 0x89, 0x67, 8]); // gen = next_gen
    a.emit(&[0x48, 0xc7, 0x47, 16]); // payload = 0xBAD0_0000 (torn)
    a.emit_u32(0x0bad_0000);
    a.emit(&[0x48, 0xc7, 0x47, 24]); // checksum = 0x0BAD_C504 (corrupted uncommitted seal!)
    a.emit_u32(0x0bad_c504);

    a.emit(&[0x6a, 1, 0x5f, 0x4c, 0x89, 0xee, 0x6a, 1, 0x5a, 0xb9]);
    a.emit_u32(R5_NVME_DMA_BUF0_VADDR as u32);
    a.emit_call_rel32_to(fn_nvme_exec_io)?;

    a.emit(&[0xbf]);
    a.emit_u32((R5_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.nvme_partial_pfx);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x4c, 0x89, 0xe8]);
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.s_gen);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x4c, 0x89, 0xe0]);
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.s_nl);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x48, 0x81, 0xef]);
    a.emit_u32((R5_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0x48, 0x89, 0x3c, 0x25]);
    a.emit_u32(R5_IO_BUF_VADDR as u32);
    a.emit_call_rel32_to(fn_drain_tx)?;
    // Spin waiting for simulated power-loss SIGKILL
    let stall_lp = a.pos();
    a.emit(&[0xf3, 0x90]);
    a.emit_jcc_rel8_to(0xeb, stall_lp)?;

    // 4. `dma_neg` (negative control: attempt DMA into RX kernel 0x0020_1000 -> rejected -99, submitted unchanged)
    let fn_dma_neg = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]); // push rbx, r12, r13
    a.emit(&[0x4c, 0x8b, 0x24, 0x25]); // mov r12, [R5_NVME_STATE + 40] (submitted before)
    a.emit_u32((R5_NVME_STATE_VADDR + 40) as u32);

    a.emit(&[0x6a, 2, 0x5f, 0x31, 0xf6, 0x6a, 1, 0x5a, 0xb9]); // READ, slba=0, nlb=1, prp1=KERNEL_TEXT_VADDR!
    a.emit_u32(KERNEL_TEXT_VADDR as u32);
    a.emit_call_rel32_to(fn_nvme_exec_io)?;
    a.emit(&[0x48, 0x89, 0xc3]); // rbx = rc (must be -99)
    a.emit(&[0x4c, 0x8b, 0x2c, 0x25]); // mov r13, [R5_NVME_STATE + 40] (submitted after)
    a.emit_u32((R5_NVME_STATE_VADDR + 40) as u32);

    a.emit(&[0xbf]);
    a.emit_u32((R5_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0x48, 0x83, 0xfb, (-99i8) as u8]); // cmp rbx, -99
    let je_neg_ok = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xbe]);
    a.emit_u32(strs.nvme_err);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.s_prompt);
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_neg_fin = a.emit_jmp_rel32_placeholder();

    a.patch_rel8_here(je_neg_ok)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.dma_neg_pfx);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x4c, 0x89, 0xe0]); // sub_before
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.s_after);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x4c, 0x89, 0xe8]); // sub_after
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.s_prompt);
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_call_rel32_here(jmp_neg_fin)?;
    a.emit(&[0x48, 0x81, 0xef]);
    a.emit_u32((R5_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0x48, 0x89, 0x3c, 0x25]);
    a.emit_u32(R5_IO_BUF_VADDR as u32);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);

    Ok((fn_nvme_write, fn_nvme_read, fn_nvme_partial, fn_dma_neg))
}

/// Emit `gpu_draw` handler: configures Bochs VBE 640x480x32bpp LFB via `0x01CE`/`0x01CF`,
/// invokes Lean-proved `os_gpu_compositor_exec` for 4 RGBA32 surfaces into the 16x16 staging tile,
/// and blits upscaled 40x30 cells into the real BAR0 linear framebuffer.
fn emit_r5_gpu_draw(
    a: &mut TrampolineAsm,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &R5HwStrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54, 0x41, 0x55]); // push rbx, r12, r13

    a.emit(&[0x48, 0x83, 0x7d, R5_ST_GPU_READY as u8, 1]);
    let je_vga_ok = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0xbf]);
    a.emit_u32((R5_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.gpu_err);
    a.emit_call_rel32_to(fn_append_cstr)?;
    let jmp_gpu_fin = a.emit_jmp_rel32_placeholder();

    a.patch_rel8_here(je_vga_ok)?;

    // Configure Bochs VBE dispi registers (0x01CE index, 0x01CF data): 640x480x32bpp LFB
    for (idx, val) in [
        (4u16, 0x0000u16), // VBE_DISPI_INDEX_ENABLE = 0
        (1, 640),          // XRES = 640
        (2, 480),          // YRES = 480
        (3, 32),           // BPP = 32
        (4, 0x0041),       // ENABLE | LFB_ENABLED
    ] {
        a.emit_outw_imm(0x01ce, idx);
        a.emit_outw_imm(0x01cf, val);
    }

    // Zero R5_GPU_DISP_VADDR (4096 B = 512 qwords)
    a.emit(&[0xbf]);
    a.emit_u32(R5_GPU_DISP_VADDR as u32);
    a.emit(&[0xb9]);
    a.emit_u32(512);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab]);

    // Loop over 4 surfaces in R5_CONFIG_VADDR + R5_CFG_SURFACES_OFF
    a.emit(&[0xbb]); // rbx = surfaces ptr
    a.emit_u32((R5_CONFIG_VADDR + R5_CFG_SURFACES_OFF as u64) as u32);
    a.emit(&[0x45, 0x31, 0xe4, 0x45, 0x31, 0xed]); // r12 = 0 (idx), r13 = 0 (total pixels)

    let surf_lp = a.pos();
    // Copy 8 qwords (64 B) from [rbx] -> R5_GPU_IO_VADDR
    a.emit(&[0x48, 0x89, 0xde, 0xbf]);
    a.emit_u32(R5_GPU_IO_VADDR as u32);
    a.emit(&[0x6a, 8, 0x59, 0xf3, 0x48, 0xa5, 0x48, 0x89, 0xf3]); // rep movsq; rbx = rsi

    // op=1: CREATE_SURFACE
    a.emit(&[0xbf]);
    a.emit_u32(R5_GPU_DISP_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(R5_GPU_IO_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(R5_GPU_COMPOSITOR_VADDR)?;

    // op=2: UPDATE_AND_COMPOSITE (io[0] = surface_id already set; io[8] = io[48] rgba_color; arg = owner_sip = 1)
    a.emit(&[0xbe]);
    a.emit_u32(R5_GPU_IO_VADDR as u32);
    a.emit(&[0x48, 0x8b, 0x46, 48, 0x48, 0x89, 0x46, 8]); // mov rax, [rsi+48]; mov [rsi+8], rax
    a.emit(&[0xbf]);
    a.emit_u32(R5_GPU_DISP_VADDR as u32);
    a.emit(&[0x6a, 2, 0x5a, 0x6a, 1, 0x59]); // rdx=2, rcx=1
    a.emit_call_abs_vaddr(R5_GPU_COMPOSITOR_VADDR)?;
    a.emit(&[0x49, 0x01, 0xc5]); // add r13, rax (accumulate composited pixels)

    a.emit(&[0x41, 0xff, 0xc4, 0x41, 0x83, 0xfc, 4]); // inc r12d; cmp r12d, 4
    a.emit_jcc_rel8_to(0x72, surf_lp)?;

    // Blit 16x16 verified staging tile (R5_GPU_DISP_VADDR + 1088) -> 640x480x32bpp LFB (40x30 upscale)
    a.emit(&[0x48, 0x8b, 0x7d, R5_ST_GPU_FB_BAR0 as u8]); // rdi = fb_phys
    a.emit(&[0x45, 0x31, 0xc0]); // r8d = 0 (ty = 0..16)
    let ty_lp = a.pos();
    a.emit(&[0x41, 0xb9]); // mov r9d, 30 (ry = 30..0)
    a.emit_u32(30);
    let ry_lp = a.pos();
    a.emit(&[0x4c, 0x89, 0xc6, 0x48, 0xc1, 0xe6, 6, 0x48, 0x81, 0xc6]); // rsi = (r8 << 6) + DISP + 1088
    a.emit_u32((R5_GPU_DISP_VADDR + 1088) as u32);
    a.emit(&[0x41, 0xba]); // mov r10d, 16 (tx = 16..0)
    a.emit_u32(16);
    let tx_lp = a.pos();
    a.emit(&[0xad, 0xb9]); // lodsd; mov ecx, 40
    a.emit_u32(40);
    a.emit(&[0xf3, 0xab, 0x41, 0xff, 0xca]); // rep stosd; dec r10d
    a.emit_jcc_rel8_to(0x75, tx_lp)?;
    a.emit(&[0x41, 0xff, 0xc9]); // dec r9d
    a.emit_jcc_rel8_to(0x75, ry_lp)?;
    a.emit(&[0x41, 0xff, 0xc0, 0x41, 0x83, 0xf8, 16]); // inc r8d; cmp r8d, 16
    a.emit_jcc_rel8_to(0x72, ty_lp)?;

    // Format GPU_DRAW_OK res=640x480 pixels=<r13> surfaces=4\nnoble>
    a.emit(&[0xbf]);
    a.emit_u32((R5_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.gpu_draw_ok);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x4c, 0x89, 0xe8]);
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.s_surf);
    a.emit_call_rel32_to(fn_append_cstr)?;

    a.patch_call_rel32_here(jmp_gpu_fin)?;
    a.emit(&[0x48, 0x81, 0xef]);
    a.emit_u32((R5_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0x48, 0x89, 0x3c, 0x25]);
    a.emit_u32(R5_IO_BUF_VADDR as u32);
    a.emit(&[0x41, 0x5d, 0x41, 0x5c, 0x5b, 0xc3]);
    Ok(fn_off)
}

/// Emit `irq_stat` handler: formats `IRQ0_TICKS=<dec>\nnoble> ` into `R5_IO_BUF_VADDR`.
fn emit_r5_irq_stat(
    a: &mut TrampolineAsm,
    fn_append_cstr: usize,
    fn_append_u64_dec: usize,
    strs: &R5HwStrAddrs,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53]); // push rbx (16-byte stack aligned)
    a.emit(&[0xbf]);
    a.emit_u32((R5_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0xbe]);
    a.emit_u32(strs.irq_stat_pfx);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x48, 0x8b, 0x45, R5_ST_IRQ0_TICKS as u8]);
    a.emit_call_rel32_to(fn_append_u64_dec)?;
    a.emit(&[0xbe]);
    a.emit_u32(strs.s_prompt);
    a.emit_call_rel32_to(fn_append_cstr)?;
    a.emit(&[0x48, 0x81, 0xef]);
    a.emit_u32((R5_IO_BUF_VADDR + 8) as u32);
    a.emit(&[0x48, 0x89, 0x3c, 0x25]);
    a.emit_u32(R5_IO_BUF_VADDR as u32);
    a.emit(&[0x5b, 0xc3]);
    Ok(fn_off)
}

/// Assemble the complete Round 5 Track 3 (`--r5-hw`) pure-Rust x86-64 PVH trampoline.
/// Returns `(trampoline_bytes, idt_stubs_off, irq0_off, irq_spurious_off)`.
fn assemble_r5_hw_trampoline(
    strs: &R5HwStrAddrs,
) -> Result<(Vec<u8>, usize, usize, usize), CallError> {
    let mut a = TrampolineAsm::with_capacity(3_000);

    // 1. 32-bit Protected Mode PVH Entry (`_pvh_start` at 0x0020_0000)
    a.emit(&[0xfa, 0xfc, 0x0f, 0x20, 0xe0, 0x83, 0xc8, 0x20, 0x0f, 0x22, 0xe0, 0xb8]);
    a.emit_u32(R5_PML4_VADDR as u32);
    a.emit(&[0x0f, 0x22, 0xd8, 0xb9]);
    a.emit_u32(0xc000_0080);
    a.emit(&[0x0f, 0x32, 0x0d]);
    a.emit_u32(0x0000_0900);
    a.emit(&[0x0f, 0x30, 0x0f, 0x20, 0xc0, 0x83, 0xe0, 0xfb, 0x0d]);
    a.emit_u32(0x8001_0002);
    a.emit(&[0x0f, 0x22, 0xc0, 0x0f, 0x01, 0x15]);
    a.emit_u32(R5_GDTR_VADDR as u32);
    let start64_vaddr = RX_LOAD_VADDR + (a.pos() as u64) + 7;
    a.emit(&[0xea]);
    a.emit_u32(start64_vaddr as u32);
    a.emit_u16(0x0008);

    // 2. 64-bit Long Mode Entry + IDT Load + BSS Zero (`0x0021_5000..0x0023_0000`) + COM1 Init
    a.emit(&[0xbc]);
    a.emit_u32(R5_STACK_TOP_VADDR as u32);
    a.emit(&[0x6a, 0x10, 0x58, 0x8e, 0xd8, 0x8e, 0xc0, 0x8e, 0xd0]);
    a.emit(&[0xb8]);
    a.emit_u32(R5_IDTR_VADDR as u32);
    a.emit(&[0x0f, 0x01, 0x18, 0xbf]);
    a.emit_u32(R5_OS_WORLD_VADDR as u32);
    a.emit(&[0xb9]);
    a.emit_u32(((R5_STACK_GUARD_VADDR - R5_OS_WORLD_VADDR) / 8) as u32);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab]);

    // Set `rbp = R5_STATE_VADDR` (preserved across all Lean-proved kernel calls!)
    a.emit(&[0xbd]);
    a.emit_u32(R5_STATE_VADDR as u32);

    // COM1 init
    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03f9);
    for (dl, val) in [(0xf9u8, 0x00u8), (0xfb, 0x03), (0xfa, 0xc7), (0xfc, 0x03)] {
        a.emit(&[0xb2, dl, 0xb0, val, 0xee]);
    }

    let jmp_boot_main = a.emit_jmp_rel32_placeholder();

    // 3. Hardware Bridge & R5-HW Subroutines
    let fn_com1_putc = emit_nos4_com1_putc(&mut a)?;
    let fn_drain_tx = emit_nos4_drain_tx(&mut a, fn_com1_putc, &R5_HW_LAYOUT)?;
    let fn_poweroff = emit_nos4_poweroff(&mut a)?;
    let (idt_stubs_off, irq0_off, irq_spurious_off) =
        emit_r5_irq_stubs(&mut a, fn_com1_putc, fn_poweroff)?;
    let fn_map_mmio = emit_nos4_map_mmio_2m(&mut a, &R5_HW_LAYOUT)?;
    let (fn_pci_read32, fn_pci_write32) = emit_nos4_pci_helpers(&mut a)?;
    let (fn_print_cstr, fn_append_cstr, fn_append_u64_dec, _) =
        emit_nos7_str_helpers(&mut a, fn_com1_putc)?;
    let fn_pit_pic_init = emit_r5_pit_pic_init(&mut a);
    let fn_boot_verify = emit_r5_boot_verify(&mut a, fn_print_cstr, fn_poweroff, strs)?;
    let fn_pci_init =
        emit_r5_pci_init_nvme_and_vga(&mut a, fn_pci_read32, fn_pci_write32, fn_map_mmio)?;
    let fn_nvme_exec_io = emit_r5_nvme_exec_io(&mut a)?;
    let fn_nvme_scan_ab = emit_r5_nvme_scan_ab(&mut a, fn_nvme_exec_io)?;
    let (fn_nvme_write, fn_nvme_read, fn_nvme_partial, fn_dma_neg) = emit_r5_nvme_commands(
        &mut a,
        fn_nvme_exec_io,
        fn_nvme_scan_ab,
        fn_append_cstr,
        fn_append_u64_dec,
        fn_drain_tx,
        strs,
    )?;
    let fn_gpu_draw = emit_r5_gpu_draw(&mut a, fn_append_cstr, fn_append_u64_dec, strs)?;
    let fn_irq_stat = emit_r5_irq_stat(&mut a, fn_append_cstr, fn_append_u64_dec, strs)?;

    // 4. `_boot_main`: Boot RX Self-Hash -> PCI NVMe + VGA Init -> PIT/PIC IRQ0 Init -> `os_pure_kernel_step` BOOT_INIT
    a.patch_call_rel32_here(jmp_boot_main)?;
    a.emit_call_rel32_to(fn_boot_verify)?;
    a.emit_call_rel32_to(fn_pci_init)?;
    a.emit_call_rel32_to(fn_pit_pic_init)?;

    a.emit(&[0xbf]);
    a.emit_u32(R5_OS_WORLD_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(R5_IO_BUF_VADDR as u32);
    a.emit(&[0x31, 0xd2, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit_call_rel32_to(fn_drain_tx)?;

    // 5. Main Interactive Ring-0 Serial Loop (with `sti` enabled during idle/polling for real IRQ0 ticks!)
    let main_loop = a.pos();
    a.emit(&[0x31, 0xdb]); // xor ebx, ebx
    a.emit(&[0xbe]);
    a.emit_u32(R5_IO_BUF_VADDR as u32);
    a.emit(&[0xfb]); // sti — enable real hardware timer IRQ0 preemption during shell polling!

    let rx_wait = a.pos();
    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03fd);
    a.emit(&[0xec, 0xa8, 1]);
    a.emit_jcc_rel8_to(0x74, rx_wait)?;
    a.emit(&[0xb2, 0xf8, 0xec, 0x3c, 0x0d]);
    a.emit_jcc_rel8_to(0x74, rx_wait)?;
    a.emit(&[0x3c, 0x0a]);
    let je_rx_done = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x80, 0xfb, 255]);
    a.emit_jcc_rel8_to(0x73, rx_wait)?;
    a.emit(&[0x88, 0x44, 0x1e, 8, 0xff, 0xc3]);
    a.emit_jcc_rel8_to(0xeb, rx_wait)?;

    a.patch_rel8_here(je_rx_done)?;
    a.emit(&[0xfa]); // cli during command dispatch (re-enabled on next main_loop iteration)
    a.emit(&[0x48, 0x89, 0x1e]); // [R5_IO_BUF_VADDR] = rx_len

    // Helper closure to match exact command string at `[rsi+8..]` (len in ebx)
    let mut emit_cmd_dispatch = |cmd: &[u8], target_fn: usize| -> Result<(), CallError> {
        a.emit(&[0x83, 0xfb, cmd.len() as u8]);
        let mut misses = vec![a.emit_jcc_rel8_placeholder(0x75)];
        // Check first 4 bytes
        let w0 = u32::from_le_bytes([cmd[0], cmd[1], cmd[2], cmd[3]]);
        a.emit(&[0x81, 0x7e, 8]);
        a.emit_u32(w0);
        misses.push(a.emit_jcc_rel8_placeholder(0x75));
        // Check remaining bytes (cmd.len() is 7..12)
        if cmd.len() >= 8 {
            let w1 = u32::from_le_bytes([cmd[4], cmd[5], cmd[6], cmd[7]]);
            a.emit(&[0x81, 0x7e, 12]);
            a.emit_u32(w1);
            misses.push(a.emit_jcc_rel8_placeholder(0x75));
            for (k, &b) in cmd[8..].iter().enumerate() {
                a.emit(&[0x80, 0x7e, (16 + k) as u8, b]);
                misses.push(a.emit_jcc_rel8_placeholder(0x75));
            }
        } else {
            for (k, &b) in cmd[4..].iter().enumerate() {
                a.emit(&[0x80, 0x7e, (12 + k) as u8, b]);
                misses.push(a.emit_jcc_rel8_placeholder(0x75));
            }
        }
        a.emit_call_rel32_to(target_fn)?;
        a.emit_call_rel32_to(fn_drain_tx)?;
        a.emit_jmp_rel32_to(main_loop)?;
        for m in misses {
            a.patch_rel8_here(m)?;
        }
        Ok(())
    };

    emit_cmd_dispatch(b"nvme_write", fn_nvme_write)?;
    emit_cmd_dispatch(b"nvme_read", fn_nvme_read)?;
    emit_cmd_dispatch(b"nvme_partial", fn_nvme_partial)?;
    emit_cmd_dispatch(b"dma_neg", fn_dma_neg)?;
    emit_cmd_dispatch(b"gpu_draw", fn_gpu_draw)?;
    emit_cmd_dispatch(b"irq_stat", fn_irq_stat)?;

    // Normal shell dispatch into Lean-proved `os_pure_kernel_step` (handles `help`, `set`, `get`, `shutdown`, etc.)
    a.emit(&[0xbe]);
    a.emit_u32(R5_IO_BUF_VADDR as u32);
    a.emit(&[0xbf]);
    a.emit_u32(R5_OS_WORLD_VADDR as u32);
    a.emit(&[0x6a, 1, 0x5a, 0x89, 0xd9]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0x93]); // xchg eax, ebx
    a.emit_call_rel32_to(fn_drain_tx)?;
    a.emit(&[0x85, 0xdb]);
    a.emit_jcc_rel32_to(0x84, main_loop)?;
    a.emit_jmp_rel32_to(fn_poweroff)?;

    if a.code.len() > MAX_NOS7_TRAMPOLINE_BYTES || a.code.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_TRAMPOLINE_TOO_LARGE",
            format!(
                "R5-HW trampoline size {} exceeds budget {}",
                a.code.len(),
                MAX_NOS7_TRAMPOLINE_BYTES
            ),
        ));
    }

    Ok((a.code, idt_stubs_off, irq0_off, irq_spurious_off))
}

// ============================================================================
// 3. Static 4-Level 4 KiB W^X Page Tables + 64-bit GDT + PVH ELF64 Emission
// ============================================================================

fn write_u64_le(buf: &mut [u8], off: usize, val: u64) {
    buf[off..off + 8].copy_from_slice(&val.to_le_bytes());
}

fn write_u32_le(buf: &mut [u8], off: usize, val: u32) {
    buf[off..off + 4].copy_from_slice(&val.to_le_bytes());
}

fn write_u16_le(buf: &mut [u8], off: usize, val: u16) {
    buf[off..off + 2].copy_from_slice(&val.to_le_bytes());
}

fn read_u16_le(buf: &[u8], off: usize) -> Result<u16, CallError> {
    let slice = buf
        .get(off..off + 2)
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "truncated u16 read"))?;
    Ok(u16::from_le_bytes([slice[0], slice[1]]))
}

fn read_u32_le(buf: &[u8], off: usize) -> Result<u32, CallError> {
    let slice = buf
        .get(off..off + 4)
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "truncated u32 read"))?;
    Ok(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
}

fn read_u64_le(buf: &[u8], off: usize) -> Result<u64, CallError> {
    let slice = buf
        .get(off..off + 8)
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "truncated u64 read"))?;
    Ok(u64::from_le_bytes([
        slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
    ]))
}

fn populate_static_wx_page_tables_and_gdt(rw_segment: &mut [u8]) {
    debug_assert_eq!(rw_segment.len(), RW_LOAD_FILESZ);

    // Page 0 of RW segment (0x0020_C000): PML4
    // Entry 0 -> PDPT at 0x0020_D000 (P=1, RW=1, NX=0; strict W^X enforced at leaf PTEs)
    write_u64_le(rw_segment, 0, PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);

    // Page 1 of RW segment (0x0020_D000): PDPT
    // Entry 0 -> PD at 0x0020_E000 (P=1, RW=1, NX=0)
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 2 of RW segment (0x0020_E000): PD
    // Entry 0: 0x0000_0000..0x0020_0000 (2 MiB identity page, P=1, RW=1, PS=1, NX=1) for PVH boot info
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    // Entry 1: 0x0020_0000..0x0040_0000 -> 4 KiB PT at 0x0020_F000 (P=1, RW=1, NX=0)
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3 of RW segment (0x0020_F000): 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..12 (0x0020_0000..0x0020_C000): strict hardware R+X (P=1, RW=0, NX=0)
    for i in 0..12usize {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // Pages 12..27 (0x0020_C000..0x0021_B000): strict hardware R+W+NX (P=1, RW=1, NX=1)
    for i in 12..27usize {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Page 27 (0x0021_B000): UNMAPPED P=0 hardware stack guard page (remains 0)
    write_u64_le(rw_segment, pt_off + 27 * 8, 0);

    // Pages 28..32 (0x0021_C000..0x0022_0000): 16 KiB Ring-0 stack, strict R+W+NX
    for i in 28..32usize {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4 of RW segment (0x0021_0000): 64-bit GDT + GDTR descriptor
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000); // 0x00: null
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff); // 0x08: 64-bit Ring-0 code (RX)
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff); // 0x10: 64-bit Ring-0 data (RW)
    // GDTR at 0x0021_0018 (limit = 23, base = 0x0021_0000)
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, GDT_VADDR);
}

fn emit_pvh_elf64(trampoline: &[u8], verified_kernel: &[u8]) -> Result<Vec<u8>, CallError> {
    if trampoline.len() > MAX_TRAMPOLINE_BYTES || trampoline.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!("trampoline size {} exceeds page-0 budget", trampoline.len()),
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + verified_kernel.len() > RX_LOAD_SIZE {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!(
                "verified kernel size {} overflows PT_LOAD[0] ({})",
                verified_kernel.len(),
                RX_LOAD_SIZE
            ),
        ));
    }

    let mut elf = vec![0u8; PURE_OS_ELF_TOTAL_BYTES];

    // ------------------------------------------------------------------------
    // ELF64 Header (64 B)
    // ------------------------------------------------------------------------
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    write_u16_le(&mut elf, 16, ET_EXEC);
    write_u16_le(&mut elf, 18, EM_X86_64);
    write_u32_le(&mut elf, 20, 1); // e_version
    write_u64_le(&mut elf, 24, RX_LOAD_VADDR); // e_entry
    write_u64_le(&mut elf, 32, 64); // e_phoff
    write_u64_le(&mut elf, 40, 0); // e_shoff (pure loader-view, zero sections)
    write_u32_le(&mut elf, 48, 0); // e_flags
    write_u16_le(&mut elf, 52, 64); // e_ehsize
    write_u16_le(&mut elf, 54, 56); // e_phentsize
    write_u16_le(&mut elf, 56, 3); // e_phnum: PT_LOAD[0] RX, PT_LOAD[1] RW, PT_NOTE PVH
    write_u16_le(&mut elf, 58, 0); // e_shentsize
    write_u16_le(&mut elf, 60, 0); // e_shnum
    write_u16_le(&mut elf, 62, 0); // e_shstrndx

    // ------------------------------------------------------------------------
    // Program Headers (3 * 56 B starting at offset 64)
    // ------------------------------------------------------------------------
    // PHDR 0: PT_LOAD (PF_R | PF_X) — trampoline + XEN note + 41,219 B Lean-proved kernel
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 40, RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W) — static W^X page tables + GDT + os_world + io_buf + guard + stack
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, RW_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph1 + 16, RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 24, RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 32, RW_LOAD_FILESZ as u64);
    write_u64_le(&mut elf, ph1 + 40, RW_LOAD_MEMSZ as u64);
    write_u64_le(&mut elf, ph1 + 48, PAGE_SIZE as u64);

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY (type = 18, owner = "Xen\0", entry = 0x0020_0000)
    let ph2 = ph1 + 56;
    write_u32_le(&mut elf, ph2, PT_NOTE);
    write_u32_le(&mut elf, ph2 + 4, PF_R);
    write_u64_le(&mut elf, ph2 + 8, PVH_NOTE_FILE_OFFSET);
    write_u64_le(&mut elf, ph2 + 16, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 24, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 32, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 40, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 48, 4);

    // ------------------------------------------------------------------------
    // PT_LOAD[0] Payload (0x1000..0xD000): int3 trap-filled, then trampoline + note + verified kernel
    // ------------------------------------------------------------------------
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + RX_LOAD_SIZE;
    elf[rx_start..rx_end].fill(0xcc); // int3 trap sled in unused RX space

    // Trampoline at 0x0020_0000
    elf[rx_start..rx_start + trampoline.len()].copy_from_slice(trampoline);

    // XEN_ELFNOTE_PHYS32_ENTRY at 0x0020_0F00 (file offset 0x1F00)
    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4); // n_namesz = 4 ("Xen\0")
    write_u32_le(&mut elf, note_off + 4, 4); // n_descsz = 4 (u32 phys32 entry)
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY); // type = 18
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    // Lean-proved 41,219 B Pure Noble OS kernel at 0x0020_1000
    let kernel_file_off = rx_start + KERNEL_TEXT_OFFSET_IN_RX;
    elf[kernel_file_off..kernel_file_off + verified_kernel.len()].copy_from_slice(verified_kernel);

    // ------------------------------------------------------------------------
    // PT_LOAD[1] Payload (0xD000..0x12000): Static 4-level W^X page tables + 64-bit GDT
    // ------------------------------------------------------------------------
    let rw_start = RW_LOAD_FILE_OFFSET as usize;
    let rw_end = rw_start + RW_LOAD_FILESZ;
    populate_static_wx_page_tables_and_gdt(&mut elf[rw_start..rw_end]);

    Ok(elf)
}

// ============================================================================
// 4. Fail-Closed Post-Emission Loader-View & W^X Self-Audit
// ============================================================================

/// Strictly audit the emitted PVH ELF64 binary (loader-view headers, 0 W+X `PT_LOAD`s,
/// valid `XEN_ELFNOTE_PHYS32_ENTRY`, exact 41,219 B Lean-proved kernel payload at
/// `0x0020_1000`, and static 4-level W^X + unmapped stack guard page-table invariants).
pub fn audit_pure_noble_os_pvh_elf(
    elf_bytes: &[u8],
    expected_kernel_bytes: &[u8],
) -> Result<(), CallError> {
    if elf_bytes.len() < 64 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "ELF smaller than 64-byte header",
        ));
    }
    if elf_bytes[0..4] != ELF_MAGIC
        || elf_bytes[4] != ELFCLASS64
        || elf_bytes[5] != ELFDATA2LSB
        || elf_bytes[6] != EV_CURRENT
    {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "invalid ELF64 little-endian identification header",
        ));
    }
    if read_u16_le(elf_bytes, 16)? != ET_EXEC || read_u16_le(elf_bytes, 18)? != EM_X86_64 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "expected ET_EXEC + EM_X86_64",
        ));
    }
    if read_u64_le(elf_bytes, 24)? != RX_LOAD_VADDR {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "unexpected e_entry (expected 0x00200000)",
        ));
    }

    let phoff = read_u64_le(elf_bytes, 32)? as usize;
    let phentsize = read_u16_le(elf_bytes, 54)? as usize;
    let phnum = read_u16_le(elf_bytes, 56)? as usize;
    if phentsize != 56 || phnum == 0 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "invalid program header table geometry",
        ));
    }

    let mut load_ranges: Vec<(u64, u64)> = Vec::new();
    let mut exec_ranges: Vec<(u64, u64, usize)> = Vec::new();
    let mut rw_page_table_off: Option<usize> = None;
    let mut pvh_entry32: Option<u32> = None;

    for idx in 0..phnum {
        let base = phoff
            .checked_add(idx * phentsize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "phdr offset overflow"))?;
        let p_type = read_u32_le(elf_bytes, base)?;
        let p_flags = read_u32_le(elf_bytes, base + 4)?;
        let p_offset = read_u64_le(elf_bytes, base + 8)?;
        let p_vaddr = read_u64_le(elf_bytes, base + 16)?;
        let p_paddr = read_u64_le(elf_bytes, base + 24)?;
        let p_filesz = read_u64_le(elf_bytes, base + 32)?;
        let p_memsz = read_u64_le(elf_bytes, base + 40)?;
        let p_align = read_u64_le(elf_bytes, base + 48)?;

        let file_end = (p_offset as usize)
            .checked_add(p_filesz as usize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "segment file range overflow"))?;
        if file_end > elf_bytes.len() {
            return Err(CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                format!("segment {idx} exceeds ELF file bounds"),
            ));
        }

        match p_type {
            PT_LOAD => {
                if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(CallError::new(
                        "E_PURE_OS_WX_VIOLATION",
                        format!("PT_LOAD[{idx}] violates W^X (flags=0x{p_flags:x})"),
                    ));
                }
                if p_vaddr != p_paddr
                    || !p_vaddr.is_multiple_of(PAGE_SIZE as u64)
                    || !p_offset.is_multiple_of(PAGE_SIZE as u64)
                    || p_align != PAGE_SIZE as u64
                    || p_memsz < p_filesz
                {
                    return Err(CallError::new(
                        "E_PURE_OS_ELF_AUDIT",
                        format!("PT_LOAD[{idx}] failed 4 KiB identity alignment/size check"),
                    ));
                }
                let v_end = p_vaddr
                    .checked_add(p_memsz)
                    .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "vaddr overflow"))?;
                for &(prev_lo, prev_hi) in &load_ranges {
                    if p_vaddr < prev_hi && prev_lo < v_end {
                        return Err(CallError::new(
                            "E_PURE_OS_ELF_AUDIT",
                            format!("PT_LOAD[{idx}] overlaps previous PT_LOAD"),
                        ));
                    }
                }
                load_ranges.push((p_vaddr, v_end));
                if (p_flags & PF_X) != 0 {
                    exec_ranges.push((p_vaddr, p_vaddr + p_filesz, p_offset as usize));
                } else if (p_flags & PF_W) != 0 && p_vaddr == PML4_VADDR {
                    rw_page_table_off = Some(p_offset as usize);
                }
            }
            PT_NOTE => {
                let note = &elf_bytes[p_offset as usize..file_end];
                if note.len() >= 20 {
                    let namesz = read_u32_le(note, 0)?;
                    let descsz = read_u32_le(note, 4)?;
                    let n_type = read_u32_le(note, 8)?;
                    if namesz == 4
                        && descsz == 4
                        && n_type == XEN_ELFNOTE_PHYS32_ENTRY
                        && &note[12..16] == XEN_NOTE_OWNER
                    {
                        pvh_entry32 = Some(read_u32_le(note, 16)?);
                    }
                }
            }
            _ => {}
        }
    }

    // Verify valid PT_NOTE PVH entry inside executable PT_LOAD
    let entry32 = pvh_entry32.ok_or_else(|| {
        CallError::new(
            "E_PURE_OS_MISSING_PVH_NOTE",
            "missing XEN_ELFNOTE_PHYS32_ENTRY (type=18, owner=\"Xen\\0\")",
        )
    })?;
    if u64::from(entry32) != RX_LOAD_VADDR {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            format!("unexpected PVH phys32 entry 0x{entry32:08x}"),
        ));
    }

    // Extract and verify the exact 41,219 B Lean-proved kernel payload at 0x0020_1000
    let (rx_lo, rx_hi, rx_file_off) = exec_ranges
        .iter()
        .copied()
        .find(|&(lo, hi, _)| {
            KERNEL_TEXT_VADDR >= lo
                && KERNEL_TEXT_VADDR + (expected_kernel_bytes.len() as u64) <= hi
        })
        .ok_or_else(|| {
            CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                "executable PT_LOAD missing 0x00201000 kernel range",
            )
        })?;
    let _ = rx_hi;
    let payload_off = rx_file_off + (KERNEL_TEXT_VADDR - rx_lo) as usize;
    let payload = &elf_bytes[payload_off..payload_off + expected_kernel_bytes.len()];
    if payload != expected_kernel_bytes {
        return Err(CallError::new(
            "E_PURE_OS_PAYLOAD_MISMATCH",
            "emitted ELF bytes at 0x00201000 do not match Lean-proved kernel bytes",
        ));
    }
    let payload_b3 = blake3::hash(payload).to_hex().to_string();
    if payload_b3 != EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3 {
        return Err(CallError::new(
            "E_PURE_OS_PAYLOAD_MISMATCH",
            format!(
                "emitted kernel payload BLAKE3 `{payload_b3}` != expected `{EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3}`"
            ),
        ));
    }

    // Verify static 4-level W^X + P=0 stack guard page table invariants
    let pt_base_off = rw_page_table_off.ok_or_else(|| {
        CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "missing RW PT_LOAD segment at 0x0020C000 containing static page tables",
        )
    })?;
    let pt_off = pt_base_off + 3 * PAGE_SIZE;
    for i in 0..12usize {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) != 0 || (pte & PTE_NX) != 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("RX page {i} PTE 0x{pte:016x} failed strict P=1,RW=0,NX=0 check"),
            ));
        }
    }
    for i in 12..27usize {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("RW page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1 check"),
            ));
        }
    }
    let guard_pte = read_u64_le(elf_bytes, pt_off + 27 * 8)?;
    if (guard_pte & PTE_PRESENT) != 0 {
        return Err(CallError::new(
            "E_PURE_OS_GUARD_PAGE",
            format!("stack guard page 0x0021B000 PTE 0x{guard_pte:016x} MUST be unmapped (P=0)"),
        ));
    }
    for i in 28..32usize {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("stack page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1 check"),
            ));
        }
    }

    Ok(())
}

// ============================================================================
// 4B. NOS-4 Static 4-Level W^X Page Tables + GDT + 64-bit IDT + PVH ELF64
// ============================================================================

fn populate_nos4_static_wx_page_tables_gdt_idt(rw_segment: &mut [u8], idt_stubs_off: usize) {
    debug_assert_eq!(rw_segment.len(), NOS4_RW_LOAD_FILESZ);

    // Page 0 (0x0020_E000): PML4 -> PDPT at 0x0020_F000
    write_u64_le(rw_segment, 0, NOS4_PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);

    // Page 1 (0x0020_F000): PDPT -> PD at 0x0021_0000
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        NOS4_PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 2 (0x0021_0000): PD
    // Entry 0: 0..2 MiB identity RW+NX (PVH boot info)
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    // Entry 1: 2..4 MiB -> 4 KiB PT at 0x0021_1000
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        NOS4_PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3 (0x0021_1000): 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..14 (0x0020_0000..0x0020_E000): strict R+X (P=1, RW=0, NX=0)
    for i in 0..NOS4_RX_LOAD_PAGES {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // Pages 14..54 (0x0020_E000..0x0023_6000): strict R+W+NX (P=1, RW=1, NX=1)
    for i in NOS4_RX_LOAD_PAGES..NOS4_STACK_GUARD_PAGE_IDX {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Page 54 (0x0023_6000): UNMAPPED P=0 hardware stack guard page
    write_u64_le(rw_segment, pt_off + NOS4_STACK_GUARD_PAGE_IDX * 8, 0);

    // Pages 55..59 (0x0023_7000..0x0023_B000): 16 KiB Ring-0 stack, strict R+W+NX
    for i in (NOS4_STACK_GUARD_PAGE_IDX + 1)..(NOS4_RX_LOAD_PAGES + NOS4_RW_LOAD_MEM_PAGES) {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4 (0x0021_2000): 64-bit GDT + GDTR + IDTR + 32-entry 64-bit IDT
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000); // 0x00: null
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff); // 0x08: 64-bit Ring-0 code (RX)
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff); // 0x10: 64-bit Ring-0 data (RW)
    // GDTR at +0x18 (0x0021_2018)
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, NOS4_GDT_VADDR);
    // IDTR at +0x28 (0x0021_2028): limit = 32*16 - 1 = 511, base = 0x0021_2100
    write_u16_le(
        rw_segment,
        gdt_off + 0x28,
        (NOS4_IDT_VECTORS * 16 - 1) as u16,
    );
    write_u64_le(rw_segment, gdt_off + 0x2a, NOS4_IDT_VADDR);

    // 32 x 16-byte 64-bit Interrupt Gates at +0x100 (0x0021_2100..0x0021_2300)
    for vec in 0..NOS4_IDT_VECTORS {
        let handler_vaddr = RX_LOAD_VADDR + (idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        let off = gdt_off + 0x100 + vec * 16;
        write_u16_le(rw_segment, off, (handler_vaddr & 0xffff) as u16);
        write_u16_le(rw_segment, off + 2, 0x0008); // 64-bit code selector
        rw_segment[off + 4] = 0x00; // IST = 0
        rw_segment[off + 5] = 0x8e; // Present | DPL=0 | 64-bit Interrupt Gate
        write_u16_le(rw_segment, off + 6, ((handler_vaddr >> 16) & 0xffff) as u16);
        write_u32_le(rw_segment, off + 8, (handler_vaddr >> 32) as u32);
        write_u32_le(rw_segment, off + 12, 0);
    }
}

fn emit_nos4_pvh_elf64(
    trampoline: &[u8],
    verified_kernel: &[u8],
    net_frame_kernel: &[u8],
    blk_ring_kernel: &[u8],
    idt_stubs_off: usize,
) -> Result<Vec<u8>, CallError> {
    if trampoline.len() > MAX_NOS4_TRAMPOLINE_BYTES || trampoline.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!(
                "NOS-4 trampoline size {} exceeds page-0 budget",
                trampoline.len()
            ),
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + verified_kernel.len() > NOS4_NET_FRAME_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "os_pure_kernel overflows into os_net_frame page",
        ));
    }
    if net_frame_kernel.len() > PAGE_SIZE || blk_ring_kernel.len() > PAGE_SIZE {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "extra Lean-proved kernel exceeds 4 KiB page slot",
        ));
    }

    let mut elf = vec![0u8; NOS4_ELF_TOTAL_BYTES];

    // ELF64 Header (64 B)
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    write_u16_le(&mut elf, 16, ET_EXEC);
    write_u16_le(&mut elf, 18, EM_X86_64);
    write_u32_le(&mut elf, 20, 1);
    write_u64_le(&mut elf, 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, 32, 64);
    write_u64_le(&mut elf, 40, 0);
    write_u32_le(&mut elf, 48, 0);
    write_u16_le(&mut elf, 52, 64);
    write_u16_le(&mut elf, 54, 56);
    write_u16_le(&mut elf, 56, 3);
    write_u16_le(&mut elf, 58, 0);
    write_u16_le(&mut elf, 60, 0);
    write_u16_le(&mut elf, 62, 0);

    // PHDR 0: PT_LOAD (PF_R | PF_X) — trampoline + PVH note + 48,444 B Lean-proved kernels (10 kernels!)
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, NOS4_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 40, NOS4_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W) — static W^X page tables + GDT/IDT + os_world + VirtIO DMA + guard + stack
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, NOS4_RW_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph1 + 16, NOS4_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 24, NOS4_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 32, NOS4_RW_LOAD_FILESZ as u64);
    write_u64_le(&mut elf, ph1 + 40, NOS4_RW_LOAD_MEMSZ as u64);
    write_u64_le(&mut elf, ph1 + 48, PAGE_SIZE as u64);

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY
    let ph2 = ph1 + 56;
    write_u32_le(&mut elf, ph2, PT_NOTE);
    write_u32_le(&mut elf, ph2 + 4, PF_R);
    write_u64_le(&mut elf, ph2 + 8, PVH_NOTE_FILE_OFFSET);
    write_u64_le(&mut elf, ph2 + 16, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 24, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 32, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 40, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 48, 4);

    // PT_LOAD[0] RX payload: int3 trap sled, then trampoline + note + 3 Lean-proved kernel images
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + NOS4_RX_LOAD_SIZE;
    elf[rx_start..rx_end].fill(0xcc);
    elf[rx_start..rx_start + trampoline.len()].copy_from_slice(trampoline);

    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4);
    write_u32_le(&mut elf, note_off + 4, 4);
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY);
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    let k_off = rx_start + KERNEL_TEXT_OFFSET_IN_RX;
    elf[k_off..k_off + verified_kernel.len()].copy_from_slice(verified_kernel);
    let nf_off = rx_start + NOS4_NET_FRAME_OFFSET_IN_RX;
    elf[nf_off..nf_off + net_frame_kernel.len()].copy_from_slice(net_frame_kernel);
    let br_off = rx_start + NOS4_BLK_RING_OFFSET_IN_RX;
    elf[br_off..br_off + blk_ring_kernel.len()].copy_from_slice(blk_ring_kernel);

    // PT_LOAD[1] RW payload: static 4-level W^X page tables + GDT + 64-bit IDT
    let rw_start = NOS4_RW_LOAD_FILE_OFFSET as usize;
    let rw_end = rw_start + NOS4_RW_LOAD_FILESZ;
    populate_nos4_static_wx_page_tables_gdt_idt(&mut elf[rw_start..rw_end], idt_stubs_off);

    Ok(elf)
}

/// Fail-closed post-emission loader-view, W^X, 3-kernel BLAKE3, and 64-bit IDT self-audit for NOS-4.
pub fn audit_nos4_pvh_elf(
    elf_bytes: &[u8],
    expected_kernel: &[u8],
    expected_net_frame: &[u8],
    expected_blk_ring: &[u8],
    idt_stubs_off: usize,
) -> Result<(), CallError> {
    if elf_bytes.len() < 64 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "ELF smaller than 64-byte header",
        ));
    }
    if elf_bytes[0..4] != ELF_MAGIC
        || elf_bytes[4] != ELFCLASS64
        || elf_bytes[5] != ELFDATA2LSB
        || elf_bytes[6] != EV_CURRENT
        || read_u16_le(elf_bytes, 16)? != ET_EXEC
        || read_u16_le(elf_bytes, 18)? != EM_X86_64
        || read_u64_le(elf_bytes, 24)? != RX_LOAD_VADDR
    {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "invalid NOS-4 ELF64 header",
        ));
    }

    let phoff = read_u64_le(elf_bytes, 32)? as usize;
    let phentsize = read_u16_le(elf_bytes, 54)? as usize;
    let phnum = read_u16_le(elf_bytes, 56)? as usize;
    if phentsize != 56 || phnum != 3 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "unexpected NOS-4 program header count",
        ));
    }

    let mut rx_file_off: Option<usize> = None;
    let mut rw_file_off: Option<usize> = None;
    let mut pvh_entry32: Option<u32> = None;

    for idx in 0..phnum {
        let base = phoff + idx * phentsize;
        let p_type = read_u32_le(elf_bytes, base)?;
        let p_flags = read_u32_le(elf_bytes, base + 4)?;
        let p_offset = read_u64_le(elf_bytes, base + 8)?;
        let p_vaddr = read_u64_le(elf_bytes, base + 16)?;
        let p_paddr = read_u64_le(elf_bytes, base + 24)?;
        let p_filesz = read_u64_le(elf_bytes, base + 32)?;
        let p_memsz = read_u64_le(elf_bytes, base + 40)?;
        let file_end = (p_offset as usize)
            .checked_add(p_filesz as usize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "segment range overflow"))?;
        if file_end > elf_bytes.len() {
            return Err(CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                "segment exceeds ELF bounds",
            ));
        }

        match p_type {
            PT_LOAD => {
                if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(CallError::new(
                        "E_PURE_OS_WX_VIOLATION",
                        format!("NOS-4 PT_LOAD[{idx}] violates W^X"),
                    ));
                }
                if p_vaddr != p_paddr || p_memsz < p_filesz {
                    return Err(CallError::new(
                        "E_PURE_OS_ELF_AUDIT",
                        format!("NOS-4 PT_LOAD[{idx}] failed identity/size check"),
                    ));
                }
                if (p_flags & PF_X) != 0 && p_vaddr == RX_LOAD_VADDR {
                    rx_file_off = Some(p_offset as usize);
                } else if (p_flags & PF_W) != 0 && p_vaddr == NOS4_PML4_VADDR {
                    rw_file_off = Some(p_offset as usize);
                }
            }
            PT_NOTE => {
                let note = &elf_bytes[p_offset as usize..file_end];
                if note.len() >= 20
                    && read_u32_le(note, 0)? == 4
                    && read_u32_le(note, 4)? == 4
                    && read_u32_le(note, 8)? == XEN_ELFNOTE_PHYS32_ENTRY
                    && &note[12..16] == XEN_NOTE_OWNER
                {
                    pvh_entry32 = Some(read_u32_le(note, 16)?);
                }
            }
            _ => {}
        }
    }

    if pvh_entry32 != Some(RX_LOAD_VADDR as u32) {
        return Err(CallError::new(
            "E_PURE_OS_MISSING_PVH_NOTE",
            "missing or invalid XEN_ELFNOTE_PHYS32_ENTRY",
        ));
    }

    let rx_off = rx_file_off
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "missing NOS-4 RX segment"))?;
    let rw_off = rw_file_off
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "missing NOS-4 RW segment"))?;

    // Verify all 3 Lean-proved kernel payloads & BLAKE3 digests inside PT_LOAD[0]
    let checks: [(&str, usize, &[u8], &str); 3] = [
        (
            "os_pure_kernel",
            KERNEL_TEXT_OFFSET_IN_RX,
            expected_kernel,
            EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3,
        ),
        (
            "os_net_frame",
            NOS4_NET_FRAME_OFFSET_IN_RX,
            expected_net_frame,
            EXPECTED_OS_NET_FRAME_RAW_TEXT_BLAKE3,
        ),
        (
            "os_virtio_blk_ring",
            NOS4_BLK_RING_OFFSET_IN_RX,
            expected_blk_ring,
            EXPECTED_OS_VIRTIO_BLK_RING_RAW_TEXT_BLAKE3,
        ),
    ];
    for (name, off_in_rx, expected, expected_b3) in checks {
        let start = rx_off + off_in_rx;
        let payload = &elf_bytes[start..start + expected.len()];
        if payload != expected || blake3::hash(payload).to_hex().as_str() != expected_b3 {
            return Err(CallError::new(
                "E_PURE_OS_PAYLOAD_MISMATCH",
                format!("NOS-4 {name} payload or BLAKE3 mismatch in PT_LOAD[0]"),
            ));
        }
    }

    // Verify static 4 KiB W^X PTEs + P=0 guard page
    let pt_off = rw_off + 3 * PAGE_SIZE;
    for i in 0..NOS4_RX_LOAD_PAGES {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) != 0 || (pte & PTE_NX) != 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-4 RX page {i} PTE 0x{pte:016x} failed strict P=1,RW=0,NX=0"),
            ));
        }
    }
    for i in NOS4_RX_LOAD_PAGES..NOS4_STACK_GUARD_PAGE_IDX {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-4 RW page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1"),
            ));
        }
    }
    let guard_pte = read_u64_le(elf_bytes, pt_off + NOS4_STACK_GUARD_PAGE_IDX * 8)?;
    if (guard_pte & PTE_PRESENT) != 0 {
        return Err(CallError::new(
            "E_PURE_OS_GUARD_PAGE",
            format!("NOS-4 stack guard page PTE 0x{guard_pte:016x} MUST be unmapped (P=0)"),
        ));
    }
    for i in (NOS4_STACK_GUARD_PAGE_IDX + 1)..(NOS4_RX_LOAD_PAGES + NOS4_RW_LOAD_MEM_PAGES) {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-4 stack page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1"),
            ));
        }
    }

    // Verify all 32 64-bit IDT gates point to exact exception stubs in Page 0
    let idt_off = rw_off + 4 * PAGE_SIZE + 0x100;
    for vec in 0..NOS4_IDT_VECTORS {
        let gate = idt_off + vec * 16;
        let lo = u64::from(read_u16_le(elf_bytes, gate)?);
        let sel = read_u16_le(elf_bytes, gate + 2)?;
        let attr = elf_bytes[gate + 5];
        let mid = u64::from(read_u16_le(elf_bytes, gate + 6)?);
        let hi = u64::from(read_u32_le(elf_bytes, gate + 8)?);
        let target = lo | (mid << 16) | (hi << 32);
        let expected_target = RX_LOAD_VADDR + (idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        if sel != 0x0008 || attr != 0x8e || target != expected_target {
            return Err(CallError::new(
                "E_PURE_OS_IDT_AUDIT",
                format!(
                    "NOS-4 IDT vector {vec} invalid (sel=0x{sel:x}, attr=0x{attr:x}, target=0x{target:x})"
                ),
            ));
        }
    }

    Ok(())
}

// ============================================================================
// 4C. NOS-7 Static 4-Level W^X Page Tables + GDT + IDT + Config + PVH ELF64
// ============================================================================

fn populate_nos7_static_wx_page_tables_gdt_idt_cfg(
    rw_segment: &mut [u8],
    idt_stubs_off: usize,
    cfg_page: &[u8; PAGE_SIZE],
) {
    debug_assert_eq!(rw_segment.len(), NOS7_RW_LOAD_FILESZ);

    // Page 0 (0x0021_2000): PML4 -> PDPT at 0x0021_3000
    write_u64_le(rw_segment, 0, NOS7_PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);

    // Page 1 (0x0021_3000): PDPT -> PD at 0x0021_4000
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        NOS7_PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 2 (0x0021_4000): PD
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        NOS7_PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3 (0x0021_5000): 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..18 (0x0020_0000..0x0021_2000): strict R+X (P=1, RW=0, NX=0)
    for i in 0..NOS7_RX_LOAD_PAGES {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // Pages 18..63 (0x0021_2000..0x0023_F000): strict R+W+NX (includes CODE_STAGE at page 62!)
    for i in NOS7_RX_LOAD_PAGES..NOS7_STACK_GUARD_PAGE_IDX {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Page 63 (0x0023_F000): UNMAPPED P=0 hardware stack guard page
    write_u64_le(rw_segment, pt_off + NOS7_STACK_GUARD_PAGE_IDX * 8, 0);

    // Pages 64..68 (0x0024_0000..0x0024_4000): 16 KiB Ring-0 stack, strict R+W+NX
    for i in (NOS7_STACK_GUARD_PAGE_IDX + 1)..(NOS7_RX_LOAD_PAGES + NOS7_RW_LOAD_MEM_PAGES) {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4 (0x0021_6000): 64-bit GDT + GDTR + IDTR + 32-entry 64-bit IDT
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000);
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff);
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff);
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, NOS7_GDT_VADDR);
    write_u16_le(
        rw_segment,
        gdt_off + 0x28,
        (NOS4_IDT_VECTORS * 16 - 1) as u16,
    );
    write_u64_le(rw_segment, gdt_off + 0x2a, NOS7_IDT_VADDR);

    for vec in 0..NOS4_IDT_VECTORS {
        let handler_vaddr = RX_LOAD_VADDR + (idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        let off = gdt_off + 0x100 + vec * 16;
        write_u16_le(rw_segment, off, (handler_vaddr & 0xffff) as u16);
        write_u16_le(rw_segment, off + 2, 0x0008);
        rw_segment[off + 4] = 0x00;
        rw_segment[off + 5] = 0x8e;
        write_u16_le(rw_segment, off + 6, ((handler_vaddr >> 16) & 0xffff) as u16);
        write_u32_le(rw_segment, off + 8, (handler_vaddr >> 32) as u32);
        write_u32_le(rw_segment, off + 12, 0);
    }

    // Page 5 (0x0021_7000): NOS-7 static config data page (RW+NX)
    rw_segment[5 * PAGE_SIZE..6 * PAGE_SIZE].copy_from_slice(cfg_page);
}

struct Nos7ElfPayloads<'a> {
    trampoline: &'a [u8],
    verified_kernel: &'a [u8],
    net_frame_kernel: &'a [u8],
    blk_ring_kernel: &'a [u8],
    blake3_auth_kernel: &'a [u8],
    cap_policy_kernel: &'a [u8],
    smp_sched_kernel: &'a [u8],
    cfg_page: &'a [u8; PAGE_SIZE],
    idt_stubs_off: usize,
}

fn emit_nos7_pvh_elf64(p: &Nos7ElfPayloads<'_>) -> Result<Vec<u8>, CallError> {
    if p.trampoline.len() > MAX_NOS7_TRAMPOLINE_BYTES || p.trampoline.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!(
                "NOS-7 trampoline size {} exceeds page-0 budget",
                p.trampoline.len()
            ),
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + p.verified_kernel.len() > NOS4_NET_FRAME_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "os_pure_kernel overflows into os_net_frame page",
        ));
    }
    if p.net_frame_kernel.len() > PAGE_SIZE
        || p.blk_ring_kernel.len() > PAGE_SIZE
        || p.blake3_auth_kernel.len() > PAGE_SIZE
        || p.cap_policy_kernel.len() > PAGE_SIZE
        || p.smp_sched_kernel.len() > 2 * PAGE_SIZE
    {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "NOS-7 extra Lean-proved kernel exceeds page slot",
        ));
    }

    let mut elf = vec![0u8; NOS7_ELF_TOTAL_BYTES];

    // ELF64 Header (64 B)
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    write_u16_le(&mut elf, 16, ET_EXEC);
    write_u16_le(&mut elf, 18, EM_X86_64);
    write_u32_le(&mut elf, 20, 1);
    write_u64_le(&mut elf, 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, 32, 64);
    write_u64_le(&mut elf, 40, 0);
    write_u32_le(&mut elf, 48, 0);
    write_u16_le(&mut elf, 52, 64);
    write_u16_le(&mut elf, 54, 56);
    write_u16_le(&mut elf, 56, 3);
    write_u16_le(&mut elf, 58, 0);
    write_u16_le(&mut elf, 60, 0);
    write_u16_le(&mut elf, 62, 0);

    // PHDR 0: PT_LOAD (PF_R | PF_X) — trampoline + PVH note + 62,988 B Lean-proved kernels (13 kernels!)
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, NOS7_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 40, NOS7_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W) — page tables + GDT/IDT + config + BSS + staging + guard + stack
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, NOS7_RW_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph1 + 16, NOS7_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 24, NOS7_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 32, NOS7_RW_LOAD_FILESZ as u64);
    write_u64_le(&mut elf, ph1 + 40, NOS7_RW_LOAD_MEMSZ as u64);
    write_u64_le(&mut elf, ph1 + 48, PAGE_SIZE as u64);

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY
    let ph2 = ph1 + 56;
    write_u32_le(&mut elf, ph2, PT_NOTE);
    write_u32_le(&mut elf, ph2 + 4, PF_R);
    write_u64_le(&mut elf, ph2 + 8, PVH_NOTE_FILE_OFFSET);
    write_u64_le(&mut elf, ph2 + 16, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 24, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 32, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 40, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 48, 4);

    // PT_LOAD[0] RX payload: int3 trap sled, then trampoline + PVH note + all 6 Lean-proved kernel slots
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + NOS7_RX_LOAD_SIZE;
    elf[rx_start..rx_end].fill(0xcc);
    elf[rx_start..rx_start + p.trampoline.len()].copy_from_slice(p.trampoline);

    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4);
    write_u32_le(&mut elf, note_off + 4, 4);
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY);
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    for (off_in_rx, bytes) in [
        (KERNEL_TEXT_OFFSET_IN_RX, p.verified_kernel),
        (NOS4_NET_FRAME_OFFSET_IN_RX, p.net_frame_kernel),
        (NOS4_BLK_RING_OFFSET_IN_RX, p.blk_ring_kernel),
        (NOS7_BLAKE3_AUTH_OFFSET_IN_RX, p.blake3_auth_kernel),
        (NOS7_CAP_POLICY_OFFSET_IN_RX, p.cap_policy_kernel),
        (NOS7_SMP_SCHED_CODE_OFFSET_IN_RX, p.smp_sched_kernel),
    ] {
        let dst = rx_start + off_in_rx;
        elf[dst..dst + bytes.len()].copy_from_slice(bytes);
    }

    // PT_LOAD[1] RW payload: static W^X page tables + GDT + IDT + NOS-7 config page
    let rw_start = NOS7_RW_LOAD_FILE_OFFSET as usize;
    let rw_end = rw_start + NOS7_RW_LOAD_FILESZ;
    populate_nos7_static_wx_page_tables_gdt_idt_cfg(
        &mut elf[rw_start..rw_end],
        p.idt_stubs_off,
        p.cfg_page,
    );

    Ok(elf)
}

/// Fail-closed post-emission loader-view, W^X, 6-slot (13-kernel) BLAKE3, unseen-capsule-absent-from-RX,
/// and 64-bit IDT self-audit for NOS-7.
fn audit_nos7_pvh_elf(elf_bytes: &[u8], p: &Nos7ElfPayloads<'_>) -> Result<(), CallError> {
    if elf_bytes.len() < 64
        || elf_bytes[0..4] != ELF_MAGIC
        || elf_bytes[4] != ELFCLASS64
        || elf_bytes[5] != ELFDATA2LSB
        || elf_bytes[6] != EV_CURRENT
        || read_u16_le(elf_bytes, 16)? != ET_EXEC
        || read_u16_le(elf_bytes, 18)? != EM_X86_64
        || read_u64_le(elf_bytes, 24)? != RX_LOAD_VADDR
    {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "invalid NOS-7 ELF64 header",
        ));
    }

    let phoff = read_u64_le(elf_bytes, 32)? as usize;
    let phentsize = read_u16_le(elf_bytes, 54)? as usize;
    let phnum = read_u16_le(elf_bytes, 56)? as usize;
    if phentsize != 56 || phnum != 3 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "unexpected NOS-7 program header count",
        ));
    }

    let mut rx_file_off: Option<usize> = None;
    let mut rw_file_off: Option<usize> = None;
    let mut pvh_entry32: Option<u32> = None;

    for idx in 0..phnum {
        let base = phoff + idx * phentsize;
        let p_type = read_u32_le(elf_bytes, base)?;
        let p_flags = read_u32_le(elf_bytes, base + 4)?;
        let p_offset = read_u64_le(elf_bytes, base + 8)?;
        let p_vaddr = read_u64_le(elf_bytes, base + 16)?;
        let p_paddr = read_u64_le(elf_bytes, base + 24)?;
        let p_filesz = read_u64_le(elf_bytes, base + 32)?;
        let p_memsz = read_u64_le(elf_bytes, base + 40)?;
        let file_end = (p_offset as usize)
            .checked_add(p_filesz as usize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "segment range overflow"))?;
        if file_end > elf_bytes.len() {
            return Err(CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                "NOS-7 segment exceeds ELF bounds",
            ));
        }

        match p_type {
            PT_LOAD => {
                if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(CallError::new(
                        "E_PURE_OS_WX_VIOLATION",
                        format!("NOS-7 PT_LOAD[{idx}] violates W^X"),
                    ));
                }
                if p_vaddr != p_paddr || p_memsz < p_filesz {
                    return Err(CallError::new(
                        "E_PURE_OS_ELF_AUDIT",
                        format!("NOS-7 PT_LOAD[{idx}] failed identity/size check"),
                    ));
                }
                if (p_flags & PF_X) != 0 && p_vaddr == RX_LOAD_VADDR {
                    rx_file_off = Some(p_offset as usize);
                } else if (p_flags & PF_W) != 0 && p_vaddr == NOS7_PML4_VADDR {
                    rw_file_off = Some(p_offset as usize);
                }
            }
            PT_NOTE => {
                let note = &elf_bytes[p_offset as usize..file_end];
                if note.len() >= 20
                    && read_u32_le(note, 0)? == 4
                    && read_u32_le(note, 4)? == 4
                    && read_u32_le(note, 8)? == XEN_ELFNOTE_PHYS32_ENTRY
                    && &note[12..16] == XEN_NOTE_OWNER
                {
                    pvh_entry32 = Some(read_u32_le(note, 16)?);
                }
            }
            _ => {}
        }
    }

    if pvh_entry32 != Some(RX_LOAD_VADDR as u32) {
        return Err(CallError::new(
            "E_PURE_OS_MISSING_PVH_NOTE",
            "missing or invalid NOS-7 XEN_ELFNOTE_PHYS32_ENTRY",
        ));
    }

    let rx_off = rx_file_off
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "missing NOS-7 RX segment"))?;
    let rw_off = rw_file_off
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "missing NOS-7 RW segment"))?;

    // Verify the unseen Code-Over-Wire kernel bytes are NOT present anywhere inside PT_LOAD[0]!
    let rx_slice = &elf_bytes[rx_off..rx_off + NOS7_RX_LOAD_SIZE];
    if rx_slice
        .windows(9)
        .any(|w| w == &NOS7_UNSEEN_CAPSULE_CODE[..9])
    {
        return Err(CallError::new(
            "E_PURE_OS_CAPSULE_IN_RX",
            "unseen Code-Over-Wire capsule bytes MUST NOT exist in PT_LOAD[0]",
        ));
    }

    // Verify all 6 Lean-proved kernel slots (13 kernels total) & BLAKE3 digests inside PT_LOAD[0]
    let checks: [(&str, usize, &[u8], &str); 6] = [
        (
            "os_pure_kernel",
            KERNEL_TEXT_OFFSET_IN_RX,
            p.verified_kernel,
            EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3,
        ),
        (
            "os_net_frame",
            NOS4_NET_FRAME_OFFSET_IN_RX,
            p.net_frame_kernel,
            EXPECTED_OS_NET_FRAME_RAW_TEXT_BLAKE3,
        ),
        (
            "os_virtio_blk_ring",
            NOS4_BLK_RING_OFFSET_IN_RX,
            p.blk_ring_kernel,
            EXPECTED_OS_VIRTIO_BLK_RING_RAW_TEXT_BLAKE3,
        ),
        (
            "os_blake3_auth",
            NOS7_BLAKE3_AUTH_OFFSET_IN_RX,
            p.blake3_auth_kernel,
            EXPECTED_OS_BLAKE3_AUTH_RAW_TEXT_BLAKE3,
        ),
        (
            "os_cap_policy",
            NOS7_CAP_POLICY_OFFSET_IN_RX,
            p.cap_policy_kernel,
            EXPECTED_OS_CAP_POLICY_RAW_TEXT_BLAKE3,
        ),
        (
            "os_smp_sched",
            NOS7_SMP_SCHED_CODE_OFFSET_IN_RX,
            p.smp_sched_kernel,
            EXPECTED_OS_SMP_SCHED_RAW_TEXT_BLAKE3,
        ),
    ];
    for (name, off_in_rx, expected, expected_b3) in checks {
        let start = rx_off + off_in_rx;
        let payload = &elf_bytes[start..start + expected.len()];
        if payload != expected || blake3::hash(payload).to_hex().as_str() != expected_b3 {
            return Err(CallError::new(
                "E_PURE_OS_PAYLOAD_MISMATCH",
                format!("NOS-7 {name} payload or BLAKE3 mismatch in PT_LOAD[0]"),
            ));
        }
    }

    // Verify static 4 KiB W^X PTEs (including staging page 62 strictly RW+NX and guard page 63 P=0)
    let pt_off = rw_off + 3 * PAGE_SIZE;
    for i in 0..NOS7_RX_LOAD_PAGES {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) != 0 || (pte & PTE_NX) != 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-7 RX page {i} PTE 0x{pte:016x} failed strict P=1,RW=0,NX=0"),
            ));
        }
    }
    for i in NOS7_RX_LOAD_PAGES..NOS7_STACK_GUARD_PAGE_IDX {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-7 RW page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1"),
            ));
        }
    }
    let guard_pte = read_u64_le(elf_bytes, pt_off + NOS7_STACK_GUARD_PAGE_IDX * 8)?;
    if (guard_pte & PTE_PRESENT) != 0 {
        return Err(CallError::new(
            "E_PURE_OS_GUARD_PAGE",
            format!("NOS-7 stack guard page PTE 0x{guard_pte:016x} MUST be unmapped (P=0)"),
        ));
    }
    for i in (NOS7_STACK_GUARD_PAGE_IDX + 1)..(NOS7_RX_LOAD_PAGES + NOS7_RW_LOAD_MEM_PAGES) {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-7 stack page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1"),
            ));
        }
    }

    // Verify all 32 64-bit IDT gates point to exact exception stubs in Page 0
    let idt_off = rw_off + 4 * PAGE_SIZE + 0x100;
    for vec in 0..NOS4_IDT_VECTORS {
        let gate = idt_off + vec * 16;
        let lo = u64::from(read_u16_le(elf_bytes, gate)?);
        let sel = read_u16_le(elf_bytes, gate + 2)?;
        let attr = elf_bytes[gate + 5];
        let mid = u64::from(read_u16_le(elf_bytes, gate + 6)?);
        let hi = u64::from(read_u32_le(elf_bytes, gate + 8)?);
        let target = lo | (mid << 16) | (hi << 32);
        let expected_target = RX_LOAD_VADDR + (p.idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        if sel != 0x0008 || attr != 0x8e || target != expected_target {
            return Err(CallError::new(
                "E_PURE_OS_IDT_AUDIT",
                format!(
                    "NOS-7 IDT vector {vec} invalid (sel=0x{sel:x}, attr=0x{attr:x}, target=0x{target:x})"
                ),
            ));
        }
    }

    Ok(())
}

// ============================================================================
// 4D. NOS-10 Static 4-Level W^X Page Tables + GDT + IDT + Config + PVH ELF64
// ============================================================================

fn populate_nos10_static_wx_page_tables_gdt_idt_cfg(
    rw_segment: &mut [u8],
    idt_stubs_off: usize,
    cfg_page: &[u8; PAGE_SIZE],
) {
    debug_assert_eq!(rw_segment.len(), NOS10_RW_LOAD_FILESZ);

    // Page 0 (0x0021_5000): PML4 -> PDPT at 0x0021_6000
    write_u64_le(rw_segment, 0, NOS10_PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);

    // Page 1 (0x0021_6000): PDPT -> PD at 0x0021_7000
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        NOS10_PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 2 (0x0021_7000): PD
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        NOS10_PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3 (0x0021_8000): 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..21 (0x0020_0000..0x0021_5000): strict R+X (P=1, RW=0, NX=0)
    for i in 0..NOS10_RX_LOAD_PAGES {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // Pages 21..37 (0x0021_5000..0x0022_5000): strict R+W+NX
    for i in NOS10_RX_LOAD_PAGES..NOS10_STACK_GUARD_PAGE_IDX {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Page 37 (0x0022_5000): UNMAPPED P=0 hardware stack guard page
    write_u64_le(rw_segment, pt_off + NOS10_STACK_GUARD_PAGE_IDX * 8, 0);

    // Pages 38..42 (0x0022_6000..0x0022_A000): 16 KiB Ring-0 stack, strict R+W+NX
    for i in (NOS10_STACK_GUARD_PAGE_IDX + 1)..(NOS10_RX_LOAD_PAGES + NOS10_RW_LOAD_MEM_PAGES) {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4 (0x0021_9000): 64-bit GDT + GDTR + IDTR + 32-entry 64-bit IDT
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000);
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff);
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff);
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, NOS10_GDT_VADDR);
    write_u16_le(
        rw_segment,
        gdt_off + 0x28,
        (NOS4_IDT_VECTORS * 16 - 1) as u16,
    );
    write_u64_le(rw_segment, gdt_off + 0x2a, NOS10_IDT_VADDR);

    for vec in 0..NOS4_IDT_VECTORS {
        let handler_vaddr = RX_LOAD_VADDR + (idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        let off = gdt_off + 0x100 + vec * 16;
        write_u16_le(rw_segment, off, (handler_vaddr & 0xffff) as u16);
        write_u16_le(rw_segment, off + 2, 0x0008);
        rw_segment[off + 4] = 0x00;
        rw_segment[off + 5] = 0x8e;
        write_u16_le(rw_segment, off + 6, ((handler_vaddr >> 16) & 0xffff) as u16);
        write_u32_le(rw_segment, off + 8, (handler_vaddr >> 32) as u32);
        write_u32_le(rw_segment, off + 12, 0);
    }

    // Page 5 (0x0021_A000): NOS-10 static config data page (RW+NX)
    rw_segment[5 * PAGE_SIZE..6 * PAGE_SIZE].copy_from_slice(cfg_page);
}

struct Nos10ElfPayloads<'a> {
    trampoline: &'a [u8],
    verified_kernel: &'a [u8],
    net_frame_kernel: &'a [u8],
    blk_ring_kernel: &'a [u8],
    blake3_auth_kernel: &'a [u8],
    cap_policy_kernel: &'a [u8],
    smp_sched_kernel: &'a [u8],
    aead_chacha_kernel: &'a [u8],
    merkle_cafs_kernel: &'a [u8],
    gossip_peer_kernel: &'a [u8],
    cfg_page: &'a [u8; PAGE_SIZE],
    idt_stubs_off: usize,
}

fn emit_nos10_pvh_elf64(p: &Nos10ElfPayloads<'_>) -> Result<Vec<u8>, CallError> {
    if p.trampoline.len() > MAX_NOS7_TRAMPOLINE_BYTES || p.trampoline.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!(
                "NOS-10 trampoline size {} exceeds page-0 budget",
                p.trampoline.len()
            ),
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + p.verified_kernel.len() > NOS4_NET_FRAME_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "os_pure_kernel overflows into os_net_frame page",
        ));
    }
    if p.net_frame_kernel.len() > PAGE_SIZE
        || p.blk_ring_kernel.len() > PAGE_SIZE
        || p.blake3_auth_kernel.len() > PAGE_SIZE
        || p.cap_policy_kernel.len() > PAGE_SIZE
        || p.smp_sched_kernel.len() > 2 * PAGE_SIZE
        || p.aead_chacha_kernel.len() > PAGE_SIZE
        || p.merkle_cafs_kernel.len() > PAGE_SIZE
        || p.gossip_peer_kernel.len() > PAGE_SIZE
    {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "NOS-10 extra Lean-proved kernel exceeds page slot",
        ));
    }

    let mut elf = vec![0u8; NOS10_ELF_TOTAL_BYTES];

    // ELF64 Header (64 B)
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    write_u16_le(&mut elf, 16, ET_EXEC);
    write_u16_le(&mut elf, 18, EM_X86_64);
    write_u32_le(&mut elf, 20, 1);
    write_u64_le(&mut elf, 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, 32, 64);
    write_u64_le(&mut elf, 40, 0);
    write_u32_le(&mut elf, 48, 0);
    write_u16_le(&mut elf, 52, 64);
    write_u16_le(&mut elf, 54, 56);
    write_u16_le(&mut elf, 56, 3);
    write_u16_le(&mut elf, 58, 0);
    write_u16_le(&mut elf, 60, 0);
    write_u16_le(&mut elf, 62, 0);

    // PHDR 0: PT_LOAD (PF_R | PF_X) — trampoline + PVH note + 75,205 B Lean-proved kernels (16 kernels!)
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, NOS10_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 40, NOS10_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W) — page tables + GDT/IDT + config + BSS + guard + stack
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, NOS10_RW_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph1 + 16, NOS10_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 24, NOS10_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 32, NOS10_RW_LOAD_FILESZ as u64);
    write_u64_le(&mut elf, ph1 + 40, NOS10_RW_LOAD_MEMSZ as u64);
    write_u64_le(&mut elf, ph1 + 48, PAGE_SIZE as u64);

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY
    let ph2 = ph1 + 56;
    write_u32_le(&mut elf, ph2, PT_NOTE);
    write_u32_le(&mut elf, ph2 + 4, PF_R);
    write_u64_le(&mut elf, ph2 + 8, PVH_NOTE_FILE_OFFSET);
    write_u64_le(&mut elf, ph2 + 16, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 24, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 32, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 40, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 48, 4);

    // PT_LOAD[0] RX payload: int3 trap sled, then trampoline + PVH note + all 9 Lean-proved kernel slots
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + NOS10_RX_LOAD_SIZE;
    elf[rx_start..rx_end].fill(0xcc);
    elf[rx_start..rx_start + p.trampoline.len()].copy_from_slice(p.trampoline);

    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4);
    write_u32_le(&mut elf, note_off + 4, 4);
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY);
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    for (off_in_rx, bytes) in [
        (KERNEL_TEXT_OFFSET_IN_RX, p.verified_kernel),
        (NOS4_NET_FRAME_OFFSET_IN_RX, p.net_frame_kernel),
        (NOS4_BLK_RING_OFFSET_IN_RX, p.blk_ring_kernel),
        (NOS7_BLAKE3_AUTH_OFFSET_IN_RX, p.blake3_auth_kernel),
        (NOS7_CAP_POLICY_OFFSET_IN_RX, p.cap_policy_kernel),
        (NOS7_SMP_SCHED_CODE_OFFSET_IN_RX, p.smp_sched_kernel),
        (NOS10_AEAD_CHACHA_OFFSET_IN_RX, p.aead_chacha_kernel),
        (NOS10_MERKLE_CAFS_OFFSET_IN_RX, p.merkle_cafs_kernel),
        (NOS10_GOSSIP_PEER_OFFSET_IN_RX, p.gossip_peer_kernel),
    ] {
        let dst = rx_start + off_in_rx;
        elf[dst..dst + bytes.len()].copy_from_slice(bytes);
    }

    let rw_start = NOS10_RW_LOAD_FILE_OFFSET as usize;
    let rw_end = rw_start + NOS10_RW_LOAD_FILESZ;
    populate_nos10_static_wx_page_tables_gdt_idt_cfg(
        &mut elf[rw_start..rw_end],
        p.idt_stubs_off,
        p.cfg_page,
    );

    Ok(elf)
}

/// Fail-closed post-emission loader-view, W^X, 9-slot (16-kernel) BLAKE3, and 64-bit IDT self-audit for NOS-10.
fn audit_nos10_pvh_elf(elf_bytes: &[u8], p: &Nos10ElfPayloads<'_>) -> Result<(), CallError> {
    if elf_bytes.len() < 64
        || elf_bytes[0..4] != ELF_MAGIC
        || elf_bytes[4] != ELFCLASS64
        || elf_bytes[5] != ELFDATA2LSB
        || elf_bytes[6] != EV_CURRENT
        || read_u16_le(elf_bytes, 16)? != ET_EXEC
        || read_u16_le(elf_bytes, 18)? != EM_X86_64
        || read_u64_le(elf_bytes, 24)? != RX_LOAD_VADDR
    {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "invalid NOS-10 ELF64 header",
        ));
    }

    let phoff = read_u64_le(elf_bytes, 32)? as usize;
    let phentsize = read_u16_le(elf_bytes, 54)? as usize;
    let phnum = read_u16_le(elf_bytes, 56)? as usize;
    if phentsize != 56 || phnum != 3 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_AUDIT",
            "unexpected NOS-10 program header count",
        ));
    }

    let mut rx_file_off: Option<usize> = None;
    let mut rw_file_off: Option<usize> = None;
    let mut pvh_entry32: Option<u32> = None;

    for idx in 0..phnum {
        let base = phoff + idx * phentsize;
        let p_type = read_u32_le(elf_bytes, base)?;
        let p_flags = read_u32_le(elf_bytes, base + 4)?;
        let p_offset = read_u64_le(elf_bytes, base + 8)?;
        let p_vaddr = read_u64_le(elf_bytes, base + 16)?;
        let p_paddr = read_u64_le(elf_bytes, base + 24)?;
        let p_filesz = read_u64_le(elf_bytes, base + 32)?;
        let p_memsz = read_u64_le(elf_bytes, base + 40)?;
        let file_end = (p_offset as usize)
            .checked_add(p_filesz as usize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "segment range overflow"))?;
        if file_end > elf_bytes.len() {
            return Err(CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                "NOS-10 segment exceeds ELF bounds",
            ));
        }

        match p_type {
            PT_LOAD => {
                if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                    return Err(CallError::new(
                        "E_PURE_OS_WX_VIOLATION",
                        format!("NOS-10 PT_LOAD[{idx}] violates W^X"),
                    ));
                }
                if p_vaddr != p_paddr || p_memsz < p_filesz {
                    return Err(CallError::new(
                        "E_PURE_OS_ELF_AUDIT",
                        format!("NOS-10 PT_LOAD[{idx}] failed identity/size check"),
                    ));
                }
                if (p_flags & PF_X) != 0 && p_vaddr == RX_LOAD_VADDR {
                    rx_file_off = Some(p_offset as usize);
                } else if (p_flags & PF_W) != 0 && p_vaddr == NOS10_PML4_VADDR {
                    rw_file_off = Some(p_offset as usize);
                }
            }
            PT_NOTE => {
                let note = &elf_bytes[p_offset as usize..file_end];
                if note.len() >= 20
                    && read_u32_le(note, 0)? == 4
                    && read_u32_le(note, 4)? == 4
                    && read_u32_le(note, 8)? == XEN_ELFNOTE_PHYS32_ENTRY
                    && &note[12..16] == XEN_NOTE_OWNER
                {
                    pvh_entry32 = Some(read_u32_le(note, 16)?);
                }
            }
            _ => {}
        }
    }

    if pvh_entry32 != Some(RX_LOAD_VADDR as u32) {
        return Err(CallError::new(
            "E_PURE_OS_MISSING_PVH_NOTE",
            "missing or invalid NOS-10 XEN_ELFNOTE_PHYS32_ENTRY",
        ));
    }

    let rx_off = rx_file_off
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "missing NOS-10 RX segment"))?;
    let rw_off = rw_file_off
        .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "missing NOS-10 RW segment"))?;

    // Verify all 9 Lean-proved kernel slots (16 kernels total = 75,205 B) & BLAKE3 digests inside PT_LOAD[0]
    let checks: [(&str, usize, &[u8], &str); 9] = [
        (
            "os_pure_kernel",
            KERNEL_TEXT_OFFSET_IN_RX,
            p.verified_kernel,
            EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3,
        ),
        (
            "os_net_frame",
            NOS4_NET_FRAME_OFFSET_IN_RX,
            p.net_frame_kernel,
            EXPECTED_OS_NET_FRAME_RAW_TEXT_BLAKE3,
        ),
        (
            "os_virtio_blk_ring",
            NOS4_BLK_RING_OFFSET_IN_RX,
            p.blk_ring_kernel,
            EXPECTED_OS_VIRTIO_BLK_RING_RAW_TEXT_BLAKE3,
        ),
        (
            "os_blake3_auth",
            NOS7_BLAKE3_AUTH_OFFSET_IN_RX,
            p.blake3_auth_kernel,
            EXPECTED_OS_BLAKE3_AUTH_RAW_TEXT_BLAKE3,
        ),
        (
            "os_cap_policy",
            NOS7_CAP_POLICY_OFFSET_IN_RX,
            p.cap_policy_kernel,
            EXPECTED_OS_CAP_POLICY_RAW_TEXT_BLAKE3,
        ),
        (
            "os_smp_sched",
            NOS7_SMP_SCHED_CODE_OFFSET_IN_RX,
            p.smp_sched_kernel,
            EXPECTED_OS_SMP_SCHED_RAW_TEXT_BLAKE3,
        ),
        (
            "os_aead_chacha",
            NOS10_AEAD_CHACHA_OFFSET_IN_RX,
            p.aead_chacha_kernel,
            EXPECTED_OS_AEAD_CHACHA_RAW_TEXT_BLAKE3,
        ),
        (
            "os_merkle_cafs",
            NOS10_MERKLE_CAFS_OFFSET_IN_RX,
            p.merkle_cafs_kernel,
            EXPECTED_OS_MERKLE_CAFS_RAW_TEXT_BLAKE3,
        ),
        (
            "os_gossip_peer",
            NOS10_GOSSIP_PEER_OFFSET_IN_RX,
            p.gossip_peer_kernel,
            EXPECTED_OS_GOSSIP_PEER_RAW_TEXT_BLAKE3,
        ),
    ];
    for (name, off_in_rx, expected, expected_b3) in checks {
        let start = rx_off + off_in_rx;
        let payload = &elf_bytes[start..start + expected.len()];
        if payload != expected || blake3::hash(payload).to_hex().as_str() != expected_b3 {
            return Err(CallError::new(
                "E_PURE_OS_PAYLOAD_MISMATCH",
                format!("NOS-10 {name} payload or BLAKE3 mismatch in PT_LOAD[0]"),
            ));
        }
    }

    // Verify static 4 KiB W^X PTEs + P=0 stack guard page
    let pt_off = rw_off + 3 * PAGE_SIZE;
    for i in 0..NOS10_RX_LOAD_PAGES {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) != 0 || (pte & PTE_NX) != 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-10 RX page {i} PTE 0x{pte:016x} failed strict P=1,RW=0,NX=0"),
            ));
        }
    }
    for i in NOS10_RX_LOAD_PAGES..NOS10_STACK_GUARD_PAGE_IDX {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-10 RW page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1"),
            ));
        }
    }
    let guard_pte = read_u64_le(elf_bytes, pt_off + NOS10_STACK_GUARD_PAGE_IDX * 8)?;
    if (guard_pte & PTE_PRESENT) != 0 {
        return Err(CallError::new(
            "E_PURE_OS_GUARD_PAGE",
            format!("NOS-10 stack guard page PTE 0x{guard_pte:016x} MUST be unmapped (P=0)"),
        ));
    }
    for i in (NOS10_STACK_GUARD_PAGE_IDX + 1)..(NOS10_RX_LOAD_PAGES + NOS10_RW_LOAD_MEM_PAGES) {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) == 0 || (pte & PTE_NX) == 0 {
            return Err(CallError::new(
                "E_PURE_OS_PAGETABLE_WX",
                format!("NOS-10 stack page {i} PTE 0x{pte:016x} failed strict P=1,RW=1,NX=1"),
            ));
        }
    }

    // Verify all 32 64-bit IDT gates
    let idt_off = rw_off + 4 * PAGE_SIZE + 0x100;
    for vec in 0..NOS4_IDT_VECTORS {
        let gate = idt_off + vec * 16;
        let lo = u64::from(read_u16_le(elf_bytes, gate)?);
        let sel = read_u16_le(elf_bytes, gate + 2)?;
        let attr = elf_bytes[gate + 5];
        let mid = u64::from(read_u16_le(elf_bytes, gate + 6)?);
        let hi = u64::from(read_u32_le(elf_bytes, gate + 8)?);
        let target = lo | (mid << 16) | (hi << 32);
        let expected_target = RX_LOAD_VADDR + (p.idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        if sel != 0x0008 || attr != 0x8e || target != expected_target {
            return Err(CallError::new(
                "E_PURE_OS_IDT_AUDIT",
                format!(
                    "NOS-10 IDT vector {vec} invalid (sel=0x{sel:x}, attr=0x{attr:x}, target=0x{target:x})"
                ),
            ));
        }
    }

    Ok(())
}

// ============================================================================
// 4D2. Round 5 Track 3 (`--r5-hw`) Static 4 KiB W^X Page Tables + PVH ELF64
// ============================================================================

struct R5HwElfPayloads<'a> {
    trampoline: &'a [u8],
    verified_kernel: &'a [u8],
    blake3_auth_kernel: &'a [u8],
    nvme_queue_kernel: &'a [u8],
    gpu_compositor_kernel: &'a [u8],
    cfg_page: &'a [u8; PAGE_SIZE],
    idt_stubs_off: usize,
    irq0_off: usize,
    irq_spurious_off: usize,
}

fn r5_hw_idt_target(p: &R5HwElfPayloads<'_>, vec: usize) -> u64 {
    let off = if vec < NOS4_IDT_VECTORS {
        p.idt_stubs_off + nos4_idt_stub_delta(vec)
    } else if vec == 0x20 {
        p.irq0_off
    } else {
        p.irq_spurious_off
    };
    RX_LOAD_VADDR + off as u64
}

fn populate_r5_hw_static_wx_page_tables_gdt_idt_cfg(
    rw_segment: &mut [u8],
    p: &R5HwElfPayloads<'_>,
) {
    debug_assert_eq!(rw_segment.len(), R5_RW_LOAD_FILESZ);

    // Page 0: PML4 -> PDPT
    write_u64_le(rw_segment, 0, R5_PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);
    // Page 1: PDPT -> PD
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        R5_PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );
    // Page 2: PD (0..2 MiB RW+NX 2 MiB; 2..4 MiB -> 4 KiB PT)
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        R5_PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3: 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..15 (0x0020_0000..0x0020_F000): strict R+X (P=1, RW=0, NX=0)
    for i in 0..R5_RX_LOAD_PAGES {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // Pages 15..48 (0x0020_F000..0x0023_0000): strict R+W+NX
    for i in R5_RX_LOAD_PAGES..R5_STACK_GUARD_PAGE_IDX {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Page 48 (0x0023_0000): UNMAPPED P=0 hardware stack guard page
    write_u64_le(rw_segment, pt_off + R5_STACK_GUARD_PAGE_IDX * 8, 0);

    // Pages 49..53 (0x0023_1000..0x0023_5000): 16 KiB Ring-0 stack, strict R+W+NX
    for i in (R5_STACK_GUARD_PAGE_IDX + 1)..(R5_RX_LOAD_PAGES + R5_RW_LOAD_MEM_PAGES) {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4: 64-bit GDT + GDTR + IDTR + 48-entry 64-bit IDT (0..31 exceptions + 32 IRQ0 + 33..47 PIC)
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000);
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff);
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff);
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, R5_GDT_VADDR);
    write_u16_le(
        rw_segment,
        gdt_off + 0x28,
        (R5_IDT_VECTORS * 16 - 1) as u16,
    );
    write_u64_le(rw_segment, gdt_off + 0x2a, R5_IDT_VADDR);

    for vec in 0..R5_IDT_VECTORS {
        let handler_vaddr = r5_hw_idt_target(p, vec);
        let off = gdt_off + 0x100 + vec * 16;
        write_u16_le(rw_segment, off, (handler_vaddr & 0xffff) as u16);
        write_u16_le(rw_segment, off + 2, 0x0008);
        rw_segment[off + 4] = 0x00;
        rw_segment[off + 5] = 0x8e;
        write_u16_le(rw_segment, off + 6, ((handler_vaddr >> 16) & 0xffff) as u16);
        write_u32_le(rw_segment, off + 8, (handler_vaddr >> 32) as u32);
        write_u32_le(rw_segment, off + 12, 0);
    }

    // Page 5: R5-HW static config page (RW+NX)
    rw_segment[5 * PAGE_SIZE..6 * PAGE_SIZE].copy_from_slice(p.cfg_page);
}

fn emit_r5_hw_pvh_elf64(p: &R5HwElfPayloads<'_>) -> Result<Vec<u8>, CallError> {
    if p.trampoline.len() > MAX_NOS7_TRAMPOLINE_BYTES || p.trampoline.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!(
                "R5-HW trampoline size {} exceeds page-0 budget",
                p.trampoline.len()
            ),
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + p.verified_kernel.len() > R5_BLAKE3_AUTH_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "os_pure_kernel overflows into os_blake3_auth page",
        ));
    }
    if p.blake3_auth_kernel.len() > PAGE_SIZE
        || p.nvme_queue_kernel.len() > PAGE_SIZE
        || p.gpu_compositor_kernel.len() > PAGE_SIZE
    {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "R5-HW extra Lean-proved kernel exceeds 4 KiB page slot",
        ));
    }

    let mut elf = vec![0u8; R5_ELF_TOTAL_BYTES];

    // ELF64 Header (64 B)
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    write_u16_le(&mut elf, 16, ET_EXEC);
    write_u16_le(&mut elf, 18, EM_X86_64);
    write_u32_le(&mut elf, 20, 1);
    write_u64_le(&mut elf, 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, 32, 64);
    write_u64_le(&mut elf, 40, 0);
    write_u32_le(&mut elf, 48, 0);
    write_u16_le(&mut elf, 52, 64);
    write_u16_le(&mut elf, 54, 56);
    write_u16_le(&mut elf, 56, 3);

    // PHDR 0: PT_LOAD (PF_R | PF_X) — trampoline + PVH note + 52,610 B Lean-proved kernels (11 kernels)
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, R5_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 40, R5_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W) — page tables + GDT/IDT + config + BSS + guard + stack
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, R5_RW_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph1 + 16, R5_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 24, R5_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 32, R5_RW_LOAD_FILESZ as u64);
    write_u64_le(&mut elf, ph1 + 40, R5_RW_LOAD_MEMSZ as u64);
    write_u64_le(&mut elf, ph1 + 48, PAGE_SIZE as u64);

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY
    let ph2 = ph1 + 56;
    write_u32_le(&mut elf, ph2, PT_NOTE);
    write_u32_le(&mut elf, ph2 + 4, PF_R);
    write_u64_le(&mut elf, ph2 + 8, PVH_NOTE_FILE_OFFSET);
    write_u64_le(&mut elf, ph2 + 16, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 24, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 32, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 40, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 48, 4);

    // PT_LOAD[0] RX payload: int3 trap sled, then trampoline + PVH note + 4 Lean-proved kernel slots
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + R5_RX_LOAD_SIZE;
    elf[rx_start..rx_end].fill(0xcc);
    elf[rx_start..rx_start + p.trampoline.len()].copy_from_slice(p.trampoline);

    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4);
    write_u32_le(&mut elf, note_off + 4, 4);
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY);
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    for (off_in_rx, bytes) in [
        (KERNEL_TEXT_OFFSET_IN_RX, p.verified_kernel),
        (R5_BLAKE3_AUTH_OFFSET_IN_RX, p.blake3_auth_kernel),
        (R5_NVME_QUEUE_OFFSET_IN_RX, p.nvme_queue_kernel),
        (R5_GPU_COMPOSITOR_OFFSET_IN_RX, p.gpu_compositor_kernel),
    ] {
        let dst = rx_start + off_in_rx;
        elf[dst..dst + bytes.len()].copy_from_slice(bytes);
    }

    let rw_start = R5_RW_LOAD_FILE_OFFSET as usize;
    let rw_end = rw_start + R5_RW_LOAD_FILESZ;
    populate_r5_hw_static_wx_page_tables_gdt_idt_cfg(&mut elf[rw_start..rw_end], p);

    Ok(elf)
}

/// Fail-closed post-emission loader-view, W^X, 4-slot (11-kernel) BLAKE3, and 48-vector 64-bit IDT self-audit for R5-HW.
fn audit_r5_hw_pvh_elf(elf_bytes: &[u8], p: &R5HwElfPayloads<'_>) -> Result<(), CallError> {
    const PT_DYNAMIC: u32 = 2;
    const PT_INTERP: u32 = 3;

    if elf_bytes.len() != R5_ELF_TOTAL_BYTES {
        return Err(CallError::new(
            "E_PURE_OS_ELF_SIZE",
            format!(
                "R5-HW ELF size {} != expected {}",
                elf_bytes.len(),
                R5_ELF_TOTAL_BYTES
            ),
        ));
    }
    if elf_bytes[0..4] != ELF_MAGIC
        || elf_bytes[4] != ELFCLASS64
        || elf_bytes[5] != ELFDATA2LSB
        || elf_bytes[6] != EV_CURRENT
    {
        return Err(CallError::new("E_PURE_OS_ELF_HEADER", "invalid ELF64 header"));
    }
    if read_u16_le(elf_bytes, 16)? != ET_EXEC || read_u16_le(elf_bytes, 18)? != EM_X86_64 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_HEADER",
            "R5-HW ELF must be static ET_EXEC + EM_X86_64",
        ));
    }
    if read_u64_le(elf_bytes, 24)? != RX_LOAD_VADDR {
        return Err(CallError::new(
            "E_PURE_OS_ELF_HEADER",
            "R5-HW ELF unexpected e_entry (expected RX_LOAD_VADDR)",
        ));
    }

    let phoff = read_u64_le(elf_bytes, 32)? as usize;
    let phentsize = read_u16_le(elf_bytes, 54)? as usize;
    let phnum = read_u16_le(elf_bytes, 56)? as usize;
    if phentsize != 56 || phnum != 3 {
        return Err(CallError::new(
            "E_PURE_OS_ELF_PHNUM",
            format!("expected 3 program headers of 56 B, got {phnum} x {phentsize} B"),
        ));
    }

    let mut phys_load_ranges: Vec<(u64, u64)> = Vec::new();
    let mut exec_load_segs: Vec<(u64, u64, usize)> = Vec::new();
    let mut rw_load_segs: Vec<(u64, u64, usize)> = Vec::new();

    for i in 0..phnum {
        let off = phoff
            .checked_add(i * phentsize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "phdr offset overflow"))?;
        let p_type = read_u32_le(elf_bytes, off)?;
        let p_flags = read_u32_le(elf_bytes, off + 4)?;
        let p_offset = read_u64_le(elf_bytes, off + 8)?;
        let p_vaddr = read_u64_le(elf_bytes, off + 16)?;
        let p_paddr = read_u64_le(elf_bytes, off + 24)?;
        let p_filesz = read_u64_le(elf_bytes, off + 32)?;
        let p_memsz = read_u64_le(elf_bytes, off + 40)?;
        let p_align = read_u64_le(elf_bytes, off + 48)?;

        if p_type == PT_DYNAMIC || p_type == PT_INTERP {
            return Err(CallError::new(
                "E_PURE_OS_DYNAMIC_FORBIDDEN",
                format!("R5-HW static PVH ELF forbids PT_DYNAMIC/PT_INTERP (p_type={p_type})"),
            ));
        }

        let file_end = (p_offset as usize)
            .checked_add(p_filesz as usize)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "segment file range overflow"))?;
        if file_end > elf_bytes.len() {
            return Err(CallError::new(
                "E_PURE_OS_ELF_AUDIT",
                format!("segment {i} exceeds ELF file bounds"),
            ));
        }

        if p_type == PT_LOAD {
            if (p_flags & (PF_W | PF_X)) == (PF_W | PF_X) {
                return Err(CallError::new(
                    "E_PURE_OS_WX_VIOLATION",
                    format!("PT_LOAD[{i}] has W+X flags 0x{p_flags:x}"),
                ));
            }
            if p_paddr != p_vaddr
                || !p_vaddr.is_multiple_of(PAGE_SIZE as u64)
                || !p_offset.is_multiple_of(PAGE_SIZE as u64)
                || p_align != PAGE_SIZE as u64
                || p_memsz < p_filesz
            {
                return Err(CallError::new(
                    "E_PURE_OS_ELF_AUDIT",
                    format!("PT_LOAD[{i}] failed identity p_paddr==p_vaddr / alignment / size check"),
                ));
            }
            let p_end = p_paddr
                .checked_add(p_memsz)
                .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "p_paddr + p_memsz overflow"))?;
            for &(prev_lo, prev_hi) in &phys_load_ranges {
                if p_paddr < prev_hi && prev_lo < p_end {
                    return Err(CallError::new(
                        "E_PURE_OS_ELF_AUDIT",
                        format!("PT_LOAD[{i}] physical range overlaps previous PT_LOAD"),
                    ));
                }
            }
            phys_load_ranges.push((p_paddr, p_end));

            let v_file_end = p_vaddr
                .checked_add(p_filesz)
                .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", "p_vaddr + p_filesz overflow"))?;
            if (p_flags & PF_X) != 0 {
                exec_load_segs.push((p_vaddr, v_file_end, p_offset as usize));
            } else if (p_flags & PF_W) != 0 {
                rw_load_segs.push((p_vaddr, v_file_end, p_offset as usize));
            }
        }
    }

    // Resolve each kernel slot strictly through the validated executable PT_LOAD table (never hardcoded file offsets)
    let resolve_vaddr_slice = |segs: &[(u64, u64, usize)], vaddr: u64, len: usize, label: &str| -> Result<&[u8], CallError> {
        let end_vaddr = vaddr
            .checked_add(len as u64)
            .ok_or_else(|| CallError::new("E_PURE_OS_ELF_AUDIT", format!("{label} vaddr overflow")))?;
        let &(seg_lo, _seg_hi, seg_file_off) = segs
            .iter()
            .find(|&&(lo, hi, _)| vaddr >= lo && end_vaddr <= hi)
            .ok_or_else(|| {
                CallError::new(
                    "E_PURE_OS_ELF_AUDIT",
                    format!("R5-HW validated PT_LOAD table missing {label} at 0x{vaddr:08x}"),
                )
            })?;
        let file_off = seg_file_off + (vaddr - seg_lo) as usize;
        Ok(&elf_bytes[file_off..file_off + len])
    };

    for (label, vaddr, expected) in [
        ("os_pure_kernel", KERNEL_TEXT_VADDR, p.verified_kernel),
        ("os_blake3_auth", R5_BLAKE3_AUTH_VADDR, p.blake3_auth_kernel),
        ("os_nvme_queue", R5_NVME_QUEUE_VADDR, p.nvme_queue_kernel),
        ("os_gpu_compositor", R5_GPU_COMPOSITOR_VADDR, p.gpu_compositor_kernel),
    ] {
        let actual = resolve_vaddr_slice(&exec_load_segs, vaddr, expected.len(), label)?;
        if blake3::hash(actual) != blake3::hash(expected) {
            return Err(CallError::new(
                "E_PURE_OS_PAYLOAD_MISMATCH",
                format!("R5-HW loader-view {label} at 0x{vaddr:08x} failed BLAKE3 self-audit"),
            ));
        }
    }

    // Verify strict 4 KiB W^X page tables + P=0 stack guard page via validated RW PT_LOAD
    let pt_bytes = resolve_vaddr_slice(&rw_load_segs, R5_PT_VADDR, PAGE_SIZE, "R5_PT")?;
    for i in 0..R5_RX_LOAD_PAGES {
        let pte = read_u64_le(pt_bytes, i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) != 0 || (pte & PTE_NX) != 0 {
            return Err(CallError::new(
                "E_PURE_OS_PT_WX",
                format!("R5-HW RX page {i} PTE 0x{pte:016x} violates strict R+X"),
            ));
        }
    }
    let guard_pte = read_u64_le(pt_bytes, R5_STACK_GUARD_PAGE_IDX * 8)?;
    if guard_pte != 0 {
        return Err(CallError::new(
            "E_PURE_OS_GUARD_PAGE",
            format!("R5-HW stack guard page PTE 0x{guard_pte:016x} must be 0"),
        ));
    }

    // Verify all 48 64-bit IDT gates (0..31 exceptions + 32 PIT IRQ0 + 33..47 PIC) via validated RW PT_LOAD
    let idt_bytes = resolve_vaddr_slice(&rw_load_segs, R5_IDT_VADDR, R5_IDT_VECTORS * 16, "R5_IDT")?;
    for vec in 0..R5_IDT_VECTORS {
        let off = vec * 16;
        let lo = u64::from(read_u16_le(idt_bytes, off)?);
        let sel = read_u16_le(idt_bytes, off + 2)?;
        let attr = idt_bytes[off + 5];
        let mid = u64::from(read_u16_le(idt_bytes, off + 6)?);
        let hi = u64::from(read_u32_le(idt_bytes, off + 8)?);
        let target = lo | (mid << 16) | (hi << 32);
        let expected_target = r5_hw_idt_target(p, vec);
        if sel != 0x0008 || attr != 0x8e || target != expected_target {
            return Err(CallError::new(
                "E_PURE_OS_IDT_AUDIT",
                format!(
                    "R5-HW IDT vector {vec} invalid (sel=0x{sel:x}, attr=0x{attr:x}, target=0x{target:x})"
                ),
            ));
        }
    }

    Ok(())
}

// ============================================================================
// 4E. Zero-C11 Bare-Metal UEFI PE32+ Emitter (`--uefi`)
// ============================================================================

/// Assemble 100% position-independent x86-64 UEFI `efi_main(rcx=ImageHandle, rdx=SystemTable) -> EFI_STATUS`
/// (MS x64 ABI -> System V AMD64 ABI bridge) that boots live under real EDK2/OVMF UEFI firmware:
/// initializes COM1 (`0x3F8`), resolves `.data` `os_world` + `io_buf` via `RIP`-relative `lea`,
/// invokes the embedded `41,219 B` Lean-proved `os_pure_kernel_step` (`BOOT_INIT` + interactive
/// COM1 serial shell loop), prints `NOBLE_UEFI_SHUTDOWN`, and powers off cleanly via ACPI S5
/// (`outw 0x604, 0x2000`) / `SystemTable->RuntimeServices->ResetSystem(EfiResetShutdown=2, 0, 0, NULL)`.
pub fn assemble_uefi_efi_main() -> Result<Vec<u8>, CallError> {
    let mut a = TrampolineAsm::with_capacity(UEFI_KERNEL_OFFSET_IN_TEXT);

    // 1. Prologue: save MS x64 callee-saved regs (rbx, rbp, rdi, rsi, r12..r15).
    //    On entry rsp % 16 == 8; 8 pushes -> rsp % 16 == 8; sub rsp, 40 -> rsp % 16 == 0 + 32 B shadow space.
    a.emit(&[
        0x53, // push rbx
        0x55, // push rbp
        0x57, // push rdi
        0x56, // push rsi
        0x41, 0x54, // push r12
        0x41, 0x55, // push r13
        0x41, 0x56, // push r14
        0x41, 0x57, // push r15
        0x48, 0x83, 0xec, 0x28, // sub rsp, 40
        0x49, 0x89, 0xd7, // mov r15, rdx (save EFI_SYSTEM_TABLE*)
        0xfa, // cli (prevent OVMF timer tick from polling COM1)
        0xfc, // cld (ensure lodsq/lodsb increment rsi)
    ]);

    // 2. RIP-relative pointers to .data: r14 = &os_world, rbp = &io_buf (zero fixed physical addresses!)
    let next_rva_r14 = UEFI_TEXT_RVA + (a.pos() as u32) + 7;
    let disp_r14 = (UEFI_DATA_RVA as i64 - next_rva_r14 as i64) as i32;
    a.emit(&[0x4c, 0x8d, 0x35]); // lea r14, [rip + disp32]
    a.emit_i32(disp_r14);

    let next_rva_rbp = UEFI_TEXT_RVA + (a.pos() as u32) + 7;
    let disp_rbp = ((UEFI_DATA_RVA + 16_384) as i64 - next_rva_rbp as i64) as i32;
    a.emit(&[0x48, 0x8d, 0x2d]); // lea rbp, [rip + disp32]
    a.emit_i32(disp_rbp);

    // 3. Initialize COM1 (0x3F8, 115200 8N1, FIFO enabled) via compact (dl, al) table
    a.emit(&[0x48, 0x8d, 0x35, 0, 0, 0, 0]); // lea rsi, [rip + com1_init_tbl]
    let disp_com1_tbl = a.pos() - 4;
    a.emit(&[0x66, 0xba, 0x00, 0x03]); // mov dx, 0x0300
    a.emit(&[0x6a, 0x07, 0x59]); // push 7; pop rcx
    let com1_loop = a.pos();
    a.emit(&[0xac, 0x88, 0xc2]); // lodsb; mov dl, al
    a.emit(&[0xac, 0xee]); // lodsb; out dx, al
    a.emit_jcc_rel8_to(0xe2, com1_loop)?; // loop com1_loop (exits with rcx == 0!)

    // 4. Boot Init: os_pure_kernel_step(os_world, io_buf, BOOT_INIT=0, arg=0) + drain_tx
    //    (rcx is already 0 from com1_loop!)
    a.emit(&[0x31, 0xd2]); // xor edx, edx (op = 0)
    let call_boot_step = a.emit_call_rel32_placeholder();

    // 5. Main Interactive COM1 Serial Loop (exact parity with PVH trampoline; dh == 0x03 from drain_tx)
    let main_loop = a.pos();
    a.emit(&[0x31, 0xdb]); // xor ebx, ebx (rx_len = 0)

    let rx_wait = a.pos();
    a.emit(&[0xb2, 0xfd, 0xec, 0xa8, 0x01]); // mov dl, 0xfd; in al, dx; test al, 0x01
    a.emit_jcc_rel8_to(0x74, rx_wait)?; // jz rx_wait
    a.emit(&[0xb2, 0xf8, 0xec]); // mov dl, 0xf8; in al, dx
    a.emit(&[0x3c, 0x0d]); // cmp al, '\r'
    a.emit_jcc_rel8_to(0x74, rx_wait)?; // je rx_wait
    a.emit(&[0x3c, 0x0a]); // cmp al, '\n'
    let je_rx_done = a.emit_jcc_rel8_placeholder(0x74); // je rx_done
    a.emit(&[0x80, 0xfb, 0xff]); // cmp bl, 255
    a.emit_jcc_rel8_to(0x73, rx_wait)?; // jae rx_wait
    a.emit(&[0x88, 0x44, 0x1d, 0x08]); // mov [rbp + rbx + 8], al
    a.emit(&[0xff, 0xc3]); // inc ebx
    a.emit_jcc_rel8_to(0xeb, rx_wait)?; // jmp rx_wait

    // rx_done:
    a.patch_rel8_here(je_rx_done)?;
    a.emit(&[0x48, 0x89, 0x5d, 0x00]); // mov [rbp], rbx (io_buf[0] = rx_len)
    a.emit(&[0x6a, 0x01, 0x5a]); // push 1; pop rdx (op = 1 SHELL_STEP)
    a.emit(&[0x89, 0xd9]); // mov ecx, ebx (arg = rx_len)
    let call_shell_step = a.emit_call_rel32_placeholder();
    a.emit(&[0x84, 0xdb]); // test bl, bl (0 = continue, 1 = shutdown)
    a.emit_jcc_rel8_to(0x74, main_loop)?; // jz main_loop

    // 6. Clean UEFI Shutdown: print "NOBLE_UEFI_SHUTDOWN\n", flush COM1, ACPI S5 + ResetSystem
    a.emit(&[0x48, 0x8d, 0x35, 0, 0, 0, 0]); // lea rsi, [rip + shutdown_str]
    let disp_shutdown_str = a.pos() - 4;
    a.emit(&[0xb1, 20]); // mov cl, 20 (rcx == 0 after drain_tx!)
    let call_drain_shutdown = a.emit_call_rel32_placeholder();

    // Flush COM1 transmitter (LSR.TEMT bit 6 == 1)
    a.emit(&[0xb2, 0xfd]); // mov dl, 0xfd (dh == 0x03 from drain_tx_buf)
    let flush_wait = a.pos();
    a.emit(&[0xec, 0xa8, 0x40]); // in al, dx; test al, 0x40 (TEMT)
    a.emit_jcc_rel8_to(0x74, flush_wait)?; // jz flush_wait

    // ACPI S5 poweroff (QEMU PIIX4/Q35)
    a.emit_outw_imm(0x0604, 0x2000);

    // UEFI SystemTable->RuntimeServices->ResetSystem(EfiResetShutdown=2, 0, 0, NULL)
    a.emit(&[
        0x49, 0x8b, 0x47, 0x58, // mov rax, [r15 + 0x58] (RuntimeServices)
        0x6a, 0x02, 0x59, // push 2; pop rcx (EfiResetShutdown = 2)
        0x31, 0xd2, // xor edx, edx (EFI_SUCCESS = 0)
        0x45, 0x31, 0xc0, // xor r8d, r8d (DataSize = 0)
        0x45, 0x31, 0xc9, // xor r9d, r9d (ResetData = NULL)
        0xff, 0x50, 0x68, // call [rax + 0x68] (ResetSystem)
    ]);

    // Fallback halt loop
    let halt_off = a.pos();
    a.emit(&[0xfa, 0xf4]); // cli; hlt
    a.emit_jcc_rel8_to(0xeb, halt_off)?;

    // 7. Helper: step_and_drain(edx=op, rcx=arg) -> ebx=action; drains io_buf[8..8+tx_len] to COM1
    a.patch_call_rel32_here(call_boot_step)?;
    a.patch_call_rel32_here(call_shell_step)?;
    a.emit(&[0x4c, 0x89, 0xf7, 0x48, 0x89, 0xee]); // mov rdi, r14; mov rsi, rbp
    a.emit(&[0x53]); // push rbx (align rsp % 16 == 0 before SysV call!)
    let next_rva_call = UEFI_TEXT_RVA + (a.pos() as u32) + 5;
    let rel_call = (UEFI_KERNEL_RVA as i64 - next_rva_call as i64) as i32;
    a.emit(&[0xe8]); // call rel32 -> UEFI_KERNEL_RVA (`os_pure_kernel_step`)
    a.emit_i32(rel_call);
    a.emit(&[0x5a, 0x89, 0xc3]); // pop rdx; mov ebx, eax (save action)
    a.emit(&[0x48, 0x89, 0xee, 0x48, 0xad, 0x48, 0x91]); // mov rsi, rbp; lodsq; xchg rax, rcx
    a.emit(&[0xb8, 0x00, 0x02, 0x00, 0x00]); // mov eax, 512
    a.emit(&[0x48, 0x39, 0xc1]); // cmp rcx, rax
    a.emit(&[0x48, 0x0f, 0x47, 0xc8]); // cmova rcx, rax

    // Alternate entry: drain_tx_buf(rsi=ptr, rcx=len) -> unconditionally leaves rcx=0, dh=0x03
    a.patch_call_rel32_here(call_drain_shutdown)?;
    a.emit(&[0x66, 0xba, 0xfd, 0x03]); // mov dx, 0x03FD
    let jrcxz_done = a.emit_jcc_rel8_placeholder(0xe3); // jrcxz done
    let tx_loop = a.pos();
    a.emit(&[0xb2, 0xfd, 0xec, 0xa8, 0x20]); // mov dl, 0xfd; in al, dx; test al, 0x20
    a.emit_jcc_rel8_to(0x74, tx_loop)?; // jz tx_loop
    a.emit(&[0xac, 0xb2, 0xf8, 0xee]); // lodsb; mov dl, 0xf8; out dx, al
    a.emit_jcc_rel8_to(0xe2, tx_loop)?; // loop tx_loop
    a.patch_rel8_here(jrcxz_done)?;
    a.emit(&[0xc3]); // ret

    // 8. Embedded read-only data inside `.text` stub slot (strictly R+X, RIP-relative)
    a.patch_call_rel32_here(disp_com1_tbl)?;
    a.emit(&[
        0xf9, 0x00, // IER = 0 (polling mode)
        0xfb, 0x80, // LCR = 0x80 (DLAB = 1)
        0xf8, 0x01, // DLL = 1 (115200 baud)
        0xf9, 0x00, // DLM = 0
        0xfb, 0x03, // LCR = 0x03 (8N1, DLAB = 0)
        0xfa, 0xc7, // FCR = 0xC7 (FIFO enable + clear)
        0xfc, 0x03, // MCR = 0x03 (DTR | RTS)
    ]);

    a.patch_call_rel32_here(disp_shutdown_str)?;
    a.emit(b"NOBLE_UEFI_SHUTDOWN\n");

    if a.code.len() > UEFI_KERNEL_OFFSET_IN_TEXT {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_LAYOUT",
            format!(
                "UEFI efi_main ({} B) exceeds {} B stub slot",
                a.code.len(),
                UEFI_KERNEL_OFFSET_IN_TEXT
            ),
        ));
    }
    Ok(a.code)
}

/// Emit a spec-valid, strict W^X x86-64 UEFI PE32+ executable (`*.efi`) directly in pure Rust
/// (**0 C11, 0 Clang, 0 `lld-link`**) embedding the `41,219 B` Lean-proved `os_pure_kernel_step`.
pub fn emit_uefi_pe32_plus(efi_main: &[u8], verified_kernel: &[u8]) -> Result<Vec<u8>, CallError> {
    if efi_main.len() > UEFI_KERNEL_OFFSET_IN_TEXT {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_LAYOUT",
            "efi_main exceeds 0x100 slot",
        ));
    }
    if verified_kernel.len() != EXPECTED_PURE_OS_KERNEL_LEN {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_LAYOUT",
            format!(
                "verified kernel len {} != expected {}",
                verified_kernel.len(),
                EXPECTED_PURE_OS_KERNEL_LEN
            ),
        ));
    }

    let mut pe = vec![0u8; UEFI_PE_TOTAL_BYTES];

    // 1. DOS Header (0x00..0x40): "MZ" + e_lfanew = 0x80
    write_u16_le(&mut pe, 0x00, UEFI_PE_DOS_MAGIC);
    write_u32_le(&mut pe, 0x3c, UEFI_PE_LFANEW);

    // 2. PE Signature (0x80..0x84): "PE\0\0"
    let pe_off = UEFI_PE_LFANEW as usize;
    pe[pe_off..pe_off + 4].copy_from_slice(&UEFI_PE_SIGNATURE);

    // 3. COFF File Header (0x84..0x98, 20 B)
    let coff = pe_off + 4;
    write_u16_le(&mut pe, coff, UEFI_COFF_MACHINE_AMD64); // Machine = AMD64
    write_u16_le(&mut pe, coff + 2, 2); // NumberOfSections = 2 (.text, .data)
    write_u32_le(&mut pe, coff + 4, 0); // TimeDateStamp = 0 (deterministic)
    write_u32_le(&mut pe, coff + 8, 0); // PointerToSymbolTable
    write_u32_le(&mut pe, coff + 12, 0); // NumberOfSymbols
    write_u16_le(&mut pe, coff + 16, 240); // SizeOfOptionalHeader = 240 (PE32+ + 16 data dirs)
    write_u16_le(&mut pe, coff + 18, UEFI_COFF_CHARACTERISTICS);

    // 4. Optional Header PE32+ (0x98..0x188, 240 B)
    let opt = coff + 20;
    write_u16_le(&mut pe, opt, UEFI_OPT_MAGIC_PE32_PLUS); // Magic = 0x020B
    pe[opt + 2] = 1; // MajorLinkerVersion
    pe[opt + 3] = 0; // MinorLinkerVersion
    write_u32_le(&mut pe, opt + 4, UEFI_TEXT_RAW_SIZE); // SizeOfCode
    write_u32_le(&mut pe, opt + 8, UEFI_DATA_RAW_SIZE); // SizeOfInitializedData
    write_u32_le(&mut pe, opt + 12, 0); // SizeOfUninitializedData
    write_u32_le(&mut pe, opt + 16, UEFI_TEXT_RVA); // AddressOfEntryPoint = 0x1000
    write_u32_le(&mut pe, opt + 20, UEFI_TEXT_RVA); // BaseOfCode = 0x1000
    write_u64_le(&mut pe, opt + 24, UEFI_IMAGE_BASE); // ImageBase
    write_u32_le(&mut pe, opt + 32, UEFI_SECTION_ALIGNMENT); // SectionAlignment = 4096
    write_u32_le(&mut pe, opt + 36, UEFI_FILE_ALIGNMENT); // FileAlignment = 512
    write_u16_le(&mut pe, opt + 44, 1); // MajorImageVersion
    write_u32_le(&mut pe, opt + 56, UEFI_SIZE_OF_IMAGE); // SizeOfImage
    write_u32_le(&mut pe, opt + 60, UEFI_SIZE_OF_HEADERS); // SizeOfHeaders = 512
    write_u32_le(&mut pe, opt + 64, 0); // CheckSum
    write_u16_le(&mut pe, opt + 68, UEFI_SUBSYSTEM_EFI_APPLICATION); // Subsystem = 10 EFI_APPLICATION
    write_u16_le(&mut pe, opt + 70, 0x0100); // DllCharacteristics = NX_COMPAT
    write_u64_le(&mut pe, opt + 72, 0x10000); // SizeOfStackReserve
    write_u64_le(&mut pe, opt + 80, 0x4000); // SizeOfStackCommit
    write_u64_le(&mut pe, opt + 88, 0x10000); // SizeOfHeapReserve
    write_u64_le(&mut pe, opt + 96, 0x1000); // SizeOfHeapCommit
    write_u32_le(&mut pe, opt + 104, 0); // LoaderFlags
    write_u32_le(&mut pe, opt + 108, 16); // NumberOfRvaAndSizes = 16

    // 5. Section Headers (0x188..0x1D8, 2 * 40 B)
    let sh0 = opt + 240;
    pe[sh0..sh0 + 8].copy_from_slice(b".text\0\0\0");
    write_u32_le(&mut pe, sh0 + 8, UEFI_TEXT_VSIZE);
    write_u32_le(&mut pe, sh0 + 12, UEFI_TEXT_RVA);
    write_u32_le(&mut pe, sh0 + 16, UEFI_TEXT_RAW_SIZE);
    write_u32_le(&mut pe, sh0 + 20, UEFI_TEXT_RAW_OFFSET);
    write_u32_le(&mut pe, sh0 + 36, UEFI_SCN_TEXT_CHARS); // CODE | EXECUTE | READ (NO WRITE!)

    let sh1 = sh0 + 40;
    pe[sh1..sh1 + 8].copy_from_slice(b".data\0\0\0");
    write_u32_le(&mut pe, sh1 + 8, UEFI_DATA_VSIZE);
    write_u32_le(&mut pe, sh1 + 12, UEFI_DATA_RVA);
    write_u32_le(&mut pe, sh1 + 16, UEFI_DATA_RAW_SIZE);
    write_u32_le(&mut pe, sh1 + 20, UEFI_DATA_RAW_OFFSET);
    write_u32_le(&mut pe, sh1 + 36, UEFI_SCN_DATA_CHARS); // INITIALIZED_DATA | READ | WRITE (NO EXECUTE!)

    // 6. `.text` raw section: int3 trap sled + efi_main at +0x000 + Lean-proved os_pure_kernel_step at +0x100
    let text_start = UEFI_TEXT_RAW_OFFSET as usize;
    let text_end = text_start + UEFI_TEXT_RAW_SIZE as usize;
    pe[text_start..text_end].fill(0xcc);
    pe[text_start..text_start + efi_main.len()].copy_from_slice(efi_main);
    let kern_start = text_start + UEFI_KERNEL_OFFSET_IN_TEXT;
    pe[kern_start..kern_start + verified_kernel.len()].copy_from_slice(verified_kernel);

    // 7. `.data` raw section: zero-initialized os_world (16 KiB) + io_buf (4 KiB)
    Ok(pe)
}

/// Fail-closed PE32+ header, strict W^X, and embedded Lean-proved kernel BLAKE3 self-audit for `--uefi`.
pub fn audit_uefi_pe32_plus(pe: &[u8], expected_kernel: &[u8]) -> Result<(), CallError> {
    if pe.len() < UEFI_SIZE_OF_HEADERS as usize {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_AUDIT",
            "UEFI PE32+ image truncated",
        ));
    }
    if read_u16_le(pe, 0x00)? != UEFI_PE_DOS_MAGIC {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_AUDIT",
            "invalid DOS MZ magic",
        ));
    }
    let lfanew = read_u32_le(pe, 0x3c)? as usize;
    if lfanew != UEFI_PE_LFANEW as usize || pe[lfanew..lfanew + 4] != UEFI_PE_SIGNATURE {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_AUDIT",
            "invalid e_lfanew or PE signature",
        ));
    }

    let coff = lfanew + 4;
    let machine = read_u16_le(pe, coff)?;
    let num_sections = read_u16_le(pe, coff + 2)? as usize;
    let opt_size = read_u16_le(pe, coff + 16)? as usize;
    let chars = read_u16_le(pe, coff + 18)?;
    if machine != UEFI_COFF_MACHINE_AMD64
        || num_sections != 2
        || opt_size != 240
        || chars != UEFI_COFF_CHARACTERISTICS
    {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_AUDIT",
            "invalid COFF AMD64 header",
        ));
    }

    let opt = coff + 20;
    let magic = read_u16_le(pe, opt)?;
    let entry_rva = read_u32_le(pe, opt + 16)?;
    let sec_align = read_u32_le(pe, opt + 32)?;
    let file_align = read_u32_le(pe, opt + 36)?;
    let subsystem = read_u16_le(pe, opt + 68)?;
    if magic != UEFI_OPT_MAGIC_PE32_PLUS
        || entry_rva != UEFI_TEXT_RVA
        || sec_align != UEFI_SECTION_ALIGNMENT
        || file_align != UEFI_FILE_ALIGNMENT
        || subsystem != UEFI_SUBSYSTEM_EFI_APPLICATION
    {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_AUDIT",
            "invalid PE32+ Optional Header or non-EFI_APPLICATION subsystem",
        ));
    }

    let mut text_raw_off: Option<usize> = None;
    let mut saw_data = false;
    for idx in 0..num_sections {
        let sh = opt + opt_size + idx * 40;
        let name = &pe[sh..sh + 8];
        let raw_size = read_u32_le(pe, sh + 16)? as usize;
        let raw_ptr = read_u32_le(pe, sh + 20)? as usize;
        let scn_chars = read_u32_le(pe, sh + 36)?;

        if raw_ptr
            .checked_add(raw_size)
            .is_none_or(|end| end > pe.len())
        {
            return Err(CallError::new(
                "E_PURE_OS_UEFI_AUDIT",
                "PE32+ section exceeds image bounds",
            ));
        }
        // Strict W^X across every section!
        if (scn_chars & (UEFI_SCN_MEM_WRITE | UEFI_SCN_MEM_EXECUTE))
            == (UEFI_SCN_MEM_WRITE | UEFI_SCN_MEM_EXECUTE)
        {
            return Err(CallError::new(
                "E_PURE_OS_UEFI_WX_VIOLATION",
                format!("PE32+ section {idx} violates strict W^X"),
            ));
        }
        if name == b".text\0\0\0" {
            if scn_chars != UEFI_SCN_TEXT_CHARS {
                return Err(CallError::new(
                    "E_PURE_OS_UEFI_WX_VIOLATION",
                    ".text section must be strictly CODE | EXECUTE | READ (no WRITE)",
                ));
            }
            text_raw_off = Some(raw_ptr);
        } else if name == b".data\0\0\0" {
            if scn_chars != UEFI_SCN_DATA_CHARS {
                return Err(CallError::new(
                    "E_PURE_OS_UEFI_WX_VIOLATION",
                    ".data section must be strictly INITIALIZED_DATA | READ | WRITE (no EXECUTE)",
                ));
            }
            saw_data = true;
        }
    }

    let text_off = text_raw_off
        .ok_or_else(|| CallError::new("E_PURE_OS_UEFI_AUDIT", "missing .text section"))?;
    if !saw_data {
        return Err(CallError::new(
            "E_PURE_OS_UEFI_AUDIT",
            "missing .data section",
        ));
    }

    let kern_start = text_off + UEFI_KERNEL_OFFSET_IN_TEXT;
    let payload = &pe[kern_start..kern_start + expected_kernel.len()];
    if payload != expected_kernel
        || blake3::hash(payload).to_hex().as_str() != EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3
    {
        return Err(CallError::new(
            "E_PURE_OS_PAYLOAD_MISMATCH",
            "UEFI PE32+ .text os_pure_kernel_step payload or BLAKE3 mismatch",
        ));
    }

    Ok(())
}

// ============================================================================
// 5. Public Entrypoints
// ============================================================================

/// Compile all 8 verified Pure Noble OS kernels and assemble the complete zero-C11,
/// zero-Clang, zero-`ld.lld` PVH ELF64 image in memory (NOS-3 backwards-compatible mode).
pub fn build_pure_noble_os_image() -> Result<CompiledPureNobleOsImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, linked_text_blake3, callees) =
        compile_pure_os_kernel_bytes()?;
    let trampoline_bytes = assemble_pvh_trampoline()?;
    let elf_bytes = emit_pvh_elf64(&trampoline_bytes, &verified_kernel_bytes)?;
    audit_pure_noble_os_pvh_elf(&elf_bytes, &verified_kernel_bytes)?;
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    Ok(CompiledPureNobleOsImage {
        elf_bytes,
        trampoline_bytes,
        verified_kernel_bytes,
        net_frame_kernel_bytes: None,
        blk_ring_kernel_bytes: None,
        blake3_auth_kernel_bytes: None,
        cap_policy_kernel_bytes: None,
        smp_sched_kernel_bytes: None,
        aead_chacha_kernel_bytes: None,
        merkle_cafs_kernel_bytes: None,
        gossip_peer_kernel_bytes: None,
        nvme_queue_kernel_bytes: None,
        gpu_compositor_kernel_bytes: None,
        raw_linked_text_blake3,
        linked_text_blake3,
        elf_blake3,
        virtio_blk_driver_enabled: false,
        virtio_net_mesh_enabled: false,
        boot_rx_self_verify_enabled: false,
        crypto_mesh_auth_enabled: false,
        noble_core_policy_enabled: false,
        code_over_wire_wx_enabled: false,
        smp_sched_enabled: false,
        nvme_driver_enabled: false,
        gpu_framebuffer_enabled: false,
        timer_irq_preemption_enabled: false,
        idt_vectors: 0,
        callees,
    })
}

/// Compile all 10 verified Pure Noble OS kernels (`48,444 B` Lean-proved machine code) and assemble
/// the NOS-4 zero-C11, zero-Clang, zero-`ld.lld` PVH ELF64 image with 64-bit IDT + VirtIO-blk
/// persistent CAFS + VirtIO-net UDP `4242` `NMSH v1` live mesh.
pub fn build_pure_noble_os_virtio_image() -> Result<CompiledPureNobleOsImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, linked_text_blake3, mut callees) =
        compile_pure_os_kernel_bytes()?;
    let (net_frame_bytes, net_summary, blk_ring_bytes, blk_summary) = compile_nos4_extra_kernels()?;
    callees.push(net_summary);
    callees.push(blk_summary);

    let (trampoline_bytes, idt_stubs_off) = assemble_nos4_trampoline()?;
    let elf_bytes = emit_nos4_pvh_elf64(
        &trampoline_bytes,
        &verified_kernel_bytes,
        &net_frame_bytes,
        &blk_ring_bytes,
        idt_stubs_off,
    )?;
    audit_nos4_pvh_elf(
        &elf_bytes,
        &verified_kernel_bytes,
        &net_frame_bytes,
        &blk_ring_bytes,
        idt_stubs_off,
    )?;
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    Ok(CompiledPureNobleOsImage {
        elf_bytes,
        trampoline_bytes,
        verified_kernel_bytes,
        net_frame_kernel_bytes: Some(net_frame_bytes),
        blk_ring_kernel_bytes: Some(blk_ring_bytes),
        blake3_auth_kernel_bytes: None,
        cap_policy_kernel_bytes: None,
        smp_sched_kernel_bytes: None,
        aead_chacha_kernel_bytes: None,
        merkle_cafs_kernel_bytes: None,
        gossip_peer_kernel_bytes: None,
        nvme_queue_kernel_bytes: None,
        gpu_compositor_kernel_bytes: None,
        raw_linked_text_blake3,
        linked_text_blake3,
        elf_blake3,
        virtio_blk_driver_enabled: true,
        virtio_net_mesh_enabled: true,
        boot_rx_self_verify_enabled: false,
        crypto_mesh_auth_enabled: false,
        noble_core_policy_enabled: false,
        code_over_wire_wx_enabled: false,
        smp_sched_enabled: false,
        nvme_driver_enabled: false,
        gpu_framebuffer_enabled: false,
        timer_irq_preemption_enabled: false,
        idt_vectors: NOS4_IDT_VECTORS,
        callees,
    })
}

/// Compile all 13 verified Pure Noble OS kernels (`62,988 B` Lean-proved machine code, `> 94%`
/// verified executable code) and assemble the NOS-7 zero-C11, zero-Clang, zero-`ld.lld` PVH ELF64
/// image with Boot RX self-hash, authenticated UDP `4242` mesh (`os_blake3_auth_exec`), `Noble Core`
/// firewall (`os_cap_policy_exec`), strict W^X Code-Over-Wire execution, and 4-core SMP scheduler
/// (`os_smp_sched_exec`).
pub fn build_pure_noble_os_nos7_image() -> Result<CompiledPureNobleOsImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, linked_text_blake3, mut callees) =
        compile_pure_os_kernel_bytes()?;
    let (net_frame_bytes, net_summary, blk_ring_bytes, blk_summary) = compile_nos4_extra_kernels()?;
    let nos7_extra = compile_nos7_extra_kernels()?;
    callees.push(net_summary);
    callees.push(blk_summary);
    callees.push(nos7_extra.blake3_auth_summary);
    callees.push(nos7_extra.cap_policy_summary);
    callees.push(nos7_extra.smp_sched_summary);

    let (cfg_page, strs) = build_nos7_config_page(&verified_kernel_bytes)?;
    let (trampoline_bytes, idt_stubs_off) = assemble_nos7_trampoline(&strs)?;
    let payloads = Nos7ElfPayloads {
        trampoline: &trampoline_bytes,
        verified_kernel: &verified_kernel_bytes,
        net_frame_kernel: &net_frame_bytes,
        blk_ring_kernel: &blk_ring_bytes,
        blake3_auth_kernel: &nos7_extra.blake3_auth,
        cap_policy_kernel: &nos7_extra.cap_policy,
        smp_sched_kernel: &nos7_extra.smp_sched,
        cfg_page: &cfg_page,
        idt_stubs_off,
    };
    let elf_bytes = emit_nos7_pvh_elf64(&payloads)?;
    audit_nos7_pvh_elf(&elf_bytes, &payloads)?;
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    Ok(CompiledPureNobleOsImage {
        elf_bytes,
        trampoline_bytes,
        verified_kernel_bytes,
        net_frame_kernel_bytes: Some(net_frame_bytes),
        blk_ring_kernel_bytes: Some(blk_ring_bytes),
        blake3_auth_kernel_bytes: Some(nos7_extra.blake3_auth),
        cap_policy_kernel_bytes: Some(nos7_extra.cap_policy),
        smp_sched_kernel_bytes: Some(nos7_extra.smp_sched),
        aead_chacha_kernel_bytes: None,
        merkle_cafs_kernel_bytes: None,
        gossip_peer_kernel_bytes: None,
        nvme_queue_kernel_bytes: None,
        gpu_compositor_kernel_bytes: None,
        raw_linked_text_blake3,
        linked_text_blake3,
        elf_blake3,
        virtio_blk_driver_enabled: true,
        virtio_net_mesh_enabled: true,
        boot_rx_self_verify_enabled: true,
        crypto_mesh_auth_enabled: true,
        noble_core_policy_enabled: true,
        code_over_wire_wx_enabled: true,
        smp_sched_enabled: true,
        nvme_driver_enabled: false,
        gpu_framebuffer_enabled: false,
        timer_irq_preemption_enabled: false,
        idt_vectors: NOS4_IDT_VECTORS,
        callees,
    })
}

/// Compile all 16 verified Pure Noble OS kernels (`75,205 B` Lean-proved machine code) and assemble
/// the NOS-10 zero-C11, zero-Clang, zero-`ld.lld` PVH ELF64 image with Boot RX self-hash, 4-core SMP,
/// live ChaCha20-AEAD (`aead`), live Merkle-Tree CoW CAFS (`merkle`), and live Multi-ISA Gossip (`gossip`).
pub fn build_pure_noble_os_nos10_image() -> Result<CompiledPureNobleOsImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, linked_text_blake3, mut callees) =
        compile_pure_os_kernel_bytes()?;
    let (net_frame_bytes, net_summary, blk_ring_bytes, blk_summary) = compile_nos4_extra_kernels()?;
    let nos7_extra = compile_nos7_extra_kernels()?;
    let nos10_extra = compile_nos10_extra_kernels()?;
    callees.push(net_summary);
    callees.push(blk_summary);
    callees.push(nos7_extra.blake3_auth_summary);
    callees.push(nos7_extra.cap_policy_summary);
    callees.push(nos7_extra.smp_sched_summary);
    callees.push(nos10_extra.aead_chacha_summary);
    callees.push(nos10_extra.merkle_cafs_summary);
    callees.push(nos10_extra.gossip_peer_summary);

    let (cfg_page, strs) = build_nos10_config_page(&verified_kernel_bytes)?;
    let (trampoline_bytes, idt_stubs_off) = assemble_nos10_trampoline(&strs)?;
    let payloads = Nos10ElfPayloads {
        trampoline: &trampoline_bytes,
        verified_kernel: &verified_kernel_bytes,
        net_frame_kernel: &net_frame_bytes,
        blk_ring_kernel: &blk_ring_bytes,
        blake3_auth_kernel: &nos7_extra.blake3_auth,
        cap_policy_kernel: &nos7_extra.cap_policy,
        smp_sched_kernel: &nos7_extra.smp_sched,
        aead_chacha_kernel: &nos10_extra.aead_chacha,
        merkle_cafs_kernel: &nos10_extra.merkle_cafs,
        gossip_peer_kernel: &nos10_extra.gossip_peer,
        cfg_page: &cfg_page,
        idt_stubs_off,
    };
    let elf_bytes = emit_nos10_pvh_elf64(&payloads)?;
    audit_nos10_pvh_elf(&elf_bytes, &payloads)?;
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    Ok(CompiledPureNobleOsImage {
        elf_bytes,
        trampoline_bytes,
        verified_kernel_bytes,
        net_frame_kernel_bytes: Some(net_frame_bytes),
        blk_ring_kernel_bytes: Some(blk_ring_bytes),
        blake3_auth_kernel_bytes: Some(nos7_extra.blake3_auth),
        cap_policy_kernel_bytes: Some(nos7_extra.cap_policy),
        smp_sched_kernel_bytes: Some(nos7_extra.smp_sched),
        aead_chacha_kernel_bytes: Some(nos10_extra.aead_chacha),
        merkle_cafs_kernel_bytes: Some(nos10_extra.merkle_cafs),
        gossip_peer_kernel_bytes: Some(nos10_extra.gossip_peer),
        nvme_queue_kernel_bytes: None,
        gpu_compositor_kernel_bytes: None,
        raw_linked_text_blake3,
        linked_text_blake3,
        elf_blake3,
        virtio_blk_driver_enabled: false,
        virtio_net_mesh_enabled: false,
        boot_rx_self_verify_enabled: true,
        crypto_mesh_auth_enabled: true,
        noble_core_policy_enabled: true,
        code_over_wire_wx_enabled: false,
        smp_sched_enabled: true,
        nvme_driver_enabled: false,
        gpu_framebuffer_enabled: false,
        timer_irq_preemption_enabled: false,
        idt_vectors: NOS4_IDT_VECTORS,
        callees,
    })
}

/// Compile all 11 verified Pure Noble OS kernels (`52,610 B` Lean-proved machine code) and assemble
/// the Round 5 Track 3 (`--r5-hw`) zero-C11, zero-Clang, zero-`ld.lld` PVH ELF64 image with:
/// - In-guest BLAKE3 RX self-check (`os_blake3_auth_exec`)
/// - Real PCIe NVMe BAR0 MMIO driver + DMA ownership guard (`os_nvme_queue_exec`)
/// - Real Bochs/QEMU VGA 640x480x32bpp LFB compositor (`os_gpu_compositor_exec`)
/// - Real PIT/PIC hardware timer IRQ0 preemption (`IDT 0x20`, `IRQ0_TICKS`)
pub fn build_pure_noble_os_r5_hw_image() -> Result<CompiledPureNobleOsImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, linked_text_blake3, mut callees) =
        compile_pure_os_kernel_bytes()?;
    let r5_extra = compile_r5_hw_extra_kernels()?;
    callees.push(r5_extra.blake3_auth_summary);
    callees.push(r5_extra.nvme_queue_summary);
    callees.push(r5_extra.gpu_compositor_summary);

    let (cfg_page, strs) = build_r5_hw_config_page(&verified_kernel_bytes)?;
    let (trampoline_bytes, idt_stubs_off, irq0_off, irq_spurious_off) =
        assemble_r5_hw_trampoline(&strs)?;
    let payloads = R5HwElfPayloads {
        trampoline: &trampoline_bytes,
        verified_kernel: &verified_kernel_bytes,
        blake3_auth_kernel: &r5_extra.blake3_auth,
        nvme_queue_kernel: &r5_extra.nvme_queue,
        gpu_compositor_kernel: &r5_extra.gpu_compositor,
        cfg_page: &cfg_page,
        idt_stubs_off,
        irq0_off,
        irq_spurious_off,
    };
    let elf_bytes = emit_r5_hw_pvh_elf64(&payloads)?;
    audit_r5_hw_pvh_elf(&elf_bytes, &payloads)?;
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    Ok(CompiledPureNobleOsImage {
        elf_bytes,
        trampoline_bytes,
        verified_kernel_bytes,
        net_frame_kernel_bytes: None,
        blk_ring_kernel_bytes: None,
        blake3_auth_kernel_bytes: Some(r5_extra.blake3_auth),
        cap_policy_kernel_bytes: None,
        smp_sched_kernel_bytes: None,
        aead_chacha_kernel_bytes: None,
        merkle_cafs_kernel_bytes: None,
        gossip_peer_kernel_bytes: None,
        nvme_queue_kernel_bytes: Some(r5_extra.nvme_queue),
        gpu_compositor_kernel_bytes: Some(r5_extra.gpu_compositor),
        raw_linked_text_blake3,
        linked_text_blake3,
        elf_blake3,
        virtio_blk_driver_enabled: false,
        virtio_net_mesh_enabled: false,
        boot_rx_self_verify_enabled: true,
        crypto_mesh_auth_enabled: false,
        noble_core_policy_enabled: false,
        code_over_wire_wx_enabled: false,
        smp_sched_enabled: false,
        nvme_driver_enabled: true,
        gpu_framebuffer_enabled: true,
        timer_irq_preemption_enabled: true,
        idt_vectors: R5_IDT_VECTORS,
        callees,
    })
}

/// Compile the 8-kernel (`41,219 B`) Pure Noble OS kernel and emit a spec-valid, strict W^X
/// x86-64 UEFI PE32+ executable (`*.efi`) directly in pure Rust (0 C11, 0 Clang, 0 `lld-link`).
pub fn build_pure_noble_os_uefi_image() -> Result<CompiledPureNobleOsImage, CallError> {
    let (verified_kernel_bytes, raw_linked_text_blake3, linked_text_blake3, callees) =
        compile_pure_os_kernel_bytes()?;
    let efi_main = assemble_uefi_efi_main()?;
    let pe_bytes = emit_uefi_pe32_plus(&efi_main, &verified_kernel_bytes)?;
    audit_uefi_pe32_plus(&pe_bytes, &verified_kernel_bytes)?;
    let elf_blake3 = blake3::hash(&pe_bytes).to_hex().to_string();

    Ok(CompiledPureNobleOsImage {
        elf_bytes: pe_bytes,
        trampoline_bytes: efi_main,
        verified_kernel_bytes,
        net_frame_kernel_bytes: None,
        blk_ring_kernel_bytes: None,
        blake3_auth_kernel_bytes: None,
        cap_policy_kernel_bytes: None,
        smp_sched_kernel_bytes: None,
        aead_chacha_kernel_bytes: None,
        merkle_cafs_kernel_bytes: None,
        gossip_peer_kernel_bytes: None,
        nvme_queue_kernel_bytes: None,
        gpu_compositor_kernel_bytes: None,
        raw_linked_text_blake3,
        linked_text_blake3,
        elf_blake3,
        virtio_blk_driver_enabled: false,
        virtio_net_mesh_enabled: false,
        boot_rx_self_verify_enabled: false,
        crypto_mesh_auth_enabled: false,
        noble_core_policy_enabled: false,
        code_over_wire_wx_enabled: false,
        smp_sched_enabled: false,
        nvme_driver_enabled: false,
        gpu_framebuffer_enabled: false,
        timer_irq_preemption_enabled: false,
        idt_vectors: 0,
        callees,
    })
}

fn write_image_and_receipt(
    args: &BuildPureNobleOsArgs,
    img: CompiledPureNobleOsImage,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    if let Some(parent) = args.output_path.parent() {
        if !parent.as_os_str().is_empty() && parent != Path::new(".") {
            std::fs::create_dir_all(parent).map_err(|e| {
                CallError::new(
                    "E_PURE_OS_IO",
                    format!("failed creating parent dir {}: {e}", parent.display()),
                )
            })?;
        }
    }
    std::fs::write(&args.output_path, &img.elf_bytes).map_err(|e| {
        CallError::new(
            "E_PURE_OS_IO",
            format!(
                "failed writing Pure Noble OS image to {}: {e}",
                args.output_path.display()
            ),
        )
    })?;

    let tramp_len = img.trampoline_bytes.len();
    let extra_len = img.net_frame_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.blk_ring_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.blake3_auth_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.cap_policy_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.smp_sched_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.aead_chacha_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.merkle_cafs_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.gossip_peer_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.nvme_queue_kernel_bytes.as_ref().map_or(0, Vec::len)
        + img.gpu_compositor_kernel_bytes.as_ref().map_or(0, Vec::len);
    let verified_total_len = img.verified_kernel_bytes.len() + extra_len;
    let total_code = (tramp_len + verified_total_len) as f64;
    let verified_code_pct = (((verified_total_len as f64) / total_code) * 100_000.0).round() / 1000.0;

    Ok(PureNobleOsBuildReceipt {
        status: "ok".to_string(),
        built: true,
        output_path: args.output_path.display().to_string(),
        c_lines: 0,
        clang_invocations: 0,
        lld_invocations: 0,
        trampoline_bytes: tramp_len,
        verified_noble_os_bytes: verified_total_len,
        verified_code_pct,
        verified_kernels_count: img.callees.len() + 1,
        raw_linked_text_blake3: img.raw_linked_text_blake3,
        linked_text_blake3: img.linked_text_blake3,
        elf_size_bytes: img.elf_bytes.len(),
        elf_blake3: img.elf_blake3,
        pvh_phys32_entry_hex: format!("0x{RX_LOAD_VADDR:08x}"),
        kernel_entry_vaddr_hex: format!("0x{KERNEL_TEXT_VADDR:08x}"),
        wx_enforced: true,
        zero_wx_segments: true,
        stack_guard_unmapped: true,
        virtio_blk_driver_enabled: img.virtio_blk_driver_enabled,
        virtio_net_mesh_enabled: img.virtio_net_mesh_enabled,
        boot_rx_self_verify_enabled: img.boot_rx_self_verify_enabled,
        crypto_mesh_auth_enabled: img.crypto_mesh_auth_enabled,
        noble_core_policy_enabled: img.noble_core_policy_enabled,
        code_over_wire_wx_enabled: img.code_over_wire_wx_enabled,
        smp_sched_enabled: img.smp_sched_enabled,
        nvme_driver_enabled: img.nvme_driver_enabled,
        gpu_framebuffer_enabled: img.gpu_framebuffer_enabled,
        timer_irq_preemption_enabled: img.timer_irq_preemption_enabled,
        idt_vectors: img.idt_vectors,
        callees: img.callees,
    })
}

/// Build and write the standalone Pure Noble OS PVH ELF64 binary to disk (`enable_virtio = false`
/// for NOS-3 8-kernel mode, `enable_virtio = true` for NOS-4 10-kernel VirtIO + IDT mode).
pub fn run_build_pure_noble_os_with_virtio(
    args: &BuildPureNobleOsArgs,
    enable_virtio: bool,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    let img = if enable_virtio {
        build_pure_noble_os_virtio_image()?
    } else {
        build_pure_noble_os_image()?
    };
    write_image_and_receipt(args, img)
}

/// Build and write the standalone NOS-7 13-kernel (`62,988 B`) Pure Noble OS PVH ELF64 binary to disk.
pub fn run_build_pure_noble_os_nos7(
    args: &BuildPureNobleOsArgs,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    let img = build_pure_noble_os_nos7_image()?;
    write_image_and_receipt(args, img)
}

/// Build and write the standalone NOS-10 16-kernel (`75,205 B`) Pure Noble OS PVH ELF64 binary to disk.
pub fn run_build_pure_noble_os_nos10(
    args: &BuildPureNobleOsArgs,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    let img = build_pure_noble_os_nos10_image()?;
    write_image_and_receipt(args, img)
}

/// Build and write the standalone zero-C11 Bare-Metal UEFI PE32+ (`*.efi`) image to disk.
pub fn run_build_pure_noble_os_uefi(
    args: &BuildPureNobleOsArgs,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    let img = build_pure_noble_os_uefi_image()?;
    write_image_and_receipt(args, img)
}

/// Build and write the standalone Round 5 Track 3 (`--r5-hw`) 11-kernel (`52,610 B`) Pure Noble OS
/// PVH ELF64 image with real PCIe NVMe + Bochs VGA 640x480x32bpp LFB + PIT/PIC IRQ0 preemption.
pub fn run_build_pure_noble_os_r5_hw(
    args: &BuildPureNobleOsArgs,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    let img = build_pure_noble_os_r5_hw_image()?;
    write_image_and_receipt(args, img)
}

/// Build and write the standalone Pure Noble OS image to disk and return a structured receipt.
/// - `--r5-hw`: 11-kernel (`52,610 B`) Round 5 Track 3 real PCIe NVMe + Bochs VGA LFB + PIT/PIC IRQ0 PVH image.
/// - `--uefi`: Zero-C11 Bare-Metal x86-64 UEFI PE32+ (`*.efi`) image embedding `41,219 B` `os_pure_kernel_step`.
/// - `--nos10`: 16-kernel (`75,205 B`) NOS-10 Boot RX + 4-Core SMP + Live AEAD + Merkle CoW + Gossip PVH image.
/// - `--nos7`: 13-kernel (`62,988 B`) NOS-7 Boot RX Self-Hash + Crypto Mesh Auth + Noble Core Firewall
///   + Strict W^X Code-Over-Wire + 4-Core SMP PVH image.
/// - `--virtio` / `--nos4`: 10-kernel (`48,444 B`) NOS-4 VirtIO-blk + VirtIO-net + IDT PVH image.
/// - default: 8-kernel (`41,219 B`, `< 512 B` trampoline) NOS-3 PVH image (100% backwards-compatible).
pub fn run_build_pure_noble_os(
    args: &BuildPureNobleOsArgs,
) -> Result<PureNobleOsBuildReceipt, CallError> {
    if std::env::args().any(|a| a == "--r5-hw") {
        return run_build_pure_noble_os_r5_hw(args);
    }
    if std::env::args().any(|a| a == "--uefi") {
        return run_build_pure_noble_os_uefi(args);
    }
    if std::env::args().any(|a| a == "--nos10") {
        return run_build_pure_noble_os_nos10(args);
    }
    if std::env::args().any(|a| a == "--nos7") {
        return run_build_pure_noble_os_nos7(args);
    }
    let enable_virtio = std::env::args().any(|a| a == "--virtio" || a == "--nos4");
    run_build_pure_noble_os_with_virtio(args, enable_virtio)
}

// ============================================================================
// 6. Wave 2 Track 2C: Pure Composed-Root Zero-Bypass PVH Target
//    (`os_step_root_exec` -> `os_cap_arena_exec` + `os_gpu_compositor_auth_exec` + `os_nvme_queue_exec`)
// ============================================================================

/// Placement of one linked non-root subsystem child inside the composed-root PVH `PT_LOAD[0]`.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ComposedRootCalleePlacement {
    pub name: String,
    pub fn_name: String,
    pub vaddr: u64,
    pub target_offset_in_linked: usize,
    pub byte_len: usize,
    pub raw_text_blake3: String,
}

/// Complete in-memory compiled Pure Noble OS Composed-Root (`os_step_root_exec`) PVH ELF64 image.
///
/// Enforces Astra 6.2's single-root zero-bypass discipline:
/// - Linked strictly via untrusted [`SwLinkInputTable`] (ZERO synthetic proof records).
/// - Hardware bridge emits **ZERO** direct calls to any non-root subsystem; EVERY exit from
///   the bridge targets ONLY exact `os_step_vaddr` (`KERNEL_TEXT_VADDR`).
#[derive(Clone, Debug)]
pub struct CompiledComposedRootOsImage {
    pub elf_bytes: Vec<u8>,
    pub bridge_bytes: Vec<u8>,
    pub pm32_boot_len: usize,
    pub idt_entry_vaddrs: Vec<u64>,
    pub linked_kernel_bytes: Vec<u8>,
    pub root_caller_len: usize,
    pub os_step_vaddr: u64,
    pub rx_load_pages: usize,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub elf_blake3: String,
    pub callees: Vec<ComposedRootCalleePlacement>,
}

struct ComposedRootLayout {
    rx_load_pages: usize,
    rx_load_size: usize,
    rw_load_vaddr: u64,
    rw_load_file_offset: u64,
    rw_load_filesz: usize,
    rw_load_memsz: usize,
    rw_load_mem_pages: usize,
    elf_total_bytes: usize,
    pml4_vaddr: u64,
    pdpt_vaddr: u64,
    pd_vaddr: u64,
    pt_vaddr: u64,
    gdt_vaddr: u64,
    gdtr_vaddr: u64,
    idtr_vaddr: u64,
    idt_vaddr: u64,
    os_world_vaddr: u64,
    io_buf_vaddr: u64,
    stack_guard_page_idx: usize,
    stack_top_vaddr: u64,
}

impl ComposedRootLayout {
    fn for_linked_kernel_len(linked_len: usize) -> Result<Self, CallError> {
        if linked_len == 0 {
            return Err(CallError::new(
                "E_PURE_OS_LAYOUT",
                "composed-root linked kernel must be non-empty",
            ));
        }
        let kernel_pages = linked_len.div_ceil(PAGE_SIZE);
        let rx_load_pages = 1 + kernel_pages;
        let rw_load_file_pages = 5usize; // PML4, PDPT, PD, PT, GDT+IDT
        let rw_load_mem_pages = 15usize; // 5 tables + 4 os_world + 1 io_buf + 1 guard + 4 stack
        if rx_load_pages + rw_load_mem_pages > 512 {
            return Err(CallError::new(
                "E_PURE_OS_LAYOUT",
                format!(
                    "composed-root total pages {} exceeds single 4 KiB PT capacity (512)",
                    rx_load_pages + rw_load_mem_pages
                ),
            ));
        }
        let rx_load_size = rx_load_pages * PAGE_SIZE;
        let rw_load_vaddr = RX_LOAD_VADDR + rx_load_size as u64;
        let rw_load_file_offset = RX_LOAD_FILE_OFFSET + rx_load_size as u64;
        let rw_load_filesz = rw_load_file_pages * PAGE_SIZE;
        let rw_load_memsz = rw_load_mem_pages * PAGE_SIZE;
        let elf_total_bytes = RX_LOAD_FILE_OFFSET as usize + rx_load_size + rw_load_filesz;

        let pml4_vaddr = rw_load_vaddr;
        let pdpt_vaddr = rw_load_vaddr + PAGE_SIZE as u64;
        let pd_vaddr = rw_load_vaddr + (2 * PAGE_SIZE) as u64;
        let pt_vaddr = rw_load_vaddr + (3 * PAGE_SIZE) as u64;
        let gdt_vaddr = rw_load_vaddr + (4 * PAGE_SIZE) as u64;
        let gdtr_vaddr = gdt_vaddr + 0x18;
        let idtr_vaddr = gdt_vaddr + 0x28;
        let idt_vaddr = gdt_vaddr + 0x100;
        let os_world_vaddr = rw_load_vaddr + (5 * PAGE_SIZE) as u64;
        let io_buf_vaddr = rw_load_vaddr + (9 * PAGE_SIZE) as u64;
        let stack_guard_page_idx = rx_load_pages + 10;
        let stack_top_vaddr = rw_load_vaddr + (15 * PAGE_SIZE) as u64;

        Ok(Self {
            rx_load_pages,
            rx_load_size,
            rw_load_vaddr,
            rw_load_file_offset,
            rw_load_filesz,
            rw_load_memsz,
            rw_load_mem_pages,
            elf_total_bytes,
            pml4_vaddr,
            pdpt_vaddr,
            pd_vaddr,
            pt_vaddr,
            gdt_vaddr,
            gdtr_vaddr,
            idtr_vaddr,
            idt_vaddr,
            os_world_vaddr,
            io_buf_vaddr,
            stack_guard_page_idx,
            stack_top_vaddr,
        })
    }
}

struct CompiledComposedRootKernel {
    linked_text_bytes: Vec<u8>,
    caller_len: usize,
    raw_linked_text_blake3: String,
    linked_text_blake3: String,
    callees: Vec<ComposedRootCalleePlacement>,
}

const COMPOSED_ROOT_CHILD_SOURCES: [(&str, &str); 3] = [
    ("os_cap_arena", OS_CAP_ARENA_SSA),
    ("os_gpu_compositor_auth", OS_GPU_COMPOSITOR_AUTH_SSA),
    ("os_nvme_queue", OS_NVME_QUEUE_SSA),
];

/// Compile `os_cap_arena_exec`, `os_gpu_compositor_auth_exec`, and `os_nvme_queue_exec` into a
/// strictly untrusted [`SwLinkInputTable`] and link `kernels/os/os_step_root_composed.nssa`.
fn compile_composed_root_os_kernel() -> Result<CompiledComposedRootKernel, CallError> {
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut link_table = SwLinkInputTable::new();
    let mut label_by_fn: std::collections::BTreeMap<String, String> =
        std::collections::BTreeMap::new();

    for (module_label, src) in COMPOSED_ROOT_CHILD_SOURCES {
        let parsed = parse_store_world_ssa(src, &reg)?;
        let art = compile_store_world_ssa_to_linked_elf(src, None)?;
        if module_label == "os_gpu_compositor_auth" {
            if art.linked_text_bytes.len() != EXPECTED_OS_GPU_COMPOSITOR_AUTH_LEN {
                return Err(CallError::new(
                    "E_PURE_OS_GPU_AUTH_LEN_DRIFT",
                    format!(
                        "compiled os_gpu_compositor_auth_exec len {} != expected {}",
                        art.linked_text_bytes.len(),
                        EXPECTED_OS_GPU_COMPOSITOR_AUTH_LEN
                    ),
                ));
            }
            if art.raw_linked_text_blake3 != EXPECTED_OS_GPU_COMPOSITOR_AUTH_RAW_TEXT_BLAKE3 {
                return Err(CallError::new(
                    "E_PURE_OS_GPU_AUTH_HASH_DRIFT",
                    format!(
                        "compiled os_gpu_compositor_auth_exec hash `{}` != expected `{}`",
                        art.raw_linked_text_blake3,
                        EXPECTED_OS_GPU_COMPOSITOR_AUTH_RAW_TEXT_BLAKE3
                    ),
                ));
            }
        } else if module_label == "os_nvme_queue" {
            if art.linked_text_bytes.len() != EXPECTED_OS_NVME_QUEUE_LEN {
                return Err(CallError::new(
                    "E_PURE_OS_NVME_QUEUE_LEN_DRIFT",
                    format!(
                        "compiled os_nvme_queue_exec len {} != expected {}",
                        art.linked_text_bytes.len(),
                        EXPECTED_OS_NVME_QUEUE_LEN
                    ),
                ));
            }
            if art.raw_linked_text_blake3 != EXPECTED_OS_NVME_QUEUE_RAW_TEXT_BLAKE3 {
                return Err(CallError::new(
                    "E_PURE_OS_NVME_QUEUE_HASH_DRIFT",
                    format!(
                        "compiled os_nvme_queue_exec hash `{}` != expected `{}`",
                        art.raw_linked_text_blake3, EXPECTED_OS_NVME_QUEUE_RAW_TEXT_BLAKE3
                    ),
                ));
            }
        }

        let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
            parsed_prog: &parsed,
            text_bytes: art.linked_text_bytes,
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: art.linked_text_len as u64,
            }],
            callee_target_offsets: Vec::new(),
            import_id_hex: None,
        })?;
        label_by_fn.insert(parsed.fn_name().to_string(), module_label.to_string());
        link_table.register(link_in)?;
    }

    let root_art =
        compile_store_world_ssa_with_link_inputs(OS_STEP_ROOT_COMPOSED_SSA, None, &link_table)?;

    let mut callees = Vec::with_capacity(root_art.witness.callees.len());
    for cw in &root_art.witness.callees {
        let label = label_by_fn
            .get(&cw.name)
            .cloned()
            .unwrap_or_else(|| cw.name.clone());
        callees.push(ComposedRootCalleePlacement {
            name: label,
            fn_name: cw.name.clone(),
            vaddr: KERNEL_TEXT_VADDR + cw.target_offset as u64,
            target_offset_in_linked: cw.target_offset,
            byte_len: cw.byte_len,
            raw_text_blake3: cw.raw_text_blake3.clone(),
        });
    }
    if callees.len() != 3 {
        return Err(CallError::new(
            "E_PURE_OS_COMPOSED_ROOT_CALLEES",
            format!(
                "expected 3 linked subsystem callees in os_step_root_exec, got {}",
                callees.len()
            ),
        ));
    }

    Ok(CompiledComposedRootKernel {
        linked_text_bytes: root_art.linked_text_bytes,
        caller_len: root_art.caller_len,
        raw_linked_text_blake3: root_art.raw_linked_text_blake3,
        linked_text_blake3: root_art.linked_text_blake3,
        callees,
    })
}

/// Assemble the minimal zero-bypass PVH hardware bridge for `os_step_root_exec`:
/// - 32-bit PVH entry (`0x0020_0000`) -> strict 4 KiB W^X paging + 64-bit GDT -> far jump to 64-bit.
/// - 64-bit setup: 16-byte-aligned Ring-0 stack, 32-vector IDT, zero `os_world + io_buf`, COM1 init.
/// - Boot call & COM1 event loop dispatch **STRICTLY** to `KERNEL_TEXT_VADDR` (`os_step_root_exec`).
/// - **ZERO** direct calls to any non-root subsystem (`bridge_to_nonroot_subsystem_edges == 0`).
///
/// Returns `(bridge_bytes, pm32_boot_len, idt_stubs_off)`.
fn assemble_composed_root_pvh_bridge(
    layout: &ComposedRootLayout,
) -> Result<(Vec<u8>, usize, usize), CallError> {
    let mut a = TrampolineAsm::with_capacity(512);

    // 1. 32-bit Protected Mode PVH Entry (`_pvh_start` at 0x0020_0000)
    a.emit(&[0xfa, 0xfc, 0x0f, 0x20, 0xe0, 0x83, 0xc8, 0x20, 0x0f, 0x22, 0xe0, 0xb8]);
    a.emit_u32(layout.pml4_vaddr as u32);
    a.emit(&[0x0f, 0x22, 0xd8, 0xb9]);
    a.emit_u32(0xc000_0080);
    a.emit(&[0x0f, 0x32, 0x0d]);
    a.emit_u32(0x0000_0900);
    a.emit(&[0x0f, 0x30, 0x0f, 0x20, 0xc0, 0x83, 0xe0, 0xfb, 0x0d]);
    a.emit_u32(0x8001_0002);
    a.emit(&[0x0f, 0x22, 0xc0, 0x0f, 0x01, 0x15]);
    a.emit_u32(layout.gdtr_vaddr as u32);
    let start64_vaddr = RX_LOAD_VADDR + (a.pos() as u64) + 7;
    a.emit(&[0xea]);
    a.emit_u32(start64_vaddr as u32);
    a.emit_u16(0x0008);
    let pm32_boot_len = a.pos();

    // 2. 64-bit Long Mode Entry + 32-vector IDT + Zero `os_world + io_buf` + COM1 Init
    a.emit(&[0xbc]); // mov esp, stack_top (16-byte aligned!)
    a.emit_u32(layout.stack_top_vaddr as u32);
    a.emit(&[0x6a, 0x10, 0x58, 0x8e, 0xd8, 0x8e, 0xc0, 0x8e, 0xd0]);
    a.emit(&[0xb8]); // mov eax, idtr_vaddr
    a.emit_u32(layout.idtr_vaddr as u32);
    a.emit(&[0x0f, 0x01, 0x18]); // lidt [rax]

    // Zero os_world (16 KiB) + io_buf (4 KiB) = 20,480 B = 2,560 qwords
    a.emit(&[0xbf]);
    a.emit_u32(layout.os_world_vaddr as u32);
    a.emit(&[0xb9]);
    a.emit_u32(2560);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab]);

    // COM1 init (115200 8N1, polling mode)
    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03f9);
    for (dl, val) in [
        (0xf9u8, 0x00u8),
        (0xfb, 0x80),
        (0xf8, 0x01),
        (0xf9, 0x00),
        (0xfb, 0x03),
        (0xfa, 0xc7),
        (0xfc, 0x03),
    ] {
        a.emit(&[0xb2, dl, 0xb0, val, 0xee]);
    }
    let jmp_boot_main = a.emit_jmp_rel32_placeholder();

    // 3. Minimal Hardware-Only Subroutines (COM1 putc, ACPI S5 poweroff, IDT fault stubs)
    let fn_com1_putc = emit_nos4_com1_putc(&mut a)?;
    let fn_poweroff = emit_nos4_poweroff(&mut a)?;
    let idt_stubs_off = emit_nos4_idt_stubs(&mut a, fn_com1_putc, fn_poweroff)?;

    // 4. `_boot_main` + Event Bridge Loop: EVERY outgoing call targets ONLY `os_step_root_exec`!
    a.patch_call_rel32_here(jmp_boot_main)?;

    // Boot init: os_step_root_exec(os_world, io_buf, event=0, arg=0)
    a.emit(&[0xbf]);
    a.emit_u32(layout.os_world_vaddr as u32);
    a.emit(&[0xbe]);
    a.emit_u32(layout.io_buf_vaddr as u32);
    a.emit(&[0x31, 0xd2, 0x31, 0xc9]);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0xb0, b'B']);
    a.emit_call_rel32_to(fn_com1_putc)?;

    // Event loop: read command byte ('0'..'4' -> event 0..4 into os_step_root_exec; 'q' -> poweroff)
    let main_loop = a.pos();
    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03fd);
    let rx_wait = a.pos();
    a.emit(&[0xec, 0xa8, 0x01]);
    a.emit_jcc_rel8_to(0x74, rx_wait)?;
    a.emit(&[0xb2, 0xf8, 0xec]);
    a.emit(&[0x3c, b'q']);
    a.emit_jcc_rel32_to(0x84, fn_poweroff)?;
    a.emit(&[0x2c, b'0']);
    a.emit(&[0x3c, 5]);
    a.emit_jcc_rel8_to(0x73, main_loop)?;
    a.emit(&[0x0f, 0xb6, 0xd0]); // movzx edx, al
    a.emit(&[0x31, 0xc9]); // xor ecx, ecx
    a.emit(&[0xbf]);
    a.emit_u32(layout.os_world_vaddr as u32);
    a.emit(&[0xbe]);
    a.emit_u32(layout.io_buf_vaddr as u32);
    a.emit_call_abs_vaddr(KERNEL_TEXT_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
    let js_err = a.emit_jcc_rel8_placeholder(0x78);
    a.emit(&[0xb0, b'+']);
    let jmp_ack = a.emit_jcc_rel8_placeholder(0xeb);
    a.patch_rel8_here(js_err)?;
    a.emit(&[0xb0, b'-']);
    a.patch_rel8_here(jmp_ack)?;
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit_jmp_rel32_to(main_loop)?;

    if a.code.len() > MAX_TRAMPOLINE_BYTES || a.code.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_TRAMPOLINE_TOO_LARGE",
            format!(
                "composed-root bridge size {} exceeds budget {}",
                a.code.len(),
                MAX_TRAMPOLINE_BYTES
            ),
        ));
    }

    Ok((a.code, pm32_boot_len, idt_stubs_off))
}

fn populate_composed_root_wx_page_tables_gdt_idt(
    rw_segment: &mut [u8],
    layout: &ComposedRootLayout,
    idt_stubs_off: usize,
) {
    debug_assert_eq!(rw_segment.len(), layout.rw_load_filesz);

    // Page 0: PML4 -> PDPT
    write_u64_le(rw_segment, 0, layout.pdpt_vaddr | PTE_PRESENT | PTE_WRITABLE);
    // Page 1: PDPT -> PD
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        layout.pd_vaddr | PTE_PRESENT | PTE_WRITABLE,
    );
    // Page 2: PD (0..2 MiB RW+NX 2 MiB; 2..4 MiB -> 4 KiB PT)
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        layout.pt_vaddr | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3: 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // RX pages: strict hardware R+X (P=1, RW=0, NX=0)
    for i in 0..layout.rx_load_pages {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // RW pages below stack guard: strict hardware R+W+NX
    for i in layout.rx_load_pages..layout.stack_guard_page_idx {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Unmapped P=0 stack guard page
    write_u64_le(rw_segment, pt_off + layout.stack_guard_page_idx * 8, 0);
    // 16 KiB Ring-0 stack: strict R+W+NX
    for i in (layout.stack_guard_page_idx + 1)..(layout.rx_load_pages + layout.rw_load_mem_pages) {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4: 64-bit GDT + GDTR + IDTR + 32-vector 64-bit IDT
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000);
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff);
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff);
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, layout.gdt_vaddr);
    write_u16_le(
        rw_segment,
        gdt_off + 0x28,
        (NOS4_IDT_VECTORS * 16 - 1) as u16,
    );
    write_u64_le(rw_segment, gdt_off + 0x2a, layout.idt_vaddr);

    for vec in 0..NOS4_IDT_VECTORS {
        let handler_vaddr = RX_LOAD_VADDR + (idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        let off = gdt_off + 0x100 + vec * 16;
        write_u16_le(rw_segment, off, (handler_vaddr & 0xffff) as u16);
        write_u16_le(rw_segment, off + 2, 0x0008);
        rw_segment[off + 4] = 0x00;
        rw_segment[off + 5] = 0x8e;
        write_u16_le(rw_segment, off + 6, ((handler_vaddr >> 16) & 0xffff) as u16);
        write_u32_le(rw_segment, off + 8, (handler_vaddr >> 32) as u32);
        write_u32_le(rw_segment, off + 12, 0);
    }
}

fn emit_composed_root_pvh_elf64(
    layout: &ComposedRootLayout,
    bridge: &[u8],
    linked_kernel: &[u8],
    idt_stubs_off: usize,
) -> Result<Vec<u8>, CallError> {
    if bridge.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "composed-root bridge overlaps PVH note",
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + linked_kernel.len() > layout.rx_load_size {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "composed-root linked kernel overflows PT_LOAD[0]",
        ));
    }

    let mut elf = vec![0u8; layout.elf_total_bytes];

    // ELF64 Header (64 B)
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    write_u16_le(&mut elf, 16, ET_EXEC);
    write_u16_le(&mut elf, 18, EM_X86_64);
    write_u32_le(&mut elf, 20, 1);
    write_u64_le(&mut elf, 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, 32, 64);
    write_u64_le(&mut elf, 40, 0);
    write_u32_le(&mut elf, 48, 0);
    write_u16_le(&mut elf, 52, 64);
    write_u16_le(&mut elf, 54, 56);
    write_u16_le(&mut elf, 56, 3);

    // PHDR 0: PT_LOAD (PF_R | PF_X)
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, layout.rx_load_size as u64);
    write_u64_le(&mut elf, ph0 + 40, layout.rx_load_size as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W)
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, layout.rw_load_file_offset);
    write_u64_le(&mut elf, ph1 + 16, layout.rw_load_vaddr);
    write_u64_le(&mut elf, ph1 + 24, layout.rw_load_vaddr);
    write_u64_le(&mut elf, ph1 + 32, layout.rw_load_filesz as u64);
    write_u64_le(&mut elf, ph1 + 40, layout.rw_load_memsz as u64);
    write_u64_le(&mut elf, ph1 + 48, PAGE_SIZE as u64);

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY
    let ph2 = ph1 + 56;
    write_u32_le(&mut elf, ph2, PT_NOTE);
    write_u32_le(&mut elf, ph2 + 4, PF_R);
    write_u64_le(&mut elf, ph2 + 8, PVH_NOTE_FILE_OFFSET);
    write_u64_le(&mut elf, ph2 + 16, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 24, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 32, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 40, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 48, 4);

    // PT_LOAD[0] RX payload: 0xCC INT3 trap sled, then bridge + PVH note + linked os_step_root_exec
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + layout.rx_load_size;
    elf[rx_start..rx_end].fill(0xcc);
    elf[rx_start..rx_start + bridge.len()].copy_from_slice(bridge);

    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4);
    write_u32_le(&mut elf, note_off + 4, 4);
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY);
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    let kern_off = rx_start + KERNEL_TEXT_OFFSET_IN_RX;
    elf[kern_off..kern_off + linked_kernel.len()].copy_from_slice(linked_kernel);

    // PT_LOAD[1] RW payload: static 4-level W^X page tables + GDT + 32-vector IDT
    let rw_start = layout.rw_load_file_offset as usize;
    let rw_end = rw_start + layout.rw_load_filesz;
    populate_composed_root_wx_page_tables_gdt_idt(&mut elf[rw_start..rw_end], layout, idt_stubs_off);

    Ok(elf)
}

fn audit_composed_root_pvh_elf(
    elf_bytes: &[u8],
    layout: &ComposedRootLayout,
    expected_linked_kernel: &[u8],
    idt_stubs_off: usize,
) -> Result<(), CallError> {
    if elf_bytes.len() != layout.elf_total_bytes {
        return Err(CallError::new(
            "E_PURE_OS_ELF_SIZE",
            format!(
                "composed-root ELF len {} != expected {}",
                elf_bytes.len(),
                layout.elf_total_bytes
            ),
        ));
    }
    if elf_bytes[0..4] != ELF_MAGIC
        || elf_bytes[4] != ELFCLASS64
        || elf_bytes[5] != ELFDATA2LSB
        || elf_bytes[6] != EV_CURRENT
        || read_u16_le(elf_bytes, 16)? != ET_EXEC
        || read_u16_le(elf_bytes, 18)? != EM_X86_64
        || read_u64_le(elf_bytes, 24)? != RX_LOAD_VADDR
    {
        return Err(CallError::new(
            "E_PURE_OS_ELF_HEADER",
            "invalid composed-root PVH ELF64 header",
        ));
    }

    let rx_off = RX_LOAD_FILE_OFFSET as usize;
    let kern_start = rx_off + KERNEL_TEXT_OFFSET_IN_RX;
    let payload = &elf_bytes[kern_start..kern_start + expected_linked_kernel.len()];
    if blake3::hash(payload) != blake3::hash(expected_linked_kernel) {
        return Err(CallError::new(
            "E_PURE_OS_PAYLOAD_MISMATCH",
            "composed-root linked kernel payload BLAKE3 mismatch in PT_LOAD[0]",
        ));
    }

    let rw_off = layout.rw_load_file_offset as usize;
    let pt_off = rw_off + 3 * PAGE_SIZE;
    for i in 0..layout.rx_load_pages {
        let pte = read_u64_le(elf_bytes, pt_off + i * 8)?;
        if (pte & PTE_PRESENT) == 0 || (pte & PTE_WRITABLE) != 0 || (pte & PTE_NX) != 0 {
            return Err(CallError::new(
                "E_PURE_OS_PT_WX",
                format!("composed-root RX page {i} PTE 0x{pte:016x} violates strict R+X"),
            ));
        }
    }
    let guard_pte = read_u64_le(elf_bytes, pt_off + layout.stack_guard_page_idx * 8)?;
    if guard_pte != 0 {
        return Err(CallError::new(
            "E_PURE_OS_GUARD_PAGE",
            format!("composed-root stack guard page PTE 0x{guard_pte:016x} must be 0"),
        ));
    }

    let idt_off = rw_off + 4 * PAGE_SIZE + 0x100;
    for vec in 0..NOS4_IDT_VECTORS {
        let gate = idt_off + vec * 16;
        let lo = u64::from(read_u16_le(elf_bytes, gate)?);
        let sel = read_u16_le(elf_bytes, gate + 2)?;
        let attr = elf_bytes[gate + 5];
        let mid = u64::from(read_u16_le(elf_bytes, gate + 6)?);
        let hi = u64::from(read_u32_le(elf_bytes, gate + 8)?);
        let target = lo | (mid << 16) | (hi << 32);
        let expected_target = RX_LOAD_VADDR + (idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        if sel != 0x0008 || attr != 0x8e || target != expected_target {
            return Err(CallError::new(
                "E_PURE_OS_IDT_AUDIT",
                format!("composed-root IDT vector {vec} invalid"),
            ));
        }
    }

    Ok(())
}

/// Compile `kernels/os/os_step_root_composed.nssa` + its 3 subsystem callees (`os_cap_arena_exec`,
/// `os_gpu_compositor_auth_exec`, `os_nvme_queue_exec`) strictly via untrusted [`SwLinkInputTable`]
/// and emit a zero-bypass static `ET_EXEC` PVH ELF64 where EVERY exit from the hardware bridge
/// targets ONLY exact `os_step_root_exec` (`bridge_to_nonroot_subsystem_edges == 0`).
pub fn build_pure_noble_os_composed_root_image() -> Result<CompiledComposedRootOsImage, CallError> {
    let compiled = compile_composed_root_os_kernel()?;
    let layout = ComposedRootLayout::for_linked_kernel_len(compiled.linked_text_bytes.len())?;
    let (bridge_bytes, pm32_boot_len, idt_stubs_off) = assemble_composed_root_pvh_bridge(&layout)?;
    let elf_bytes =
        emit_composed_root_pvh_elf64(&layout, &bridge_bytes, &compiled.linked_text_bytes, idt_stubs_off)?;
    audit_composed_root_pvh_elf(
        &elf_bytes,
        &layout,
        &compiled.linked_text_bytes,
        idt_stubs_off,
    )?;

    let idt_entry_vaddrs = [0usize, 4, 8, 12]
        .into_iter()
        .map(|delta| RX_LOAD_VADDR + (idt_stubs_off + delta) as u64)
        .collect();
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    Ok(CompiledComposedRootOsImage {
        elf_bytes,
        bridge_bytes,
        pm32_boot_len,
        idt_entry_vaddrs,
        linked_kernel_bytes: compiled.linked_text_bytes,
        root_caller_len: compiled.caller_len,
        os_step_vaddr: KERNEL_TEXT_VADDR,
        rx_load_pages: layout.rx_load_pages,
        raw_linked_text_blake3: compiled.raw_linked_text_blake3,
        linked_text_blake3: compiled.linked_text_blake3,
        elf_blake3,
        callees: compiled.callees,
    })
}

// ============================================================================
// 5. Step 2 Wave 2: Zero-Bypass Shipping PVH OS (`--r5-hw-composed`)
//    (`os_step_root_nvme_auth_exec` -> `os_cap_arena_exec` +
//     `os_gpu_compositor_auth_exec` + `os_nvme_boot_init_exec` +
//     `os_nvme_queue_v2_exec`)
// ============================================================================

/// Consumer-owned protected region specs + derived v2 `SwImportId`s for the 4 certified
/// Step 2 Wave 2 child leaves of `os_step_root_nvme_auth_exec`.
#[derive(Clone, Debug)]
pub struct R5ComposedRolePolicyBundle {
    pub cap_spec: ProtectedRegionSpec,
    pub gpu_spec: ProtectedRegionSpec,
    pub nvme_spec: ProtectedRegionSpec,
    pub cap_import_id: SwImportId,
    pub gpu_import_id: SwImportId,
    pub nvme_boot_init_import_id: SwImportId,
    pub nvme_queue_v2_import_id: SwImportId,
    pub role_policy: SwImportRolePolicy,
}

/// Default Step 2 Wave 2 `SwImportId` of `kernels/os/os_nvme_queue_v2.nssa` inside
/// `kernels/os/os_step_root_nvme_auth_v2.nssa`.
pub const R5C_DEFAULT_NVME_QUEUE_V2_IMPORT_ID_HEX: &str =
    "3f367437de8a26b389a69c5f8a210a9663f8140f876eb731b4cb451683016c87";

/// Fixed caller & child offsets/limits inside the Step 2/3 `--r5-hw-composed` 16 KiB RX kernel window.
pub const R5C_ROOT_CALLER_LEN: usize = 2_966;
pub const R5C_CHILD0_BOOT_INIT_OFFSET: usize = 2_976;
pub const R5C_CHILD0_BOOT_INIT_LEN: usize = 569;
pub const R5C_CHILD1_CAP_ARENA_OFFSET: usize = 3_552;
pub const R5C_CHILD1_CAP_ARENA_LEN: usize = 2_727;
pub const R5C_CHILD2_GPU_AUTH_OFFSET: usize = 6_288;
pub const R5C_CHILD2_GPU_AUTH_LEN: usize = 4_072;
pub const R5C_CHILD3_NVME_QUEUE_OFFSET: usize = 10_368;
pub const R5C_CHILD3_NVME_QUEUE_VADDR: u64 =
    R5C_OS_STEP_VADDR + R5C_CHILD3_NVME_QUEUE_OFFSET as u64; // 0x0020_3880
pub const R5C_CHILD3_MAX_CODE_BYTES: usize = 4_096;
pub const R5C_CHILD3_MAX_STACK_BYTES: usize = 1_376;
pub const R5C_ROOT_MAX_STACK_BYTES: usize = 1_536;
pub const R5C_KERNEL_RX_WINDOW_BYTES: usize = R5C_RX_LOAD_SIZE - KERNEL_TEXT_OFFSET_IN_RX; // 16,384 B

const R5C_INTER_FUNCTION_GAPS: [(usize, usize); 4] = [
    (R5C_ROOT_CALLER_LEN, R5C_CHILD0_BOOT_INIT_OFFSET),
    (
        R5C_CHILD0_BOOT_INIT_OFFSET + R5C_CHILD0_BOOT_INIT_LEN,
        R5C_CHILD1_CAP_ARENA_OFFSET,
    ),
    (
        R5C_CHILD1_CAP_ARENA_OFFSET + R5C_CHILD1_CAP_ARENA_LEN,
        R5C_CHILD2_GPU_AUTH_OFFSET,
    ),
    (
        R5C_CHILD2_GPU_AUTH_OFFSET + R5C_CHILD2_GPU_AUTH_LEN,
        R5C_CHILD3_NVME_QUEUE_OFFSET,
    ),
];

/// Build the strict consumer-owned [`SwImportRolePolicy`] and derive all 4 canonical v2
/// `SwImportId`s for the Step 2/3 shipping composed root (`os_step_root_nvme_auth_v2.nssa`),
/// parameterized over any candidate Child 3 NVMe queue `.nssa` source.
pub fn build_r5_composed_role_policy_bundle_with_nvme_ssa(
    nvme_queue_ssa: &str,
) -> Result<R5ComposedRolePolicyBundle, CallError> {
    use noble_ssa::os_roles::{
        check_os_node, CheckedNodeRoleKind, ExactImportCatalog, NodeRole, ParamRole,
        ProfileNodeRule,
    };

    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let cap_prog = parse_store_world_ssa(OS_CAP_ARENA_SSA, &reg)?;
    let gpu_prog = parse_store_world_ssa(OS_GPU_COMPOSITOR_AUTH_SSA, &reg)?;
    let boot_init_prog = parse_store_world_ssa(OS_NVME_BOOT_INIT_SSA, &reg)?;
    let nvme_v2_prog = parse_store_world_ssa(nvme_queue_ssa, &reg)?;

    if nvme_v2_prog.arity() != 4 {
        return Err(CallError::new(
            "E_PURE_OS_CAND_ARITY",
            format!(
                "NVMe queue candidate `{}` arity {} != required 4",
                nvme_v2_prog.fn_name(),
                nvme_v2_prog.arity()
            ),
        ));
    }
    if !nvme_v2_prog.callees().is_empty()
        || !nvme_v2_prog.sw_callees().is_empty()
        || !nvme_v2_prog.sw_imports().is_empty()
    {
        return Err(CallError::new(
            "E_PURE_OS_CAND_CALLS",
            format!(
                "NVMe queue candidate `{}` must be a call-free Primitive leaf",
                nvme_v2_prog.fn_name()
            ),
        ));
    }
    let cand_pre = nvme_v2_prog.entry_pre();
    if !cand_pre.writable_const.contains(&(0, 4096))
        || !cand_pre.writable_const.contains(&(1, 128))
        || cand_pre.writable_const.len() != 2
        || !cand_pre.readable_const.is_empty()
    {
        return Err(CallError::new(
            "E_PURE_OS_CAND_PRE",
            format!(
                "NVMe queue candidate `{}` must declare exact `@pre writable_const 0 4096` and `@pre writable_const 1 128`",
                nvme_v2_prog.fn_name()
            ),
        ));
    }

    let cap_spec = ProtectedRegionSpec {
        region_id: "cap_arena".to_string(),
        authority_id: "cap_arena_authority".to_string(),
        byte_len: 2048,
        writable: true,
    };
    let gpu_spec = ProtectedRegionSpec {
        region_id: "gpu_disp".to_string(),
        authority_id: "gpu_compositor_authority".to_string(),
        byte_len: 4096,
        writable: true,
    };
    let nvme_spec = ProtectedRegionSpec {
        region_id: "nvme_state".to_string(),
        authority_id: "nvme_queue_authority".to_string(),
        byte_len: 4096,
        writable: true,
    };

    // Enforce `os_roles::check_os_node` on Candidate Child 3 as Primitive owning `nvme_state`.
    let nvme_cand_rule = ProfileNodeRule {
        node_name: nvme_v2_prog.fn_name().to_string(),
        role: NodeRole::Primitive {
            authority_id: "nvme_queue_authority".to_string(),
            exclusive_state_region: nvme_spec.clone(),
            allows_mmio_volatile: false,
            allowed_imports: Vec::new(),
            exported_permit_kind: None,
        },
        param_roles: vec![
            ParamRole::ProtectedRegion(nvme_spec.clone()),
            ParamRole::ScratchBuffer {
                len_bytes: 128,
                writable: true,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
        ],
        allow_pure_builtins: false,
    };
    let empty_catalog = ExactImportCatalog::new();
    let checked_cand = check_os_node(&nvme_v2_prog, &nvme_cand_rule, &empty_catalog)
        .map_err(|e| CallError::new(e.code(), e.message().to_string()))?;
    if checked_cand.role_kind() != CheckedNodeRoleKind::Primitive {
        return Err(CallError::new(
            "E_PURE_OS_ROLE_POLICY",
            "NVMe queue candidate checked role is not Primitive",
        ));
    }

    let cap_binding = SwImportRoleBinding {
        spec_id_override: None,
        contract_name: Some("os.cap_arena.check_op2_permit_producer".to_string()),
        param_kinds_override: Some(vec![
            ParamContractKind::ProtectedRegion(cap_spec.clone()),
            ParamContractKind::WritableBuffer { byte_len: 64 },
            ParamContractKind::Scalar,
            ParamContractKind::Scalar,
        ]),
        produces_permit: PermitProductionSpec::ReturnValue {
            authority_id: "cap_arena_authority".to_string(),
            permit_kind: PermitKind::CapabilityGrant,
            success_pred: SuccessPredicate::ReturnEqZero,
            required_op_const: Some((2, 2)),
            required_mailbox_consts: vec![
                MailboxWordInvariant::exact(1, 16, 5),
                MailboxWordInvariant::in_range(1, 24, 1, 2),
            ],
            bound_request_arg_indices: vec![1],
        },
        consumes_permit: None,
        owned_effects: OwnedEffectSet {
            owned_regions: vec![cap_spec.clone()],
            allows_mmio_volatile: false,
            exported_permits: vec![PermitKind::CapabilityGrant],
            consumed_permits: Vec::new(),
            required_authorities: vec!["cap_arena_authority".to_string()],
        },
    };

    let gpu_binding = SwImportRoleBinding {
        spec_id_override: None,
        contract_name: Some("os.gpu.compositor.auth".to_string()),
        param_kinds_override: Some(vec![
            ParamContractKind::ProtectedRegion(gpu_spec.clone()),
            ParamContractKind::WritableBuffer { byte_len: 64 },
            ParamContractKind::Scalar,
            ParamContractKind::Scalar,
        ]),
        produces_permit: PermitProductionSpec::None,
        consumes_permit: None,
        owned_effects: OwnedEffectSet {
            owned_regions: vec![gpu_spec.clone()],
            allows_mmio_volatile: false,
            exported_permits: Vec::new(),
            consumed_permits: Vec::new(),
            required_authorities: vec!["gpu_compositor_authority".to_string()],
        },
    };

    let boot_init_binding = SwImportRoleBinding {
        spec_id_override: None,
        contract_name: Some("os.nvme.boot_init.event0_only".to_string()),
        param_kinds_override: Some(vec![
            ParamContractKind::ProtectedRegion(nvme_spec.clone()),
            ParamContractKind::WritableBuffer { byte_len: 128 },
            ParamContractKind::Scalar,
            ParamContractKind::Scalar,
        ]),
        produces_permit: PermitProductionSpec::None,
        consumes_permit: None,
        owned_effects: OwnedEffectSet {
            owned_regions: vec![nvme_spec.clone()],
            allows_mmio_volatile: false,
            exported_permits: Vec::new(),
            consumed_permits: Vec::new(),
            required_authorities: vec!["nvme_queue_authority".to_string()],
        },
    };

    let mut role_policy = SwImportRolePolicy::strict();
    let cap_import_id = role_policy
        .bind_program(&cap_prog, cap_binding.clone())
        .map_err(|e| CallError::new("E_PURE_OS_ROLE_POLICY", e.to_string()))?;
    let (cap_check_id, _, _) = derive_sw_import_id_with_role_binding(&cap_prog, &cap_binding)
        .map_err(|e| CallError::new("E_PURE_OS_ROLE_POLICY", e.to_string()))?;
    if cap_import_id != cap_check_id {
        return Err(CallError::new(
            "E_PURE_OS_ROLE_POLICY",
            "derived cap_arena SwImportId mismatch",
        ));
    }

    let gpu_import_id = role_policy
        .bind_program(&gpu_prog, gpu_binding)
        .map_err(|e| CallError::new("E_PURE_OS_ROLE_POLICY", e.to_string()))?;
    let nvme_boot_init_import_id = role_policy
        .bind_program(&boot_init_prog, boot_init_binding)
        .map_err(|e| CallError::new("E_PURE_OS_ROLE_POLICY", e.to_string()))?;

    let nvme_v2_binding = SwImportRoleBinding {
        spec_id_override: None,
        contract_name: Some("os.nvme.queue.permit_consumer_arg3".to_string()),
        param_kinds_override: Some(vec![
            ParamContractKind::ProtectedRegion(nvme_spec.clone()),
            ParamContractKind::WritableBuffer { byte_len: 128 },
            ParamContractKind::Scalar,
            ParamContractKind::AffinePermit {
                kind: PermitKind::CapabilityGrant,
            },
        ]),
        produces_permit: PermitProductionSpec::None,
        consumes_permit: Some(PermitConsumptionSpec {
            permit_arg_idx: 3,
            required_kind: PermitKind::CapabilityGrant,
            required_authority_id: "cap_arena_authority".to_string(),
            required_authority_import_id: Some(cap_import_id),
            bound_request_arg_indices: vec![1],
        }),
        owned_effects: OwnedEffectSet {
            owned_regions: vec![nvme_spec.clone()],
            allows_mmio_volatile: false,
            exported_permits: Vec::new(),
            consumed_permits: vec![PermitKind::CapabilityGrant],
            required_authorities: vec!["cap_arena_authority".to_string()],
        },
    };
    let nvme_queue_v2_import_id = role_policy
        .bind_program(&nvme_v2_prog, nvme_v2_binding)
        .map_err(|e| CallError::new("E_PURE_OS_ROLE_POLICY", e.to_string()))?;

    Ok(R5ComposedRolePolicyBundle {
        cap_spec,
        gpu_spec,
        nvme_spec,
        cap_import_id,
        gpu_import_id,
        nvme_boot_init_import_id,
        nvme_queue_v2_import_id,
        role_policy,
    })
}

/// Build the strict consumer-owned [`SwImportRolePolicy`] and derive all 4 canonical v2
/// `SwImportId`s for the Step 2 Wave 2 shipping composed root (`os_step_root_nvme_auth_v2.nssa`).
pub fn build_r5_composed_role_policy_bundle() -> Result<R5ComposedRolePolicyBundle, CallError> {
    build_r5_composed_role_policy_bundle_with_nvme_ssa(OS_NVME_QUEUE_V2_SSA)
}

/// Reconstruct `os_step_root_nvme_auth_v2.nssa` with ONLY Child 3's `SwImportId` substituted
/// to `nvme_import_id` (leaving all 14 call sites, indices, operands, and children 0..2 untouched).
pub fn render_r5_composed_root_ssa_for_nvme_import(
    nvme_import_id: SwImportId,
) -> Result<String, CallError> {
    let default_call = format!(
        "call_sw @os_nvme_queue_v2_exec#{R5C_DEFAULT_NVME_QUEUE_V2_IMPORT_ID_HEX}("
    );
    let matches = OS_STEP_ROOT_NVME_AUTH_V2_SSA.matches(&default_call).count();
    if matches != 1 {
        return Err(CallError::new(
            "E_PURE_OS_ROOT_TEMPLATE",
            format!("expected exactly 1 Child 3 call_sw site in composed root template, found {matches}"),
        ));
    }
    let cand_hex = nvme_import_id.to_hex();
    if cand_hex == R5C_DEFAULT_NVME_QUEUE_V2_IMPORT_ID_HEX {
        return Ok(OS_STEP_ROOT_NVME_AUTH_V2_SSA.to_string());
    }
    let replacement = format!("call_sw @os_nvme_queue_v2_exec#{cand_hex}(");
    Ok(OS_STEP_ROOT_NVME_AUTH_V2_SSA.replacen(&default_call, &replacement, 1))
}

/// Compiled `CanonicalLinkedPcc` linked image for `os_step_root_nvme_auth_v2.nssa` + all 4
/// separately compiled certified children (`os_cap_arena_exec`, `os_gpu_compositor_auth_exec`,
/// `os_nvme_boot_init_exec`, and the bound Child 3 NVMe queue candidate).
#[derive(Clone, Debug)]
pub struct CompiledR5ComposedRootKernel {
    pub linked_text_bytes: Vec<u8>,
    pub caller_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub callees: Vec<ComposedRootCalleePlacement>,
    pub role_bundle: R5ComposedRolePolicyBundle,
}

struct PreparedR5ComposedInputs {
    role_bundle: R5ComposedRolePolicyBundle,
    root_ssa: String,
    link_table: SwLinkInputTable,
    label_by_fn: std::collections::BTreeMap<String, String>,
    cand_len: usize,
}

fn prepare_r5_composed_inputs_with_nvme_ssa(
    nvme_queue_ssa: &str,
) -> Result<PreparedR5ComposedInputs, CallError> {
    use noble_ssa::nssa_store_world_ir::{
        compute_portable_store_world_prog_blake3, parse_store_world_ssa_with_exact_imports,
    };
    use noble_ssa::os_roles::{
        check_os_node, ArenaSubregion, ArenaSubregionKind, CheckedNodeRoleKind, EventDispatchSpec,
        ExactImportCatalog, NodeRole, ParamRole, ProfileNodeRule,
    };

    let role_bundle = build_r5_composed_role_policy_bundle_with_nvme_ssa(nvme_queue_ssa)?;
    let reg = CalleeRegistry::with_builtin_proved_kernels();
    let mut link_table = SwLinkInputTable::new();
    let mut label_by_fn: std::collections::BTreeMap<String, String> =
        std::collections::BTreeMap::new();
    let mut catalog = ExactImportCatalog::new();
    let mut cand_len: usize = 0;

    let children: [(&str, &str, SwImportId, bool); 4] = [
        ("os_cap_arena", OS_CAP_ARENA_SSA, role_bundle.cap_import_id, false),
        (
            "os_gpu_compositor_auth",
            OS_GPU_COMPOSITOR_AUTH_SSA,
            role_bundle.gpu_import_id,
            false,
        ),
        (
            "os_nvme_boot_init",
            OS_NVME_BOOT_INIT_SSA,
            role_bundle.nvme_boot_init_import_id,
            false,
        ),
        (
            "os_nvme_queue_v2",
            nvme_queue_ssa,
            role_bundle.nvme_queue_v2_import_id,
            true,
        ),
    ];

    for (module_label, src, import_id, is_cand) in children {
        let parsed = parse_store_world_ssa(src, &reg)?;
        let art = compile_store_world_ssa_to_linked_elf(src, None)?;
        if is_cand {
            if art.linked_text_bytes.is_empty()
                || art.linked_text_bytes.len() > R5C_CHILD3_MAX_CODE_BYTES
            {
                return Err(CallError::new(
                    "E_PURE_OS_CAND_CODE_SIZE",
                    format!(
                        "NVMe queue candidate `{}` compiled size {} B outside 1..={} B",
                        parsed.fn_name(),
                        art.linked_text_bytes.len(),
                        R5C_CHILD3_MAX_CODE_BYTES
                    ),
                ));
            }
            if art.linked_text_bytes.last() != Some(&0xC3) {
                return Err(CallError::new(
                    "E_PURE_OS_CAND_RET",
                    format!(
                        "NVMe queue candidate `{}` last byte is {:?}, required 0xC3 (ret)",
                        parsed.fn_name(),
                        art.linked_text_bytes.last()
                    ),
                ));
            }
            if art.static_stack_bound_bytes > R5C_CHILD3_MAX_STACK_BYTES {
                return Err(CallError::new(
                    "E_PURE_OS_CAND_STACK",
                    format!(
                        "NVMe queue candidate `{}` stack {} B exceeds max {} B",
                        parsed.fn_name(),
                        art.static_stack_bound_bytes,
                        R5C_CHILD3_MAX_STACK_BYTES
                    ),
                ));
            }
            cand_len = art.linked_text_bytes.len();
        }

        let p_b3 = compute_portable_store_world_prog_blake3(&parsed)?;
        let binding = role_bundle
            .role_policy
            .binding_for_portable_prog(&p_b3)
            .ok_or_else(|| {
                CallError::new(
                    "E_PURE_OS_ROLE_POLICY",
                    format!("missing SwImportRoleBinding for `{}`", parsed.fn_name()),
                )
            })?;
        let (recheck_id, contract, effects) =
            derive_sw_import_id_with_role_binding(&parsed, binding)
                .map_err(|e| CallError::new("E_PURE_OS_ROLE_POLICY", e.to_string()))?;
        if recheck_id != import_id {
            return Err(CallError::new(
                "E_PURE_OS_ROLE_POLICY",
                format!("SwImportId mismatch for `{}`", parsed.fn_name()),
            ));
        }
        catalog
            .register(parsed.fn_name(), &parsed, contract, effects)
            .map_err(|e| CallError::new(e.code(), e.message().to_string()))?;

        let import_b3 = Blake3Hex::parse(&import_id.to_hex())
            .map_err(|e| CallError::new("E_PURE_OS_ROLE_POLICY", e.to_string()))?;
        let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
            parsed_prog: &parsed,
            text_bytes: art.linked_text_bytes,
            body_subranges: vec![CodeBodySubrange {
                start_offset: 0,
                end_offset: art.linked_text_len as u64,
            }],
            callee_target_offsets: Vec::new(),
            import_id_hex: Some(import_b3),
        })?;
        label_by_fn.insert(parsed.fn_name().to_string(), module_label.to_string());
        link_table.register(link_in)?;
    }

    let root_ssa = render_r5_composed_root_ssa_for_nvme_import(role_bundle.nvme_queue_v2_import_id)?;
    let root_rule = ProfileNodeRule {
        node_name: "os_step_root_nvme_auth_exec".to_string(),
        role: NodeRole::Root {
            entry_event_dispatch: EventDispatchSpec {
                event_arg_idx: 2,
                required_event_ids: vec![0, 1, 2, 3],
            },
            allowed_imports: vec![
                role_bundle.cap_import_id,
                role_bundle.gpu_import_id,
                role_bundle.nvme_boot_init_import_id,
                role_bundle.nvme_queue_v2_import_id,
            ],
            required_services: vec![
                role_bundle.cap_import_id,
                role_bundle.gpu_import_id,
                role_bundle.nvme_boot_init_import_id,
                role_bundle.nvme_queue_v2_import_id,
            ],
        },
        param_roles: vec![
            ParamRole::WorldArena {
                len_bytes: 16384,
                subregions: vec![
                    ArenaSubregion {
                        start_offset: 0,
                        len_bytes: 2048,
                        kind: ArenaSubregionKind::Protected(role_bundle.cap_spec.clone()),
                    },
                    ArenaSubregion {
                        start_offset: 2048,
                        len_bytes: 2048,
                        kind: ArenaSubregionKind::Scratch { writable: true },
                    },
                    ArenaSubregion {
                        start_offset: 4096,
                        len_bytes: 4096,
                        kind: ArenaSubregionKind::Protected(role_bundle.gpu_spec.clone()),
                    },
                    ArenaSubregion {
                        start_offset: 8192,
                        len_bytes: 4096,
                        kind: ArenaSubregionKind::Protected(role_bundle.nvme_spec.clone()),
                    },
                ],
            },
            ParamRole::ScratchBuffer {
                len_bytes: 128,
                writable: true,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
            ParamRole::Scalar {
                min: 0,
                max: u64::MAX,
            },
        ],
        allow_pure_builtins: false,
    };
    let root_prog = parse_store_world_ssa_with_exact_imports(&root_ssa, &reg, &catalog)?;
    let checked_root = check_os_node(&root_prog, &root_rule, &catalog)
        .map_err(|e| CallError::new(e.code(), e.message().to_string()))?;
    if checked_root.role_kind() != CheckedNodeRoleKind::Root
        || checked_root.consumed_permits().len() != 1
    {
        return Err(CallError::new(
            "E_PURE_OS_ROLE_POLICY",
            "reconstructed composed root failed Root role / single affine permit check",
        ));
    }

    Ok(PreparedR5ComposedInputs {
        role_bundle,
        root_ssa,
        link_table,
        label_by_fn,
        cand_len,
    })
}

/// Compile BOTH `CanonicalLinkedPcc` AND baseline stack-slot linked binaries for
/// `os_step_root_nvme_auth_v2` linked with any candidate Child 3 NVMe queue `.nssa` source
/// (used by the parameterized AMD Zen 5 guarded silicon differential parity harness).
pub(crate) fn compile_r5_composed_root_pair_with_nvme_ssa(
    nvme_queue_ssa: &str,
) -> Result<(Vec<u8>, Vec<u8>), CallError> {
    let prep = prepare_r5_composed_inputs_with_nvme_ssa(nvme_queue_ssa)?;
    let canonical = compile_store_world_regalloc_ssa_with_link_table(
        &prep.root_ssa,
        None,
        &prep.link_table,
        RegallocCalleeAbiKind::StackStoreWorld,
        RegallocEmitMode::CanonicalLinkedPcc,
    )?;
    let baseline =
        compile_store_world_ssa_with_link_inputs(&prep.root_ssa, None, &prep.link_table)?;
    Ok((canonical.linked_text_bytes, baseline.linked_text_bytes))
}

/// Compile the 4 Step 2/3 certified child leaves (parameterized over Child 3 NVMe queue `.nssa`)
/// and link `os_step_root_nvme_auth_v2` strictly in `RegallocEmitMode::CanonicalLinkedPcc` via
/// consumer-owned v2 `SwImportId`s.
pub fn compile_r5_composed_root_kernel_with_nvme_ssa(
    os_step_vaddr: u64,
    nvme_queue_ssa: &str,
) -> Result<CompiledR5ComposedRootKernel, CallError> {
    let prep = prepare_r5_composed_inputs_with_nvme_ssa(nvme_queue_ssa)?;

    let canonical = compile_store_world_regalloc_ssa_with_link_table(
        &prep.root_ssa,
        None,
        &prep.link_table,
        RegallocCalleeAbiKind::StackStoreWorld,
        RegallocEmitMode::CanonicalLinkedPcc,
    )?;

    if canonical.caller_len != R5C_ROOT_CALLER_LEN {
        return Err(CallError::new(
            "E_PURE_OS_R5_COMPOSED_LAYOUT",
            format!(
                "expected composed root caller_len {}, got {}",
                R5C_ROOT_CALLER_LEN, canonical.caller_len
            ),
        ));
    }
    if canonical.static_stack_bound_bytes > R5C_ROOT_MAX_STACK_BYTES {
        return Err(CallError::new(
            "E_PURE_OS_CAND_STACK",
            format!(
                "composed root static_stack_bound_bytes ({} B) exceeds ABI max {} B",
                canonical.static_stack_bound_bytes, R5C_ROOT_MAX_STACK_BYTES
            ),
        ));
    }
    if canonical.callees.len() != 4 {
        return Err(CallError::new(
            "E_PURE_OS_R5_COMPOSED_CALLEES",
            format!(
                "expected 4 linked callees in os_step_root_nvme_auth_exec, got {}",
                canonical.callees.len()
            ),
        ));
    }

    let expected_layout: [(usize, usize); 4] = [
        (R5C_CHILD0_BOOT_INIT_OFFSET, R5C_CHILD0_BOOT_INIT_LEN),
        (R5C_CHILD1_CAP_ARENA_OFFSET, R5C_CHILD1_CAP_ARENA_LEN),
        (R5C_CHILD2_GPU_AUTH_OFFSET, R5C_CHILD2_GPU_AUTH_LEN),
        (R5C_CHILD3_NVME_QUEUE_OFFSET, prep.cand_len),
    ];
    for (idx, (cw, &(exp_off, exp_len))) in canonical
        .callees
        .iter()
        .zip(expected_layout.iter())
        .enumerate()
    {
        if cw.target_offset != exp_off || cw.byte_len != exp_len {
            return Err(CallError::new(
                "E_PURE_OS_R5_COMPOSED_LAYOUT",
                format!(
                    "composed child[{idx}] `{}` placed at ({}, {} B) != expected ({exp_off}, {exp_len} B)",
                    cw.name, cw.target_offset, cw.byte_len
                ),
            ));
        }
    }

    // Verify ALL 4 inter-function gaps are exact 0xCC trap padding and Child 3 ends in 0xC3 (ret).
    for (gap_start, gap_end) in R5C_INTER_FUNCTION_GAPS {
        if !canonical.linked_text_bytes[gap_start..gap_end]
            .iter()
            .all(|&b| b == 0xCC)
        {
            return Err(CallError::new(
                "E_PURE_OS_R5_COMPOSED_PADDING",
                format!("inter-function gap [{gap_start}..{gap_end}) is not 100% 0xCC padding"),
            ));
        }
    }
    let expected_linked_len = R5C_CHILD3_NVME_QUEUE_OFFSET + prep.cand_len;
    if canonical.linked_text_bytes.len() != expected_linked_len
        || expected_linked_len > R5C_KERNEL_RX_WINDOW_BYTES
        || canonical.linked_text_bytes.last() != Some(&0xC3)
    {
        return Err(CallError::new(
            "E_PURE_OS_R5_COMPOSED_LAYOUT",
            format!(
                "linked root size {} B (expected {expected_linked_len} B <= {R5C_KERNEL_RX_WINDOW_BYTES} B) or non-0xC3 terminator",
                canonical.linked_text_bytes.len()
            ),
        ));
    }

    let mut callees = Vec::with_capacity(canonical.callees.len());
    for cw in &canonical.callees {
        let label = prep
            .label_by_fn
            .get(&cw.name)
            .cloned()
            .unwrap_or_else(|| cw.name.clone());
        callees.push(ComposedRootCalleePlacement {
            name: label,
            fn_name: cw.name.clone(),
            vaddr: os_step_vaddr + cw.target_offset as u64,
            target_offset_in_linked: cw.target_offset,
            byte_len: cw.byte_len,
            raw_text_blake3: cw.raw_text_blake3.clone(),
        });
    }

    Ok(CompiledR5ComposedRootKernel {
        linked_text_bytes: canonical.linked_text_bytes,
        caller_len: canonical.caller_len,
        frame_bytes: canonical.frame_bytes,
        static_stack_bound_bytes: canonical.static_stack_bound_bytes,
        raw_linked_text_blake3: canonical.raw_linked_text_blake3,
        linked_text_blake3: canonical.linked_text_blake3,
        callees,
        role_bundle: prep.role_bundle,
    })
}

/// Compile the 4 Step 2 Wave 2 certified child leaves and link `os_step_root_nvme_auth_v2.nssa`
/// strictly in `RegallocEmitMode::CanonicalLinkedPcc` via consumer-owned v2 `SwImportId`s.
pub fn compile_r5_composed_root_kernel(
    os_step_vaddr: u64,
) -> Result<CompiledR5ComposedRootKernel, CallError> {
    compile_r5_composed_root_kernel_with_nvme_ssa(os_step_vaddr, OS_NVME_QUEUE_V2_SSA)
}

// ----------------------------------------------------------------------------
// Fixed 4 KiB W^X Memory Map for `--r5-hw-composed` (Mirrored in Verus
// `crates/noble-pcc-core/src/pvh_pt_audit.rs::R5_COMPOSED_BOOT_LAYOUT`)
// ----------------------------------------------------------------------------

pub const R5C_RX_LOAD_PAGES: usize = 5; // Page 0 bridge + Pages 1..5 linked root (13,891 B)
pub const R5C_RX_LOAD_SIZE: usize = R5C_RX_LOAD_PAGES * PAGE_SIZE; // 20,480 B (0x5000)
pub const R5C_OS_STEP_VADDR: u64 = RX_LOAD_VADDR + PAGE_SIZE as u64; // 0x0020_1000
pub const R5C_RW_LOAD_VADDR: u64 = RX_LOAD_VADDR + R5C_RX_LOAD_SIZE as u64; // 0x0020_5000
pub const R5C_RW_LOAD_FILE_OFFSET: u64 = RX_LOAD_FILE_OFFSET + R5C_RX_LOAD_SIZE as u64; // 0x6000
pub const R5C_RW_LOAD_FILE_PAGES: usize = 5; // PML4, PDPT, PD, PT, GDT+IDT+strings
pub const R5C_RW_LOAD_FILESZ: usize = R5C_RW_LOAD_FILE_PAGES * PAGE_SIZE; // 0x5000
pub const R5C_RW_LOAD_MEM_PAGES: usize = 26; // Pages 5..31
pub const R5C_RW_LOAD_MEMSZ: usize = R5C_RW_LOAD_MEM_PAGES * PAGE_SIZE; // 0x1A000
pub const R5C_ELF_TOTAL_BYTES: usize =
    RX_LOAD_FILE_OFFSET as usize + R5C_RX_LOAD_SIZE + R5C_RW_LOAD_FILESZ; // 0xB000

pub const R5C_PML4_VADDR: u64 = R5C_RW_LOAD_VADDR; // 0x0020_5000
pub const R5C_PDPT_VADDR: u64 = R5C_RW_LOAD_VADDR + PAGE_SIZE as u64; // 0x0020_6000
pub const R5C_PD_VADDR: u64 = R5C_RW_LOAD_VADDR + (2 * PAGE_SIZE) as u64; // 0x0020_7000
pub const R5C_PT_VADDR: u64 = R5C_RW_LOAD_VADDR + (3 * PAGE_SIZE) as u64; // 0x0020_8000
pub const R5C_GDT_IDT_VADDR: u64 = R5C_RW_LOAD_VADDR + (4 * PAGE_SIZE) as u64; // 0x0020_9000
pub const R5C_GDTR_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x18; // 0x0020_9018
pub const R5C_IDTR_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x28; // 0x0020_9028
pub const R5C_IDT_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x100; // 0x0020_9100
pub const R5C_STR_PAYLOAD_A_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x400; // 0x0020_9400
pub const R5C_STR_PAYLOAD_B_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x440; // 0x0020_9440
pub const R5C_STR_AUTH_OK_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x480; // 0x0020_9480
pub const R5C_STR_DENIED_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x4c0; // 0x0020_94C0
pub const R5C_STR_FAIL_VADDR: u64 = R5C_GDT_IDT_VADDR + 0x500; // 0x0020_9500

pub const R5C_OS_WORLD_VADDR: u64 = R5C_RW_LOAD_VADDR + (5 * PAGE_SIZE) as u64; // 0x0020_A000 (4p)
pub const R5C_IO_BUF_VADDR: u64 = R5C_RW_LOAD_VADDR + (9 * PAGE_SIZE) as u64; // 0x0020_E000 (1p)
pub const R5C_BRIDGE_STATE_VADDR: u64 = R5C_RW_LOAD_VADDR + (10 * PAGE_SIZE) as u64; // 0x0020_F000 (1p)
pub const R5C_NVME_IOSQ_VADDR: u64 = R5C_RW_LOAD_VADDR + (11 * PAGE_SIZE) as u64; // 0x0021_0000 (1p)
pub const R5C_NVME_IOCQ_VADDR: u64 = R5C_RW_LOAD_VADDR + (12 * PAGE_SIZE) as u64; // 0x0021_1000 (1p)
pub const R5C_NVME_ASQ_VADDR: u64 = R5C_RW_LOAD_VADDR + (13 * PAGE_SIZE) as u64; // 0x0021_2000 (1p)
pub const R5C_NVME_ACQ_VADDR: u64 = R5C_RW_LOAD_VADDR + (14 * PAGE_SIZE) as u64; // 0x0021_3000 (1p)
pub const R5C_DMA_BUF0_VADDR: u64 = R5C_RW_LOAD_VADDR + (15 * PAGE_SIZE) as u64; // 0x0021_4000 (2p)
pub const R5C_MMIO_PT_POOL_VADDR: u64 = R5C_RW_LOAD_VADDR + (17 * PAGE_SIZE) as u64; // 0x0021_6000 (4p)
pub const R5C_MMIO_PT_POOL_END: u64 = R5C_RW_LOAD_VADDR + (21 * PAGE_SIZE) as u64; // 0x0021_A000
pub const R5C_STACK_GUARD_PAGE_IDX: usize = R5C_RX_LOAD_PAGES + 21; // Page 26 (0x0021_A000)
pub const R5C_STACK_GUARD_VADDR: u64 = R5C_RW_LOAD_VADDR + (21 * PAGE_SIZE) as u64; // 0x0021_A000 (P=0)
pub const R5C_STACK_VADDR: u64 = R5C_RW_LOAD_VADDR + (22 * PAGE_SIZE) as u64; // 0x0021_B000 (4p)
pub const R5C_STACK_TOP_VADDR: u64 = R5C_RW_LOAD_VADDR + (26 * PAGE_SIZE) as u64; // 0x0021_F000

const R5C_ST_MMIO_PT_NEXT: i8 = 0x00;
const R5C_ST_NVME_BAR0: i8 = 0x08;
const R5C_ST_NVME_DB_STRIDE: i8 = 0x10;
const R5C_ST_SAVED_CAP_SLOT: i8 = 0x18;
const R5C_ST_SAVED_CAP_EPOCH: i8 = 0x20;

/// Distinctive authorized LBA 0 payload (written via `event=3, sub_op=1` before cap revocation).
pub const R5C_PAYLOAD_A_BYTES: &[u8] = b"NOBLE_AUTH_NVME_LBA0_OK_V2";
/// Distinctive forbidden payload (attempted via `event=3, sub_op=1` AFTER cap revocation; MUST NOT hit LBA 0!).
pub const R5C_PAYLOAD_B_BYTES: &[u8] = b"NOBLE_REVOKED_FORBIDDEN_PAYLOAD";

/// Complete in-memory compiled Step 2 Wave 2 `--r5-hw-composed` shipping PVH ELF64 image.
#[derive(Clone, Debug)]
pub struct CompiledR5ComposedOsImage {
    pub elf_bytes: Vec<u8>,
    pub bridge_bytes: Vec<u8>,
    pub pm32_boot_len: usize,
    pub runtime_loop_entry_vaddr: u64,
    pub os_step_vaddr: u64,
    pub linked_kernel_bytes: Vec<u8>,
    pub caller_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub total_exec_rx_bytes: u64,
    pub proven_body_union_bytes: u64,
    pub padding_bytes: u64,
    pub unverified_rx_bytes: u64,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub elf_blake3: String,
    pub callees: Vec<ComposedRootCalleePlacement>,
}

impl CompiledR5ComposedOsImage {
    /// Construct the exact [`crate::bridge_audit::ComposedNvmeBridgeSpec`] for this image
    /// so `crate::bridge_audit::audit_composed_nvme_bridge` audits every instruction and layout invariant.
    pub fn bridge_audit_spec(&self) -> crate::bridge_audit::ComposedNvmeBridgeSpec {
        use crate::bridge_audit::{ComposedNvmeBridgeSpec, VaddrRange};

        let mut admitted_nonroot_ranges = Vec::with_capacity(self.callees.len());
        let mut proven_body_ranges = Vec::with_capacity(1 + self.callees.len());
        proven_body_ranges.push(VaddrRange::new(self.os_step_vaddr, self.caller_len as u64));
        for c in &self.callees {
            let r = VaddrRange::new(c.vaddr, c.byte_len as u64);
            admitted_nonroot_ranges.push(r);
            proven_body_ranges.push(r);
        }

        ComposedNvmeBridgeSpec {
            bridge_rx_range: VaddrRange::new(RX_LOAD_VADDR, self.bridge_bytes.len() as u64),
            os_step_vaddr: self.os_step_vaddr,
            root_rx_range: VaddrRange::new(
                self.os_step_vaddr,
                self.linked_kernel_bytes.len() as u64,
            ),
            admitted_nonroot_ranges,
            proven_body_ranges,
            allow_int3_trap_padding: true,
            pml4_vaddr: R5C_PML4_VADDR,
            page_tables_range: VaddrRange::new(R5C_PML4_VADDR, (4 * PAGE_SIZE) as u64),
            gdt_idt_range: VaddrRange::new(R5C_GDT_IDT_VADDR, PAGE_SIZE as u64),
            mmio_pt_pool_range: VaddrRange::new(R5C_MMIO_PT_POOL_VADDR, (4 * PAGE_SIZE) as u64),
            stack_guard_range: VaddrRange::new(R5C_STACK_GUARD_VADDR, PAGE_SIZE as u64),
            stack_range: VaddrRange::new(R5C_STACK_VADDR, (4 * PAGE_SIZE) as u64),
            os_world_vaddr: R5C_OS_WORLD_VADDR,
            io_buf_vaddr: R5C_IO_BUF_VADDR,
            io_buf_len: PAGE_SIZE as u64,
            bridge_state_range: VaddrRange::new(R5C_BRIDGE_STATE_VADDR, PAGE_SIZE as u64),
            runtime_dma_ranges: vec![VaddrRange::new(R5C_DMA_BUF0_VADDR, (2 * PAGE_SIZE) as u64)],
            nvme_iosq_vaddr: R5C_NVME_IOSQ_VADDR,
            nvme_iocq_vaddr: R5C_NVME_IOCQ_VADDR,
            nvme_admin_queues_range: VaddrRange::new(R5C_NVME_ASQ_VADDR, (2 * PAGE_SIZE) as u64),
            runtime_loop_entry_vaddr: self.runtime_loop_entry_vaddr,
            state_off_nvme_bar0: R5C_ST_NVME_BAR0 as u64,
            state_off_nvme_db_stride: R5C_ST_NVME_DB_STRIDE as u64,
        }
    }
}

/// JSON build receipt emitted by `noble-lower build-pure-noble-os --r5-hw-composed --out <ELF>`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct R5ComposedOsBuildReceipt {
    pub schema: String,
    pub status: String,
    pub built: bool,
    pub output_path: String,
    pub elf_bytes: usize,
    pub elf_blake3: String,
    pub bridge_bytes: usize,
    pub pm32_boot_len: usize,
    pub runtime_loop_entry_vaddr_hex: String,
    pub os_step_vaddr_hex: String,
    pub pml4_vaddr_hex: String,
    pub stack_guard_vaddr_hex: String,
    pub stack_top_vaddr_hex: String,
    pub caller_len: usize,
    pub linked_kernel_len: usize,
    pub frame_bytes: usize,
    pub static_stack_bound_bytes: usize,
    pub total_exec_rx_bytes: u64,
    pub proven_body_union_bytes: u64,
    pub padding_bytes: u64,
    pub unverified_rx_bytes: u64,
    pub raw_linked_text_blake3: String,
    pub linked_text_blake3: String,
    pub wx_enforced: bool,
    pub zero_wx_segments: bool,
    pub stack_guard_unmapped: bool,
    pub callees: Vec<ComposedRootCalleePlacement>,
}

/// Emit compact `print_cstr(rsi = null_terminated_cstr)` calling `fn_com1_putc`.
fn emit_r5c_print_cstr(a: &mut TrampolineAsm, fn_com1_putc: usize) -> Result<usize, CallError> {
    let fn_off = a.pos();
    let lp = a.pos();
    a.emit(&[0xac, 0x84, 0xc0]); // lodsb; test al, al
    let jz_done = a.emit_jcc_rel8_placeholder(0x74);
    a.emit_call_rel32_to(fn_com1_putc)?;
    a.emit_jcc_rel8_to(0xeb, lp)?;
    a.patch_rel8_here(jz_done)?;
    a.emit(&[0xc3]); // ret
    Ok(fn_off)
}

/// Emit boot-only one-shot 2 MiB RW+NX MMIO mapper (`fn_map_mmio_2m(rdi = bar0_pa)`) with
/// explicit `pool_end` bounds check, `PS_2M`, `bts rax, 63` (`PTE_NX`), and safe CR3 reload.
fn emit_r5c_map_mmio_2m(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x48, 0x89, 0xf8, 0x48, 0x25]); // mov rax, rdi; and rax, ~0x1fffff
    a.emit_u32(0xffe0_0000);
    a.emit(&[0x41, 0xb8]); // mov r8d, R5C_PML4_VADDR
    a.emit_u32(R5C_PML4_VADDR as u32);
    a.emit(&[0x41, 0xb1, 39]); // mov r9b, 39

    let lvl_loop = a.pos();
    a.emit(&[0x48, 0x89, 0xc2, 0x44, 0x88, 0xc9, 0x48, 0xd3, 0xea, 0x81, 0xe2]);
    a.emit_u32(0x1ff);
    a.emit(&[0x41, 0x80, 0xf9, 21]);
    let je_pde = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x49, 0x8b, 0x0c, 0xd0, 0xf6, 0xc1, 1]);
    let jnz_pres = a.emit_jcc_rel8_placeholder(0x75);
    a.emit(&[0x48, 0x8b, 0x4d, R5C_ST_MMIO_PT_NEXT as u8]); // mov rcx, [rbp + 0]
    a.emit(&[0x48, 0x81, 0xf9]); // cmp rcx, R5C_MMIO_PT_POOL_END (explicit pool-end check!)
    a.emit_u32(R5C_MMIO_PT_POOL_END as u32);
    let jae_oom = a.emit_jcc_rel8_placeholder(0x73);
    a.emit(&[0x81, 0x45, R5C_ST_MMIO_PT_NEXT as u8]); // add dword ptr [rbp + 0], 0x1000
    a.emit_u32(0x1000);
    a.emit(&[0x48, 0x83, 0xc9, 3, 0x49, 0x89, 0x0c, 0xd0]); // or rcx, 3; mov [r8+rdx*8], rcx
    a.patch_rel8_here(jnz_pres)?;
    a.emit(&[0x66, 0x81, 0xe1, 0x00, 0xf0, 0x49, 0x89, 0xc8, 0x41, 0x80, 0xe9, 9]);
    a.emit_jcc_rel8_to(0xeb, lvl_loop)?;

    a.patch_rel8_here(je_pde)?;
    a.emit(&[0x0c, (PTE_PRESENT | PTE_WRITABLE | PTE_PWT_PCD | PTE_PS_2M) as u8]); // or al, 0x9b
    a.emit(&[0x48, 0x0f, 0xba, 0xe8, 63]); // bts rax, 63 (PTE_NX!)
    a.emit(&[0x49, 0x89, 0x04, 0xd0]); // mov [r8 + rdx*8], rax
    a.emit(&[0x0f, 0x20, 0xd8, 0x0f, 0x22, 0xd8, 0xc3]); // mov rax, cr3; mov cr3, rax; ret

    a.patch_rel8_here(jae_oom)?;
    let local_hlt = a.pos();
    a.emit(&[0xfa, 0xf4]); // cli; hlt
    a.emit_jcc_rel8_to(0xeb, local_hlt)?;
    Ok(fn_off)
}

/// Emit boot-only PCI bus 0 NVMe scanner (`fn_pci_find_nvme() -> rax = 64-bit BAR0`).
/// Saves BAR0 in `[rbp + R5C_ST_NVME_BAR0]`. Pushes `rbx, r12` (stack-balanced).
fn emit_r5c_pci_find_nvme(
    a: &mut TrampolineAsm,
    fn_pci_read32: usize,
    fn_pci_write32: usize,
) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53, 0x41, 0x54]); // push rbx; push r12
    a.emit(&[0x31, 0xdb]); // xor ebx, ebx
    a.emit(&[0x41, 0xbc]); // mov r12d, 0x8000_0000
    a.emit_u32(0x8000_0000);

    let dev_loop = a.pos();
    a.emit(&[0xb0, 0x00]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x83, 0xf8, 0xff]); // cmp eax, -1
    let je_next = a.emit_jcc_rel32_placeholder(0x84);

    a.emit(&[0xb0, 0x08]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0xc1, 0xe8, 8, 0x3d]); // shr eax, 8; cmp eax, 0x010802 (NVMe)
    a.emit_u32(0x0001_0802);
    let jne_next = a.emit_jcc_rel32_placeholder(0x85);

    // Enable PCI Memory Space + Bus Master (0x06)
    a.emit(&[0xb0, 0x04]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x83, 0xc8, 0x06, 0x89, 0xc2, 0xb0, 0x04]);
    a.emit_call_rel32_to(fn_pci_write32)?;

    // Read 64-bit BAR0 (reg 0x10 + 0x14)
    a.emit(&[0xb0, 0x10]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x25]); // and eax, 0xffff_f000
    a.emit_u32(0xffff_f000);
    a.emit(&[0x48, 0x89, 0xc3]); // mov rbx, rax
    a.emit(&[0xb0, 0x14]);
    a.emit_call_rel32_to(fn_pci_read32)?;
    a.emit(&[0x48, 0xc1, 0xe0, 32, 0x48, 0x09, 0xc3]); // shl rax, 32; or rbx, rax
    a.emit(&[0x48, 0x89, 0x5d, R5C_ST_NVME_BAR0 as u8]); // mov [rbp + 0x08], rbx
    let jmp_done = a.emit_jmp_rel32_placeholder();

    a.patch_call_rel32_here(je_next)?;
    a.patch_call_rel32_here(jne_next)?;
    a.emit(&[0x66, 0x41, 0x81, 0xc4]); // add r12w, 0x0800
    a.emit_u16(0x0800);
    a.emit_jcc_rel32_to(0x85, dev_loop)?;

    a.patch_call_rel32_here(jmp_done)?;
    a.emit(&[0x48, 0x89, 0xd8, 0x41, 0x5c, 0x5b, 0xc3]); // mov rax, rbx; pop r12; pop rbx; ret
    Ok(fn_off)
}

/// Emit boot-only NVMe 1.4 Admin SQ0/CQ0 initialization creating I/O CQ1 + I/O SQ1.
/// Performs ZERO writes to `os_world` (delegated strictly to `os_nvme_boot_init_exec` via `event=0`).
fn emit_r5c_nvme_admin_init(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53]); // push rbx
    a.emit(&[0x48, 0x8b, 0x5d, R5C_ST_NVME_BAR0 as u8]); // mov rbx, [rbp + 0x08]

    // Read CAP (+0x00), compute doorbell stride = 4 << ((CAP >> 32) & 0xF)
    a.emit(&[0x48, 0x8b, 0x03, 0x48, 0xc1, 0xe8, 32, 0x83, 0xe0, 0x0f]);
    a.emit(&[0x88, 0xc1, 0xb8]);
    a.emit_u32(4);
    a.emit(&[0x48, 0xd3, 0xe0, 0x48, 0x89, 0x45, R5C_ST_NVME_DB_STRIDE as u8]);

    // Disable NVMe controller: CC (+0x14) = 0, wait CSTS (+0x1C).RDY == 0
    a.emit(&[0xc7, 0x43, 0x14]);
    a.emit_u32(0);
    let wait_rdy0 = a.pos();
    a.emit(&[0xf7, 0x43, 0x1c]);
    a.emit_u32(1);
    a.emit_jcc_rel8_to(0x75, wait_rdy0)?;

    // Configure AQA (+0x24) = 0x000F_000F (16 entries), ASQ (+0x28), ACQ (+0x30)
    a.emit(&[0xc7, 0x43, 0x24]);
    a.emit_u32(0x000f_000f);
    a.emit(&[0xb8]);
    a.emit_u32(R5C_NVME_ASQ_VADDR as u32);
    a.emit(&[0x48, 0x89, 0x43, 0x28]);
    a.emit(&[0xb8]);
    a.emit_u32(R5C_NVME_ACQ_VADDR as u32);
    a.emit(&[0x48, 0x89, 0x43, 0x30]);

    // Enable NVMe controller: CC (+0x14) = 0x0046_0001 (IOCQES=4, IOSQES=6, EN=1), wait CSTS.RDY == 1
    a.emit(&[0xc7, 0x43, 0x14]);
    a.emit_u32(0x0046_0001);
    let wait_rdy1 = a.pos();
    a.emit(&[0xf7, 0x43, 0x1c]);
    a.emit_u32(1);
    a.emit_jcc_rel8_to(0x74, wait_rdy1)?;

    // Admin Cmd 1: Create I/O CQ (qid=1, qsize=15, PC=1, PRP1=R5C_NVME_IOCQ_VADDR)
    a.emit(&[0xbf]);
    a.emit_u32(R5C_NVME_ASQ_VADDR as u32);
    a.emit(&[0xc7, 0x07]);
    a.emit_u32(0x0001_0005);
    a.emit(&[0xb8]);
    a.emit_u32(R5C_NVME_IOCQ_VADDR as u32);
    a.emit(&[0x48, 0x89, 0x47, 24]);
    a.emit(&[0xc7, 0x47, 40]);
    a.emit_u32(0x000f_0001);
    a.emit(&[0xc7, 0x47, 44]);
    a.emit_u32(1);
    a.emit(&[0xc7, 0x83]); // SQ0 tail DB = 1
    a.emit_u32(0x1000);
    a.emit_u32(1);
    a.emit(&[0xbe]);
    a.emit_u32((R5C_NVME_ACQ_VADDR + 14) as u32);
    let wait_acq0 = a.pos();
    a.emit(&[0xf6, 0x06, 0x01]);
    a.emit_jcc_rel8_to(0x74, wait_acq0)?;
    a.emit(&[0x48, 0x8b, 0x4d, R5C_ST_NVME_DB_STRIDE as u8]);
    a.emit(&[0xc7, 0x84, 0x0b]); // CQ0 head DB = 1
    a.emit_u32(0x1000);
    a.emit_u32(1);

    // Admin Cmd 2: Create I/O SQ (qid=1, qsize=15, cqid=1, PC=1, PRP1=R5C_NVME_IOSQ_VADDR)
    a.emit(&[0xbf]);
    a.emit_u32((R5C_NVME_ASQ_VADDR + 64) as u32);
    a.emit(&[0xc7, 0x07]);
    a.emit_u32(0x0002_0001);
    a.emit(&[0xb8]);
    a.emit_u32(R5C_NVME_IOSQ_VADDR as u32);
    a.emit(&[0x48, 0x89, 0x47, 24]);
    a.emit(&[0xc7, 0x47, 40]);
    a.emit_u32(0x000f_0001);
    a.emit(&[0xc7, 0x47, 44]);
    a.emit_u32(0x0001_0001);
    a.emit(&[0xc7, 0x83]); // SQ0 tail DB = 2
    a.emit_u32(0x1000);
    a.emit_u32(2);
    a.emit(&[0xbe]);
    a.emit_u32((R5C_NVME_ACQ_VADDR + 30) as u32);
    let wait_acq1 = a.pos();
    a.emit(&[0xf6, 0x06, 0x01]);
    a.emit_jcc_rel8_to(0x74, wait_acq1)?;
    a.emit(&[0x48, 0x8b, 0x4d, R5C_ST_NVME_DB_STRIDE as u8]);
    a.emit(&[0xc7, 0x84, 0x0b]); // CQ0 head DB = 2
    a.emit_u32(0x1000);
    a.emit_u32(2);

    a.emit(&[0x5b, 0xc3]); // pop rbx; ret
    Ok(fn_off)
}

/// Emit frozen runtime NVMe SUBMIT + CQ1 POLL helper (`fn_nvme_exec_io() -> rax`).
///
/// Assumes caller has populated `io_buf[0]=slot, [8]=epoch, [32..72)=(opcode,nsid,slba,nlb,prp1)`.
/// Satisfies every check of `crate::bridge_audit::audit_composed_nvme_bridge`:
/// - Calls ONLY `R5C_OS_STEP_VADDR` (`os_step_root_nvme_auth_exec`) with exact `rdi=os_world, rsi=io_buf`.
/// - 64-bit `test rax, rax; jnz` skips SQE copy, SQ1 doorbell, and POLL on any non-zero SUBMIT rc.
/// - Strictly on `rax == 0`: loads `[io_buf + 112]` (`new_tail`), copies exact 64B SQE via `rep movsq`,
///   rings SQ1 doorbell ONCE.
/// - POLL copies exact 16B CQE ingress (`movsq; movsq`), calls `os_step(event=3, sub_op=2)`, and rings
///   CQ1 doorbell strictly on `rax == 0 || rax == -96` (loops on `1`, exits without doorbell on `-30`).
fn emit_r5c_nvme_exec_io(a: &mut TrampolineAsm) -> Result<usize, CallError> {
    let fn_off = a.pos();
    a.emit(&[0x53]); // push rbx (aligns rsp to 0 mod 16 before `call os_step`!)

    // --- SUBMIT TX ---
    a.emit(&[0xbf]); // mov edi, R5C_OS_WORLD_VADDR
    a.emit_u32(R5C_OS_WORLD_VADDR as u32);
    a.emit(&[0xbe]); // mov esi, R5C_IO_BUF_VADDR
    a.emit_u32(R5C_IO_BUF_VADDR as u32);
    a.emit(&[0xba, 3, 0, 0, 0]); // mov edx, 3 (EVENT_NVME)
    a.emit(&[0x31, 0xc9]); // xor ecx, ecx
    a.emit(&[0x48, 0xc7, 0x46, 24, 1, 0, 0, 0]); // mov qword ptr [rsi + 24], 1 (SUBMIT)
    a.emit_call_abs_vaddr(R5C_OS_STEP_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]); // 64-bit test rax, rax
    let jnz_done = a.emit_jcc_rel32_placeholder(0x85); // skip SQE copy, SQ1 DB, and POLL on != 0!

    // Strictly on rax == 0:
    a.emit(&[0xbe]); // mov esi, R5C_IO_BUF_VADDR
    a.emit_u32(R5C_IO_BUF_VADDR as u32);
    a.emit(&[0x8b, 0x5e, 112]); // mov ebx, [rsi + 112] (new_tail)
    a.emit(&[0x89, 0xd8, 0x83, 0xe8, 1, 0x83, 0xe0, 15, 0xc1, 0xe0, 6]); // ((ebx-1)&15)<<6
    a.emit(&[0x48, 0x8d, 0xb0]); // lea rsi, [rax + os_world + 8192 + 64]
    a.emit_u32((R5C_OS_WORLD_VADDR + 8192 + 64) as u32);
    a.emit(&[0x48, 0x8d, 0xb8]); // lea rdi, [rax + nvme_iosq]
    a.emit_u32(R5C_NVME_IOSQ_VADDR as u32);
    a.emit(&[0xb9, 8, 0, 0, 0, 0xf3, 0x48, 0xa5]); // mov ecx, 8; rep movsq (exact 64B SQE!)
    a.emit(&[0x48, 0x8b, 0x55, R5C_ST_NVME_BAR0 as u8]); // mov rdx, [rbp + 0x08]
    a.emit(&[0x48, 0x8b, 0x4d, R5C_ST_NVME_DB_STRIDE as u8]); // mov rcx, [rbp + 0x10]
    a.emit(&[0x48, 0x8d, 0x94, 0x4a]); // lea rdx, [rdx + rcx*2 + 0x1000]
    a.emit_u32(0x1000);
    a.emit(&[0x89, 0x1a]); // mov dword ptr [rdx], ebx (SINGLE SQ1 tail doorbell!)

    // --- CQ1 POLL & ACK TX ---
    let poll_loop = a.pos();
    a.emit(&[0xb8]); // mov eax, R5C_OS_WORLD_VADDR
    a.emit_u32(R5C_OS_WORLD_VADDR as u32);
    a.emit(&[0x8b, 0x80]); // mov eax, [rax + 8192 + 16] (cq_head)
    a.emit_u32(8192 + 16);
    a.emit(&[0x83, 0xe0, 15, 0xc1, 0xe0, 4]); // (cq_head & 15) << 4
    a.emit(&[0x48, 0x8d, 0xb0]); // lea rsi, [rax + nvme_iocq]
    a.emit_u32(R5C_NVME_IOCQ_VADDR as u32);
    a.emit(&[0x48, 0x8d, 0xb8]); // lea rdi, [rax + os_world + 8192 + 1088]
    a.emit_u32((R5C_OS_WORLD_VADDR + 8192 + 1088) as u32);
    a.emit(&[0x48, 0xa5, 0x48, 0xa5]); // movsq; movsq (exact 16B CQE ingress copy!)

    a.emit(&[0xbf]); // mov edi, R5C_OS_WORLD_VADDR
    a.emit_u32(R5C_OS_WORLD_VADDR as u32);
    a.emit(&[0xbe]); // mov esi, R5C_IO_BUF_VADDR
    a.emit_u32(R5C_IO_BUF_VADDR as u32);
    a.emit(&[0xba, 3, 0, 0, 0]); // mov edx, 3 (EVENT_NVME)
    a.emit(&[0x31, 0xc9]); // xor ecx, ecx
    a.emit(&[0x48, 0xc7, 0x46, 24, 2, 0, 0, 0]); // mov qword ptr [rsi + 24], 2 (POLL)
    a.emit_call_abs_vaddr(R5C_OS_STEP_VADDR)?;

    // Ring CQ1 doorbell STRICTLY on rax == 0 || rax == -96 (NEVER 1 or -30)!
    a.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
    let jz_ack = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x48, 0x83, 0xf8, (-96i8) as u8]); // cmp rax, -96
    let je_ack_neg96 = a.emit_jcc_rel8_placeholder(0x74);
    a.emit(&[0x48, 0x83, 0xf8, 1]); // cmp rax, 1 (stale CQE -> spin)
    a.emit_jcc_rel8_to(0x74, poll_loop)?;
    let jmp_poll_done = a.emit_jcc_rel8_placeholder(0xeb);

    a.patch_rel8_here(jz_ack)?;
    a.patch_rel8_here(je_ack_neg96)?;
    a.emit(&[0xbe]); // mov esi, R5C_IO_BUF_VADDR
    a.emit_u32(R5C_IO_BUF_VADDR as u32);
    a.emit(&[0x8b, 0x5e, 104]); // mov ebx, [rsi + 104] (new_cq_head; preserves rax!)
    a.emit(&[0x48, 0x8b, 0x55, R5C_ST_NVME_BAR0 as u8]);
    a.emit(&[0x48, 0x8b, 0x4d, R5C_ST_NVME_DB_STRIDE as u8]);
    a.emit(&[0x48, 0x8d, 0x0c, 0x49]); // lea rcx, [rcx + rcx*2] (3 * db_stride)
    a.emit(&[0x48, 0x8d, 0x94, 0x0a]); // lea rdx, [rdx + rcx + 0x1000]
    a.emit_u32(0x1000);
    a.emit(&[0x89, 0x1a]); // mov dword ptr [rdx], ebx (SINGLE CQ1 head doorbell!)

    a.patch_call_rel32_here(jnz_done)?;
    a.patch_rel8_here(jmp_poll_done)?;
    a.emit(&[0x5b, 0xc3]); // pop rbx; ret
    Ok(fn_off)
}

/// Assemble the complete Step 2 Wave 2 (`--r5-hw-composed`) zero-bypass PVH bridge.
/// Returns `(bridge_bytes, pm32_boot_len, runtime_loop_entry_vaddr, idt_stubs_off)`.
fn assemble_r5_composed_pvh_bridge() -> Result<(Vec<u8>, usize, u64, usize), CallError> {
    let mut a = TrampolineAsm::with_capacity(2_048);

    // 1. PM32 Boot Prefix (`0x0020_0000..mode64_entry`)
    a.emit(&[0xfa, 0xfc, 0x0f, 0x20, 0xe0, 0x83, 0xc8, 0x20, 0x0f, 0x22, 0xe0, 0xb8]);
    a.emit_u32(R5C_PML4_VADDR as u32);
    a.emit(&[0x0f, 0x22, 0xd8, 0xb9]);
    a.emit_u32(0xc000_0080);
    a.emit(&[0x0f, 0x32, 0x0d]);
    a.emit_u32(0x0000_0900); // EFER.LME | EFER.NXE
    a.emit(&[0x0f, 0x30, 0x0f, 0x20, 0xc0, 0x83, 0xe0, 0xfb, 0x0d]);
    a.emit_u32(0x8001_0002); // CR0.PG | CR0.WP | CR0.MP
    a.emit(&[0x0f, 0x22, 0xc0, 0x0f, 0x01, 0x15]);
    a.emit_u32(R5C_GDTR_VADDR as u32);
    let start64_vaddr = RX_LOAD_VADDR + (a.pos() as u64) + 7;
    a.emit(&[0xea]);
    a.emit_u32(start64_vaddr as u32);
    a.emit_u16(0x0008);
    let pm32_boot_len = a.pos();

    // 2. Mode64 Boot Prologue (stack, segs, IDT, zero BSS below guard, rbp=bridge_state, MMIO cursor, COM1)
    a.emit(&[0xbc]); // mov esp, R5C_STACK_TOP_VADDR
    a.emit_u32(R5C_STACK_TOP_VADDR as u32);
    a.emit(&[0x6a, 0x10, 0x58, 0x8e, 0xd8, 0x8e, 0xc0, 0x8e, 0xd0]);
    a.emit(&[0xb8]); // mov eax, R5C_IDTR_VADDR
    a.emit_u32(R5C_IDTR_VADDR as u32);
    a.emit(&[0x0f, 0x01, 0x18]); // lidt [rax]

    // Zero BSS strictly below unmapped stack guard (`0x0020_A000..0x0021_A000` = 16 pages = 8,192 qwords)
    a.emit(&[0xbf]);
    a.emit_u32(R5C_OS_WORLD_VADDR as u32);
    a.emit(&[0xb9]);
    a.emit_u32(((R5C_STACK_GUARD_VADDR - R5C_OS_WORLD_VADDR) / 8) as u32);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab]);

    // Pin `rbp = R5C_BRIDGE_STATE_VADDR` (preserved across every certified call!)
    a.emit(&[0xbd]);
    a.emit_u32(R5C_BRIDGE_STATE_VADDR as u32);
    // Init MMIO PT pool bump cursor at `[rbp + 0]`
    a.emit(&[0x48, 0xc7, 0x45, R5C_ST_MMIO_PT_NEXT as u8]);
    a.emit_u32(R5C_MMIO_PT_POOL_VADDR as u32);

    // COM1 init (115200 8N1 polling)
    a.emit(&[0x66, 0xba]);
    a.emit_u16(0x03f9);
    for (dl, val) in [
        (0xf9u8, 0x00u8),
        (0xfb, 0x80),
        (0xf8, 0x01),
        (0xf9, 0x00),
        (0xfb, 0x03),
        (0xfa, 0xc7),
        (0xfc, 0x03),
    ] {
        a.emit(&[0xb2, dl, 0xb0, val, 0xee]);
    }

    // Boot-only PCIe NVMe discovery -> direct top-level boot call to `fn_map_mmio_2m` -> Admin SQ0/CQ0 init
    let boot_call_find_nvme = a.emit_call_rel32_placeholder();
    a.emit(&[0x48, 0x85, 0xc0]); // test rax, rax
    let boot_jz_no_nvme = a.emit_jcc_rel32_placeholder(0x84);
    a.emit(&[0x48, 0x89, 0xc7]); // mov rdi, rax
    let boot_call_map_mmio = a.emit_call_rel32_placeholder();
    let boot_call_admin_init = a.emit_call_rel32_placeholder();

    // 3. Runtime Loop Entry (strict one-way boundary; boot helpers above are UNREACHABLE below!)
    let runtime_loop_entry_vaddr = RX_LOAD_VADDR + a.pos() as u64;

    // Step 3.1: Boot Init (`event = 0, arg = 2048`) via `os_step_root_nvme_auth_exec`
    a.emit(&[0xbf]);
    a.emit_u32(R5C_OS_WORLD_VADDR as u32);
    a.emit(&[0xbe]);
    a.emit_u32(R5C_IO_BUF_VADDR as u32);
    a.emit(&[0x31, 0xd2]); // edx = 0 (BOOT_INIT)
    a.emit(&[0xb9]); // ecx = 2048 (max_lba)
    a.emit_u32(2048);
    a.emit_call_abs_vaddr(R5C_OS_STEP_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jnz_fail_boot = a.emit_jcc_rel32_placeholder(0x85);

    // Step 3.2: Mint BLK RW Capability (`event = 1, sub_op = 1, scheme = 5, rights = 3`)
    a.emit(&[0xbe]);
    a.emit_u32(R5C_IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0xc7, 0x46, 24, 1, 0, 0, 0]); // io[24] = 1 (MINT)
    a.emit(&[0x48, 0xc7, 0x46, 32, 5, 0, 0, 0]); // io[32] = 5 (BLK)
    a.emit(&[0x48, 0xc7, 0x46, 40, 3, 0, 0, 0]); // io[40] = 3 (READ|WRITE)
    a.emit(&[0xbf]);
    a.emit_u32(R5C_OS_WORLD_VADDR as u32);
    a.emit(&[0xba, 1, 0, 0, 0]); // edx = 1 (CAP_OP)
    a.emit(&[0x31, 0xc9]); // ecx = 0
    a.emit_call_abs_vaddr(R5C_OS_STEP_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jnz_fail_mint = a.emit_jcc_rel32_placeholder(0x85);
    // Save minted (slot, epoch) into bridge_state[+0x18, +0x20]
    a.emit(&[0xbe]);
    a.emit_u32(R5C_IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0x8b, 0x46, 96]); // rax = io[96] (slot)
    a.emit(&[0x48, 0x89, 0x45, R5C_ST_SAVED_CAP_SLOT as u8]);
    a.emit(&[0x48, 0x8b, 0x46, 104]); // rax = io[104] (epoch)
    a.emit(&[0x48, 0x89, 0x45, R5C_ST_SAVED_CAP_EPOCH as u8]);

    // Step 3.3: Authorized WRITE of Payload A to LBA 0 via frozen `fn_nvme_exec_io`
    a.emit(&[0xbf]); // zero 512 B DMA buf0 (64 qwords)
    a.emit_u32(R5C_DMA_BUF0_VADDR as u32);
    a.emit(&[0xb9]);
    a.emit_u32(64);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab]);
    a.emit(&[0xbe]); // copy 64 B Payload A into DMA buf0
    a.emit_u32(R5C_STR_PAYLOAD_A_VADDR as u32);
    a.emit(&[0xbf]);
    a.emit_u32(R5C_DMA_BUF0_VADDR as u32);
    a.emit(&[0xb9, 8, 0, 0, 0, 0xf3, 0x48, 0xa5]);
    // Populate io_buf for SUBMIT WRITE LBA 0
    a.emit(&[0xbe]);
    a.emit_u32(R5C_IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0x8b, 0x45, R5C_ST_SAVED_CAP_SLOT as u8, 0x48, 0x89, 0x06]); // io[0] = slot
    a.emit(&[0x48, 0x8b, 0x45, R5C_ST_SAVED_CAP_EPOCH as u8, 0x48, 0x89, 0x46, 8]); // io[8] = epoch
    a.emit(&[0x48, 0xc7, 0x46, 32, 1, 0, 0, 0]); // io[32] = 1 (WRITE)
    a.emit(&[0x48, 0xc7, 0x46, 40, 1, 0, 0, 0]); // io[40] = 1 (nsid)
    a.emit(&[0x48, 0xc7, 0x46, 48, 0, 0, 0, 0]); // io[48] = 0 (slba=0)
    a.emit(&[0x48, 0xc7, 0x46, 56, 1, 0, 0, 0]); // io[56] = 1 (nlb=1)
    a.emit(&[0x48, 0xc7, 0x46, 64]); // io[64] = prp1
    a.emit_u32(R5C_DMA_BUF0_VADDR as u32);
    let rt_call_nvme_a = a.emit_call_rel32_placeholder();
    a.emit(&[0x48, 0x85, 0xc0]);
    let jnz_fail_write_a = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0xbe]);
    a.emit_u32(R5C_STR_AUTH_OK_VADDR as u32);
    let rt_call_print_ok = a.emit_call_rel32_placeholder();

    // Step 3.4: Actual Capability Revocation (`event = 1, sub_op = 4` REVOKE)
    a.emit(&[0xbe]);
    a.emit_u32(R5C_IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0x8b, 0x45, R5C_ST_SAVED_CAP_SLOT as u8, 0x48, 0x89, 0x06]); // io[0] = slot
    a.emit(&[0x48, 0x8b, 0x45, R5C_ST_SAVED_CAP_EPOCH as u8, 0x48, 0x89, 0x46, 8]); // io[8] = epoch
    a.emit(&[0x48, 0xc7, 0x46, 24, 4, 0, 0, 0]); // io[24] = 4 (REVOKE)
    a.emit(&[0xbf]);
    a.emit_u32(R5C_OS_WORLD_VADDR as u32);
    a.emit(&[0xba, 1, 0, 0, 0]); // edx = 1 (CAP_OP)
    a.emit(&[0x31, 0xc9]); // ecx = 0
    a.emit_call_abs_vaddr(R5C_OS_STEP_VADDR)?;
    a.emit(&[0x48, 0x85, 0xc0]);
    let jnz_fail_revoke = a.emit_jcc_rel32_placeholder(0x85);

    // Step 3.5: Attempted WRITE of different Payload B to LBA 0 using revoked cap -> MUST return -30!
    a.emit(&[0xbf]); // zero 512 B DMA buf0
    a.emit_u32(R5C_DMA_BUF0_VADDR as u32);
    a.emit(&[0xb9]);
    a.emit_u32(64);
    a.emit(&[0x31, 0xc0, 0xf3, 0x48, 0xab]);
    a.emit(&[0xbe]); // copy 64 B Payload B into DMA buf0
    a.emit_u32(R5C_STR_PAYLOAD_B_VADDR as u32);
    a.emit(&[0xbf]);
    a.emit_u32(R5C_DMA_BUF0_VADDR as u32);
    a.emit(&[0xb9, 8, 0, 0, 0, 0xf3, 0x48, 0xa5]);
    a.emit(&[0xbe]);
    a.emit_u32(R5C_IO_BUF_VADDR as u32);
    a.emit(&[0x48, 0x8b, 0x45, R5C_ST_SAVED_CAP_SLOT as u8, 0x48, 0x89, 0x06]);
    a.emit(&[0x48, 0x8b, 0x45, R5C_ST_SAVED_CAP_EPOCH as u8, 0x48, 0x89, 0x46, 8]);
    a.emit(&[0x48, 0xc7, 0x46, 32, 1, 0, 0, 0]); // WRITE
    a.emit(&[0x48, 0xc7, 0x46, 40, 1, 0, 0, 0]); // nsid=1
    a.emit(&[0x48, 0xc7, 0x46, 48, 0, 0, 0, 0]); // slba=0
    a.emit(&[0x48, 0xc7, 0x46, 56, 1, 0, 0, 0]); // nlb=1
    a.emit(&[0x48, 0xc7, 0x46, 64]);
    a.emit_u32(R5C_DMA_BUF0_VADDR as u32);
    let rt_call_nvme_b = a.emit_call_rel32_placeholder();
    a.emit(&[0x48, 0x83, 0xf8, (-30i8) as u8]); // cmp rax, -30
    let jne_fail_denied = a.emit_jcc_rel32_placeholder(0x85);
    a.emit(&[0xbe]);
    a.emit_u32(R5C_STR_DENIED_VADDR as u32);
    let rt_call_print_denied = a.emit_call_rel32_placeholder();
    let rt_jmp_poweroff_ok = a.emit_jmp_rel32_placeholder();

    // Runtime failure path: print marker and power off cleanly
    let rt_fail_label = a.pos();
    a.emit(&[0xbe]);
    a.emit_u32(R5C_STR_FAIL_VADDR as u32);
    let rt_call_print_fail = a.emit_call_rel32_placeholder();
    let rt_jmp_poweroff_fail = a.emit_jmp_rel32_placeholder();

    // 4. Helpers (placed cleanly after runtime terminal poweroff jumps!)
    let fn_com1_putc = emit_nos4_com1_putc(&mut a)?;
    let fn_print_cstr = emit_r5c_print_cstr(&mut a, fn_com1_putc)?;
    let fn_poweroff = emit_nos4_poweroff(&mut a)?;
    let idt_stubs_off = emit_nos4_idt_stubs(&mut a, fn_com1_putc, fn_poweroff)?;
    let (fn_pci_read32, fn_pci_write32) = emit_nos4_pci_helpers(&mut a)?;
    let fn_pci_find_nvme = emit_r5c_pci_find_nvme(&mut a, fn_pci_read32, fn_pci_write32)?;
    let fn_map_mmio = emit_r5c_map_mmio_2m(&mut a)?;
    let fn_nvme_admin_init = emit_r5c_nvme_admin_init(&mut a)?;
    let fn_nvme_exec_io = emit_r5c_nvme_exec_io(&mut a)?;

    // Patch forward jumps & calls
    a.patch_call_rel32_to(boot_call_find_nvme, fn_pci_find_nvme)?;
    a.patch_call_rel32_to(boot_jz_no_nvme, fn_poweroff)?;
    a.patch_call_rel32_to(boot_call_map_mmio, fn_map_mmio)?;
    a.patch_call_rel32_to(boot_call_admin_init, fn_nvme_admin_init)?;

    a.patch_call_rel32_to(jnz_fail_boot, rt_fail_label)?;
    a.patch_call_rel32_to(jnz_fail_mint, rt_fail_label)?;
    a.patch_call_rel32_to(rt_call_nvme_a, fn_nvme_exec_io)?;
    a.patch_call_rel32_to(jnz_fail_write_a, rt_fail_label)?;
    a.patch_call_rel32_to(rt_call_print_ok, fn_print_cstr)?;
    a.patch_call_rel32_to(jnz_fail_revoke, rt_fail_label)?;
    a.patch_call_rel32_to(rt_call_nvme_b, fn_nvme_exec_io)?;
    a.patch_call_rel32_to(jne_fail_denied, rt_fail_label)?;
    a.patch_call_rel32_to(rt_call_print_denied, fn_print_cstr)?;
    a.patch_call_rel32_to(rt_jmp_poweroff_ok, fn_poweroff)?;
    a.patch_call_rel32_to(rt_call_print_fail, fn_print_cstr)?;
    a.patch_call_rel32_to(rt_jmp_poweroff_fail, fn_poweroff)?;

    // Hard overlap refusal before Page 0 PVH note at 0x0020_0F00 (3,840 B)!
    if a.code.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_TRAMPOLINE_TOO_LARGE",
            format!(
                "r5-hw-composed bridge size {} exceeds Page 0 PVH note offset {}",
                a.code.len(),
                PVH_NOTE_OFFSET_IN_RX
            ),
        ));
    }

    Ok((a.code, pm32_boot_len, runtime_loop_entry_vaddr, idt_stubs_off))
}

fn populate_r5_composed_wx_page_tables_gdt_idt(rw_segment: &mut [u8], idt_stubs_off: usize) {
    debug_assert_eq!(rw_segment.len(), R5C_RW_LOAD_FILESZ);

    // Page 0: PML4 -> PDPT
    write_u64_le(rw_segment, 0, R5C_PDPT_VADDR | PTE_PRESENT | PTE_WRITABLE);
    // Page 1: PDPT -> PD
    write_u64_le(
        rw_segment,
        PAGE_SIZE,
        R5C_PD_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );
    // Page 2: PD (0..2 MiB RW+NX 2 MiB; 2..4 MiB -> 4 KiB PT)
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE,
        PTE_PRESENT | PTE_WRITABLE | PTE_PS_2M | PTE_NX,
    );
    write_u64_le(
        rw_segment,
        2 * PAGE_SIZE + 8,
        R5C_PT_VADDR | PTE_PRESENT | PTE_WRITABLE,
    );

    // Page 3: 4 KiB PT for 0x0020_0000..0x0040_0000
    let pt_off = 3 * PAGE_SIZE;
    // Pages 0..5: strict hardware R+X (P=1, RW=0, NX=0)
    for i in 0..R5C_RX_LOAD_PAGES {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(rw_segment, pt_off + i * 8, paddr | PTE_PRESENT);
    }
    // Pages 5..26: strict hardware R+W+NX (P=1, RW=1, NX=1)
    for i in R5C_RX_LOAD_PAGES..R5C_STACK_GUARD_PAGE_IDX {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }
    // Page 26 (0x0021_A000): UNMAPPED P=0 hardware stack guard page
    write_u64_le(rw_segment, pt_off + R5C_STACK_GUARD_PAGE_IDX * 8, 0);
    // Pages 27..31 (0x0021_B000..0x0021_F000): 16 KiB Ring-0 stack, strict R+W+NX
    for i in (R5C_STACK_GUARD_PAGE_IDX + 1)..(R5C_RX_LOAD_PAGES + R5C_RW_LOAD_MEM_PAGES) {
        let paddr = RX_LOAD_VADDR + (i * PAGE_SIZE) as u64;
        write_u64_le(
            rw_segment,
            pt_off + i * 8,
            paddr | PTE_PRESENT | PTE_WRITABLE | PTE_NX,
        );
    }

    // Page 4: GDT + GDTR + IDTR + 32-vector 64-bit IDT + read-only strings & payloads
    let gdt_off = 4 * PAGE_SIZE;
    write_u64_le(rw_segment, gdt_off, 0x0000_0000_0000_0000);
    write_u64_le(rw_segment, gdt_off + 8, 0x00af_9a00_0000_ffff);
    write_u64_le(rw_segment, gdt_off + 16, 0x00cf_9200_0000_ffff);
    write_u16_le(rw_segment, gdt_off + 24, 23);
    write_u64_le(rw_segment, gdt_off + 26, R5C_GDT_IDT_VADDR);
    write_u16_le(
        rw_segment,
        gdt_off + 0x28,
        (NOS4_IDT_VECTORS * 16 - 1) as u16,
    );
    write_u64_le(rw_segment, gdt_off + 0x2a, R5C_IDT_VADDR);

    for vec in 0..NOS4_IDT_VECTORS {
        let handler_vaddr = RX_LOAD_VADDR + (idt_stubs_off + nos4_idt_stub_delta(vec)) as u64;
        let off = gdt_off + 0x100 + vec * 16;
        write_u16_le(rw_segment, off, (handler_vaddr & 0xffff) as u16);
        write_u16_le(rw_segment, off + 2, 0x0008);
        rw_segment[off + 4] = 0x00;
        rw_segment[off + 5] = 0x8e;
        write_u16_le(rw_segment, off + 6, ((handler_vaddr >> 16) & 0xffff) as u16);
        write_u32_le(rw_segment, off + 8, (handler_vaddr >> 32) as u32);
        write_u32_le(rw_segment, off + 12, 0);
    }

    // Read-only static strings & payloads at +0x400..+0x540
    rw_segment[gdt_off + 0x400..gdt_off + 0x400 + R5C_PAYLOAD_A_BYTES.len()]
        .copy_from_slice(R5C_PAYLOAD_A_BYTES);
    rw_segment[gdt_off + 0x440..gdt_off + 0x440 + R5C_PAYLOAD_B_BYTES.len()]
        .copy_from_slice(R5C_PAYLOAD_B_BYTES);
    let s_ok = b"AUTH_NVME_WRITE_OK\n\0";
    rw_segment[gdt_off + 0x480..gdt_off + 0x480 + s_ok.len()].copy_from_slice(s_ok);
    let s_denied = b"UNAUTH_NVME_DENIED\n\0";
    rw_segment[gdt_off + 0x4c0..gdt_off + 0x4c0 + s_denied.len()].copy_from_slice(s_denied);
    let s_fail = b"R5_COMPOSED_FAIL\n\0";
    rw_segment[gdt_off + 0x500..gdt_off + 0x500 + s_fail.len()].copy_from_slice(s_fail);
}

fn emit_r5_composed_pvh_elf64(
    bridge: &[u8],
    linked_kernel: &[u8],
    idt_stubs_off: usize,
) -> Result<Vec<u8>, CallError> {
    if bridge.len() > PVH_NOTE_OFFSET_IN_RX {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            "r5-hw-composed bridge overlaps PVH note at 0x0020_0F00",
        ));
    }
    if KERNEL_TEXT_OFFSET_IN_RX + linked_kernel.len() > R5C_RX_LOAD_SIZE {
        return Err(CallError::new(
            "E_PURE_OS_LAYOUT",
            format!(
                "r5-hw-composed linked kernel ({} B) overflows PT_LOAD[0] ({} B)",
                linked_kernel.len(),
                R5C_RX_LOAD_SIZE - KERNEL_TEXT_OFFSET_IN_RX
            ),
        ));
    }

    let mut elf = vec![0u8; R5C_ELF_TOTAL_BYTES];

    // ELF64 Header (64 B)
    elf[0..4].copy_from_slice(&ELF_MAGIC);
    elf[4] = ELFCLASS64;
    elf[5] = ELFDATA2LSB;
    elf[6] = EV_CURRENT;
    write_u16_le(&mut elf, 16, ET_EXEC);
    write_u16_le(&mut elf, 18, EM_X86_64);
    write_u32_le(&mut elf, 20, 1);
    write_u64_le(&mut elf, 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, 32, 64);
    write_u64_le(&mut elf, 40, 0);
    write_u32_le(&mut elf, 48, 0);
    write_u16_le(&mut elf, 52, 64);
    write_u16_le(&mut elf, 54, 56);
    write_u16_le(&mut elf, 56, 3);

    // PHDR 0: PT_LOAD (PF_R | PF_X)
    let ph0 = 64usize;
    write_u32_le(&mut elf, ph0, PT_LOAD);
    write_u32_le(&mut elf, ph0 + 4, PF_R | PF_X);
    write_u64_le(&mut elf, ph0 + 8, RX_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph0 + 16, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 24, RX_LOAD_VADDR);
    write_u64_le(&mut elf, ph0 + 32, R5C_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 40, R5C_RX_LOAD_SIZE as u64);
    write_u64_le(&mut elf, ph0 + 48, PAGE_SIZE as u64);

    // PHDR 1: PT_LOAD (PF_R | PF_W)
    let ph1 = ph0 + 56;
    write_u32_le(&mut elf, ph1, PT_LOAD);
    write_u32_le(&mut elf, ph1 + 4, PF_R | PF_W);
    write_u64_le(&mut elf, ph1 + 8, R5C_RW_LOAD_FILE_OFFSET);
    write_u64_le(&mut elf, ph1 + 16, R5C_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 24, R5C_RW_LOAD_VADDR);
    write_u64_le(&mut elf, ph1 + 32, R5C_RW_LOAD_FILESZ as u64);
    write_u64_le(&mut elf, ph1 + 40, R5C_RW_LOAD_MEMSZ as u64);
    write_u64_le(&mut elf, ph1 + 48, PAGE_SIZE as u64);

    // PHDR 2: PT_NOTE (PF_R) — XEN_ELFNOTE_PHYS32_ENTRY
    let ph2 = ph1 + 56;
    write_u32_le(&mut elf, ph2, PT_NOTE);
    write_u32_le(&mut elf, ph2 + 4, PF_R);
    write_u64_le(&mut elf, ph2 + 8, PVH_NOTE_FILE_OFFSET);
    write_u64_le(&mut elf, ph2 + 16, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 24, PVH_NOTE_VADDR);
    write_u64_le(&mut elf, ph2 + 32, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 40, PVH_NOTE_SIZE as u64);
    write_u64_le(&mut elf, ph2 + 48, 4);

    // PT_LOAD[0] RX payload: 0xCC trap sled + bridge + PVH note + linked CanonicalLinkedPcc root
    let rx_start = RX_LOAD_FILE_OFFSET as usize;
    let rx_end = rx_start + R5C_RX_LOAD_SIZE;
    elf[rx_start..rx_end].fill(0xcc);
    elf[rx_start..rx_start + bridge.len()].copy_from_slice(bridge);

    let note_off = PVH_NOTE_FILE_OFFSET as usize;
    write_u32_le(&mut elf, note_off, 4);
    write_u32_le(&mut elf, note_off + 4, 4);
    write_u32_le(&mut elf, note_off + 8, XEN_ELFNOTE_PHYS32_ENTRY);
    elf[note_off + 12..note_off + 16].copy_from_slice(XEN_NOTE_OWNER);
    write_u32_le(&mut elf, note_off + 16, RX_LOAD_VADDR as u32);

    let kern_off = rx_start + KERNEL_TEXT_OFFSET_IN_RX;
    elf[kern_off..kern_off + linked_kernel.len()].copy_from_slice(linked_kernel);

    // PT_LOAD[1] RW payload: static 4-level W^X page tables + GDT + 32-vector IDT + RO strings
    let rw_start = R5C_RW_LOAD_FILE_OFFSET as usize;
    let rw_end = rw_start + R5C_RW_LOAD_FILESZ;
    populate_r5_composed_wx_page_tables_gdt_idt(&mut elf[rw_start..rw_end], idt_stubs_off);

    Ok(elf)
}

/// Build the complete Step 2/3 `--r5-hw-composed` zero-bypass PVH ELF64 shipping candidate
/// parameterized over any candidate Child 3 NVMe queue `.nssa` source, verifying exact `0xCC`
/// inter-function + trailing padding and `crate::bridge_audit::audit_composed_nvme_bridge`.
pub fn build_pure_noble_os_r5_composed_image_with_nvme_ssa(
    nvme_queue_ssa: &str,
) -> Result<CompiledR5ComposedOsImage, CallError> {
    let compiled = compile_r5_composed_root_kernel_with_nvme_ssa(R5C_OS_STEP_VADDR, nvme_queue_ssa)?;
    let (bridge_bytes, pm32_boot_len, runtime_loop_entry_vaddr, idt_stubs_off) =
        assemble_r5_composed_pvh_bridge()?;
    let elf_bytes =
        emit_r5_composed_pvh_elf64(&bridge_bytes, &compiled.linked_text_bytes, idt_stubs_off)?;

    // Explicitly verify ALL inter-function gaps AND ALL trailing RX bytes
    // `[10368 + cand_len .. 16384)` are exact `0xCC` in the emitted ELF so `noble-pcc` can
    // deterministically extract exact `cand_bytes` ending in `0xC3` with zero caller length hint.
    let kern_file_off = RX_LOAD_FILE_OFFSET as usize + KERNEL_TEXT_OFFSET_IN_RX;
    let kern_window = &elf_bytes[kern_file_off..kern_file_off + R5C_KERNEL_RX_WINDOW_BYTES];
    for (gap_start, gap_end) in R5C_INTER_FUNCTION_GAPS {
        if !kern_window[gap_start..gap_end].iter().all(|&b| b == 0xCC) {
            return Err(CallError::new(
                "E_PURE_OS_R5_COMPOSED_PADDING",
                format!("ELF inter-function gap [{gap_start}..{gap_end}) is not 0xCC"),
            ));
        }
    }
    let linked_end = compiled.linked_text_bytes.len();
    if linked_end == 0
        || kern_window[linked_end - 1] != 0xC3
        || !kern_window[linked_end..R5C_KERNEL_RX_WINDOW_BYTES]
            .iter()
            .all(|&b| b == 0xCC)
    {
        return Err(CallError::new(
            "E_PURE_OS_R5_COMPOSED_PADDING",
            format!(
                "ELF trailing RX window [{linked_end}..{R5C_KERNEL_RX_WINDOW_BYTES}) is not exact 0xCC after 0xC3"
            ),
        ));
    }

    let total_exec_rx_bytes = R5C_RX_LOAD_SIZE as u64;
    let proven_body_union_bytes: u64 = (compiled.caller_len as u64)
        + compiled.callees.iter().map(|c| c.byte_len as u64).sum::<u64>();
    let padding_bytes = total_exec_rx_bytes
        .saturating_sub(bridge_bytes.len() as u64)
        .saturating_sub(proven_body_union_bytes);
    let unverified_rx_bytes = total_exec_rx_bytes.saturating_sub(proven_body_union_bytes);
    let elf_blake3 = blake3::hash(&elf_bytes).to_hex().to_string();

    let img = CompiledR5ComposedOsImage {
        elf_bytes,
        bridge_bytes,
        pm32_boot_len,
        runtime_loop_entry_vaddr,
        os_step_vaddr: R5C_OS_STEP_VADDR,
        linked_kernel_bytes: compiled.linked_text_bytes,
        caller_len: compiled.caller_len,
        frame_bytes: compiled.frame_bytes,
        static_stack_bound_bytes: compiled.static_stack_bound_bytes,
        total_exec_rx_bytes,
        proven_body_union_bytes,
        padding_bytes,
        unverified_rx_bytes,
        raw_linked_text_blake3: compiled.raw_linked_text_blake3,
        linked_text_blake3: compiled.linked_text_blake3,
        elf_blake3,
        callees: compiled.callees,
    };

    // Fail-closed strict bridge audit (`crate::bridge_audit::audit_composed_nvme_bridge`)!
    let spec = img.bridge_audit_spec();
    let audit = crate::bridge_audit::audit_composed_nvme_bridge(&img.elf_bytes, &spec)
        .map_err(|e| CallError::new("E_PURE_OS_R5_COMPOSED_BRIDGE_AUDIT", e.to_string()))?;
    if audit.bridge_to_nonroot_subsystem_edges() != 0 {
        return Err(CallError::new(
            "E_PURE_OS_R5_COMPOSED_BYPASS",
            "bridge contains direct call to non-root subsystem",
        ));
    }
    if audit.unverified_rx_bytes() != img.unverified_rx_bytes {
        return Err(CallError::new(
            "E_PURE_OS_R5_COMPOSED_RX_MISMATCH",
            format!(
                "measured unverified_rx_bytes ({}) != bridge_audit ({})",
                img.unverified_rx_bytes,
                audit.unverified_rx_bytes()
            ),
        ));
    }

    Ok(img)
}

/// Build the complete Step 2 Wave 2 `--r5-hw-composed` zero-bypass PVH ELF64 shipping candidate,
/// verifying it against `crate::bridge_audit::audit_composed_nvme_bridge`.
pub fn build_pure_noble_os_r5_composed_image() -> Result<CompiledR5ComposedOsImage, CallError> {
    build_pure_noble_os_r5_composed_image_with_nvme_ssa(OS_NVME_QUEUE_V2_SSA)
}

/// Build and write the standalone Step 2/3 (`--r5-hw-composed`) zero-bypass PVH ELF64 image
/// to disk and return its structured build receipt.
/// When `args.nvme_queue_ssa` is `None`, defaults to embedded `kernels/os/os_nvme_queue_v2.nssa`
/// preserving Step 2 digests bit-for-bit.
pub fn run_build_pure_noble_os_r5_composed(
    args: &BuildPureNobleOsArgs,
) -> Result<R5ComposedOsBuildReceipt, CallError> {
    let img = if let Some(ref cand_path) = args.nvme_queue_ssa {
        let cand_src = std::fs::read_to_string(cand_path).map_err(|e| {
            CallError::new(
                "E_PURE_OS_IO",
                format!("failed reading --nvme-queue-ssa `{}`: {e}", cand_path.display()),
            )
        })?;
        build_pure_noble_os_r5_composed_image_with_nvme_ssa(&cand_src)?
    } else {
        build_pure_noble_os_r5_composed_image()?
    };
    if let Some(parent) = args.output_path.parent() {
        if !parent.as_os_str().is_empty() {
            std::fs::create_dir_all(parent).map_err(|e| {
                CallError::new(
                    "E_PURE_OS_IO",
                    format!("failed creating output dir `{}`: {e}", parent.display()),
                )
            })?;
        }
    }
    std::fs::write(&args.output_path, &img.elf_bytes).map_err(|e| {
        CallError::new(
            "E_PURE_OS_IO",
            format!(
                "failed writing r5-hw-composed PVH ELF `{}`: {e}",
                args.output_path.display()
            ),
        )
    })?;

    Ok(R5ComposedOsBuildReceipt {
        schema: "noble-pure-os-r5-composed-build/v1".to_string(),
        status: "ok".to_string(),
        built: true,
        output_path: args.output_path.display().to_string(),
        elf_bytes: img.elf_bytes.len(),
        elf_blake3: img.elf_blake3,
        bridge_bytes: img.bridge_bytes.len(),
        pm32_boot_len: img.pm32_boot_len,
        runtime_loop_entry_vaddr_hex: format!("0x{:08x}", img.runtime_loop_entry_vaddr),
        os_step_vaddr_hex: format!("0x{:08x}", img.os_step_vaddr),
        pml4_vaddr_hex: format!("0x{R5C_PML4_VADDR:08x}"),
        stack_guard_vaddr_hex: format!("0x{R5C_STACK_GUARD_VADDR:08x}"),
        stack_top_vaddr_hex: format!("0x{R5C_STACK_TOP_VADDR:08x}"),
        caller_len: img.caller_len,
        linked_kernel_len: img.linked_kernel_bytes.len(),
        frame_bytes: img.frame_bytes,
        static_stack_bound_bytes: img.static_stack_bound_bytes,
        total_exec_rx_bytes: img.total_exec_rx_bytes,
        proven_body_union_bytes: img.proven_body_union_bytes,
        padding_bytes: img.padding_bytes,
        unverified_rx_bytes: img.unverified_rx_bytes,
        raw_linked_text_blake3: img.raw_linked_text_blake3,
        linked_text_blake3: img.linked_text_blake3,
        wx_enforced: true,
        zero_wx_segments: true,
        stack_guard_unmapped: true,
        callees: img.callees,
    })
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn count_call_targets(code: &[u8], target_vaddr: u64) -> usize {
        let mut count = 0usize;
        for idx in 0..code.len().saturating_sub(5) {
            if code[idx] == 0xe8 {
                let rel = i32::from_le_bytes([
                    code[idx + 1],
                    code[idx + 2],
                    code[idx + 3],
                    code[idx + 4],
                ]);
                let target = ((RX_LOAD_VADDR + (idx + 5) as u64) as i64) + i64::from(rel);
                if target == target_vaddr as i64 {
                    count += 1;
                }
            }
        }
        count
    }

    #[test]
    fn trampoline_assembles_under_512_bytes_with_valid_entry_and_calls() {
        let code = assemble_pvh_trampoline().expect("trampoline must assemble cleanly");
        assert!(
            code.len() <= MAX_TRAMPOLINE_BYTES,
            "trampoline {} B exceeds 511 B budget",
            code.len()
        );
        // Starts with cli; cld
        assert_eq!(&code[0..2], &[0xfa, 0xfc]);
        // Ends with ret (drain_tx helper)
        assert_eq!(*code.last().expect("non-empty"), 0xc3);

        // Verify exact two `call 0x0020_1000` sites point precisely to KERNEL_TEXT_VADDR
        let kernel_call_sites = count_call_targets(&code, KERNEL_TEXT_VADDR);
        assert_eq!(
            kernel_call_sites, 2,
            "expected exactly 2 calls to os_pure_kernel_step (BOOT_INIT + SHELL_STEP)"
        );
    }

    #[test]
    fn builds_and_audits_zero_c_pure_noble_os_pvh_elf() {
        let img = build_pure_noble_os_image().expect("pure Noble OS image build must succeed");
        assert_eq!(img.verified_kernel_bytes.len(), EXPECTED_PURE_OS_KERNEL_LEN);
        assert_eq!(
            img.raw_linked_text_blake3,
            EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3
        );
        assert_eq!(img.callees.len(), 7);
        assert_eq!(img.elf_bytes.len(), PURE_OS_ELF_TOTAL_BYTES);
        assert!(img.trampoline_bytes.len() <= MAX_TRAMPOLINE_BYTES);

        // Negative control 1: tampering 1 byte in PT_LOAD[0] kernel payload fails audit
        let mut tampered_payload = img.elf_bytes.clone();
        tampered_payload[RX_LOAD_FILE_OFFSET as usize + KERNEL_TEXT_OFFSET_IN_RX] ^= 0x01;
        let err = audit_pure_noble_os_pvh_elf(&tampered_payload, &img.verified_kernel_bytes)
            .expect_err("tampered kernel payload must fail audit");
        assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");

        // Negative control 2: setting W+X on PT_LOAD[0] fails audit
        let mut wx_elf = img.elf_bytes.clone();
        write_u32_le(&mut wx_elf, 64 + 4, PF_R | PF_W | PF_X);
        let err = audit_pure_noble_os_pvh_elf(&wx_elf, &img.verified_kernel_bytes)
            .expect_err("W+X PT_LOAD must fail audit");
        assert_eq!(err.code, "E_PURE_OS_WX_VIOLATION");

        // Negative control 3: mapping stack guard page 0x0021B000 fails audit
        let mut bad_guard = img.elf_bytes.clone();
        let guard_pte_off = RW_LOAD_FILE_OFFSET as usize + 3 * PAGE_SIZE + 27 * 8;
        write_u64_le(&mut bad_guard, guard_pte_off, STACK_GUARD_VADDR | PTE_PRESENT);
        let err = audit_pure_noble_os_pvh_elf(&bad_guard, &img.verified_kernel_bytes)
            .expect_err("present stack guard page must fail audit");
        assert_eq!(err.code, "E_PURE_OS_GUARD_PAGE");
    }

    #[test]
    fn builds_and_audits_nos4_virtio_mesh_pure_noble_os_pvh_elf() {
        let img =
            build_pure_noble_os_virtio_image().expect("NOS-4 VirtIO Pure Noble OS build must pass");
        let nf = img
            .net_frame_kernel_bytes
            .as_ref()
            .expect("os_net_frame bytes present");
        let br = img
            .blk_ring_kernel_bytes
            .as_ref()
            .expect("os_virtio_blk_ring bytes present");

        let verified_total = img.verified_kernel_bytes.len() + nf.len() + br.len();
        assert_eq!(verified_total, EXPECTED_NOS4_VERIFIED_BYTES);
        assert_eq!(img.callees.len() + 1, 10);
        assert!(img.virtio_blk_driver_enabled);
        assert!(img.virtio_net_mesh_enabled);
        assert_eq!(img.idt_vectors, 32);
        assert!(
            img.trampoline_bytes.len() <= MAX_NOS4_TRAMPOLINE_BYTES,
            "NOS-4 trampoline {} B exceeds {} B budget",
            img.trampoline_bytes.len(),
            MAX_NOS4_TRAMPOLINE_BYTES
        );
        let verified_pct =
            (verified_total as f64) / ((verified_total + img.trampoline_bytes.len()) as f64) * 100.0;
        assert!(
            verified_pct > 95.0,
            "NOS-4 verified code ratio {verified_pct:.3}% must exceed 95%"
        );

        // Verify call sites to all 3 Lean-proved kernel entrypoints
        assert!(count_call_targets(&img.trampoline_bytes, KERNEL_TEXT_VADDR) >= 4);
        assert!(count_call_targets(&img.trampoline_bytes, NOS4_NET_FRAME_VADDR) >= 2);
        assert!(count_call_targets(&img.trampoline_bytes, NOS4_BLK_RING_VADDR) >= 2);

        let (_, idt_stubs_off) = assemble_nos4_trampoline().expect("reassemble");

        // Negative control 1: tampering 1 byte in os_net_frame payload fails audit
        let mut tampered_nf = img.elf_bytes.clone();
        tampered_nf[RX_LOAD_FILE_OFFSET as usize + NOS4_NET_FRAME_OFFSET_IN_RX] ^= 0x01;
        let err = audit_nos4_pvh_elf(&tampered_nf, &img.verified_kernel_bytes, nf, br, idt_stubs_off)
            .expect_err("tampered os_net_frame must fail audit");
        assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");

        // Negative control 2: tampering 1 byte in os_virtio_blk_ring payload fails audit
        let mut tampered_br = img.elf_bytes.clone();
        tampered_br[RX_LOAD_FILE_OFFSET as usize + NOS4_BLK_RING_OFFSET_IN_RX] ^= 0x01;
        let err = audit_nos4_pvh_elf(&tampered_br, &img.verified_kernel_bytes, nf, br, idt_stubs_off)
            .expect_err("tampered os_virtio_blk_ring must fail audit");
        assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");

        // Negative control 3: corrupting an IDT gate fails audit
        let mut bad_idt = img.elf_bytes.clone();
        let idt_gate_off = NOS4_RW_LOAD_FILE_OFFSET as usize + 4 * PAGE_SIZE + 0x100 + 13 * 16;
        bad_idt[idt_gate_off + 5] = 0x00; // clear Present bit on #GP gate
        let err = audit_nos4_pvh_elf(&bad_idt, &img.verified_kernel_bytes, nf, br, idt_stubs_off)
            .expect_err("corrupted IDT gate must fail audit");
        assert_eq!(err.code, "E_PURE_OS_IDT_AUDIT");
    }

    #[test]
    fn builds_and_audits_nos7_crypto_cow_smp_pure_noble_os_pvh_elf() {
        let img =
            build_pure_noble_os_nos7_image().expect("NOS-7 Pure Noble OS build must succeed");
        let nf = img.net_frame_kernel_bytes.as_ref().expect("os_net_frame");
        let br = img.blk_ring_kernel_bytes.as_ref().expect("os_virtio_blk_ring");
        let auth = img.blake3_auth_kernel_bytes.as_ref().expect("os_blake3_auth");
        let pol = img.cap_policy_kernel_bytes.as_ref().expect("os_cap_policy");
        let smp = img.smp_sched_kernel_bytes.as_ref().expect("os_smp_sched");

        let verified_total =
            img.verified_kernel_bytes.len() + nf.len() + br.len() + auth.len() + pol.len() + smp.len();
        assert_eq!(verified_total, EXPECTED_NOS7_VERIFIED_BYTES);
        assert_eq!(verified_total, 62_988);
        assert_eq!(img.callees.len() + 1, 13);
        assert!(img.boot_rx_self_verify_enabled);
        assert!(img.crypto_mesh_auth_enabled);
        assert!(img.noble_core_policy_enabled);
        assert!(img.code_over_wire_wx_enabled);
        assert!(img.smp_sched_enabled);
        assert!(
            img.trampoline_bytes.len() <= MAX_NOS7_TRAMPOLINE_BYTES,
            "NOS-7 trampoline {} B exceeds {} B budget",
            img.trampoline_bytes.len(),
            MAX_NOS7_TRAMPOLINE_BYTES
        );
        let verified_pct =
            (verified_total as f64) / ((verified_total + img.trampoline_bytes.len()) as f64) * 100.0;
        assert!(
            verified_pct > 94.0,
            "NOS-7 verified code ratio {verified_pct:.3}% must exceed 94%"
        );

        // Verify call sites to all 6 Lean-proved kernel entrypoints
        assert!(count_call_targets(&img.trampoline_bytes, KERNEL_TEXT_VADDR) >= 3);
        assert!(count_call_targets(&img.trampoline_bytes, NOS4_NET_FRAME_VADDR) >= 2);
        assert!(count_call_targets(&img.trampoline_bytes, NOS4_BLK_RING_VADDR) >= 2);
        assert!(count_call_targets(&img.trampoline_bytes, NOS7_BLAKE3_AUTH_VADDR) >= 4);
        assert!(count_call_targets(&img.trampoline_bytes, NOS7_CAP_POLICY_VADDR) >= 2);
        assert!(count_call_targets(&img.trampoline_bytes, NOS7_SMP_SCHED_CODE_VADDR) >= 3);

        // Verify unseen capsule machine code is NOT anywhere in PT_LOAD[0]
        let rx_off = RX_LOAD_FILE_OFFSET as usize;
        let rx_slice = &img.elf_bytes[rx_off..rx_off + NOS7_RX_LOAD_SIZE];
        assert!(
            !rx_slice
                .windows(9)
                .any(|w| w == &NOS7_UNSEEN_CAPSULE_CODE[..9]),
            "unseen Code-Over-Wire capsule bytes must not exist in PT_LOAD[0]"
        );

        // Verify Code-Over-Wire staging page (page 62) starts strictly RW+NX (never W+X!)
        let pt_off = NOS7_RW_LOAD_FILE_OFFSET as usize + 3 * PAGE_SIZE;
        let stage_pte = read_u64_le(&img.elf_bytes, pt_off + NOS7_CODE_STAGE_PAGE_IDX * 8)
            .expect("read stage PTE");
        assert_eq!(
            stage_pte,
            NOS7_CODE_STAGE_VADDR | PTE_PRESENT | PTE_WRITABLE | PTE_NX
        );

        // Negative controls: tampering any of the 3 new Lean-proved kernels fails audit
        let (cfg_page, strs) =
            build_nos7_config_page(&img.verified_kernel_bytes).expect("cfg page");
        let (_, idt_stubs_off) = assemble_nos7_trampoline(&strs).expect("reassemble");
        let payloads = Nos7ElfPayloads {
            trampoline: &img.trampoline_bytes,
            verified_kernel: &img.verified_kernel_bytes,
            net_frame_kernel: nf,
            blk_ring_kernel: br,
            blake3_auth_kernel: auth,
            cap_policy_kernel: pol,
            smp_sched_kernel: smp,
            cfg_page: &cfg_page,
            idt_stubs_off,
        };
        for off in [
            NOS7_BLAKE3_AUTH_OFFSET_IN_RX,
            NOS7_CAP_POLICY_OFFSET_IN_RX,
            NOS7_SMP_SCHED_CODE_OFFSET_IN_RX,
        ] {
            let mut tampered = img.elf_bytes.clone();
            tampered[rx_off + off] ^= 0x01;
            let err = audit_nos7_pvh_elf(&tampered, &payloads)
                .expect_err("tampered NOS-7 kernel must fail audit");
            assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");
        }
    }

    #[test]
    fn builds_and_audits_nos10_16kernel_pure_noble_os_pvh_elf() {
        let img =
            build_pure_noble_os_nos10_image().expect("NOS-10 Pure Noble OS build must succeed");
        let nf = img.net_frame_kernel_bytes.as_ref().expect("os_net_frame");
        let br = img.blk_ring_kernel_bytes.as_ref().expect("os_virtio_blk_ring");
        let auth = img.blake3_auth_kernel_bytes.as_ref().expect("os_blake3_auth");
        let pol = img.cap_policy_kernel_bytes.as_ref().expect("os_cap_policy");
        let smp = img.smp_sched_kernel_bytes.as_ref().expect("os_smp_sched");
        let aead = img.aead_chacha_kernel_bytes.as_ref().expect("os_aead_chacha");
        let merkle = img.merkle_cafs_kernel_bytes.as_ref().expect("os_merkle_cafs");
        let gossip = img.gossip_peer_kernel_bytes.as_ref().expect("os_gossip_peer");

        let verified_total = img.verified_kernel_bytes.len()
            + nf.len()
            + br.len()
            + auth.len()
            + pol.len()
            + smp.len()
            + aead.len()
            + merkle.len()
            + gossip.len();
        assert_eq!(verified_total, EXPECTED_NOS10_VERIFIED_BYTES);
        assert_eq!(verified_total, 75_205);
        assert_eq!(img.callees.len() + 1, 16);
        assert!(img.boot_rx_self_verify_enabled);
        assert!(img.smp_sched_enabled);
        assert!(
            img.trampoline_bytes.len() <= MAX_NOS7_TRAMPOLINE_BYTES,
            "NOS-10 trampoline {} B exceeds {} B budget",
            img.trampoline_bytes.len(),
            MAX_NOS7_TRAMPOLINE_BYTES
        );
        let verified_pct =
            (verified_total as f64) / ((verified_total + img.trampoline_bytes.len()) as f64) * 100.0;
        assert!(
            verified_pct > 96.0,
            "NOS-10 verified code ratio {verified_pct:.3}% must exceed 96%"
        );

        // Verify direct call sites to live Ring-0 kernels
        assert!(count_call_targets(&img.trampoline_bytes, KERNEL_TEXT_VADDR) >= 2);
        assert!(count_call_targets(&img.trampoline_bytes, NOS7_BLAKE3_AUTH_VADDR) >= 1);
        assert!(count_call_targets(&img.trampoline_bytes, NOS7_CAP_POLICY_VADDR) >= 1);
        assert!(count_call_targets(&img.trampoline_bytes, NOS7_SMP_SCHED_CODE_VADDR) >= 3);
        assert!(count_call_targets(&img.trampoline_bytes, NOS10_AEAD_CHACHA_VADDR) >= 4);
        assert!(count_call_targets(&img.trampoline_bytes, NOS10_MERKLE_CAFS_VADDR) >= 5);
        assert!(count_call_targets(&img.trampoline_bytes, NOS10_GOSSIP_PEER_VADDR) >= 4);

        // Negative controls: tampering any of the 3 new NOS-10 kernels fails audit
        let rx_off = RX_LOAD_FILE_OFFSET as usize;
        let (cfg_page, strs) =
            build_nos10_config_page(&img.verified_kernel_bytes).expect("cfg page");
        let (_, idt_stubs_off) = assemble_nos10_trampoline(&strs).expect("reassemble");
        let payloads = Nos10ElfPayloads {
            trampoline: &img.trampoline_bytes,
            verified_kernel: &img.verified_kernel_bytes,
            net_frame_kernel: nf,
            blk_ring_kernel: br,
            blake3_auth_kernel: auth,
            cap_policy_kernel: pol,
            smp_sched_kernel: smp,
            aead_chacha_kernel: aead,
            merkle_cafs_kernel: merkle,
            gossip_peer_kernel: gossip,
            cfg_page: &cfg_page,
            idt_stubs_off,
        };
        for off in [
            NOS10_AEAD_CHACHA_OFFSET_IN_RX,
            NOS10_MERKLE_CAFS_OFFSET_IN_RX,
            NOS10_GOSSIP_PEER_OFFSET_IN_RX,
        ] {
            let mut tampered = img.elf_bytes.clone();
            tampered[rx_off + off] ^= 0x01;
            let err = audit_nos10_pvh_elf(&tampered, &payloads)
                .expect_err("tampered NOS-10 kernel must fail audit");
            assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");
        }
    }

    #[test]
    fn builds_and_audits_zero_c_uefi_pe32_plus_image() {
        let img =
            build_pure_noble_os_uefi_image().expect("UEFI PE32+ Pure Noble OS build must succeed");
        let pe = &img.elf_bytes;
        assert_eq!(pe.len(), UEFI_PE_TOTAL_BYTES);
        assert_eq!(img.verified_kernel_bytes.len(), EXPECTED_PURE_OS_KERNEL_LEN);
        assert_eq!(
            img.raw_linked_text_blake3,
            EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3
        );
        assert_eq!(&pe[0..2], b"MZ");
        assert_eq!(read_u32_le(pe, 0x3c).expect("lfanew"), UEFI_PE_LFANEW);
        assert_eq!(&pe[0x80..0x84], b"PE\0\0");
        assert_eq!(read_u16_le(pe, 0x84).expect("machine"), UEFI_COFF_MACHINE_AMD64);
        assert_eq!(read_u16_le(pe, 0x98).expect("opt magic"), UEFI_OPT_MAGIC_PE32_PLUS);
        assert_eq!(
            read_u16_le(pe, 0x98 + 68).expect("subsystem"),
            UEFI_SUBSYSTEM_EFI_APPLICATION
        );

        // Negative control 1: setting W+X on .text fails strict W^X audit
        let mut wx_text = pe.clone();
        let sh0_chars_off = 0x188 + 36;
        write_u32_le(&mut wx_text, sh0_chars_off, UEFI_SCN_TEXT_CHARS | UEFI_SCN_MEM_WRITE);
        let err = audit_uefi_pe32_plus(&wx_text, &img.verified_kernel_bytes)
            .expect_err("W+X .text must fail UEFI audit");
        assert_eq!(err.code, "E_PURE_OS_UEFI_WX_VIOLATION");

        // Negative control 2: setting W+X on .data fails strict W^X audit
        let mut wx_data = pe.clone();
        let sh1_chars_off = 0x188 + 40 + 36;
        write_u32_le(&mut wx_data, sh1_chars_off, UEFI_SCN_DATA_CHARS | UEFI_SCN_MEM_EXECUTE);
        let err = audit_uefi_pe32_plus(&wx_data, &img.verified_kernel_bytes)
            .expect_err("W+X .data must fail UEFI audit");
        assert_eq!(err.code, "E_PURE_OS_UEFI_WX_VIOLATION");

        // Negative control 3: tampering 1 bit in embedded Lean-proved kernel fails BLAKE3 audit
        let mut tampered_kern = pe.clone();
        tampered_kern[UEFI_TEXT_RAW_OFFSET as usize + UEFI_KERNEL_OFFSET_IN_TEXT] ^= 0x01;
        let err = audit_uefi_pe32_plus(&tampered_kern, &img.verified_kernel_bytes)
            .expect_err("tampered UEFI kernel must fail BLAKE3 audit");
        assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");
    }

    #[test]
    fn builds_and_audits_r5_hw_live_nvme_gpu_irq_pvh_elf() {
        let img =
            build_pure_noble_os_r5_hw_image().expect("R5-HW Pure Noble OS build must succeed");
        let auth = img.blake3_auth_kernel_bytes.as_ref().expect("os_blake3_auth");
        let nvme = img.nvme_queue_kernel_bytes.as_ref().expect("os_nvme_queue");
        let gpu = img
            .gpu_compositor_kernel_bytes
            .as_ref()
            .expect("os_gpu_compositor");

        let verified_total =
            img.verified_kernel_bytes.len() + auth.len() + nvme.len() + gpu.len();
        assert_eq!(verified_total, EXPECTED_R5_HW_VERIFIED_BYTES);
        assert_eq!(verified_total, 52_782);
        assert_eq!(img.callees.len() + 1, 11);
        assert!(img.boot_rx_self_verify_enabled);
        assert!(img.nvme_driver_enabled);
        assert!(img.gpu_framebuffer_enabled);
        assert!(img.timer_irq_preemption_enabled);
        assert_eq!(img.idt_vectors, R5_IDT_VECTORS);
        assert!(
            img.trampoline_bytes.len() <= MAX_NOS7_TRAMPOLINE_BYTES,
            "R5-HW trampoline {} B exceeds {} B budget",
            img.trampoline_bytes.len(),
            MAX_NOS7_TRAMPOLINE_BYTES
        );

        // Verify direct call sites to all 4 Lean-proved kernel entrypoints
        assert!(count_call_targets(&img.trampoline_bytes, KERNEL_TEXT_VADDR) >= 2);
        assert!(count_call_targets(&img.trampoline_bytes, R5_BLAKE3_AUTH_VADDR) >= 1);
        assert!(count_call_targets(&img.trampoline_bytes, R5_NVME_QUEUE_VADDR) >= 2);
        assert!(count_call_targets(&img.trampoline_bytes, R5_GPU_COMPOSITOR_VADDR) >= 2);

        let (cfg_page, strs) =
            build_r5_hw_config_page(&img.verified_kernel_bytes).expect("cfg page");
        let (_, idt_stubs_off, irq0_off, irq_spurious_off) =
            assemble_r5_hw_trampoline(&strs).expect("reassemble");
        let payloads = R5HwElfPayloads {
            trampoline: &img.trampoline_bytes,
            verified_kernel: &img.verified_kernel_bytes,
            blake3_auth_kernel: auth,
            nvme_queue_kernel: nvme,
            gpu_compositor_kernel: gpu,
            cfg_page: &cfg_page,
            idt_stubs_off,
            irq0_off,
            irq_spurious_off,
        };

        // Negative controls: tampering os_nvme_queue or os_gpu_compositor fails BLAKE3 audit
        let rx_off = RX_LOAD_FILE_OFFSET as usize;
        for off in [R5_NVME_QUEUE_OFFSET_IN_RX, R5_GPU_COMPOSITOR_OFFSET_IN_RX] {
            let mut tampered = img.elf_bytes.clone();
            tampered[rx_off + off] ^= 0x01;
            let err = audit_r5_hw_pvh_elf(&tampered, &payloads)
                .expect_err("tampered R5-HW kernel must fail audit");
            assert_eq!(err.code, "E_PURE_OS_PAYLOAD_MISMATCH");
        }

        // Negative control: corrupting IRQ0 IDT vector 0x20 fails IDT audit
        let mut bad_idt = img.elf_bytes.clone();
        let irq0_gate_off = R5_RW_LOAD_FILE_OFFSET as usize + 4 * PAGE_SIZE + 0x100 + 0x20 * 16;
        bad_idt[irq0_gate_off + 5] = 0x00;
        let err = audit_r5_hw_pvh_elf(&bad_idt, &payloads)
            .expect_err("corrupted IRQ0 IDT gate must fail audit");
        assert_eq!(err.code, "E_PURE_OS_IDT_AUDIT");
    }

    #[test]
    fn builds_and_passes_bridge_audit_for_composed_root_pvh_elf() {
        use crate::bridge_audit::{
            audit_bridge_closure, decode_direct_call_rel32_sites, BridgePolicy, VaddrRange,
        };
        use noble_pcc::loader_image::{LoaderImage, StaticPvh};

        let img = build_pure_noble_os_composed_root_image()
            .expect("composed-root Pure Noble OS PVH build must succeed");
        assert_eq!(img.os_step_vaddr, KERNEL_TEXT_VADDR);
        assert_eq!(img.callees.len(), 3);
        assert!(
            img.bridge_bytes.len() <= MAX_TRAMPOLINE_BYTES,
            "composed-root bridge {} B exceeds {} B budget",
            img.bridge_bytes.len(),
            MAX_TRAMPOLINE_BYTES
        );

        let loader_img = LoaderImage::<StaticPvh>::from_bytes(img.elf_bytes.clone(), 1)
            .expect("composed-root PVH ELF must pass LoaderImage<StaticPvh>::from_bytes");

        let root_range = VaddrRange::new(img.os_step_vaddr, img.root_caller_len as u64);
        let nonroot_ranges: Vec<VaddrRange> = img
            .callees
            .iter()
            .map(|c| VaddrRange::new(c.vaddr, c.byte_len as u64))
            .collect();
        let mut proven_ranges = Vec::with_capacity(1 + nonroot_ranges.len());
        proven_ranges.push(root_range);
        proven_ranges.extend_from_slice(&nonroot_ranges);

        let policy = BridgePolicy {
            pvh_boot_entry_vaddr: RX_LOAD_VADDR,
            pm32_boot_range: Some(VaddrRange::new(RX_LOAD_VADDR, img.pm32_boot_len as u64)),
            idt_entry_vaddrs: img.idt_entry_vaddrs.clone(),
            bridge_rx_range: VaddrRange::new(RX_LOAD_VADDR, img.bridge_bytes.len() as u64),
            os_step_vaddr: img.os_step_vaddr,
            root_rx_range: root_range,
            admitted_nonroot_ranges: nonroot_ranges,
            proven_body_ranges: proven_ranges,
            allow_int3_trap_padding: true,
        };

        let witness = audit_bridge_closure(&loader_img, &policy)
            .expect("composed-root PVH ELF MUST pass audit_bridge_closure with zero bypass");
        assert_eq!(
            witness.bridge_to_nonroot_subsystem_edges(),
            0,
            "composed-root bridge MUST have 0 direct non-root subsystem edges"
        );
        assert_eq!(
            witness.bridge_to_root_edges(),
            2,
            "expected exactly 2 bridge->root exits (boot_init + event_loop)"
        );
        assert_eq!(witness.os_step_vaddr(), KERNEL_TEXT_VADDR);
        assert_eq!(witness.pvh_boot_entry_vaddr(), RX_LOAD_VADDR);

        // Confirm dispatch actually moved into Noble: decode direct `call rel32` sites inside
        // `os_step_root_exec` and verify every child subsystem entrypoint is called by the root.
        let root_rx = loader_img
            .rx_range(root_range.start, root_range.len)
            .expect("root rx_range");
        let root_calls = decode_direct_call_rel32_sites(&loader_img, &root_rx)
            .expect("decode direct calls inside os_step_root_exec");
        let call_targets: std::collections::BTreeSet<u64> =
            root_calls.iter().map(|s| s.target_vaddr).collect();
        for c in &img.callees {
            assert!(
                call_targets.contains(&c.vaddr),
                "composed root os_step_root_exec missing direct call to child `{}` at 0x{:x}",
                c.fn_name,
                c.vaddr
            );
        }
    }

    #[test]
    fn legacy_r5_hw_pvh_elf_rejected_by_bridge_audit_with_direct_subsystem_call() {
        use crate::bridge_audit::{
            audit_bridge_closure, BridgePolicy, VaddrRange, E_BRIDGE_DIRECT_SUBSYSTEM_CALL,
        };
        use noble_pcc::loader_image::{LoaderImage, StaticPvh};

        let img =
            build_pure_noble_os_r5_hw_image().expect("R5-HW Pure Noble OS build must succeed");
        let auth = img.blake3_auth_kernel_bytes.as_ref().expect("os_blake3_auth");
        let nvme = img.nvme_queue_kernel_bytes.as_ref().expect("os_nvme_queue");
        let gpu = img
            .gpu_compositor_kernel_bytes
            .as_ref()
            .expect("os_gpu_compositor");

        let (_, strs) = build_r5_hw_config_page(&img.verified_kernel_bytes).expect("cfg page");
        let (_, idt_stubs_off, irq0_off, irq_spurious_off) =
            assemble_r5_hw_trampoline(&strs).expect("reassemble");
        let mut idt_set = std::collections::BTreeSet::new();
        for delta in [0usize, 4, 8, 12] {
            idt_set.insert(RX_LOAD_VADDR + (idt_stubs_off + delta) as u64);
        }
        idt_set.insert(RX_LOAD_VADDR + irq0_off as u64);
        idt_set.insert(RX_LOAD_VADDR + irq_spurious_off as u64);
        let idt_entry_vaddrs: Vec<u64> = idt_set.into_iter().collect();

        // Exact 32-bit PVH boot stub length in `assemble_r5_hw_trampoline`: ends right after
        // `0xEA off32 0x0008` far jump (`61` bytes).
        const R5_PM32_BOOT_LEN: u64 = 61;

        let loader_img = LoaderImage::<StaticPvh>::from_bytes(img.elf_bytes.clone(), 1)
            .expect("legacy R5-HW PVH ELF must parse in LoaderImage<StaticPvh>");
        let root_range = VaddrRange::new(KERNEL_TEXT_VADDR, img.verified_kernel_bytes.len() as u64);
        let nonroot_ranges = vec![
            VaddrRange::new(R5_BLAKE3_AUTH_VADDR, auth.len() as u64),
            VaddrRange::new(R5_NVME_QUEUE_VADDR, nvme.len() as u64),
            VaddrRange::new(R5_GPU_COMPOSITOR_VADDR, gpu.len() as u64),
        ];
        let mut proven_ranges = Vec::with_capacity(4);
        proven_ranges.push(root_range);
        proven_ranges.extend_from_slice(&nonroot_ranges);

        let policy = BridgePolicy {
            pvh_boot_entry_vaddr: RX_LOAD_VADDR,
            pm32_boot_range: Some(VaddrRange::new(RX_LOAD_VADDR, R5_PM32_BOOT_LEN)),
            idt_entry_vaddrs,
            bridge_rx_range: VaddrRange::new(RX_LOAD_VADDR, img.trampoline_bytes.len() as u64),
            os_step_vaddr: KERNEL_TEXT_VADDR,
            root_rx_range: root_range,
            admitted_nonroot_ranges: nonroot_ranges,
            proven_body_ranges: proven_ranges,
            allow_int3_trap_padding: true,
        };

        let err = audit_bridge_closure(&loader_img, &policy)
            .expect_err("legacy R5-HW bypass trampoline MUST be rejected by audit_bridge_closure");
        assert_eq!(
            err.code, E_BRIDGE_DIRECT_SUBSYSTEM_CALL,
            "expected E_BRIDGE_DIRECT_SUBSYSTEM_CALL for legacy R5-HW trampoline, got {} ({})",
            err.code, err.message
        );
    }

    #[test]
    fn composed_root_acceptance_gpu_auth_draw_and_nvme_behavior() {
        use std::collections::BTreeMap;

        use crate::store_world_emit::eval_store_world_ssa_with_link_inputs;

        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let mut link_table = SwLinkInputTable::new();
        let mut child_asts = BTreeMap::new();
        for (_label, src) in COMPOSED_ROOT_CHILD_SOURCES {
            let parsed = parse_store_world_ssa(src, &reg).expect("parse child");
            let art = compile_store_world_ssa_to_linked_elf(src, None).expect("compile child");
            let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
                parsed_prog: &parsed,
                text_bytes: art.linked_text_bytes,
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: art.linked_text_len as u64,
                }],
                callee_target_offsets: Vec::new(),
                import_id_hex: None,
            })
            .expect("SwLinkCalleeInput");
            child_asts.insert(art.raw_linked_text_blake3, parsed);
            link_table.register(link_in).expect("register child");
        }

        let world_base = 0x10_0000u64;
        let io_base = 0x20_0000u64;
        let mut mem: BTreeMap<u64, u8> = BTreeMap::new();

        let write_u64 = |m: &mut BTreeMap<u64, u8>, addr: u64, val: u64| {
            for (i, b) in val.to_le_bytes().into_iter().enumerate() {
                m.insert(addr + i as u64, b);
            }
        };
        let read_u64 = |m: &BTreeMap<u64, u8>, addr: u64| -> u64 {
            let mut bytes = [0u8; 8];
            for (i, slot) in bytes.iter_mut().enumerate() {
                *slot = m.get(&(addr + i as u64)).copied().unwrap_or(0);
            }
            u64::from_le_bytes(bytes)
        };
        let read_u32 = |m: &BTreeMap<u64, u8>, addr: u64| -> u32 {
            let mut bytes = [0u8; 4];
            for (i, slot) in bytes.iter_mut().enumerate() {
                *slot = m.get(&(addr + i as u64)).copied().unwrap_or(0);
            }
            u32::from_le_bytes(bytes)
        };
        let snapshot_range = |m: &BTreeMap<u64, u8>, base: u64, len: usize| -> Vec<u8> {
            (0..len)
                .map(|i| m.get(&(base + i as u64)).copied().unwrap_or(0))
                .collect()
        };
        let clear_io = |m: &mut BTreeMap<u64, u8>| {
            for off in 0..128u64 {
                m.insert(io_base + off, 0);
            }
        };

        // 1. EVENT_BOOT_INIT (event=0): mints GPU cap (slot 0) + NVMe cap (slot 1) + grants GPU cap.
        clear_io(&mut mem);
        let rc_boot = eval_store_world_ssa_with_link_inputs(
            OS_STEP_ROOT_COMPOSED_SSA,
            [world_base, io_base, 0, 2048],
            &mut mem,
            &link_table,
            &child_asts,
        )
        .expect("EVENT_BOOT_INIT");
        assert_eq!(rc_boot, 0, "boot init must succeed");
        let gpu_slot = read_u64(&mem, io_base + 96);
        let gpu_epoch = read_u64(&mem, io_base + 104);
        let nvme_packed = read_u64(&mem, io_base + 112);
        let nvme_slot = nvme_packed >> 32;
        let nvme_epoch = nvme_packed & 0xffff_ffff;
        assert_eq!(gpu_slot, 0);
        assert_eq!(gpu_epoch, 1);
        assert_eq!(nvme_slot, 1);
        assert_eq!(nvme_epoch, 2);

        // 2. EVENT_GPU_AUTH_DRAW (event=2): CREATE_SURFACE (sub_op=1) with valid GPU cap.
        clear_io(&mut mem);
        write_u64(&mut mem, io_base, gpu_slot);
        write_u64(&mut mem, io_base + 8, gpu_epoch);
        write_u64(&mut mem, io_base + 24, 1); // OP_CREATE_SURFACE
        write_u64(&mut mem, io_base + 32, 0); // surf_id = 0
        write_u64(&mut mem, io_base + 48, 2); // x = 2
        write_u64(&mut mem, io_base + 56, 3); // y = 3
        write_u64(&mut mem, io_base + 64, 4); // w = 4
        write_u64(&mut mem, io_base + 72, 4); // h = 4
        write_u64(&mut mem, io_base + 80, 0xFF11_2233); // rgba
        let surf_gen = eval_store_world_ssa_with_link_inputs(
            OS_STEP_ROOT_COMPOSED_SSA,
            [world_base, io_base, 2, 0],
            &mut mem,
            &link_table,
            &child_asts,
        )
        .expect("GPU create surface");
        assert_eq!(surf_gen, 1, "created surface generation must be 1");

        // 3. EVENT_GPU_AUTH_DRAW (event=2): COMPOSITE (sub_op=5) updates framebuffer!
        clear_io(&mut mem);
        write_u64(&mut mem, io_base, gpu_slot);
        write_u64(&mut mem, io_base + 8, gpu_epoch);
        write_u64(&mut mem, io_base + 24, 5); // OP_COMPOSITE
        write_u64(&mut mem, io_base + 32, 0); // surf_id = 0
        write_u64(&mut mem, io_base + 40, surf_gen); // expected_gen = 1
        let pix = eval_store_world_ssa_with_link_inputs(
            OS_STEP_ROOT_COMPOSED_SSA,
            [world_base, io_base, 2, 0],
            &mut mem,
            &link_table,
            &child_asts,
        )
        .expect("GPU composite");
        assert_eq!(pix, 16, "4x4 surface must write 16 pixels");
        let fb_base = world_base + 4096 + 1088;
        let pixel_2_3 = read_u32(&mem, fb_base + ((3 * 16 + 2) * 4) as u64);
        assert_eq!(pixel_2_3, 0xFF11_2233);

        // 4. Negative control A: stale/wrong cap epoch is DENIED with ZERO framebuffer mutation!
        let fb_before_bad_epoch = snapshot_range(&mem, fb_base, 1024);
        clear_io(&mut mem);
        write_u64(&mut mem, io_base, gpu_slot);
        write_u64(&mut mem, io_base + 8, gpu_epoch + 99); // wrong epoch!
        write_u64(&mut mem, io_base + 24, 3); // OP_DRAW_RECT
        write_u64(&mut mem, io_base + 32, 0);
        write_u64(&mut mem, io_base + 40, surf_gen);
        write_u64(&mut mem, io_base + 48, 0xDEAD_BEEF);
        let rc_bad_epoch = eval_store_world_ssa_with_link_inputs(
            OS_STEP_ROOT_COMPOSED_SSA,
            [world_base, io_base, 2, 0],
            &mut mem,
            &link_table,
            &child_asts,
        )
        .expect("denied GPU draw");
        assert!(
            (rc_bad_epoch as i64) < 0,
            "stale epoch GPU draw MUST be denied, got {}",
            rc_bad_epoch as i64
        );
        assert_eq!(
            snapshot_range(&mem, fb_base, 1024),
            fb_before_bad_epoch,
            "denied GPU draw MUST NOT mutate framebuffer"
        );

        // 4b. Negative control A2: OP_KERNEL_GRANT_CAP (sub_op=0) is unreachable via EVENT_GPU_AUTH_DRAW!
        clear_io(&mut mem);
        write_u64(&mut mem, io_base, gpu_slot);
        write_u64(&mut mem, io_base + 8, gpu_epoch);
        write_u64(&mut mem, io_base + 24, 0); // forbidden sub_op=0
        let rc_forbid_op0 = eval_store_world_ssa_with_link_inputs(
            OS_STEP_ROOT_COMPOSED_SSA,
            [world_base, io_base, 2, 0],
            &mut mem,
            &link_table,
            &child_asts,
        )
        .expect("forbidden sub_op=0");
        assert_eq!(
            rc_forbid_op0 as i64, -2,
            "EVENT_GPU_AUTH_DRAW must reject sub_op=0 with ERR_INVALID_OP (-2)"
        );
        assert_eq!(
            snapshot_range(&mem, fb_base, 1024),
            fb_before_bad_epoch,
            "rejected sub_op=0 MUST NOT mutate framebuffer"
        );

        // 5. Negative control B: revoking GPU cap via EVENT_CAP_OP (op=4) denies subsequent draw!
        clear_io(&mut mem);
        write_u64(&mut mem, io_base, gpu_slot);
        write_u64(&mut mem, io_base + 8, gpu_epoch);
        write_u64(&mut mem, io_base + 24, 4); // REVOKE
        let rc_rev = eval_store_world_ssa_with_link_inputs(
            OS_STEP_ROOT_COMPOSED_SSA,
            [world_base, io_base, 1, 0],
            &mut mem,
            &link_table,
            &child_asts,
        )
        .expect("revoke GPU cap");
        assert_eq!(rc_rev, 0);

        clear_io(&mut mem);
        write_u64(&mut mem, io_base, gpu_slot);
        write_u64(&mut mem, io_base + 8, gpu_epoch);
        write_u64(&mut mem, io_base + 24, 5); // OP_COMPOSITE with revoked cap!
        write_u64(&mut mem, io_base + 32, 0);
        write_u64(&mut mem, io_base + 40, surf_gen);
        let rc_after_rev = eval_store_world_ssa_with_link_inputs(
            OS_STEP_ROOT_COMPOSED_SSA,
            [world_base, io_base, 2, 0],
            &mut mem,
            &link_table,
            &child_asts,
        )
        .expect("post-revoke GPU composite");
        assert!(
            (rc_after_rev as i64) < 0,
            "revoked GPU cap MUST be denied, got {}",
            rc_after_rev as i64
        );
        assert_eq!(
            snapshot_range(&mem, fb_base, 1024),
            fb_before_bad_epoch,
            "post-revoke GPU op MUST NOT mutate framebuffer"
        );

        // 6. EVENT_NVME_QUEUE_OP (event=3): valid NVMe WRITE submit advances SQ tail!
        clear_io(&mut mem);
        write_u64(&mut mem, io_base, nvme_slot);
        write_u64(&mut mem, io_base + 8, nvme_epoch);
        write_u64(&mut mem, io_base + 24, 1); // SUBMIT_NVME_CMD
        write_u64(&mut mem, io_base + 32, 1); // opcode = WRITE
        write_u64(&mut mem, io_base + 40, 1); // nsid = 1
        write_u64(&mut mem, io_base + 48, 4); // slba = 4
        write_u64(&mut mem, io_base + 56, 2); // nlb = 2
        write_u64(&mut mem, io_base + 64, 0x0022_3000); // 4096-aligned PRP1
        let rc_nvme_ok = eval_store_world_ssa_with_link_inputs(
            OS_STEP_ROOT_COMPOSED_SSA,
            [world_base, io_base, 3, 0],
            &mut mem,
            &link_table,
            &child_asts,
        )
        .expect("NVMe submit");
        assert_eq!(rc_nvme_ok, 0, "authorized NVMe submit must succeed");
        assert_eq!(
            read_u64(&mem, io_base + 112),
            1,
            "new NVMe sq_tail must advance to 1"
        );

        // 7. Negative control C: wrong-cap NVMe submit is DENIED with ZERO NVMe state mutation!
        let nvme_base = world_base + 8192;
        let nvme_before_denied = snapshot_range(&mem, nvme_base, 1344);
        clear_io(&mut mem);
        write_u64(&mut mem, io_base, gpu_slot); // wrong cap slot (revoked GPU cap)!
        write_u64(&mut mem, io_base + 8, gpu_epoch);
        write_u64(&mut mem, io_base + 24, 1); // SUBMIT_NVME_CMD
        write_u64(&mut mem, io_base + 32, 1);
        write_u64(&mut mem, io_base + 40, 1);
        write_u64(&mut mem, io_base + 48, 8);
        write_u64(&mut mem, io_base + 56, 1);
        write_u64(&mut mem, io_base + 64, 0x0022_3000);
        let rc_nvme_denied = eval_store_world_ssa_with_link_inputs(
            OS_STEP_ROOT_COMPOSED_SSA,
            [world_base, io_base, 3, 0],
            &mut mem,
            &link_table,
            &child_asts,
        )
        .expect("denied NVMe submit");
        assert!(
            (rc_nvme_denied as i64) < 0,
            "unauthorized NVMe submit MUST be denied, got {}",
            rc_nvme_denied as i64
        );
        assert_eq!(
            snapshot_range(&mem, nvme_base, 1344),
            nvme_before_denied,
            "denied NVMe submit MUST NOT mutate NVMe queue state"
        );
    }

    #[test]
    fn pure_noble_os_contains_zero_synthetic_proof_record_fabrication() {
        let full_src = include_str!("pure_noble_os.rs");
        let prod_src = full_src.split("#[cfg(test)]").next().unwrap_or(full_src);
        let code_only: String = prod_src
            .lines()
            .filter(|line| {
                let t = line.trim_start();
                !t.starts_with("//!") && !t.starts_with("///") && !t.starts_with("//")
            })
            .collect::<Vec<_>>()
            .join("\n");
        for forbidden in ["independent_kernel_verified", "StoreWorldCalleeRecord"] {
            assert!(
                !code_only.contains(forbidden),
                "TCB VIOLATION: untrusted pure_noble_os.rs must NEVER contain `{forbidden}`!"
            );
        }
    }

    #[test]
    fn r5_composed_leaves_pass_os_roles_and_derive_v2_sw_import_ids() {
        use noble_ssa::os_roles::{
            check_os_node, CheckedNodeRoleKind, ExactImportCatalog, NodeRole, ParamRole,
            ProfileNodeRule,
        };

        let bundle =
            build_r5_composed_role_policy_bundle().expect("derive r5 composed role policy bundle");
        println!("CAP_IMPORT_ID={}", bundle.cap_import_id.to_hex());
        println!("GPU_IMPORT_ID={}", bundle.gpu_import_id.to_hex());
        println!(
            "NVME_BOOT_INIT_IMPORT_ID={}",
            bundle.nvme_boot_init_import_id.to_hex()
        );
        println!(
            "NVME_QUEUE_V2_IMPORT_ID={}",
            bundle.nvme_queue_v2_import_id.to_hex()
        );

        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let empty_catalog = ExactImportCatalog::new();

        // Check `os_nvme_boot_init.nssa` as Primitive owning `nvme_state`.
        let boot_init_prog =
            parse_store_world_ssa(OS_NVME_BOOT_INIT_SSA, &reg).expect("parse os_nvme_boot_init");
        let boot_init_rule = ProfileNodeRule {
            node_name: "os_nvme_boot_init_exec".to_string(),
            role: NodeRole::Primitive {
                authority_id: "nvme_queue_authority".to_string(),
                exclusive_state_region: bundle.nvme_spec.clone(),
                allows_mmio_volatile: false,
                allowed_imports: Vec::new(),
                exported_permit_kind: None,
            },
            param_roles: vec![
                ParamRole::ProtectedRegion(bundle.nvme_spec.clone()),
                ParamRole::ScratchBuffer {
                    len_bytes: 128,
                    writable: true,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
            ],
            allow_pure_builtins: false,
        };
        let checked_bi = check_os_node(&boot_init_prog, &boot_init_rule, &empty_catalog)
            .expect("os_nvme_boot_init MUST pass os_roles::check_os_node");
        assert_eq!(checked_bi.role_kind(), CheckedNodeRoleKind::Primitive);

        // Check `os_nvme_queue_v2.nssa` as Primitive owning `nvme_state`.
        let nvme_v2_prog =
            parse_store_world_ssa(OS_NVME_QUEUE_V2_SSA, &reg).expect("parse os_nvme_queue_v2");
        let nvme_v2_rule = ProfileNodeRule {
            node_name: "os_nvme_queue_v2_exec".to_string(),
            role: NodeRole::Primitive {
                authority_id: "nvme_queue_authority".to_string(),
                exclusive_state_region: bundle.nvme_spec.clone(),
                allows_mmio_volatile: false,
                allowed_imports: Vec::new(),
                exported_permit_kind: None,
            },
            param_roles: vec![
                ParamRole::ProtectedRegion(bundle.nvme_spec.clone()),
                ParamRole::ScratchBuffer {
                    len_bytes: 128,
                    writable: true,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
            ],
            allow_pure_builtins: false,
        };
        let checked_nvme = check_os_node(&nvme_v2_prog, &nvme_v2_rule, &empty_catalog)
            .expect("os_nvme_queue_v2 MUST pass os_roles::check_os_node");
        assert_eq!(checked_nvme.role_kind(), CheckedNodeRoleKind::Primitive);

        // Compile `os_step_root_nvme_auth_v2.nssa` in `CanonicalLinkedPcc` with all 4 v2 `SwImportId`s!
        let compiled = compile_r5_composed_root_kernel(KERNEL_TEXT_VADDR)
            .expect("compile os_step_root_nvme_auth_v2 in CanonicalLinkedPcc");
        println!(
            "COMPOSED_ROOT: caller_len={} linked_len={} frame_bytes={} static_stack_bound={}",
            compiled.caller_len,
            compiled.linked_text_bytes.len(),
            compiled.frame_bytes,
            compiled.static_stack_bound_bytes
        );
        for c in &compiled.callees {
            println!(
                "  CALLEE: {} ({}) off={} len={} vaddr=0x{:x}",
                c.name, c.fn_name, c.target_offset_in_linked, c.byte_len, c.vaddr
            );
        }
        assert_eq!(compiled.callees.len(), 4);

        // Verify `os_step_root_nvme_auth_v2.nssa` against `os_roles::check_os_node` via
        // `ExactImportCatalog` derived strictly from `SwImportRolePolicy`!
        use noble_ssa::nssa_store_world_ir::parse_store_world_ssa_with_exact_imports;
        use noble_ssa::os_roles::{
            ArenaSubregion, ArenaSubregionKind, EventDispatchSpec, E_OS_FORGED_PERMIT,
            E_OS_PERMIT_REQUEST_MISMATCH,
        };
        let cap_prog = parse_store_world_ssa(OS_CAP_ARENA_SSA, &reg).expect("parse cap");
        let gpu_prog = parse_store_world_ssa(OS_GPU_COMPOSITOR_AUTH_SSA, &reg).expect("parse gpu");
        let mut catalog = ExactImportCatalog::new();
        for (prog, label) in [
            (&cap_prog, "os_cap_arena_exec"),
            (&gpu_prog, "os_gpu_compositor_auth_exec"),
            (&boot_init_prog, "os_nvme_boot_init_exec"),
            (&nvme_v2_prog, "os_nvme_queue_v2_exec"),
        ] {
            let p_b3 = noble_ssa::nssa_store_world_ir::compute_portable_store_world_prog_blake3(
                prog,
            )
            .expect("portable hash");
            let binding = bundle
                .role_policy
                .binding_for_portable_prog(&p_b3)
                .expect("policy must contain child");
            let (_id, contract, effects) =
                derive_sw_import_id_with_role_binding(prog, binding).expect("derive id");
            catalog
                .register(label, prog, contract, effects)
                .expect("register into ExactImportCatalog");
        }

        let root_rule = ProfileNodeRule {
            node_name: "os_step_root_nvme_auth_exec".to_string(),
            role: NodeRole::Root {
                entry_event_dispatch: EventDispatchSpec {
                    event_arg_idx: 2,
                    required_event_ids: vec![0, 1, 2, 3],
                },
                allowed_imports: vec![
                    bundle.cap_import_id,
                    bundle.gpu_import_id,
                    bundle.nvme_boot_init_import_id,
                    bundle.nvme_queue_v2_import_id,
                ],
                required_services: vec![
                    bundle.cap_import_id,
                    bundle.gpu_import_id,
                    bundle.nvme_boot_init_import_id,
                    bundle.nvme_queue_v2_import_id,
                ],
            },
            param_roles: vec![
                ParamRole::WorldArena {
                    len_bytes: 16384,
                    subregions: vec![
                        ArenaSubregion {
                            start_offset: 0,
                            len_bytes: 2048,
                            kind: ArenaSubregionKind::Protected(bundle.cap_spec.clone()),
                        },
                        ArenaSubregion {
                            start_offset: 2048,
                            len_bytes: 2048,
                            kind: ArenaSubregionKind::Scratch { writable: true },
                        },
                        ArenaSubregion {
                            start_offset: 4096,
                            len_bytes: 4096,
                            kind: ArenaSubregionKind::Protected(bundle.gpu_spec.clone()),
                        },
                        ArenaSubregion {
                            start_offset: 8192,
                            len_bytes: 4096,
                            kind: ArenaSubregionKind::Protected(bundle.nvme_spec.clone()),
                        },
                    ],
                },
                ParamRole::ScratchBuffer {
                    len_bytes: 128,
                    writable: true,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
                ParamRole::Scalar {
                    min: 0,
                    max: u64::MAX,
                },
            ],
            allow_pure_builtins: false,
        };

        let root_prog = parse_store_world_ssa_with_exact_imports(
            OS_STEP_ROOT_NVME_AUTH_V2_SSA,
            &reg,
            &catalog,
        )
        .expect("parse os_step_root_nvme_auth_v2 with exact imports");
        let checked_root = check_os_node(&root_prog, &root_rule, &catalog)
            .expect("os_step_root_nvme_auth_v2 MUST pass os_roles::check_os_node");
        assert_eq!(checked_root.role_kind(), CheckedNodeRoleKind::Root);
        assert_eq!(checked_root.consumed_permits().len(), 1);

        // Negative control 1: forging permit via MINT (op=1) instead of CHECK (op=2) MUST fail closed!
        let bad_mint_src = OS_STEP_ROOT_NVME_AUTH_V2_SSA.replace(
            &format!(
                "%n_auth_rc = call_sw @os_cap_arena_exec#{}(%p_cap, %io, %c2, %c0)",
                bundle.cap_import_id.to_hex()
            ),
            &format!(
                "%n_auth_rc = call_sw @os_cap_arena_exec#{}(%p_cap, %io, %c1, %c0)",
                bundle.cap_import_id.to_hex()
            ),
        );
        let bad_mint_prog =
            parse_store_world_ssa_with_exact_imports(&bad_mint_src, &reg, &catalog)
                .expect("parse bad mint");
        let err_mint = check_os_node(&bad_mint_prog, &root_rule, &catalog)
            .expect_err("forged MINT permit MUST be rejected");
        assert_eq!(err_mint.code(), E_OS_FORGED_PERMIT);

        // Negative control 2: TOCTOU mutation of %io between CHECK and sink MUST fail closed!
        let bad_toctou_src = OS_STEP_ROOT_NVME_AUTH_V2_SSA.replace(
            &format!(
                "%nvme_rc = call_sw @os_nvme_queue_v2_exec#{}(%p_nvme, %io, %req_sub_op, %n_auth_rc)",
                bundle.nvme_queue_v2_import_id.to_hex()
            ),
            &format!(
                "buf.store.u64 %io, %c32, %c1\n                %nvme_rc = call_sw @os_nvme_queue_v2_exec#{}(%p_nvme, %io, %req_sub_op, %n_auth_rc)",
                bundle.nvme_queue_v2_import_id.to_hex()
            ),
        );
        let bad_toctou_prog =
            parse_store_world_ssa_with_exact_imports(&bad_toctou_src, &reg, &catalog)
                .expect("parse bad toctou");
        let err_toctou = check_os_node(&bad_toctou_prog, &root_rule, &catalog)
            .expect_err("TOCTOU write to %io between CHECK and NVMe sink MUST be rejected");
        assert_eq!(err_toctou.code(), E_OS_PERMIT_REQUEST_MISMATCH);
    }

    #[test]
    fn builds_and_audits_r5_hw_composed_pvh_elf() {
        let img = build_pure_noble_os_r5_composed_image()
            .expect("--r5-hw-composed PVH ELF MUST build and pass audit_composed_nvme_bridge");
        let spec = img.bridge_audit_spec();
        let audit = crate::bridge_audit::audit_composed_nvme_bridge(&img.elf_bytes, &spec)
            .expect("audit_composed_nvme_bridge MUST succeed");
        println!(
            "R5_COMPOSED_ELF: elf_bytes={} bridge_bytes={} pm32_boot_len={} rt_entry=0x{:x} total_rx={} proven_body={} padding={} unverified_rx={} submit_tx={} poll_tx={} nonroot_edges={}",
            img.elf_bytes.len(),
            img.bridge_bytes.len(),
            img.pm32_boot_len,
            img.runtime_loop_entry_vaddr,
            img.total_exec_rx_bytes,
            img.proven_body_union_bytes,
            img.padding_bytes,
            img.unverified_rx_bytes,
            audit.verified_submit_tx_count(),
            audit.verified_poll_tx_count(),
            audit.bridge_to_nonroot_subsystem_edges(),
        );
        assert!(img.bridge_bytes.len() <= PVH_NOTE_OFFSET_IN_RX);
        assert_eq!(audit.bridge_to_nonroot_subsystem_edges(), 0);
        assert!(audit.boot_mmio_mapper_audited());
        assert!(audit.boot_region_unreachable_from_runtime());
        assert_eq!(audit.verified_submit_tx_count(), 1);
        assert_eq!(audit.verified_poll_tx_count(), 1);
        assert_eq!(audit.proven_body_bytes(), img.proven_body_union_bytes);
        assert_eq!(audit.unverified_rx_bytes(), img.unverified_rx_bytes);
        assert!(
            img.unverified_rx_bytes < 58_007,
            "unverified_rx_bytes ({}) MUST be strictly < 58,007 B predecessor ceiling!",
            img.unverified_rx_bytes
        );
    }

    #[test]
    fn r5_composed_root_matches_all_16_frozen_dossier_oracle_vectors() {
        use std::collections::BTreeMap;
        use crate::store_world_emit::eval_store_world_ssa_with_link_inputs;

        let dossier_json: serde_json::Value = serde_json::from_str(include_str!(
            "../../../tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json"
        ))
        .expect("parse frozen r5-composed-auth-nvme dossier");
        let vectors = dossier_json["dossier"]["oracle_vectors"]
            .as_array()
            .expect("oracle_vectors array");
        assert_eq!(vectors.len(), 16);

        let bundle = build_r5_composed_role_policy_bundle().expect("role policy bundle");
        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let mut link_table = SwLinkInputTable::new();
        let mut child_asts: BTreeMap<String, noble_ssa::nssa_store_world_ir::StoreWorldSsaProgram> =
            BTreeMap::new();

        for (src, import_id) in [
            (OS_CAP_ARENA_SSA, bundle.cap_import_id),
            (OS_GPU_COMPOSITOR_AUTH_SSA, bundle.gpu_import_id),
            (OS_NVME_BOOT_INIT_SSA, bundle.nvme_boot_init_import_id),
            (OS_NVME_QUEUE_V2_SSA, bundle.nvme_queue_v2_import_id),
        ] {
            let parsed = parse_store_world_ssa(src, &reg).expect("parse child");
            let art = compile_store_world_ssa_to_linked_elf(src, None).expect("compile child");
            let import_b3 = Blake3Hex::parse(&import_id.to_hex()).expect("hex");
            let link_in = SwLinkCalleeInput::from_untrusted_compiled(UntrustedSwLinkSpec {
                parsed_prog: &parsed,
                text_bytes: art.linked_text_bytes,
                body_subranges: vec![CodeBodySubrange {
                    start_offset: 0,
                    end_offset: art.linked_text_len as u64,
                }],
                callee_target_offsets: Vec::new(),
                import_id_hex: Some(import_b3),
            })
            .expect("link_in");
            child_asts.insert(art.raw_linked_text_blake3.clone(), parsed.clone());
            child_asts.insert(import_id.to_hex(), parsed);
            link_table.register(link_in).expect("register child");
        }

        let write_u64_mem = |mem: &mut BTreeMap<u64, u8>, addr: u64, val: u64| {
            for (i, b) in val.to_le_bytes().into_iter().enumerate() {
                mem.insert(addr + i as u64, b);
            }
        };
        let write_u16_mem = |mem: &mut BTreeMap<u64, u8>, addr: u64, val: u16| {
            for (i, b) in val.to_le_bytes().into_iter().enumerate() {
                mem.insert(addr + i as u64, b);
            }
        };
        let read_u64_mem = |mem: &BTreeMap<u64, u8>, addr: u64| -> u64 {
            let mut buf = [0u8; 8];
            for (i, slot) in buf.iter_mut().enumerate() {
                *slot = mem.get(&(addr + i as u64)).copied().unwrap_or(0);
            }
            u64::from_le_bytes(buf)
        };
        let read_u32_mem = |mem: &BTreeMap<u64, u8>, addr: u64| -> u32 {
            let mut buf = [0u8; 4];
            for (i, slot) in buf.iter_mut().enumerate() {
                *slot = mem.get(&(addr + i as u64)).copied().unwrap_or(0);
            }
            u32::from_le_bytes(buf)
        };
        let snap = |mem: &BTreeMap<u64, u8>, base: u64, len: usize| -> Vec<u8> {
            (0..len)
                .map(|i| mem.get(&(base + i as u64)).copied().unwrap_or(0))
                .collect()
        };

        let world_base: u64 = 0x10_0000;
        let io_base: u64 = 0x20_0000;
        let nvme_base: u64 = world_base + 8192;
        let meta_base: u64 = world_base + 2240;

        for vec_obj in vectors {
            let name = vec_obj["name"].as_str().expect("name");
            let inp = &vec_obj["input"];
            let exp = &vec_obj["expected"];

            let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
            let booted = inp["booted"].as_bool().unwrap();
            let event = inp["event"].as_u64().unwrap();
            let sub_op = inp["sub_op"].as_u64().unwrap();
            let cap_live = inp["cap_live"].as_bool().unwrap();
            let cap_revoked = inp["cap_revoked"].as_bool().unwrap();
            let cap_slot_valid = inp["cap_slot_valid"].as_bool().unwrap();
            let cap_epoch = inp["cap_epoch"].as_u64().unwrap();
            let req_epoch = inp["req_epoch"].as_u64().unwrap();
            let cap_scheme = inp["cap_scheme"].as_u64().unwrap();
            let cap_rights = inp["cap_rights"].as_u64().unwrap();
            let opcode = inp["opcode"].as_u64().unwrap();
            let nsid: u64 = inp["nsid"].as_str().unwrap().parse().unwrap();
            let slba: u64 = inp["slba"].as_str().unwrap().parse().unwrap();
            let nlb: u64 = inp["nlb"].as_str().unwrap().parse().unwrap();
            let prp1: u64 = inp["prp1"].as_str().unwrap().parse().unwrap();
            let max_lba: u64 = inp["max_lba"].as_str().unwrap().parse().unwrap();
            let sq_tail: u64 = inp["sq_tail"].as_str().unwrap().parse().unwrap();
            let cq_head: u64 = inp["cq_head"].as_str().unwrap().parse().unwrap();
            let cq_phase: u64 = inp["cq_phase"].as_str().unwrap().parse().unwrap();
            let submitted: u64 = inp["submitted"].as_str().unwrap().parse().unwrap();
            let completed: u64 = inp["completed"].as_str().unwrap().parse().unwrap();
            let cqe_status: u16 = inp["cqe_status"].as_str().unwrap().parse().unwrap();

            // Set booted flag in root_meta[0]
            write_u64_mem(&mut mem, meta_base, u64::from(booted));

            // Populate cap_arena slot 0 at world + 64
            let slot_idx: u64 = if cap_slot_valid { 0 } else { 99 };
            if cap_slot_valid {
                let in_use = u64::from(cap_live && !cap_revoked);
                write_u64_mem(&mut mem, world_base + 64, in_use);
                write_u64_mem(&mut mem, world_base + 72, cap_scheme);
                write_u64_mem(&mut mem, world_base + 80, cap_rights);
                write_u64_mem(&mut mem, world_base + 88, cap_epoch);
            }

            // Populate nvme_state header at world + 8192
            write_u64_mem(&mut mem, nvme_base, 16); // qsize
            write_u64_mem(&mut mem, nvme_base + 8, sq_tail);
            write_u64_mem(&mut mem, nvme_base + 16, cq_head);
            write_u64_mem(&mut mem, nvme_base + 24, cq_phase);
            write_u64_mem(&mut mem, nvme_base + 32, max_lba);
            write_u64_mem(&mut mem, nvme_base + 40, submitted);
            write_u64_mem(&mut mem, nvme_base + 48, completed);
            // Pre-root 16B CQE ingress slot at 1088 + 16*(cq_head & 15)
            let cqe_off = 1088 + 16 * (cq_head & 15);
            write_u16_mem(&mut mem, nvme_base + cqe_off + 14, cqe_status);

            let nvme_before = snap(&mem, nvme_base, 1344);

            // Populate unified 128B io mailbox
            write_u64_mem(&mut mem, io_base, slot_idx);
            write_u64_mem(&mut mem, io_base + 8, req_epoch);
            write_u64_mem(&mut mem, io_base + 24, sub_op);
            write_u64_mem(&mut mem, io_base + 32, opcode);
            write_u64_mem(&mut mem, io_base + 40, nsid);
            write_u64_mem(&mut mem, io_base + 48, slba);
            write_u64_mem(&mut mem, io_base + 56, nlb);
            write_u64_mem(&mut mem, io_base + 64, prp1);

            let rc = eval_store_world_ssa_with_link_inputs(
                OS_STEP_ROOT_NVME_AUTH_V2_SSA,
                [world_base, io_base, event, 0],
                &mut mem,
                &link_table,
                &child_asts,
            )
            .unwrap_or_else(|e| panic!("eval failed on vector `{name}`: {e}"));

            let exp_rc = exp["rc"].as_i64().unwrap();
            assert_eq!(rc as i64, exp_rc, "vector `{name}` rc mismatch");

            let exp_st = &exp["state"];
            assert_eq!(
                read_u64_mem(&mem, nvme_base + 8),
                exp_st["sq_tail"].as_str().unwrap().parse::<u64>().unwrap(),
                "vector `{name}` sq_tail mismatch"
            );
            assert_eq!(
                read_u64_mem(&mem, nvme_base + 16),
                exp_st["cq_head"].as_str().unwrap().parse::<u64>().unwrap(),
                "vector `{name}` cq_head mismatch"
            );
            assert_eq!(
                read_u64_mem(&mem, nvme_base + 24),
                exp_st["cq_phase"].as_str().unwrap().parse::<u64>().unwrap(),
                "vector `{name}` cq_phase mismatch"
            );
            assert_eq!(
                read_u64_mem(&mem, nvme_base + 40),
                exp_st["submitted"].as_str().unwrap().parse::<u64>().unwrap(),
                "vector `{name}` submitted mismatch"
            );
            assert_eq!(
                read_u64_mem(&mem, nvme_base + 48),
                exp_st["completed"].as_str().unwrap().parse::<u64>().unwrap(),
                "vector `{name}` completed mismatch"
            );

            if exp["root_nvme_write_footprint"]["kind"].as_str().unwrap() == "none" {
                assert_eq!(
                    snap(&mem, nvme_base, 1344),
                    nvme_before,
                    "vector `{name}` MUST preserve nvme_state identically from root entry!"
                );
            }
            if let Some(sqe) = exp_st["sqe"].as_object() {
                let slot: u64 = sqe["slot"].as_str().unwrap().parse().unwrap();
                let sqe_addr = nvme_base + 64 + 64 * slot;
                assert_eq!(
                    u64::from(read_u32_mem(&mem, sqe_addr)),
                    sqe["cdw0"].as_str().unwrap().parse::<u64>().unwrap(),
                    "vector `{name}` sqe.cdw0 mismatch"
                );
                assert_eq!(
                    u64::from(read_u32_mem(&mem, sqe_addr + 4)),
                    sqe["nsid"].as_str().unwrap().parse::<u64>().unwrap(),
                    "vector `{name}` sqe.nsid mismatch"
                );
                assert_eq!(
                    read_u64_mem(&mem, sqe_addr + 24),
                    sqe["prp1"].as_str().unwrap().parse::<u64>().unwrap(),
                    "vector `{name}` sqe.prp1 mismatch"
                );
                assert_eq!(
                    read_u64_mem(&mem, sqe_addr + 40),
                    sqe["slba"].as_str().unwrap().parse::<u64>().unwrap(),
                    "vector `{name}` sqe.slba mismatch"
                );
                assert_eq!(
                    u64::from(read_u32_mem(&mem, sqe_addr + 48)),
                    sqe["cdw12"].as_str().unwrap().parse::<u64>().unwrap(),
                    "vector `{name}` sqe.cdw12 mismatch"
                );
            }
        }
    }

    #[test]
    fn builds_and_audits_r5_hw_composed_pvh_elf_with_alternate_nvme_queue_candidate() {
        use crate::store_world_emit::eval_store_world_ssa_with_link_inputs;
        use crate::bridge_audit::audit_composed_nvme_bridge_for_image;
        use noble_pcc::loader_image::{LoaderImage, StaticPvh};
        use std::collections::BTreeMap;

        // Genuinely different valid alternate NVMe queue `.nssa` implementation:
        // - Distinct function name, reversed POLL-first dispatch order, nested guard checks
        //   instead of flat bitwise-AND fold, and distinct compiled machine length (!= 3,523 B).
        const ALT_NVME_QUEUE_SSA: &str = r#"
@pre writable_const 0 4096
@pre writable_const 1 128
fn os_nvme_queue_alt_fixture_exec(buf.u8 %dev, buf.u8 %mb, %cmd: i64, %grant: i64) -> i64 {
  %k0 = const 0
  %k1 = const 1
  %k2 = const 2
  %k4 = const 4
  %k6 = const 6
  %k8 = const 8
  %k15 = const 15
  %k16 = const 16
  %k24 = const 24
  %k32 = const 32
  %k40 = const 40
  %k48 = const 48
  %k56 = const 56
  %k64 = const 64
  %k96 = const 96
  %k104 = const 104
  %k112 = const 112
  %k4095 = const 4095
  %mask_cid = const 0xFFFF
  %mask_sf = const 0xFFFE
  %mask_sq = const 0x3C0
  %mask_cq = const 0xF0
  %rc_bad = const -95
  %rc_err = const -96
  %rc_full = const -97

  %sq_cdw0 = i64.add %dev, 64
  %sq_nsid = i64.add %dev, 68
  %sq_r0 = i64.add %dev, 72
  %sq_mptr = i64.add %dev, 80
  %sq_prp1 = i64.add %dev, 88
  %sq_prp2 = i64.add %dev, 96
  %sq_slba = i64.add %dev, 104
  %sq_cdw12 = i64.add %dev, 112
  %sq_cdw13 = i64.add %dev, 116
  %sq_cdw14 = i64.add %dev, 120
  %cq_cid_p = i64.add %dev, 1100
  %cq_stat_p = i64.add %dev, 1102

  let mut %out_rc = copy %rc_bad
  %qs = buf.load.u64 %dev, %k0
  %qs_valid = i64.eq %qs, %k16
  if %qs_valid {
    %is_poll = i64.eq %cmd, %k2
    if %is_poll {
      %head0 = buf.load.u64 %dev, %k16
      %phase0 = buf.load.u64 %dev, %k24
      %cidx = i64.and %head0, %k15
      %csh = i64.shl %cidx, %k4
      %coff = i64.and %csh, %mask_cq
      %got_cid = buf.load.u16 %cq_cid_p, %coff
      %got_stat = buf.load.u16 %cq_stat_p, %coff
      %pbit = i64.and %got_stat, %k1
      %pmatch = i64.eq %pbit, %phase0
      if %pmatch {
        %h1 = i64.add %head0, %k1
        %head1 = i64.and %h1, %k15
        %did_wrap = i64.eq %head1, %k0
        %phase1 = i64.xor %phase0, %did_wrap
        buf.store.u64 %dev, %k16, %head1
        buf.store.u64 %dev, %k24, %phase1
        %comp0 = buf.load.u64 %dev, %k48
        %comp1 = i64.add %comp0, %k1
        buf.store.u64 %dev, %k48, %comp1
        buf.store.u64 %mb, %k96, %got_cid
        buf.store.u64 %mb, %k104, %head1
        buf.store.u64 %mb, %k112, %phase1
        %sf_bits = i64.and %got_stat, %mask_sf
        %sf_zero = i64.eq %sf_bits, %k0
        if %sf_zero {
          %out_rc = copy %k0
        } else {
          %out_rc = copy %rc_err
        }
      } else {
        %out_rc = copy %k1
      }
    } else {
      %is_submit = i64.eq %cmd, %k1
      if %is_submit {
        %opc = buf.load.u64 %mb, %k32
        %opc_ok = i64.ule %opc, %k2
        if %opc_ok {
          %ns = buf.load.u64 %mb, %k40
          %ns_ok = i64.eq %ns, %k1
          if %ns_ok {
            %prp = buf.load.u64 %mb, %k64
            %prp_lo = i64.and %prp, %k4095
            %prp_ok = i64.eq %prp_lo, %k0
            if %prp_ok {
              %nlb = buf.load.u64 %mb, %k56
              %nlb_lo = i64.ule %k1, %nlb
              %nlb_hi = i64.ule %nlb, %k8
              %nlb_ok = i64.and %nlb_lo, %nlb_hi
              if %nlb_ok {
                %slba = buf.load.u64 %mb, %k48
                %maxl = buf.load.u64 %dev, %k32
                %slba_ok = i64.ule %slba, %maxl
                if %slba_ok {
                  %rem = i64.sub %maxl, %slba
                  %range_ok = i64.ule %nlb, %rem
                  if %range_ok {
                    %sub0 = buf.load.u64 %dev, %k40
                    %cmp0 = buf.load.u64 %dev, %k48
                    %in_fl = i64.sub %sub0, %cmp0
                    %room = i64.ult %in_fl, %k16
                    if %room {
                      %tail0 = buf.load.u64 %dev, %k8
                      %sidx = i64.and %tail0, %k15
                      %ssh = i64.shl %sidx, %k6
                      %soff = i64.and %ssh, %mask_sq
                      %cid = i64.and %sub0, %mask_cid
                      %cid_sh = i64.shl %cid, %k16
                      %cdw0 = i64.or %cid_sh, %opc
                      %cdw12 = i64.sub %nlb, %k1
                      buf.store.u32 %sq_cdw0, %soff, %cdw0
                      buf.store.u32 %sq_nsid, %soff, %ns
                      buf.store.u64 %sq_r0, %soff, %k0
                      buf.store.u64 %sq_mptr, %soff, %k0
                      buf.store.u64 %sq_prp1, %soff, %prp
                      buf.store.u64 %sq_prp2, %soff, %k0
                      buf.store.u64 %sq_slba, %soff, %slba
                      buf.store.u32 %sq_cdw12, %soff, %cdw12
                      buf.store.u32 %sq_cdw13, %soff, %k0
                      buf.store.u64 %sq_cdw14, %soff, %k0
                      %t1 = i64.add %tail0, %k1
                      %tail1 = i64.and %t1, %k15
                      buf.store.u64 %dev, %k8, %tail1
                      %sub1 = i64.add %sub0, %k1
                      buf.store.u64 %dev, %k40, %sub1
                      buf.store.u64 %mb, %k104, %cid
                      buf.store.u64 %mb, %k112, %tail1
                      %out_rc = copy %k0
                    } else {
                      %out_rc = copy %rc_full
                    }
                  } else {
                  }
                } else {
                }
              } else {
              }
            } else {
            }
          } else {
          }
        } else {
        }
      } else {
      }
    }
  } else {
  }
  ret %out_rc
}
"#;

        let reg = CalleeRegistry::with_builtin_proved_kernels();
        let prog_a = parse_store_world_ssa(OS_NVME_QUEUE_V2_SSA, &reg).expect("parse A");
        let prog_b = parse_store_world_ssa(ALT_NVME_QUEUE_SSA, &reg).expect("parse B");
        assert_ne!(
            prog_b.ssa_blake3(),
            prog_a.ssa_blake3(),
            "alternate candidate canonical_ssa_blake3 must differ from Candidate A"
        );

        let img_a = build_pure_noble_os_r5_composed_image().expect("build Image A");
        let img_b = build_pure_noble_os_r5_composed_image_with_nvme_ssa(ALT_NVME_QUEUE_SSA)
            .expect("build Image B with alternate NVMe queue candidate");

        assert_eq!(img_b.callees.len(), 4);
        let child3_b = &img_b.callees[3];
        assert_eq!(child3_b.target_offset_in_linked, R5C_CHILD3_NVME_QUEUE_OFFSET);
        assert_eq!(child3_b.vaddr, R5C_CHILD3_NVME_QUEUE_VADDR);
        assert_ne!(
            child3_b.byte_len, 3_523,
            "alternate candidate compiled length must differ from Candidate A (3523 B)"
        );
        assert!(child3_b.byte_len <= R5C_CHILD3_MAX_CODE_BYTES);
        assert!(img_b.static_stack_bound_bytes <= R5C_ROOT_MAX_STACK_BYTES);
        assert_ne!(
            img_b.elf_blake3, img_a.elf_blake3,
            "alternate candidate image_blake3 must differ from Candidate A"
        );

        // Verify exact `0xCC` padding across ALL 4 inter-function gaps AND ALL trailing bytes
        // `[10368 + cand_len .. 16384)`, plus deterministic reverse-scan extraction ending in `0xC3`.
        let kern_file_off = RX_LOAD_FILE_OFFSET as usize + KERNEL_TEXT_OFFSET_IN_RX;
        let kern_window = &img_b.elf_bytes[kern_file_off..kern_file_off + R5C_KERNEL_RX_WINDOW_BYTES];
        for (gap_start, gap_end) in R5C_INTER_FUNCTION_GAPS {
            assert!(
                kern_window[gap_start..gap_end].iter().all(|&b| b == 0xCC),
                "gap [{gap_start}..{gap_end}) must be 0xCC"
            );
        }
        let cand_end = R5C_CHILD3_NVME_QUEUE_OFFSET + child3_b.byte_len;
        let cand_bytes = &kern_window[R5C_CHILD3_NVME_QUEUE_OFFSET..cand_end];
        assert_eq!(cand_bytes.last(), Some(&0xC3));
        assert!(
            kern_window[cand_end..R5C_KERNEL_RX_WINDOW_BYTES]
                .iter()
                .all(|&b| b == 0xCC),
            "all trailing bytes after Child 3 up to 16384 must be 0xCC"
        );
        // Zero-hint reverse scan from 16384 recovers exact cand_len!
        let mut scan_end = R5C_KERNEL_RX_WINDOW_BYTES;
        while scan_end > R5C_CHILD3_NVME_QUEUE_OFFSET && kern_window[scan_end - 1] == 0xCC {
            scan_end -= 1;
        }
        assert_eq!(scan_end - R5C_CHILD3_NVME_QUEUE_OFFSET, child3_b.byte_len);

        // Verify LoaderImage<StaticPvh> + bound `audit_composed_nvme_bridge_for_image`.
        let loader_img = LoaderImage::<StaticPvh>::from_bytes(img_b.elf_bytes.clone(), 1)
            .expect("alternate PVH ELF must pass LoaderImage<StaticPvh>::from_bytes");
        let spec_b = img_b.bridge_audit_spec();
        let receipt_b = audit_composed_nvme_bridge_for_image(&loader_img, &spec_b)
            .expect("alternate PVH ELF must pass audit_composed_nvme_bridge_for_image");
        assert_eq!(receipt_b.bridge_to_nonroot_subsystem_edges(), 0);
        assert_eq!(receipt_b.verified_submit_tx_count(), 1);
        assert_eq!(receipt_b.verified_poll_tx_count(), 1);
        assert_eq!(receipt_b.unverified_rx_bytes(), img_b.unverified_rx_bytes);

        // Cross-check the reconstructed composed root with alternate Child 3 against all 16
        // frozen dossier oracle vectors!
        let prep_b = prepare_r5_composed_inputs_with_nvme_ssa(ALT_NVME_QUEUE_SSA)
            .expect("prepare composed inputs for alternate candidate");
        let mut child_asts: BTreeMap<String, noble_ssa::nssa_store_world_ir::StoreWorldSsaProgram> =
            BTreeMap::new();
        for (src, import_id) in [
            (OS_CAP_ARENA_SSA, prep_b.role_bundle.cap_import_id),
            (OS_GPU_COMPOSITOR_AUTH_SSA, prep_b.role_bundle.gpu_import_id),
            (OS_NVME_BOOT_INIT_SSA, prep_b.role_bundle.nvme_boot_init_import_id),
            (ALT_NVME_QUEUE_SSA, prep_b.role_bundle.nvme_queue_v2_import_id),
        ] {
            let parsed = parse_store_world_ssa(src, &reg).expect("parse child");
            let art = compile_store_world_ssa_to_linked_elf(src, None).expect("compile child");
            child_asts.insert(art.raw_linked_text_blake3.clone(), parsed.clone());
            child_asts.insert(import_id.to_hex(), parsed);
        }

        let dossier_json: serde_json::Value = serde_json::from_str(include_str!(
            "../../../tools/noble-spec-dossier/dossiers/r5-composed-auth-nvme.v1.json"
        ))
        .expect("parse frozen dossier");
        let vectors = dossier_json["dossier"]["oracle_vectors"]
            .as_array()
            .expect("oracle_vectors");
        assert_eq!(vectors.len(), 16);

        let write_u64_mem = |mem: &mut BTreeMap<u64, u8>, addr: u64, val: u64| {
            for (i, b) in val.to_le_bytes().into_iter().enumerate() {
                mem.insert(addr + i as u64, b);
            }
        };
        let write_u16_mem = |mem: &mut BTreeMap<u64, u8>, addr: u64, val: u16| {
            for (i, b) in val.to_le_bytes().into_iter().enumerate() {
                mem.insert(addr + i as u64, b);
            }
        };
        let world_base: u64 = 0x10_0000;
        let io_base: u64 = 0x20_0000;
        let nvme_base: u64 = world_base + 8192;
        let meta_base: u64 = world_base + 2240;

        for vec_obj in vectors {
            let name = vec_obj["name"].as_str().expect("name");
            let inp = &vec_obj["input"];
            let exp = &vec_obj["expected"];
            let mut mem: BTreeMap<u64, u8> = BTreeMap::new();
            write_u64_mem(&mut mem, meta_base, u64::from(inp["booted"].as_bool().unwrap()));
            let cap_slot_valid = inp["cap_slot_valid"].as_bool().unwrap();
            let slot_idx: u64 = if cap_slot_valid { 0 } else { 99 };
            if cap_slot_valid {
                let in_use = u64::from(
                    inp["cap_live"].as_bool().unwrap() && !inp["cap_revoked"].as_bool().unwrap(),
                );
                write_u64_mem(&mut mem, world_base + 64, in_use);
                write_u64_mem(&mut mem, world_base + 72, inp["cap_scheme"].as_u64().unwrap());
                write_u64_mem(&mut mem, world_base + 80, inp["cap_rights"].as_u64().unwrap());
                write_u64_mem(&mut mem, world_base + 88, inp["cap_epoch"].as_u64().unwrap());
            }
            let cq_head: u64 = inp["cq_head"].as_str().unwrap().parse().unwrap();
            write_u64_mem(&mut mem, nvme_base, 16);
            write_u64_mem(&mut mem, nvme_base + 8, inp["sq_tail"].as_str().unwrap().parse().unwrap());
            write_u64_mem(&mut mem, nvme_base + 16, cq_head);
            write_u64_mem(&mut mem, nvme_base + 24, inp["cq_phase"].as_str().unwrap().parse().unwrap());
            write_u64_mem(&mut mem, nvme_base + 32, inp["max_lba"].as_str().unwrap().parse().unwrap());
            write_u64_mem(&mut mem, nvme_base + 40, inp["submitted"].as_str().unwrap().parse().unwrap());
            write_u64_mem(&mut mem, nvme_base + 48, inp["completed"].as_str().unwrap().parse().unwrap());
            let cqe_off = 1088 + 16 * (cq_head & 15);
            write_u16_mem(
                &mut mem,
                nvme_base + cqe_off + 14,
                inp["cqe_status"].as_str().unwrap().parse().unwrap(),
            );
            write_u64_mem(&mut mem, io_base, slot_idx);
            write_u64_mem(&mut mem, io_base + 8, inp["req_epoch"].as_u64().unwrap());
            write_u64_mem(&mut mem, io_base + 24, inp["sub_op"].as_u64().unwrap());
            write_u64_mem(&mut mem, io_base + 32, inp["opcode"].as_u64().unwrap());
            write_u64_mem(&mut mem, io_base + 40, inp["nsid"].as_str().unwrap().parse().unwrap());
            write_u64_mem(&mut mem, io_base + 48, inp["slba"].as_str().unwrap().parse().unwrap());
            write_u64_mem(&mut mem, io_base + 56, inp["nlb"].as_str().unwrap().parse().unwrap());
            write_u64_mem(&mut mem, io_base + 64, inp["prp1"].as_str().unwrap().parse().unwrap());

            let rc = eval_store_world_ssa_with_link_inputs(
                &prep_b.root_ssa,
                [world_base, io_base, inp["event"].as_u64().unwrap(), 0],
                &mut mem,
                &prep_b.link_table,
                &child_asts,
            )
            .unwrap_or_else(|e| panic!("alternate candidate eval failed on `{name}`: {e}"));
            assert_eq!(
                rc as i64,
                exp["rc"].as_i64().unwrap(),
                "alternate candidate vector `{name}` rc mismatch"
            );
        }

        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        {
            let sil = crate::store_world_regalloc::run_r5_composed_nvme_guarded_silicon_parity(
                ALT_NVME_QUEUE_SSA,
                1_000,
            )
            .expect("alternate candidate MUST pass parameterized PROT_NONE Zen 5 silicon parity");
            assert_eq!(sil.mismatches, 0);
            assert_eq!(sil.clobbers, 0);
            assert_eq!(sil.total_calls, 1_000);
        }
    }
}
