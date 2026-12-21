#![forbid(unsafe_code)]
//! Embedded Pure Noble SSA OS kernel sources, 4 KiB W^X memory maps, and kernel builders.

use noble_ssa::nssa_call_ir::{CallError, CalleeRegistry};
use noble_ssa::nssa_store_world_ir::{
    parse_store_world_ssa, CodeBodySubrange, SwLinkCalleeInput, SwLinkInputTable,
    UntrustedSwLinkSpec,
};

use crate::store_world_emit::{
    compile_store_world_ssa_to_linked_elf, compile_store_world_ssa_with_link_inputs,
};

use super::PureNobleOsCalleeSummary;

// ============================================================================
// Embedded Pure Noble SSA OS Kernel Sources (0 lines of C11!)
// ============================================================================

pub(super) const OS_CAP_ARENA_SSA: &str = include_str!("../../../../kernels/os/os_cap_arena.nssa");
pub(super) const OS_SHELL_PARSE_SSA: &str = include_str!("../../../../kernels/os/os_shell_parse.nssa");
pub(super) const OS_LINEAR_RING_SSA: &str = include_str!("../../../../kernels/os/os_linear_ring.nssa");
pub(super) const OS_CAFS_ENGINE_SSA: &str = include_str!("../../../../kernels/os/os_cafs_engine.nssa");
pub(super) const OS_KV_ENGINE_SSA: &str = include_str!("../../../../kernels/os/os_kv_engine.nssa");
pub(super) const OS_MESH_PROTO_SSA: &str = include_str!("../../../../kernels/os/os_mesh_proto.nssa");
pub(super) const OS_SIP_EXEC_SSA: &str = include_str!("../../../../kernels/os/os_sip_exec.nssa");
pub(super) const OS_PURE_KERNEL_SSA: &str = include_str!("../../../../kernels/os/os_pure_kernel.nssa");
pub(super) const OS_NET_FRAME_SSA: &str = include_str!("../../../../kernels/os/os_net_frame.nssa");
pub(super) const OS_VIRTIO_BLK_RING_SSA: &str = include_str!("../../../../kernels/os/os_virtio_blk_ring.nssa");
pub(super) const OS_BLAKE3_AUTH_SSA: &str = include_str!("../../../../kernels/os/os_blake3_auth.nssa");
pub(super) const OS_SMP_SCHED_SSA: &str = include_str!("../../../../kernels/os/os_smp_sched.nssa");
pub(super) const OS_AEAD_CHACHA_SSA: &str = include_str!("../../../../kernels/os/os_aead_chacha.nssa");
pub(super) const OS_MERKLE_CAFS_SSA: &str = include_str!("../../../../kernels/os/os_merkle_cafs.nssa");
pub(super) const OS_GOSSIP_PEER_SSA: &str = include_str!("../../../../kernels/os/os_gossip_peer.nssa");
pub(super) const OS_NVME_QUEUE_SSA: &str = include_str!("../../../../kernels/os/os_nvme_queue.nssa");
pub(super) const OS_GPU_COMPOSITOR_SSA: &str = include_str!("../../../../kernels/os/os_gpu_compositor.nssa");
pub(super) const OS_GPU_COMPOSITOR_AUTH_SSA: &str =
    include_str!("../../../../kernels/os/os_gpu_compositor_auth.nssa");
pub(super) const OS_STEP_ROOT_COMPOSED_SSA: &str =
    include_str!("../../../../kernels/os/os_step_root_composed.nssa");
pub(super) const OS_NVME_BOOT_INIT_SSA: &str =
    include_str!("../../../../kernels/os/os_nvme_boot_init.nssa");
pub(super) const OS_NVME_QUEUE_V2_SSA: &str =
    include_str!("../../../../kernels/os/os_nvme_queue_v2.nssa");
pub(super) const OS_STEP_ROOT_NVME_AUTH_V2_SSA: &str =
    include_str!("../../../../kernels/os/os_step_root_nvme_auth_v2.nssa");

/// Canonical deterministic StoreWorld `.nssa` compiled from
/// `tools/noble-core/examples/os_cap_policy.ncore` via `tools/noble-core/noble-core-storeworld.mjs`
/// (Lean 4.35 + `nanoda_bin` 8 MiB + `leanchecker-paranoid --fresh` verified, `3,833 B`).
pub(super) const OS_CAP_POLICY_SSA: &str = r#"// Generated deterministically by tools/noble-core/noble-core-storeworld.mjs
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

pub(super) const PURE_OS_CALLEE_SOURCES: [(&str, &str); 7] = [
    ("os_cap_arena", OS_CAP_ARENA_SSA),
    ("os_shell_parse", OS_SHELL_PARSE_SSA),
    ("os_linear_ring", OS_LINEAR_RING_SSA),
    ("os_cafs_engine", OS_CAFS_ENGINE_SSA),
    ("os_kv_engine", OS_KV_ENGINE_SSA),
    ("os_mesh_proto", OS_MESH_PROTO_SSA),
    ("os_sip_exec", OS_SIP_EXEC_SSA),
];

/// Exact byte length of the Lean-proved Pure Noble OS linked kernel (`os_pure_kernel_step` + 7 callees).
pub const EXPECTED_PURE_OS_KERNEL_LEN: usize = 41_571;

/// Exact BLAKE3 digest of the Pure Noble OS linked `.text` bytes (`NOS-3 Part A`, post-`9beca26d`).
pub const EXPECTED_PURE_OS_RAW_LINKED_TEXT_BLAKE3: &str =
    "189fed32ef6d3ced90c407e4191246b311750a17e77edf818dd846d6c2b35f66";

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

/// Exact byte length and BLAKE3 digest of `os_blake3_auth_exec` (`NOS-5`, single 4 KiB RX page post-`9beca26d`).
pub const EXPECTED_OS_BLAKE3_AUTH_LEN: usize = 4_064;
pub const EXPECTED_OS_BLAKE3_AUTH_RAW_TEXT_BLAKE3: &str =
    "7a38f104f6482ac0cb8cb80b6ecd4abbe20f5da655963b4961989bafe00e44f4";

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

/// Exact byte length and BLAKE3 digest of `os_merkle_cafs_exec` (`NOS-9` / `NOS-10`, post-`9beca26d`/`5e517441`).
pub const EXPECTED_OS_MERKLE_CAFS_LEN: usize = 5_047;
pub const EXPECTED_OS_MERKLE_CAFS_RAW_TEXT_BLAKE3: &str =
    "6c35e27f8d0da28b74aa55ef59cc3e189b4412322e052b4227d06a83496b11e0";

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
pub(super) const ST_MMIO_PT_NEXT: i8 = 0x00;
pub(super) const ST_BLK_NOTIFY: i8 = 0x08;
pub(super) const ST_NET_RX_NOTIFY: i8 = 0x10;
pub(super) const ST_NET_TX_NOTIFY: i8 = 0x18;
pub(super) const ST_NET_RX_LAST_USED: i8 = 0x20;
pub(super) const ST_NET_MAC: i8 = 0x28;
pub(super) const ST_NET_OUR_IP: i8 = 0x30;
pub(super) const ST_NET_PEER_IP: i8 = 0x38;
pub(super) const ST_NET_SEQ: i8 = 0x40;
pub(super) const ST_NET_REPLY_READY: i8 = 0x48;
pub(super) const ST_NET_REPLY_OP: i8 = 0x50;
pub(super) const ST_NET_REPLY_LEN: i8 = 0x58;
pub(super) const ST_PCI_COMMON: i8 = 0x60;
pub(super) const ST_PCI_NOTIFY: i8 = 0x68;
pub(super) const ST_PCI_DEVICE: i8 = 0x70;
pub(super) const ST_PCI_NOTIFY_MUL: i8 = 0x78;
pub(super) const ST_BLK_REQ_HDR_OFF: i32 = 0x80; // 16 B (+0x10 = status byte, +0x20 = 64 B io)
pub(super) const ST_BLK_IO_OFF: i32 = 0xA0; // 64 B
// Compact disp8 TX control fields packed into unused bytes [0x49..0x50) right after 1-byte ST_NET_REPLY_READY (0x48)
pub(super) const ST_TX_AUTH_MODE: i8 = 0x49; // u8: 0=unsigned, 1=signed, 2=signed+1bit-forged
pub(super) const ST_TX_CAP_MASK: i8 = 0x4a; // u8: cap_mask (<= 0x1F)
pub(super) const ST_TX_SCHEME_ID: i8 = 0x4b; // u8: scheme_id in NMSH reserved [10..12)
pub(super) const ST_TX_SEQ_OVERRIDE: i8 = 0x4c; // u32: 0=auto-inc ST_NET_SEQ, nonzero=explicit seq
pub(super) const ST_NET_REPLY_BUF_OFF: i32 = 0x200; // 512 B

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
pub(super) const NOS7_MESH_SHARED_KEY: [u64; 4] = [
    0x4e4f_424c_455f_4b30,
    0x4e4f_424c_455f_4b31,
    0x4e4f_424c_455f_4b32,
    0x4e4f_424c_455f_4b33,
];

/// Byte length of the `os_pure_kernel_step` RX prefix self-hashed at boot via `os_blake3_auth_exec(op=3)`.
pub const NOS7_BOOT_RX_HASH_LEN: usize = 960;

// Fixed offsets inside `NOS7_CONFIG_VADDR` (Page 23, `0x0021_7000`, strictly `RW+NX`)
pub(super) const NOS7_CFG_BOOT_DIGEST_OFF: usize = 0x000; // 32 B
pub(super) const NOS7_CFG_MESH_KEY_OFF: usize = 0x020; // 32 B
pub(super) const NOS7_CFG_CAPSULE_OFF: usize = 0x040; // 80 B: [32 B digest | sel=1 | arg=6 | len=16 | 0 | 16 B code]
pub(super) const NOS7_CFG_POLICY_RULES_OFF: usize = 0x090; // 3 * 40 B = 120 B
pub(super) const NOS7_CFG_SMP_OPS_OFF: usize = 0x110; // 8 * 72 B = 576 B
pub(super) const NOS7_CFG_STRINGS_OFF: usize = 0x360;

/// Internal hardware-bridge address layout shared cleanly between NOS-4 and NOS-7 emitters.
#[derive(Clone, Copy)]
pub(super) struct HwLayout {
    pub(super) pml4: u64,
    pub(super) io_buf: u64,
    pub(super) cafs: u64,
    pub(super) mmio_pt_pool: u64,
    pub(super) blk_vq_state: u64,
    pub(super) blk_desc: u64,
    pub(super) blk_avail: u64,
    pub(super) blk_used: u64,
    pub(super) blk_bounce: u64,
    pub(super) net_rx_desc: u64,
    pub(super) net_rx_avail: u64,
    pub(super) net_rx_bufs: u64,
    pub(super) net_tx_desc: u64,
}

pub(super) const NOS4_HW_LAYOUT: HwLayout = HwLayout {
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

pub(super) const NOS7_HW_LAYOUT: HwLayout = HwLayout {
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

/// NOS-10 `PT_LOAD[0]` (`PF_R | PF_X`): 22 pages = 90,112 B (`0x0020_0000..0x0021_6000`).
/// - Page 0 (`0x0020_0000`): Pure-Rust NOS-10 trampoline (`<= 3,840 B`) + XEN PVH note at `+0x0F00`
/// - Pages 1..18 (`0x0020_1000..0x0021_2000`): All 13 NOS-7 kernels
/// - Page 18 (`0x0021_2000..0x0021_3000`): `os_aead_chacha_exec` (`4,027 B`)
/// - Pages 19..21 (`0x0021_3000..0x0021_5000`): `os_merkle_cafs_exec` (`5,047 B`, 2 × 4 KiB W^X pages post-`9beca26d`/`5e517441`)
/// - Page 21 (`0x0021_5000..0x0021_6000`): `os_gossip_peer_exec` (`4,096 B`)
pub const NOS10_RX_LOAD_PAGES: usize = 22;
pub const NOS10_RX_LOAD_SIZE: usize = NOS10_RX_LOAD_PAGES * PAGE_SIZE; // 90,112 B
pub const NOS10_AEAD_CHACHA_VADDR: u64 = 0x0021_2000;
pub const NOS10_AEAD_CHACHA_OFFSET_IN_RX: usize = 18 * PAGE_SIZE;
pub const NOS10_MERKLE_CAFS_VADDR: u64 = 0x0021_3000;
pub const NOS10_MERKLE_CAFS_OFFSET_IN_RX: usize = 19 * PAGE_SIZE;
pub const NOS10_GOSSIP_PEER_VADDR: u64 = 0x0021_5000;
pub const NOS10_GOSSIP_PEER_OFFSET_IN_RX: usize = 21 * PAGE_SIZE;

/// NOS-10 `PT_LOAD[1]` (`PF_R | PF_W`, strictly `NX`):
/// `0x0021_6000..0x0022_B000` (21 pages = 86,016 B memsz; 6 file-backed pages = 24,576 B filesz).
pub const NOS10_RW_LOAD_VADDR: u64 = 0x0021_6000;
pub const NOS10_RW_LOAD_FILE_OFFSET: u64 = RX_LOAD_FILE_OFFSET + NOS10_RX_LOAD_SIZE as u64; // 0x0001_7000
pub const NOS10_RW_LOAD_FILE_PAGES: usize = 6; // PML4, PDPT, PD, PT, GDT+IDT, NOS10_CONFIG
pub const NOS10_RW_LOAD_FILESZ: usize = NOS10_RW_LOAD_FILE_PAGES * PAGE_SIZE; // 24,576 B
pub const NOS10_RW_LOAD_MEM_PAGES: usize = 21; // pages 22..43 (0x0021_6000..0x0022_B000)
pub const NOS10_RW_LOAD_MEMSZ: usize = NOS10_RW_LOAD_MEM_PAGES * PAGE_SIZE; // 86,016 B
pub const NOS10_ELF_TOTAL_BYTES: usize =
    RX_LOAD_FILE_OFFSET as usize + NOS10_RX_LOAD_SIZE + NOS10_RW_LOAD_FILESZ; // 118,784 B

pub const NOS10_PML4_VADDR: u64 = 0x0021_6000;
pub const NOS10_PDPT_VADDR: u64 = 0x0021_7000;
pub const NOS10_PD_VADDR: u64 = 0x0021_8000;
pub const NOS10_PT_VADDR: u64 = 0x0021_9000;
pub const NOS10_GDT_VADDR: u64 = 0x0021_A000;
pub const NOS10_GDTR_VADDR: u64 = 0x0021_A018;
pub const NOS10_IDTR_VADDR: u64 = 0x0021_A028;
pub const NOS10_IDT_VADDR: u64 = 0x0021_A100;
pub const NOS10_CONFIG_VADDR: u64 = 0x0021_B000;

// NOS-10 BSS zeroed at boot (0x0021_C000..0x0022_6000 = 10 pages = 40,960 B = 5,120 qwords)
pub const NOS10_OS_WORLD_VADDR: u64 = 0x0021_C000; // 16 KiB (pages 28..31)
pub const NOS10_IO_BUF_VADDR: u64 = 0x0022_0000; // 4 KiB COM1/kernel I/O mailbox (page 32)
pub const NOS10_AUTH_CTX_VADDR: u64 = 0x0022_1000; // 2048 B `%ctx` for os_blake3_auth_exec
pub const NOS10_AUTH_PKT_VADDR: u64 = 0x0022_1800; // 1024 B `%pkt` for os_blake3_auth_exec
pub const NOS10_SMP_IO_VADDR: u64 = 0x0022_1C00; // 64 B `%io` for os_smp_sched_exec
pub const NOS10_POLICY_IO_VADDR: u64 = 0x0022_1C40; // 64 B `%io` for os_cap_policy_exec
pub const NOS10_MERKLE_IO_VADDR: u64 = 0x0022_1C80; // 64 B `%io` for os_merkle_cafs_exec
pub const NOS10_GOSSIP_IO_VADDR: u64 = 0x0022_1CC0; // 64 B `%io` for os_gossip_peer_exec
pub const NOS10_POLICY_TABLE_VADDR: u64 = 0x0022_2000; // 1024 B `%table` for os_cap_policy_exec
pub const NOS10_GOSSIP_TBL_VADDR: u64 = 0x0022_2800; // 2048 B `%tbl` for os_gossip_peer_exec
pub const NOS10_SMP_SCHED_STATE_VADDR: u64 = 0x0022_3000; // 4096 B `%sched` for os_smp_sched_exec
pub const NOS10_AEAD_CTX_VADDR: u64 = 0x0022_4000; // 2048 B `%ctx` for os_aead_chacha_exec
pub const NOS10_AEAD_PKT_VADDR: u64 = 0x0022_4800; // 1024 B `%pkt` for os_aead_chacha_exec
pub const NOS10_AEAD_SAVED_CT_VADDR: u64 = 0x0022_4C00; // 128 B saved ciphertext copy for replay/decrypt
pub const NOS10_MERKLE_FS_VADDR: u64 = 0x0022_5000; // 4096 B `%fs` for os_merkle_cafs_exec
pub const NOS10_STACK_GUARD_PAGE_IDX: usize = 38; // 0x0022_6000 UNMAPPED P=0
pub const NOS10_STACK_GUARD_VADDR: u64 = 0x0022_6000;
pub const NOS10_STACK_TOP_VADDR: u64 = 0x0022_B000; // 16 KiB stack: 0x0022_7000..0x0022_B000

pub(super) const NOS10_CFG_GOSSIP_PEERS_OFF: usize = 0x350; // 3 * 48 B = 144 B (0x350..0x3E0)
pub(super) const NOS10_CFG_AEAD_PT_OFF: usize = 0x3E0; // 32 B plaintext (0x3E0..0x400)
pub(super) const NOS10_CFG_STRINGS_OFF: usize = 0x400; // NUL-terminated static strings

pub(super) const NOS10_HW_LAYOUT: HwLayout = HwLayout {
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

pub(super) const NOS4_VIRTIO_QSZ: u16 = 16;
pub(super) const NOS4_MESH_UDP_PORT: u16 = 4242;
pub(super) const NOS4_CAFS_MAGIC: u64 = 0x5346_4143_4C42_4F4E; // "NOBLCAFS" LE
pub(super) const NOS4_NMSH_MAGIC: u32 = 0x4853_4D4E; // "NMSH" LE
pub(super) const PTE_PWT_PCD: u64 = (1 << 3) | (1 << 4);

// ELF64 constants
pub(super) const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];
pub(super) const ELFCLASS64: u8 = 2;
pub(super) const ELFDATA2LSB: u8 = 1;
pub(super) const EV_CURRENT: u8 = 1;
pub(super) const ET_EXEC: u16 = 2;
pub(super) const EM_X86_64: u16 = 62;
pub(super) const PT_LOAD: u32 = 1;
pub(super) const PT_NOTE: u32 = 4;
pub(super) const PF_X: u32 = 1;
pub(super) const PF_W: u32 = 2;
pub(super) const PF_R: u32 = 4;
pub(super) const XEN_ELFNOTE_PHYS32_ENTRY: u32 = 18;
pub(super) const XEN_NOTE_OWNER: &[u8; 4] = b"Xen\0";

// x86-64 Page Table Flags
pub(super) const PTE_PRESENT: u64 = 1 << 0;
pub(super) const PTE_WRITABLE: u64 = 1 << 1;
pub(super) const PTE_PS_2M: u64 = 1 << 7;
pub(super) const PTE_NX: u64 = 1 << 63;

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
pub(super) const R5_ST_NVME_BAR0: i8 = 0x08;
pub(super) const R5_ST_NVME_DB_STRIDE: i8 = 0x10;
pub(super) const R5_ST_NVME_CUR_GEN: i8 = 0x18;
pub(super) const R5_ST_GPU_FB_BAR0: i8 = 0x20;
pub(super) const R5_ST_IRQ0_TICKS: i8 = 0x28;
pub(super) const R5_ST_NVME_READY: i8 = 0x30;
pub(super) const R5_ST_GPU_READY: i8 = 0x38;

// Crash-safe A/B NVMe record constants
pub(super) const R5_NVME_REC_MAGIC: u64 = 0x4E4F_424C_4535_5235; // "NOBLE5R5"
pub(super) const R5_NVME_REC_SEAL: u64 = 0x5A5A_A5A5_1234_5678;
pub(super) const R5_NVME_PAYLOAD_BASE: u64 = 0x1337_0000;

// Fixed offsets inside `R5_CONFIG_VADDR`
pub(super) const R5_CFG_BOOT_DIGEST_OFF: usize = 0x000; // 32 B
pub(super) const R5_CFG_MESH_KEY_OFF: usize = 0x020; // 32 B
pub(super) const R5_CFG_SURFACES_OFF: usize = 0x040; // 4 * 64 B = 256 B (0x040..0x140)
pub(super) const R5_CFG_STRINGS_OFF: usize = 0x160;

pub(super) const R5_HW_LAYOUT: HwLayout = HwLayout {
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
// 1. Pure Noble SSA Compilation of All 8 Verified OS Kernels
// ============================================================================

pub(super) fn compile_pure_os_kernel_bytes(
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
pub(super) fn compile_nos4_extra_kernels() -> Result<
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
pub(super) fn compile_checked_extra_kernel(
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
pub(super) struct Nos7ExtraKernels {
    pub(super) blake3_auth: Vec<u8>,
    pub(super) blake3_auth_summary: PureNobleOsCalleeSummary,
    pub(super) cap_policy: Vec<u8>,
    pub(super) cap_policy_summary: PureNobleOsCalleeSummary,
    pub(super) smp_sched: Vec<u8>,
    pub(super) smp_sched_summary: PureNobleOsCalleeSummary,
}

/// Compile and fail-closed BLAKE3-check all 3 additional Lean-proved NOS-7 Pure Noble SSA kernels
/// (`4,060 + 3,833 + 6,651 = 14,544 B`, bringing total verified code to `62,988 B` across 13 kernels).
pub(super) fn compile_nos7_extra_kernels() -> Result<Nos7ExtraKernels, CallError> {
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
pub(super) struct Nos10ExtraKernels {
    pub(super) aead_chacha: Vec<u8>,
    pub(super) aead_chacha_summary: PureNobleOsCalleeSummary,
    pub(super) merkle_cafs: Vec<u8>,
    pub(super) merkle_cafs_summary: PureNobleOsCalleeSummary,
    pub(super) gossip_peer: Vec<u8>,
    pub(super) gossip_peer_summary: PureNobleOsCalleeSummary,
}

/// Compile and fail-closed BLAKE3-check all 3 additional Lean-proved NOS-10 Pure Noble SSA kernels
/// (`4,027 + 4,094 + 4,096 = 12,217 B`, bringing total verified code to `75,205 B` across 16 kernels).
pub(super) fn compile_nos10_extra_kernels() -> Result<Nos10ExtraKernels, CallError> {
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
pub(super) struct R5HwExtraKernels {
    pub(super) blake3_auth: Vec<u8>,
    pub(super) blake3_auth_summary: PureNobleOsCalleeSummary,
    pub(super) nvme_queue: Vec<u8>,
    pub(super) nvme_queue_summary: PureNobleOsCalleeSummary,
    pub(super) gpu_compositor: Vec<u8>,
    pub(super) gpu_compositor_summary: PureNobleOsCalleeSummary,
}

/// Compile and fail-closed BLAKE3-check all 3 additional Lean-proved R5-HW Pure Noble SSA kernels
/// (`4,060 + 3,288 + 4,043 = 11,391 B`, bringing total verified code to `52,610 B` across 11 kernels).
pub(super) fn compile_r5_hw_extra_kernels() -> Result<R5HwExtraKernels, CallError> {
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

