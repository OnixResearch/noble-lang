# Noble ChaosControl Deterministic Simulation Testing (`noble-chaoscontrol-dst`)

Standalone deterministic simulation testing (DST) guest workload (`noble-dst-guest`) and campaign controller (`noble-dst-ctl`) exercising Noble's Verus-verified `#![no_std]` kernel primitives and crash-safe VirtIO-Blk storage state machines inside [ChaosControl](https://github.com/brittonr/chaoscontrol) deterministic KVM.

**Trust boundary:** Strictly outside Noble's Trusted Computing Base (`#![forbid(unsafe_code)]`, zero `#[allow(...)]`, zero `Deserialize` on proof/receipt witness types). Never fabricates Lean PCC `ReleaseReceipt`s.

## Targets Exercised Inside Deterministic KVM

### Target A — Verus-Verified `#![no_std]` `noble-pcc-core`
1. **`ca_fs` (Dual-Bank Ping-Pong Content-Addressed BLAKE3 Filesystem on VirtIO-Blk `/dev/vda`):**
   - Blocks 0..1 (Bank A) and Blocks 2..3 (Bank B) store domain-separated BLAKE3-authenticated superblocks + 64-entry directory tables validated on every commit and cold recovery by Verus-verified `validate_superblock`, `validate_cafs_extents`, and `plan_append_extent`.
   - Immutable append-only data blocks live strictly at `block >= CAFS_DATA_START_BLOCK (8)` and are flushed with `sync_all()` **before** ping-pong committing the inactive metadata bank.
2. **`cap_arena`:** Randomized attenuated capability delegation (`delegate_cap_handle`, `attenuate_rights`), SIP arena ownership transfers (`transfer_arena_ownership`), pairwise W^X disjointness (`validate_arena_table_disjoint`), scheme registry uniqueness (`validate_scheme_registry`), and fail-closed rejection of forged/stale-generation handles and W^X violations.
3. **`linear_ring`:** Zero-copy producer/consumer transfers initialized at `u32::MAX - 8` to exercise wrapping index arithmetic, checking `validate_ring_ownership`, producer+consumer slot conservation, and FIFO shadow-oracle parity.
4. **`elf64_loader`:** Valid Static-PVH `PT_LOAD` physical placement acceptance plus fail-closed rejection of overlapping extents, `p_paddr != p_vaddr` mismatches, and truncated ELF64 headers.

### Target B — Receipt-Gated Atomic Slot Table (VirtIO-Blk Blocks 4 & 5)
- Dual-bank ping-pong slot table (8 ABI slots) backed by content-addressed CAFS artifacts on `/dev/vda`.
- Enforces fail-closed BLAKE3 cryptographic receipt verification (`noble-dst-receipt/v1`), strict lexicographic rank improvement `(proven_step_bound, proven_stack_bytes)` (zero downgrade, zero equal-rank thrash), artifact-before-slot persistence, and torn-inactive-bank sibling fallback recovery.

## Planted-Bug Negative Controls (`noble_dst_bug=<variant>`)
- `none` — Clean crash-safe protocol (must pass with `0` safety failures and `100%` cataloged assertion coverage).
- `skip_receipt_check` — Skips receipt MAC verification on submission (caught by ChaosControl safety assertion + deterministically reproduced via `chaoscontrol-explore reproduce`).
- `allow_downgrade` — Admits a worse-rank candidate (caught by rank-monotonicity safety assertion).
- `unsafe_inplace_commit` — Commits CAFS superblock in-place without persisting data blocks first (caught by content-hash verification assertion).

## Running via Typed Lattice Nickel DAG (`workflows/noble-chaoscontrol-dst.ncl`)

```bash
nickel typecheck workflows/noble-chaoscontrol-dst.ncl
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" --init
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" import workflows/noble-chaoscontrol-dst.ncl
lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" authority inspect noble-chaoscontrol-dst
NOBLE_DST_KERNEL="$VMLINUX" NOBLE_DST_EXPLORE_BIN="$EXPLORE_BIN" \
  lattice --config "$LDIR/config.ncl" --data-dir "$LDIR/data" run noble-chaoscontrol-dst \
  --allow-local-effects --output json
```

## Future Upstream Enhancement
- Direct Noble Static-PVH unikernel ELF boot (`XEN_ELFNOTE_PHYS32_ENTRY` + `hvm_start_info`) in `chaoscontrol-vmm` (`crates/chaoscontrol-vmm/src/vm.rs` currently uses 64-bit Linux `Elf::load` + `LinuxBootConfigurator`).
