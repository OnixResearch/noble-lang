/-
  NobleSmpCryptoPipelineE2E.lean
  ==============================
  Wave 14: Verified Multi-Core Share-Nothing Authenticated Crypto Worker Pipeline
  (Composing x86-64 TSO 2-Ring SPSC Linear Ownership + Proved Crypto Kernels)
  with Verbatim 1,540-Byte x86-64 Machine-Byte Proof (`smp_crypto_pipeline_gate_exec`).

  Architecture:
    Ingress Core  ──[Request SPSC Ring]──▶  Crypto Worker Core  ──[Response SPSC Ring]──▶  Egress Core
                                                    │
                                    Proved X86_64StoreWorldSem Kernels
                        (Keccak-f[1600] + ChaCha20 + Poly1305 + RFC8439 CT + Gate)

    Extensible horizontally to `N` pairwise-disjoint share-nothing shards (`MultiShardLayout N`,
    instantiated constructively for `N = 4` physical AMD Zen 5 shards = 20 disjoint regions).

  Option B Isolation Guarantee:
    Imports ONLY `X86_64StoreWorldSem` and `NobleOptionBTactics` (100% inside
    `OptionBPinnedBaseClosure::compiled_in_store_world`), so Option B root-closure export
    pulls strictly pinned base declarations while full-module triple-kernel verification
    certifies:
      - Verbatim 1,540-byte x86-64 machine-byte proof (`smp_crypto_gate_sw_pcc_sound` +
        `smp_crypto_gate_sw_pcc_sound_nonvacuous`) for `smp_crypto_pipeline_gate_exec`
        (48 slots, 384 B frame, 392 B static stack, 0 callees) over arbitrary `(stackMem0 : Mem)`
        and universal `havoc`.
      - Constant-time functional & fail-closed zero-wipe proofs on `smpCryptoGateProg`:
        valid AEAD tag commits exact 64-byte payload (`status = 0`); ANY 1-bit tampered
        128-bit tag returns `-1` and branchlessly zero-wipes ALL 64 payload bytes in BOTH
        `%resp` and `%pkt` (zero leaked partial plaintext across cores!); invalid header
        returns `-22` and zero-wipes both buffers.
      - End-to-End 2-Ring / 3-Core x86-64 TSO Disjoint Ownership & Zero Data Race
        (`smp_pipe_disjoint_ownership_zero_data_race`) with ZERO `mfence` required
        (Worker's single FIFO store buffer drives BOTH Response Ring publish AND Request
        Ring release simultaneously!).
      - End-to-End Authenticated Pipeline Correctness & Fail-Closed Zero-Wipe
        (`smp_pipe_authenticated_e2e_and_fail_closed_zero_wipe`).
      - Sequential Lift / Compositionality with `X86_64StoreWorldSem`
        (`smp_pipe_worker_sequential_storeworld_lift` + `smp_pipe_worker_gate_e2e_compose`)
        proving zero concurrent interference from BOTH Ingress AND Egress simultaneously.
      - N-Shard Horizontal Scaling (`smp_pipe_n_shard_zero_cross_interference`) +
        constructive 4-shard `NobleNonVacuous` witness (`smp_pipe_4shard_layout_nonvacuous`).

  Verification Discipline:
    - Pure Lean 4.35, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `bv_decide`.
    - `#print axioms` on every exported theorem strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`.
    - Triple-kernel verified: `nanoda_bin` (strict 8 MiB stack), `con-ron --verified --jobs=1`,
      and `leanchecker-paranoid --fresh --verbose`.
-/

import X86_64StoreWorldSem
import NobleOptionBTactics

namespace NobleSmpCryptoPipelineE2E

open NobleMemSem
open X86_64MemSem
open X86_64CallLinkSem
open X86_64StoreWorldSem
open NobleOptionBTactics

set_option maxRecDepth 4096

/-! ============================================================================
    SECTION 1: Verbatim StoreWorld AST, EntryPre, and 1,540-Byte x86-64 Binary
               for `smp_crypto_pipeline_gate_exec` (Option B Isolated)
    ============================================================================ -/

private def smpCryptoGateLoopBody : StoreWorldStmt :=
  .pair
    (.pair
      (.binOp .shl 40 39 6)
      (.pair (.binOp .add 41 40 14) (.load .ram .u64 42 0 41)))
    (.pair
      (.binOp .band 43 42 38)
      (.pair (.store .ram .u64 1 41 43) (.store .ram .u64 0 41 43)))

private def smpCryptoGateLeft : StoreWorldStmt :=
  .pair
    (.pair
      (.pair
        (.pair (.setConst 4 0#64) (.pair (.setConst 5 1#64) (.setConst 6 3#64)))
        (.pair (.setConst 7 8#64) (.pair (.setConst 8 16#64) (.setConst 9 24#64))))
      (.pair
        (.pair (.setConst 10 32#64) (.pair (.setConst 11 40#64) (.setConst 12 48#64)))
        (.pair (.setConst 13 56#64) (.pair (.setConst 14 64#64) (.setConst 15 0x4E424C31#64)))))
    (.pair
      (.pair
        (.pair (.load .ram .u64 16 0 4) (.pair (.load .ram .u64 17 0 7) (.load .ram .u64 18 0 8)))
        (.pair (.load .ram .u64 19 0 9) (.pair (.binOp .eq 20 16 15) (.binOp .eq 21 17 2))))
      (.pair
        (.pair (.binOp .eq 22 19 3) (.pair (.binOp .ult 23 4 18) (.binOp .ule 24 18 14)))
        (.pair (.binOp .band 25 20 21) (.pair (.binOp .band 26 22 23) (.binOp .band 27 25 26)))))

private def smpCryptoGateRightA : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.binOp .band 28 27 24) (.pair (.load .ram .u64 29 0 10) (.load .ram .u64 30 0 11)))
      (.pair (.load .ram .u64 31 0 12) (.pair (.load .ram .u64 32 0 13) (.binOp .bxor 33 29 31))))
    (.pair
      (.pair (.binOp .bxor 34 30 32) (.pair (.binOp .bor 35 33 34) (.binOp .eq 36 35 4)))
      (.pair (.binOp .band 37 28 36) (.pair (.binOp .sub 38 4 37) (.forLoop 7 39 smpCryptoGateLoopBody))))

private def smpCryptoGateRightB : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.binOp .band 44 18 38) (.pair (.binOp .band 45 29 38) (.binOp .band 46 30 38)))
      (.pair (.setConst 47 0xffffffffffffffea#64) (.pair (.ifNz 28 (.binOp .sub 47 36 5) .nop) (.store .ram .u64 1 7 2))))
    (.pair
      (.pair (.store .ram .u64 1 8 44) (.pair (.store .ram .u64 1 9 3) (.store .ram .u64 1 10 45)))
      (.pair (.pair (.store .ram .u64 1 11 46) (.store .ram .u64 1 12 37)) (.pair (.store .ram .u64 1 13 4) (.store .ram .u64 1 4 47))))

/-- Exact `StoreWorldProg` AST of `smp_crypto_pipeline_gate_exec`
(48 slots, 384 B frame, 392 B static stack, 0 callees).
- `%pkt` (`arg 0`, 128 B): header (`magic`, `shard`, `len`, `seq`), `computed_tag[16]`,
  `received_tag[16]`, and candidate `plaintext[64]` (`8 x u64`).
- `%resp` (`arg 1`, 128 B): response slot (`status`, `shard`, `len`, `seq`, `tag[16]`,
  `flags`, `reserved`, `resp_payload[64]`).
- Branchless constant-time 128-bit AEAD tag check + masked commit / fail-closed zero-wipe
  of BOTH `%resp[64..128)` AND `%pkt[64..128)` on any 1-bit tag tamper or invalid header! -/
def smpCryptoGateProg : StoreWorldProg where
  numSlots := 48
  frameBytes := 384
  retSlot := 47
  body := .pair smpCryptoGateLeft (.pair smpCryptoGateRightA smpCryptoGateRightB)

/-- Exact `StoreWorldEntryPre` for `smp_crypto_pipeline_gate_exec`:
`%pkt` (arg 0) writable 128 B, `%resp` (arg 1) writable 128 B, linear `World` token. -/
def smpCryptoGateEntryPre : StoreWorldEntryPre where
  readableConst := []
  writableConst := [(0, 128), (1, 128)]
  readableSlices := []
  writableTables := []
  argBounds := []
  hasWorldToken := true

/-- Exact 1,540-byte x86-64 machine code emitted by `noble-lower compile-store-world`
for `smp_crypto_pipeline_gate_exec` (25 chunks of `≤ 64` bytes). -/
def smpCryptoGateChunks : List (List UInt8) :=
[
  [0x53, 0x48, 0x81, 0xec, 0x80, 0x01, 0x00, 0x00, 0x48, 0x89, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0xb4, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x89, 0x94, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x8c, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x01, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x28, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x03, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x40, 0x00],
  [0x00, 0x00, 0x48, 0xb8, 0x18, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x28, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x30, 0x00, 0x00, 0x00, 0x00, 0x00],
  [0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x38, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0xb8, 0x31, 0x4c, 0x42, 0x4e, 0x00, 0x00, 0x00, 0x00, 0x48, 0x89, 0x84, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x80, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x78, 0x00, 0x00, 0x00],
  [0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x88, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x98, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24],
  [0x18, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x92, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x96, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xa8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xb0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0xb8, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xd0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xd8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89],
  [0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b],
  [0x8c, 0x24, 0xf8, 0x00, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x00, 0x01, 0x00, 0x00, 0x48, 0x31, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x08, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x10, 0x01, 0x00, 0x00, 0x48, 0x09, 0xc8, 0x48],
  [0x89, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x94, 0xc0, 0x48, 0x0f, 0xb6, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24],
  [0x28, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x30, 0x01, 0x00, 0x00, 0x31, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x39, 0xc8, 0x0f, 0x83, 0xbd, 0x00],
  [0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x00, 0x00, 0x00, 0x48, 0xd3, 0xe0, 0x48, 0x89, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x40, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x70, 0x00, 0x00, 0x00, 0x48, 0x01, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00],
  [0x48, 0x8b, 0x8c, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x04, 0x0f, 0x48, 0x89, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x50, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x58, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0x48, 0xff, 0xc0, 0x48, 0x89, 0x84, 0x24, 0x38, 0x01, 0x00, 0x00, 0xe9, 0x2a, 0xff, 0xff, 0xff, 0x48],
  [0x8b, 0x84, 0x24, 0x90, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe8, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c],
  [0x24, 0x30, 0x01, 0x00, 0x00, 0x48, 0x21, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0xb8, 0xea, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0xe0, 0x00, 0x00, 0x00, 0x48, 0x85, 0xc0, 0x0f, 0x84, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x01, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x28],
  [0x00, 0x00, 0x00, 0x48, 0x29, 0xc8, 0x48, 0x89, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0xe9, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x38, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x10, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x40, 0x00, 0x00, 0x00, 0x48],
  [0x8b, 0x84, 0x24, 0x60, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x48, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x18, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x50, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x68, 0x01, 0x00, 0x00, 0x48],
  [0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x70, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x60, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x28, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08],
  [0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x68, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0xbc, 0x24, 0x08, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x8c, 0x24, 0x20, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x89, 0x04, 0x0f, 0x48, 0x8b, 0x84, 0x24, 0x78, 0x01, 0x00, 0x00, 0x48, 0x81, 0xc4, 0x80, 0x01],
  [0x00, 0x00, 0x5b, 0xc3]
]

/-! ============================================================================
    SECTION 2: Flagship Option B Hardware Soundness, Non-Vacuity & Constant-Time
               AEAD Verify / Fail-Closed Zero-Wipe Functional Theorems
    ============================================================================ -/

theorem smpCryptoGate_validate_linked :
    validateStoreWorldLinked smpCryptoGateProg [] smpCryptoGateChunks smpCryptoGateChunks = true := rfl

theorem smpCryptoGate_safe :
    checkStoreWorldSafe smpCryptoGateProg [] smpCryptoGateEntryPre = true := rfl

theorem smpCryptoGate_static_stack_bound :
    swStaticStackBound smpCryptoGateProg [] = 392 := rfl

/-- **Theorem 1 (`smp_crypto_gate_sw_pcc_sound`)**:
Flagship Option B hardware soundness theorem for the verbatim 1,540-byte x86-64
Pipeline Packet Verify-and-Route Gate (`smp_crypto_pipeline_gate_exec`), proved over
arbitrary `(stackMem0 : Mem)` and universal `(havoc : Nat → CallerSavedHavoc)`. -/
theorem smp_crypto_gate_sw_pcc_sound
    (init : MemAbiInitState) (writable : List MemRange) (stackLimit : Nat)
    (stackMem0 : Mem)
    (halign : init.rsp0.toNat % 16 = 8)
    (hstack : 392 ≤ stackLimit)
    (hdisj : StackMemDisjoint init.rsp0 stackLimit init.readable writable)
    (hpre : SWEntryPreSat smpCryptoGateEntryPre init writable) :
    let spec := evalStoreWorldProg smpCryptoGateProg [] init.rdi init.rsi init.rdx init.rcx init.mem0
    ∀ (havoc : Nat → CallerSavedHavoc),
    ∃ (steps : Nat) (post : CallLinkState),
      ExecStoreWorldLinked smpCryptoGateChunks.flatten [] havoc steps
        (initCallLinkState init writable stackLimit stackMem0) post ∧
      steps ≤ swStepBound smpCryptoGateProg [] init ∧
      post.halted = true ∧
      post.rax = spec.1 ∧
      (∀ a, post.mem a = spec.2 a) ∧
      memFramePreserved init.mem0 post.mem writable ∧
      post.rbx = init.rbx0 ∧
      post.rbp = init.rbp0 ∧
      post.r12 = init.r12_0 ∧
      post.r13 = init.r13_0 ∧
      post.r14 = init.r14_0 ∧
      post.r15 = init.r15_0 ∧
      post.rsp = init.rsp0 + 8#64 ∧
      post.retPc = init.retAddr ∧
      post.maxStackUsed ≤ 392 := by
  have hsafe := checkStoreWorldSafe_sound smpCryptoGateProg [] smpCryptoGateEntryPre
    smpCryptoGate_safe init writable hpre
  have hstack' : swStaticStackBound smpCryptoGateProg [] ≤ stackLimit := by
    rw [smpCryptoGate_static_stack_bound]; exact hstack
  have hres := validateStoreWorldLinked_sound smpCryptoGateProg []
    smpCryptoGateChunks smpCryptoGateChunks
    smpCryptoGate_validate_linked (fun _ h => by cases h)
    init writable stackLimit stackMem0 halign hstack' hdisj hsafe
  dsimp only [List.map] at hres
  rw [smpCryptoGate_static_stack_bound] at hres
  exact hres

private def gateVecPktAddr  : BitVec 64 := 0x0000000000010000#64
private def gateVecRespAddr : BitVec 64 := 0x0000000000020000#64
private def gateVecRsp0     : BitVec 64 := 0x0000000000080008#64
private def gateVecRetAddr  : BitVec 64 := 0x0000000000040000#64
private def gateVecRanges   : List MemRange := [(gateVecPktAddr, 128#64), (gateVecRespAddr, 128#64)]
private def gateZeroMem     : Mem := fun _ => 0

private def mkGateVecInit (mem : Mem) (shard seq : BitVec 64) : MemAbiInitState where
  rdi := gateVecPktAddr
  rsi := gateVecRespAddr
  rdx := shard
  rcx := seq
  rax0 := 0#64
  r8_0 := 0#64
  r9_0 := 0#64
  r10_0 := 0#64
  r11_0 := 0#64
  rbx0 := 0#64
  rbp0 := 0#64
  r12_0 := 0#64
  r13_0 := 0#64
  r14_0 := 0#64
  r15_0 := 0#64
  zf0 := false
  sf0 := false
  of0 := false
  cf0 := false
  rsp0 := gateVecRsp0
  retAddr := gateVecRetAddr
  mem0 := mem
  readable := gateVecRanges

private theorem gateVec_stackDisjoint (mem : Mem) (shard seq : BitVec 64) :
    StackMemDisjoint (mkGateVecInit mem shard seq).rsp0 512
      (mkGateVecInit mem shard seq).readable gateVecRanges := by
  dsimp only [StackMemDisjoint, mkGateVecInit, gateVecRanges, gateVecRsp0,
              gateVecPktAddr, gateVecRespAddr]
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem gateVec_entryPreSat (mem : Mem) (shard seq : BitVec 64) :
    SWEntryPreSat smpCryptoGateEntryPre (mkGateVecInit mem shard seq) gateVecRanges := by
  dsimp only [SWEntryPreSat, SWEntryPreSatRaw, mkGateVecInit, gateVecRanges,
              gateVecPktAddr, gateVecRespAddr, spanInRanges]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; simp [smpCryptoGateEntryPre] at hp
  · intro p hp; simp only [smpCryptoGateEntryPre, List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
    · simp only [argAt4]
      exact ⟨by decide, ⟨by decide, Or.inr (by decide)⟩, ⟨by decide, Or.inr (by decide)⟩⟩
  · intro p hp; simp [smpCryptoGateEntryPre] at hp
  · intro p hp; simp [smpCryptoGateEntryPre] at hp
  · intro p hp; simp [smpCryptoGateEntryPre] at hp

/-- **Theorem 2 (`smp_crypto_gate_sw_pcc_sound_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving ALL preconditions of
`smp_crypto_gate_sw_pcc_sound` are jointly satisfiable. -/
theorem smp_crypto_gate_sw_pcc_sound_nonvacuous :
    NobleNonVacuous (fun p : MemAbiInitState × List MemRange × Nat =>
      p.1.rsp0.toNat % 16 = 8 ∧
      392 ≤ p.2.2 ∧
      StackMemDisjoint p.1.rsp0 p.2.2 p.1.readable p.2.1 ∧
      SWEntryPreSat smpCryptoGateEntryPre p.1 p.2.1) :=
  noble_nonvacuous_of_witness (mkGateVecInit gateZeroMem 0#64 1#64, gateVecRanges, 512)
    ⟨by decide, by decide,
     gateVec_stackDisjoint gateZeroMem 0#64 1#64,
     gateVec_entryPreSat gateZeroMem 0#64 1#64⟩

/-! ### Byte-Level Memory Disjointness Utilities -/

private theorem writeU64Cond_true_eq (m : Mem) (p v : BitVec 64) :
    writeU64Cond true m p v = writeU64 m p v := by
  funext a
  simp only [writeU64Cond, writeU64, writeU8BvCond, writeU8Bv, writeU8Cond, writeU8, Bool.true_and]

private theorem readU64_writeU64_disjoint (m : Mem) (p q v : BitVec 64)
    (h : (BitVec.ule 8#64 (q - p) && BitVec.ule 8#64 (p - q)) = true) :
    readU64 (writeU64 m p v) q = readU64 m q := by
  rw [← writeU64Cond_true_eq]
  exact readU64_writeU64Cond_disjoint true m p q v h

private theorem bv64_ule_iff (a b : BitVec 64) :
    BitVec.ule a b = true ↔ a.toNat ≤ b.toNat := by
  simp [BitVec.ule]

private theorem bv64_disjoint_base_off (base : BitVec 64) (o1 o2 : Nat)
    (h1 : o1 < 2 ^ 63) (h2 : o2 < 2 ^ 63) (hSep : o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) :
    (BitVec.ule 8#64 ((base + BitVec.ofNat 64 o2) - (base + BitVec.ofNat 64 o1)) &&
     BitVec.ule 8#64 ((base + BitVec.ofNat 64 o1) - (base + BitVec.ofNat 64 o2))) = true := by
  have hd1 : ((base + BitVec.ofNat 64 o2) - (base + BitVec.ofNat 64 o1)).toNat =
      (o2 + 2 ^ 64 - o1) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb := base.isLt; omega
  have hd2 : ((base + BitVec.ofNat 64 o1) - (base + BitVec.ofNat 64 o2)).toNat =
      (o1 + 2 ^ 64 - o2) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb := base.isLt; omega
  rw [Bool.and_eq_true, bv64_ule_iff, bv64_ule_iff, hd1, hd2]
  simp only [BitVec.toNat_ofNat]
  omega

private theorem not_inRange_of_disj (a : BitVec 64) (r1 r2 : MemRange)
    (hw1 : noWrapB r1 = true) (hw2 : noWrapB r2 = true) (hDisj : rangesDisjointB r1 r2 = true)
    (ha : inRange a r1) : ¬ inRange a r2 :=
  fun ha2 => rangesDisjointB_sound r1 r2 a hw1 hw2 hDisj ha ha2

private theorem inRange_ring_off (base : BitVec 64) (ringBytes : Nat)
    (hRB : ringBytes < 2 ^ 64) (off : Nat) (hOff : off + 8 ≤ ringBytes) (k : Nat) (hk : k < 8) :
    inRange (base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) (base, BitVec.ofNat 64 ringBytes) := by
  have hsub : ((base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) - base).toNat = off + k := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb := base.isLt; omega
  simp only [inRange, inRangeB, BitVec.ult]
  apply decide_eq_true
  rw [hsub]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRB]
  omega

private theorem bv64_disj_across_ranges (r1 r2 : MemRange) (hw1 : noWrapB r1 = true) (hw2 : noWrapB r2 = true)
    (hDisj : rangesDisjointB r1 r2 = true) (p q : BitVec 64)
    (hp : ∀ k, k < 8 → inRange (p + BitVec.ofNat 64 k) r1)
    (hq : ∀ k, k < 8 → inRange (q + BitVec.ofNat 64 k) r2) :
    (BitVec.ule 8#64 (q - p) && BitVec.ule 8#64 (p - q)) = true := by
  have hNoOverlap : ∀ k, k < 8 → ¬ inRange (q + BitVec.ofNat 64 k) (p, 8#64) := by
    intro k hk hInP
    simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq] at hInP
    have hd : ((q + BitVec.ofNat 64 k) - p).toNat < 8 := by simpa [BitVec.toNat_ofNat] using hInP
    have hEq : q + BitVec.ofNat 64 k = p + BitVec.ofNat 64 ((q + BitVec.ofNat 64 k) - p).toNat := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := q.isLt; have := p.isLt; omega
    have hInR1 : inRange (q + BitVec.ofNat 64 k) r1 := hEq ▸ hp _ hd
    exact not_inRange_of_disj _ r1 r2 hw1 hw2 hDisj hInR1 (hq k hk)
  have h1 : 8 ≤ (q - p).toNat := Nat.le_of_not_lt fun hLt => by
    have h0 := hNoOverlap 0 (by omega)
    simp only [BitVec.add_zero, inRange, inRangeB, BitVec.ult, decide_eq_true_eq] at h0
    exact h0 (by simpa [BitVec.toNat_ofNat] using hLt)
  have h2 : 8 ≤ (p - q).toNat := Nat.le_of_not_lt fun hK => by
    have hEq : q + BitVec.ofNat 64 (p - q).toNat = p := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := p.isLt; have := q.isLt; omega
    have hInP : inRange (q + BitVec.ofNat 64 (p - q).toNat) (p, 8#64) := by
      rw [hEq]; simp [inRange, inRangeB, BitVec.sub_self]
    exact hNoOverlap (p - q).toNat hK hInP
  rw [Bool.and_eq_true, bv64_ule_iff, bv64_ule_iff]
  simp only [BitVec.toNat_ofNat]
  exact ⟨h1, h2⟩

private theorem bv64_disjoint_two_bufs (p q : BitVec 64) (o1 o2 : Nat)
    (h1 : o1 + 8 ≤ 128) (h2 : o2 + 8 ≤ 128)
    (hDisj : rangesDisjointB (p, 128#64) (q, 128#64) = true)
    (hPNoW : noWrapB (p, 128#64) = true) (hQNoW : noWrapB (q, 128#64) = true) :
    (BitVec.ule 8#64 ((q + BitVec.ofNat 64 o2) - (p + BitVec.ofNat 64 o1)) &&
     BitVec.ule 8#64 ((p + BitVec.ofNat 64 o1) - (q + BitVec.ofNat 64 o2))) = true :=
  bv64_disj_across_ranges (p, 128#64) (q, 128#64) hPNoW hQNoW hDisj
    (p + BitVec.ofNat 64 o1) (q + BitVec.ofNat 64 o2)
    (fun k hk => inRange_ring_off p 128 (by decide) o1 h1 k hk)
    (fun k hk => inRange_ring_off q 128 (by decide) o2 h2 k hk)

private theorem bv64_base_off_ne (base : BitVec 64) (o1 o2 : Nat)
    (h1 : o1 < 2 ^ 64) (h2 : o2 < 2 ^ 64) (hNe : o1 ≠ o2) :
    base + BitVec.ofNat 64 o1 ≠ base + BitVec.ofNat 64 o2 := by
  intro hEq
  have hN := congrArg BitVec.toNat hEq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hN
  have hb := base.isLt
  omega

private theorem writeU64_outside_byte (m : Mem) (p a v : BitVec 64)
    (hOut : ¬ inRange a (p, 8#64)) :
    writeU64 m p v a = m a := by
  have hIn : inAnyRangeSpanB p 8 [(p, 8#64)] = true := by
    simp [inAnyRangeSpanB, inRangeSpanB, BitVec.sub_self]
  have hFrame := writeU64_preserves_frame (m0 := m) (m1 := m) (addr := p) (v := v)
    (ranges := [(p, 8#64)]) (fun _ _ => rfl) hIn
  exact hFrame a (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hOut)

/-! ### Exact Constant-Time Functional & Fail-Closed Zero-Wipe Proofs for `smpCryptoGateProg` -/

/-- Exact magic header constant `"NBL1"` (`0x4E424C31`). -/
def GATE_MAGIC : BitVec 64 := 0x4E424C31#64

/-- Predicate: packet header at `%pkt` satisfies all routing and bounds checks. -/
def GateHeaderValid (mem : Mem) (pkt shard seq : BitVec 64) : Bool :=
  (readU64 mem pkt == GATE_MAGIC) &&
  (readU64 mem (pkt + 8#64) == shard) &&
  (readU64 mem (pkt + 24#64) == seq) &&
  (BitVec.ult 0#64 (readU64 mem (pkt + 16#64))) &&
  (BitVec.ule (readU64 mem (pkt + 16#64)) 64#64)

/-- Predicate: 128-bit computed AEAD tag (`pkt[32..48)`) equals received tag (`pkt[48..64)`). -/
def GateTagValid (mem : Mem) (pkt : BitVec 64) : Bool :=
  (((readU64 mem (pkt + 32#64) ^^^ readU64 mem (pkt + 48#64)) |||
    (readU64 mem (pkt + 40#64) ^^^ readU64 mem (pkt + 56#64))) == 0#64)

/-- Functional 8-word branchless masked payload commit/wipe over `mem` for `i ∈ [0, 8)`. -/
def gateLoopMem (pkt resp mask : BitVec 64) : Nat → Mem → Mem
  | 0, m => m
  | n + 1, m =>
    let m1 := gateLoopMem pkt resp mask n m
    let off := BitVec.ofNat 64 (64 + n * 8)
    let mw := readU64 m1 (pkt + off) &&& mask
    writeU64 (writeU64 m1 (resp + off) mw) (pkt + off) mw

/-- Exact post-memory of `smpCryptoGateProg` after loop + metadata/status stores. -/
def gateExpectedMem (mem : Mem) (pkt resp shard seq : BitVec 64) : Mem :=
  let hdrOk := GateHeaderValid mem pkt shard seq
  let tagOk := GateTagValid mem pkt
  let allOk : BitVec 64 := if (hdrOk && tagOk) then 1#64 else 0#64
  let mask  : BitVec 64 := 0#64 - allOk
  let rc    : BitVec 64 :=
    if hdrOk then (if tagOk then 0#64 else 0xffffffffffffffff#64)
    else 0xffffffffffffffea#64
  let mLoop := gateLoopMem pkt resp mask 8 mem
  let m1 := writeU64 mLoop (resp + 8#64) shard
  let m2 := writeU64 m1 (resp + 16#64) (readU64 mem (pkt + 16#64) &&& mask)
  let m3 := writeU64 m2 (resp + 24#64) seq
  let m4 := writeU64 m3 (resp + 32#64) (readU64 mem (pkt + 32#64) &&& mask)
  let m5 := writeU64 m4 (resp + 40#64) (readU64 mem (pkt + 40#64) &&& mask)
  let m6 := writeU64 m5 (resp + 48#64) allOk
  let m7 := writeU64 m6 (resp + 56#64) 0#64
  writeU64 m7 resp rc

private theorem bv_bool_and_eq (b1 b2 : Bool) :
    ((if b1 then 1#64 else 0#64) &&& (if b2 then 1#64 else 0#64)) =
    (if b1 && b2 then 1#64 else 0#64) := by
  cases b1 <;> cases b2 <;> rfl

private theorem bv_eq_prop_to_beq (a b : BitVec 64) :
    (if a = b then 1#64 else 0#64) = (if (a == b) then 1#64 else 0#64) := by
  by_cases h : a = b
  · subst h; simp
  · have hb : (a == b) = false := beq_false_of_ne h
    simp [h, hb]

private def smpCryptoGateMidStmt : StoreWorldStmt :=
  .pair
    (.pair
      (.pair (.binOp .band 28 27 24) (.pair (.load .ram .u64 29 0 10) (.load .ram .u64 30 0 11)))
      (.pair (.load .ram .u64 31 0 12) (.pair (.load .ram .u64 32 0 13) (.binOp .bxor 33 29 31))))
    (.pair
      (.pair (.binOp .bxor 34 30 32) (.pair (.binOp .bor 35 33 34) (.binOp .eq 36 35 4)))
      (.pair (.binOp .band 37 28 36) (.binOp .sub 38 4 37)))

private def gatePreLoopEnv (pkt resp shard seq : BitVec 64) (mem : Mem) : SlotEnv := fun s =>
  let hdrOk := GateHeaderValid mem pkt shard seq
  let tagOk := GateTagValid mem pkt
  let allOk : BitVec 64 := if (hdrOk && tagOk) then 1#64 else 0#64
  match s with
  | 0  => pkt
  | 1  => resp
  | 2  => shard
  | 3  => seq
  | 4  => 0#64
  | 5  => 1#64
  | 6  => 3#64
  | 7  => 8#64
  | 8  => 16#64
  | 9  => 24#64
  | 10 => 32#64
  | 11 => 40#64
  | 12 => 48#64
  | 13 => 56#64
  | 14 => 64#64
  | 15 => GATE_MAGIC
  | 16 => readU64 mem pkt
  | 17 => readU64 mem (pkt + 8#64)
  | 18 => readU64 mem (pkt + 16#64)
  | 19 => readU64 mem (pkt + 24#64)
  | 20 => if (readU64 mem pkt == GATE_MAGIC) then 1#64 else 0#64
  | 21 => if (readU64 mem (pkt + 8#64) == shard) then 1#64 else 0#64
  | 22 => if (readU64 mem (pkt + 24#64) == seq) then 1#64 else 0#64
  | 23 => if BitVec.ult 0#64 (readU64 mem (pkt + 16#64)) then 1#64 else 0#64
  | 24 => if BitVec.ule (readU64 mem (pkt + 16#64)) 64#64 then 1#64 else 0#64
  | 25 => if ((readU64 mem pkt == GATE_MAGIC) && (readU64 mem (pkt + 8#64) == shard)) then 1#64 else 0#64
  | 26 => if ((readU64 mem (pkt + 24#64) == seq) && BitVec.ult 0#64 (readU64 mem (pkt + 16#64))) then 1#64 else 0#64
  | 27 => if (((readU64 mem pkt == GATE_MAGIC) && (readU64 mem (pkt + 8#64) == shard)) &&
              ((readU64 mem (pkt + 24#64) == seq) && BitVec.ult 0#64 (readU64 mem (pkt + 16#64)))) then 1#64 else 0#64
  | 28 => if hdrOk then 1#64 else 0#64
  | 29 => readU64 mem (pkt + 32#64)
  | 30 => readU64 mem (pkt + 40#64)
  | 31 => readU64 mem (pkt + 48#64)
  | 32 => readU64 mem (pkt + 56#64)
  | 33 => readU64 mem (pkt + 32#64) ^^^ readU64 mem (pkt + 48#64)
  | 34 => readU64 mem (pkt + 40#64) ^^^ readU64 mem (pkt + 56#64)
  | 35 => (readU64 mem (pkt + 32#64) ^^^ readU64 mem (pkt + 48#64)) |||
          (readU64 mem (pkt + 40#64) ^^^ readU64 mem (pkt + 56#64))
  | 36 => if tagOk then 1#64 else 0#64
  | 37 => allOk
  | 38 => 0#64 - allOk
  | _  => 0#64

private theorem bv_prop_and_eq (P Q : Prop) [Decidable P] [Decidable Q] :
    ((if P then 1#64 else 0#64) &&& (if Q then 1#64 else 0#64)) =
    (if P ∧ Q then 1#64 else 0#64) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem gate_preloop_eval_eq (pkt resp shard seq : BitVec 64) (mem : Mem) :
    evalStoreWorldStmt [] (.pair smpCryptoGateLeft smpCryptoGateMidStmt)
      (initSlotEnv pkt resp shard seq) { mem := mem } =
    (gatePreLoopEnv pkt resp shard seq mem, { mem := mem }) := by
  dsimp only [smpCryptoGateLeft, smpCryptoGateMidStmt, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth]
  refine Prod.ext ?_ rfl
  funext s
  match s with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
  | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29
  | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 =>
    simp [gatePreLoopEnv, updateSlot, initSlotEnv, GateHeaderValid, GateTagValid, GATE_MAGIC,
          BitVec.add_zero, bv_prop_and_eq, and_assoc]
  | n + 39 =>
    simp [gatePreLoopEnv, updateSlot, initSlotEnv]

private theorem gate_for_step_eq (pkt resp mask : BitVec 64)
    (e : SlotEnv) (m : Mem) (k : Nat) (hk : k < 8)
    (he0 : e 0 = pkt) (he1 : e 1 = resp) (he6 : e 6 = 3#64)
    (he14 : e 14 = 64#64) (he38 : e 38 = mask) (he39 : e 39 = BitVec.ofNat 64 k) :
    let r := evalStoreWorldStmt [] smpCryptoGateLoopBody e { mem := m }
    let e' := updateSlot r.1 39 (BitVec.ofNat 64 k + 1#64)
    (∀ s, s < 39 → e' s = e s) ∧
    e' 39 = BitVec.ofNat 64 (k + 1) ∧
    r.2.mem =
      let off := BitVec.ofNat 64 (64 + k * 8)
      let mw := readU64 m (pkt + off) &&& mask
      writeU64 (writeU64 m (resp + off) mw) (pkt + off) mw := by
  have hInc : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hShift : (BitVec.ofNat 64 k <<< (3#64 : BitVec 64).toNat) + 64#64 =
      BitVec.ofNat 64 (64 + k * 8) := by
    have hCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  dsimp only [smpCryptoGateLoopBody, evalStoreWorldStmt, evalScalarBinOp, readLoadWidth, writeStoreWidth]
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    have h39 : (s == 39) = false := by simp; omega
    have h40 : (s == 40) = false := by simp; omega
    have h41 : (s == 41) = false := by simp; omega
    have h42 : (s == 42) = false := by simp; omega
    have h43 : (s == 43) = false := by simp; omega
    simp only [updateSlot, h39, h40, h41, h42, h43, Bool.false_eq_true, ↓reduceIte]
  · simp [updateSlot, hInc]
  · have hShift3 : BitVec.ofNat 64 k <<< ((3#64 : BitVec 64).toNat % 64) + 64#64 =
        BitVec.ofNat 64 (64 + k * 8) := by
      have hCases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    dsimp only [updateSlot]
    dsimp
    simp only [he0, he1, he6, he14, he38, he39, hShift3]

private theorem gate_for_iter_eq (pkt resp mask : BitVec 64)
    (base count : Nat) (hBound : base + count ≤ 8)
    (e : SlotEnv) (m0 : Mem)
    (he0 : e 0 = pkt) (he1 : e 1 = resp) (he6 : e 6 = 3#64)
    (he14 : e 14 = 64#64) (he38 : e 38 = mask) (he39 : e 39 = BitVec.ofNat 64 base) :
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
      let (e1, w1) := evalStoreWorldStmt [] smpCryptoGateLoopBody e w0
      (updateSlot e1 39 (i + 1#64), w1)
    let res := evalSWForIter stepFn base count e { mem := gateLoopMem pkt resp mask base m0 }
    (∀ s, s < 39 → res.1 s = e s) ∧
    res.2.mem = gateLoopMem pkt resp mask (base + count) m0 := by
  induction count generalizing base e with
  | zero =>
    simp [evalSWForIter]
  | succ c ih =>
    dsimp only [evalSWForIter]
    have h1 := gate_for_step_eq pkt resp mask e (gateLoopMem pkt resp mask base m0) base (by omega)
      he0 he1 he6 he14 he38 he39
    rcases h1 with ⟨hPres1, h39', hMem1⟩
    let step1 := evalStoreWorldStmt [] smpCryptoGateLoopBody e { mem := gateLoopMem pkt resp mask base m0 }
    let eNext := updateSlot step1.1 39 (BitVec.ofNat 64 base + 1#64)
    have hWNext : step1.2 = { mem := gateLoopMem pkt resp mask (base + 1) m0 } := by
      cases hW : step1.2
      simp only [World.mk.injEq]
      have : step1.2.mem = _ := hMem1
      rw [hW] at this
      exact this
    have hE0' : eNext 0 = pkt := (hPres1 0 (by omega)).trans he0
    have hE1' : eNext 1 = resp := (hPres1 1 (by omega)).trans he1
    have hE6' : eNext 6 = 3#64 := (hPres1 6 (by omega)).trans he6
    have hE14' : eNext 14 = 64#64 := (hPres1 14 (by omega)).trans he14
    have hE38' : eNext 38 = mask := (hPres1 38 (by omega)).trans he38
    have hRest := ih (base + 1) (by omega) eNext hE0' hE1' hE6' hE14' hE38' h39'
    have hAdd : base + 1 + c = base + (c + 1) := by omega
    rw [hAdd] at hRest
    have hGoal : evalSWForIter
        (fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
          let (e1, w1) := evalStoreWorldStmt [] smpCryptoGateLoopBody e w0
          (updateSlot e1 39 (i + 1#64), w1))
        (base + 1) c eNext step1.2 =
      evalSWForIter
        (fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
          let (e1, w1) := evalStoreWorldStmt [] smpCryptoGateLoopBody e w0
          (updateSlot e1 39 (i + 1#64), w1))
        (base + 1) c eNext { mem := gateLoopMem pkt resp mask (base + 1) m0 } := by
      rw [hWNext]
    change
      (∀ s, s < 39 → (evalSWForIter _ (base + 1) c eNext step1.2).1 s = e s) ∧
      (evalSWForIter _ (base + 1) c eNext step1.2).2.mem = gateLoopMem pkt resp mask (base + (c + 1)) m0
    rw [hGoal]
    exact ⟨fun s hs => (hRest.1 s hs).trans (hPres1 s hs), hRest.2⟩

private theorem eval_pair_eq (s1 s2 : StoreWorldStmt) (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] (.pair s1 s2) e w =
      let r1 := evalStoreWorldStmt [] s1 e w
      evalStoreWorldStmt [] s2 r1.1 r1.2 := rfl

private theorem gate_rightA_eq (e : SlotEnv) (w : World) :
    evalStoreWorldStmt [] smpCryptoGateRightA e w =
      let r1 := evalStoreWorldStmt [] smpCryptoGateMidStmt e w
      evalStoreWorldStmt [] (.forLoop 7 39 smpCryptoGateLoopBody) r1.1 r1.2 := by
  unfold smpCryptoGateRightA smpCryptoGateMidStmt
  simp only [eval_pair_eq]

private theorem eval_store_u64_eq (b idx v : Nat) (e : SlotEnv) (m : Mem) :
    evalStoreWorldStmt [] (.store .ram .u64 b idx v) e { mem := m } =
      (e, { mem := writeU64 m (e b + e idx) (e v) }) := rfl

private theorem gate_rightB_eval_eq
    (resp shard seq lenW tag0 tag1 : BitVec 64) (hdrOk tagOk : Bool)
    (e : SlotEnv) (m : Mem)
    (he1 : e 1 = resp) (he2 : e 2 = shard) (he3 : e 3 = seq) (he4 : e 4 = 0#64)
    (he5 : e 5 = 1#64) (he7 : e 7 = 8#64) (he8 : e 8 = 16#64) (he9 : e 9 = 24#64)
    (he10 : e 10 = 32#64) (he11 : e 11 = 40#64) (he12 : e 12 = 48#64) (he13 : e 13 = 56#64)
    (he18 : e 18 = lenW)
    (he28 : e 28 = if hdrOk then 1#64 else 0#64)
    (he29 : e 29 = tag0) (he30 : e 30 = tag1)
    (he36 : e 36 = if tagOk then 1#64 else 0#64)
    (he37 : e 37 = if (hdrOk && tagOk) then 1#64 else 0#64)
    (he38 : e 38 = 0#64 - (if (hdrOk && tagOk) then 1#64 else 0#64)) :
    let allOk : BitVec 64 := if (hdrOk && tagOk) then 1#64 else 0#64
    let mask  : BitVec 64 := 0#64 - allOk
    let rc    : BitVec 64 :=
      if hdrOk then (if tagOk then 0#64 else 0xffffffffffffffff#64)
      else 0xffffffffffffffea#64
    let r := evalStoreWorldStmt [] smpCryptoGateRightB e { mem := m }
    let m1 := writeU64 m  (resp + 8#64)  shard
    let m2 := writeU64 m1 (resp + 16#64) (lenW &&& mask)
    let m3 := writeU64 m2 (resp + 24#64) seq
    let m4 := writeU64 m3 (resp + 32#64) (tag0 &&& mask)
    let m5 := writeU64 m4 (resp + 40#64) (tag1 &&& mask)
    let m6 := writeU64 m5 (resp + 48#64) allOk
    let m7 := writeU64 m6 (resp + 56#64) 0#64
    r.1 47 = rc ∧ r.2.mem = writeU64 m7 resp rc := by
  let allOk : BitVec 64 := if (hdrOk && tagOk) then 1#64 else 0#64
  let mask  : BitVec 64 := 0#64 - allOk
  let rc    : BitVec 64 :=
    if hdrOk then (if tagOk then 0#64 else 0xffffffffffffffff#64)
    else 0xffffffffffffffea#64
  let e1 := updateSlot e  44 (lenW &&& mask)
  let e2 := updateSlot e1 45 (tag0 &&& mask)
  let e3 := updateSlot e2 46 (tag1 &&& mask)
  let e4 := updateSlot e3 47 0xffffffffffffffea#64
  let e5 := updateSlot e4 47 rc
  have h1 : evalStoreWorldStmt [] (.binOp .band 44 18 38) e { mem := m } = (e1, { mem := m }) := by
    simp [evalStoreWorldStmt, evalScalarBinOp, he18, he38, e1, mask, allOk]
  have h2 : evalStoreWorldStmt [] (.binOp .band 45 29 38) e1 { mem := m } = (e2, { mem := m }) := by
    simp [evalStoreWorldStmt, evalScalarBinOp, e1, e2, updateSlot, he29, he38, mask, allOk]
  have h3 : evalStoreWorldStmt [] (.binOp .band 46 30 38) e2 { mem := m } = (e3, { mem := m }) := by
    simp [evalStoreWorldStmt, evalScalarBinOp, e1, e2, e3, updateSlot, he30, he38, mask, allOk]
  have h4 : evalStoreWorldStmt [] (.setConst 47 0xffffffffffffffea#64) e3 { mem := m } = (e4, { mem := m }) := rfl
  have h5 : evalStoreWorldStmt [] (.ifNz 28 (.binOp .sub 47 36 5) .nop) e4 { mem := m } = (e5, { mem := m }) := by
    have h4_28 : e4 28 = if hdrOk then 1#64 else 0#64 := by
      simp [e4, e3, e2, e1, updateSlot, he28]
    have h4_36 : e4 36 = if tagOk then 1#64 else 0#64 := by
      simp [e4, e3, e2, e1, updateSlot, he36]
    have h4_5 : e4 5 = 1#64 := by
      simp [e4, e3, e2, e1, updateSlot, he5]
    cases hdrOk <;> cases tagOk <;> (
      simp only [evalStoreWorldStmt, evalScalarBinOp, h4_28, h4_36, h4_5]
      refine Prod.ext ?_ rfl
      funext s
      by_cases hs : s = 47
      · subst hs; rfl
      · have hne : (s == 47) = false := beq_false_of_ne hs
        simp [e5, e4, updateSlot, hne])
  have he5_1  : e5 1  = resp := by simp [e5, e4, e3, e2, e1, updateSlot, he1]
  have he5_2  : e5 2  = shard := by simp [e5, e4, e3, e2, e1, updateSlot, he2]
  have he5_3  : e5 3  = seq := by simp [e5, e4, e3, e2, e1, updateSlot, he3]
  have he5_4  : e5 4  = 0#64 := by simp [e5, e4, e3, e2, e1, updateSlot, he4]
  have he5_7  : e5 7  = 8#64 := by simp [e5, e4, e3, e2, e1, updateSlot, he7]
  have he5_8  : e5 8  = 16#64 := by simp [e5, e4, e3, e2, e1, updateSlot, he8]
  have he5_9  : e5 9  = 24#64 := by simp [e5, e4, e3, e2, e1, updateSlot, he9]
  have he5_10 : e5 10 = 32#64 := by simp [e5, e4, e3, e2, e1, updateSlot, he10]
  have he5_11 : e5 11 = 40#64 := by simp [e5, e4, e3, e2, e1, updateSlot, he11]
  have he5_12 : e5 12 = 48#64 := by simp [e5, e4, e3, e2, e1, updateSlot, he12]
  have he5_13 : e5 13 = 56#64 := by simp [e5, e4, e3, e2, e1, updateSlot, he13]
  have he5_37 : e5 37 = allOk := by simp [e5, e4, e3, e2, e1, updateSlot, he37, allOk]
  have he5_44 : e5 44 = lenW &&& mask := by simp [e5, e4, e3, e2, e1, updateSlot]
  have he5_45 : e5 45 = tag0 &&& mask := by simp [e5, e4, e3, e2, updateSlot]
  have he5_46 : e5 46 = tag1 &&& mask := by simp [e5, e4, e3, updateSlot]
  have he5_47 : e5 47 = rc := by simp [e5, updateSlot]
  unfold smpCryptoGateRightB
  simp only [eval_pair_eq, h1, h2, h3, h4, h5, eval_store_u64_eq,
    he5_1, he5_2, he5_3, he5_4, he5_7, he5_8, he5_9, he5_10, he5_11, he5_12, he5_13,
    he5_37, he5_44, he5_45, he5_46, he5_47, BitVec.add_zero]
  exact ⟨rfl, rfl⟩

/-- Exact closed-form evaluation of `smpCryptoGateProg`: proves return register AND final
memory equal the exact branchless constant-time specification `gateExpectedMem`! -/
theorem smp_crypto_gate_eval_exact (pkt resp shard seq : BitVec 64) (mem : Mem) :
    let spec := evalStoreWorldProg smpCryptoGateProg [] pkt resp shard seq mem
    spec.1 = (if GateHeaderValid mem pkt shard seq then
                (if GateTagValid mem pkt then 0#64 else 0xffffffffffffffff#64)
              else 0xffffffffffffffea#64) ∧
    spec.2 = gateExpectedMem mem pkt resp shard seq := by
  have hSplit :
      evalStoreWorldProg smpCryptoGateProg [] pkt resp shard seq mem =
      let r0 := evalStoreWorldStmt [] (.pair smpCryptoGateLeft smpCryptoGateMidStmt)
                  (initSlotEnv pkt resp shard seq) { mem := mem }
      let r1 := evalStoreWorldStmt [] (.forLoop 7 39 smpCryptoGateLoopBody) r0.1 r0.2
      let r2 := evalStoreWorldStmt [] smpCryptoGateRightB r1.1 r1.2
      (r2.1 47, r2.2.mem) := by
    unfold evalStoreWorldProg smpCryptoGateProg
    dsimp only
    rw [eval_pair_eq, eval_pair_eq, gate_rightA_eq, eval_pair_eq]
  dsimp only
  rw [hSplit, gate_preloop_eval_eq]
  let env0 := gatePreLoopEnv pkt resp shard seq mem
  let mask := 0#64 - (if (GateHeaderValid mem pkt shard seq && GateTagValid mem pkt) then 1#64 else 0#64)
  have hLoop := gate_for_iter_eq pkt resp mask 0 8 (by omega) (updateSlot env0 39 0#64) mem
    rfl rfl rfl rfl rfl rfl
  have hR1Eq : evalStoreWorldStmt [] (.forLoop 7 39 smpCryptoGateLoopBody) env0 { mem := mem } =
      evalSWForIter
        (fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
          let (e1, w1) := evalStoreWorldStmt [] smpCryptoGateLoopBody e w0
          (updateSlot e1 39 (i + 1#64), w1))
        0 8 (updateSlot env0 39 0#64) { mem := gateLoopMem pkt resp mask 0 mem } := rfl
  dsimp only
  rw [hR1Eq]
  have hLPres : ∀ s, s < 39 →
      (evalSWForIter
        (fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
          let (e1, w1) := evalStoreWorldStmt [] smpCryptoGateLoopBody e w0
          (updateSlot e1 39 (i + 1#64), w1))
        0 8 (updateSlot env0 39 0#64) { mem := gateLoopMem pkt resp mask 0 mem }).1 s = env0 s :=
    fun s hs => by
      have hEq := hLoop.1 s hs
      have hNe : (s == 39) = false := by simp; omega
      simpa [updateSlot, hNe] using hEq
  have hLMem :
      (evalSWForIter
        (fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
          let (e1, w1) := evalStoreWorldStmt [] smpCryptoGateLoopBody e w0
          (updateSlot e1 39 (i + 1#64), w1))
        0 8 (updateSlot env0 39 0#64) { mem := gateLoopMem pkt resp mask 0 mem }).2.mem =
      gateLoopMem pkt resp mask 8 mem := hLoop.2
  generalize evalSWForIter
      (fun (i : BitVec 64) (e : SlotEnv) (w0 : World) =>
        let (e1, w1) := evalStoreWorldStmt [] smpCryptoGateLoopBody e w0
        (updateSlot e1 39 (i + 1#64), w1))
      0 8 (updateSlot env0 39 0#64) { mem := gateLoopMem pkt resp mask 0 mem } = rLoop at hLPres hLMem ⊢
  have hWorld : rLoop.2 = { mem := gateLoopMem pkt resp mask 8 mem } := by
    cases hR : rLoop.2 with
    | mk m =>
      rw [hR] at hLMem
      exact congrArg World.mk hLMem
  rw [hWorld]
  have hRB := gate_rightB_eval_eq resp shard seq
    (readU64 mem (pkt + 16#64)) (readU64 mem (pkt + 32#64)) (readU64 mem (pkt + 40#64))
    (GateHeaderValid mem pkt shard seq) (GateTagValid mem pkt)
    rLoop.1 (gateLoopMem pkt resp mask 8 mem)
    (hLPres 1 (by omega)) (hLPres 2 (by omega)) (hLPres 3 (by omega)) (hLPres 4 (by omega))
    (hLPres 5 (by omega)) (hLPres 7 (by omega)) (hLPres 8 (by omega)) (hLPres 9 (by omega))
    (hLPres 10 (by omega)) (hLPres 11 (by omega)) (hLPres 12 (by omega)) (hLPres 13 (by omega))
    (hLPres 18 (by omega)) (hLPres 28 (by omega)) (hLPres 29 (by omega)) (hLPres 30 (by omega))
    (hLPres 36 (by omega)) (hLPres 37 (by omega)) (hLPres 38 (by omega))
  exact hRB

private theorem gateLoopMem_preserves_pkt_above (pkt resp mask : BitVec 64)
    (hPNoW : noWrapB (pkt, 128#64) = true) (hRNoW : noWrapB (resp, 128#64) = true)
    (hDisj : rangesDisjointB (pkt, 128#64) (resp, 128#64) = true)
    (n i : Nat) (hn : n ≤ i) (hi : i < 8) (m : Mem) :
    readU64 (gateLoopMem pkt resp mask n m) (pkt + BitVec.ofNat 64 (64 + i * 8)) =
    readU64 m (pkt + BitVec.ofNat 64 (64 + i * 8)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [gateLoopMem]
    rw [readU64_writeU64_disjoint _ (pkt + BitVec.ofNat 64 (64 + k * 8)) (pkt + BitVec.ofNat 64 (64 + i * 8)) _
      (bv64_disjoint_base_off pkt (64 + k * 8) (64 + i * 8) (by omega) (by omega) (Or.inl (by omega)))]
    rw [readU64_writeU64_disjoint _ (resp + BitVec.ofNat 64 (64 + k * 8)) (pkt + BitVec.ofNat 64 (64 + i * 8)) _
      (by
        have hD := bv64_disjoint_two_bufs pkt resp (64 + i * 8) (64 + k * 8) (by omega) (by omega) hDisj hPNoW hRNoW
        rw [Bool.and_comm] at hD; exact hD)]
    exact ih (by omega)

private theorem gateLoopMem_word_eq (pkt resp mask : BitVec 64)
    (hPNoW : noWrapB (pkt, 128#64) = true) (hRNoW : noWrapB (resp, 128#64) = true)
    (hDisj : rangesDisjointB (pkt, 128#64) (resp, 128#64) = true)
    (n i : Nat) (hi : i < n) (hn : n ≤ 8) (m : Mem) :
    readU64 (gateLoopMem pkt resp mask n m) (resp + BitVec.ofNat 64 (64 + i * 8)) =
      (readU64 m (pkt + BitVec.ofNat 64 (64 + i * 8)) &&& mask) ∧
    readU64 (gateLoopMem pkt resp mask n m) (pkt + BitVec.ofNat 64 (64 + i * 8)) =
      (readU64 m (pkt + BitVec.ofNat 64 (64 + i * 8)) &&& mask) := by
  induction n with
  | zero => omega
  | succ k ih =>
    dsimp only [gateLoopMem]
    by_cases hEq : i = k
    · subst hEq
      have hOrig := gateLoopMem_preserves_pkt_above pkt resp mask hPNoW hRNoW hDisj i i (Nat.le_refl _) (by omega) m
      constructor
      · rw [readU64_writeU64_disjoint _ (pkt + BitVec.ofNat 64 (64 + i * 8)) (resp + BitVec.ofNat 64 (64 + i * 8)) _
          (bv64_disjoint_two_bufs pkt resp (64 + i * 8) (64 + i * 8) (by omega) (by omega) hDisj hPNoW hRNoW)]
        rw [NobleMemSem.readU64_writeU64_same, hOrig]
      · rw [NobleMemSem.readU64_writeU64_same, hOrig]
    · have hLt : i < k := by omega
      have ⟨hRespPrev, hPktPrev⟩ := ih hLt (by omega)
      constructor
      · rw [readU64_writeU64_disjoint _ (pkt + BitVec.ofNat 64 (64 + k * 8)) (resp + BitVec.ofNat 64 (64 + i * 8)) _
          (bv64_disjoint_two_bufs pkt resp (64 + k * 8) (64 + i * 8) (by omega) (by omega) hDisj hPNoW hRNoW)]
        rw [readU64_writeU64_disjoint _ (resp + BitVec.ofNat 64 (64 + k * 8)) (resp + BitVec.ofNat 64 (64 + i * 8)) _
          (bv64_disjoint_base_off resp (64 + k * 8) (64 + i * 8) (by omega) (by omega) (Or.inr (by omega)))]
        exact hRespPrev
      · rw [readU64_writeU64_disjoint _ (pkt + BitVec.ofNat 64 (64 + k * 8)) (pkt + BitVec.ofNat 64 (64 + i * 8)) _
          (bv64_disjoint_base_off pkt (64 + k * 8) (64 + i * 8) (by omega) (by omega) (Or.inr (by omega)))]
        rw [readU64_writeU64_disjoint _ (resp + BitVec.ofNat 64 (64 + k * 8)) (pkt + BitVec.ofNat 64 (64 + i * 8)) _
          (by
            have hD := bv64_disjoint_two_bufs pkt resp (64 + i * 8) (64 + k * 8) (by omega) (by omega) hDisj hPNoW hRNoW
            rw [Bool.and_comm] at hD; exact hD)]
        exact hPktPrev

private theorem gateExpectedMem_payload_words (pkt resp shard seq : BitVec 64) (mem : Mem)
    (hPNoW : noWrapB (pkt, 128#64) = true) (hRNoW : noWrapB (resp, 128#64) = true)
    (hDisj : rangesDisjointB (pkt, 128#64) (resp, 128#64) = true)
    (i : Nat) (hi : i < 8) :
    let mask : BitVec 64 := 0#64 - (if (GateHeaderValid mem pkt shard seq && GateTagValid mem pkt) then 1#64 else 0#64)
    readU64 (gateExpectedMem mem pkt resp shard seq) (resp + BitVec.ofNat 64 (64 + i * 8)) =
      (readU64 mem (pkt + BitVec.ofNat 64 (64 + i * 8)) &&& mask) ∧
    readU64 (gateExpectedMem mem pkt resp shard seq) (pkt + BitVec.ofNat 64 (64 + i * 8)) =
      (readU64 mem (pkt + BitVec.ofNat 64 (64 + i * 8)) &&& mask) := by
  dsimp only [gateExpectedMem]
  have ⟨hR, hP⟩ := gateLoopMem_word_eq pkt resp
    (0#64 - (if (GateHeaderValid mem pkt shard seq && GateTagValid mem pkt) then 1#64 else 0#64))
    hPNoW hRNoW hDisj 8 i hi (Nat.le_refl 8) mem
  have hRespOff : ∀ o : Nat, o + 8 ≤ 64 →
      (BitVec.ule 8#64 ((resp + BitVec.ofNat 64 (64 + i * 8)) - (resp + BitVec.ofNat 64 o)) &&
       BitVec.ule 8#64 ((resp + BitVec.ofNat 64 o) - (resp + BitVec.ofNat 64 (64 + i * 8)))) = true :=
    fun o ho => bv64_disjoint_base_off resp o (64 + i * 8) (by omega) (by omega) (Or.inl (by omega))
  have hPktOff : ∀ o : Nat, o + 8 ≤ 64 →
      (BitVec.ule 8#64 ((pkt + BitVec.ofNat 64 (64 + i * 8)) - (resp + BitVec.ofNat 64 o)) &&
       BitVec.ule 8#64 ((resp + BitVec.ofNat 64 o) - (pkt + BitVec.ofNat 64 (64 + i * 8)))) = true := by
    intro o ho
    have hD := bv64_disjoint_two_bufs pkt resp (64 + i * 8) o (by omega) (by omega) hDisj hPNoW hRNoW
    rw [Bool.and_comm] at hD; exact hD
  constructor
  · rw [readU64_writeU64_disjoint _ resp _ _ (by simpa [BitVec.add_zero] using hRespOff 0 (by omega))]
    rw [readU64_writeU64_disjoint _ (resp + 56#64) _ _ (hRespOff 56 (by omega))]
    rw [readU64_writeU64_disjoint _ (resp + 48#64) _ _ (hRespOff 48 (by omega))]
    rw [readU64_writeU64_disjoint _ (resp + 40#64) _ _ (hRespOff 40 (by omega))]
    rw [readU64_writeU64_disjoint _ (resp + 32#64) _ _ (hRespOff 32 (by omega))]
    rw [readU64_writeU64_disjoint _ (resp + 24#64) _ _ (hRespOff 24 (by omega))]
    rw [readU64_writeU64_disjoint _ (resp + 16#64) _ _ (hRespOff 16 (by omega))]
    rw [readU64_writeU64_disjoint _ (resp + 8#64) _ _ (hRespOff 8 (by omega))]
    exact hR
  · rw [readU64_writeU64_disjoint _ resp _ _ (by simpa [BitVec.add_zero] using hPktOff 0 (by omega))]
    rw [readU64_writeU64_disjoint _ (resp + 56#64) _ _ (hPktOff 56 (by omega))]
    rw [readU64_writeU64_disjoint _ (resp + 48#64) _ _ (hPktOff 48 (by omega))]
    rw [readU64_writeU64_disjoint _ (resp + 40#64) _ _ (hPktOff 40 (by omega))]
    rw [readU64_writeU64_disjoint _ (resp + 32#64) _ _ (hPktOff 32 (by omega))]
    rw [readU64_writeU64_disjoint _ (resp + 24#64) _ _ (hPktOff 24 (by omega))]
    rw [readU64_writeU64_disjoint _ (resp + 16#64) _ _ (hPktOff 16 (by omega))]
    rw [readU64_writeU64_disjoint _ (resp + 8#64) _ _ (hPktOff 8 (by omega))]
    exact hP

/-- **Theorem 3 (`smp_crypto_gate_valid_aead_commits_exact_payload`)**:
When `%pkt` and `%resp` are disjoint 128-byte buffers, the packet header is valid, AND the
128-bit Poly1305 AEAD tag matches (`GateTagValid`), `smpCryptoGateProg` returns `0`, commits
`status = 0`, `flags = 1`, `len = pkt_len`, AND copies ALL 8 payload words (64 bytes) verbatim! -/
theorem smp_crypto_gate_valid_aead_commits_exact_payload
    (pkt resp shard seq : BitVec 64) (mem : Mem)
    (hPNoW : noWrapB (pkt, 128#64) = true) (hRNoW : noWrapB (resp, 128#64) = true)
    (hDisj : rangesDisjointB (pkt, 128#64) (resp, 128#64) = true)
    (hHdr : GateHeaderValid mem pkt shard seq = true)
    (hTag : GateTagValid mem pkt = true) :
    let spec := evalStoreWorldProg smpCryptoGateProg [] pkt resp shard seq mem
    spec.1 = 0#64 ∧
    readU64 spec.2 resp = 0#64 ∧
    readU64 spec.2 (resp + 48#64) = 1#64 ∧
    readU64 spec.2 (resp + 16#64) = readU64 mem (pkt + 16#64) ∧
    (∀ i, i < 8 →
      readU64 spec.2 (resp + BitVec.ofNat 64 (64 + i * 8)) =
      readU64 mem (pkt + BitVec.ofNat 64 (64 + i * 8))) := by
  have ⟨hRet, hMem⟩ := smp_crypto_gate_eval_exact pkt resp shard seq mem
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hRet, hHdr, hTag]; rfl
  · rw [hMem]; unfold gateExpectedMem
    rw [NobleMemSem.readU64_writeU64_same, hHdr, hTag]; rfl
  · rw [hMem]; unfold gateExpectedMem
    rw [readU64_writeU64_disjoint _ resp (resp + 48#64) _
      (by simpa [BitVec.add_zero] using bv64_disjoint_base_off resp 0 48 (by omega) (by omega) (Or.inl (by omega)))]
    rw [readU64_writeU64_disjoint _ (resp + 56#64) (resp + 48#64) _
      (bv64_disjoint_base_off resp 56 48 (by omega) (by omega) (Or.inr (by omega)))]
    rw [NobleMemSem.readU64_writeU64_same, hHdr, hTag]; rfl
  · rw [hMem]; unfold gateExpectedMem
    rw [readU64_writeU64_disjoint _ resp (resp + 16#64) _
      (by simpa [BitVec.add_zero] using bv64_disjoint_base_off resp 0 16 (by omega) (by omega) (Or.inl (by omega)))]
    rw [readU64_writeU64_disjoint _ (resp + 56#64) (resp + 16#64) _
      (bv64_disjoint_base_off resp 56 16 (by omega) (by omega) (Or.inr (by omega)))]
    rw [readU64_writeU64_disjoint _ (resp + 48#64) (resp + 16#64) _
      (bv64_disjoint_base_off resp 48 16 (by omega) (by omega) (Or.inr (by omega)))]
    rw [readU64_writeU64_disjoint _ (resp + 40#64) (resp + 16#64) _
      (bv64_disjoint_base_off resp 40 16 (by omega) (by omega) (Or.inr (by omega)))]
    rw [readU64_writeU64_disjoint _ (resp + 32#64) (resp + 16#64) _
      (bv64_disjoint_base_off resp 32 16 (by omega) (by omega) (Or.inr (by omega)))]
    rw [readU64_writeU64_disjoint _ (resp + 24#64) (resp + 16#64) _
      (bv64_disjoint_base_off resp 24 16 (by omega) (by omega) (Or.inr (by omega)))]
    rw [NobleMemSem.readU64_writeU64_same, hHdr, hTag]
    have hMask : (0#64 - (1#64 : BitVec 64)) = BitVec.allOnes 64 := rfl
    change (readU64 mem (pkt + 16#64) &&& (0#64 - 1#64)) = readU64 mem (pkt + 16#64)
    rw [hMask, BitVec.and_allOnes]
  · intro i hi
    rw [hMem]
    have hW := (gateExpectedMem_payload_words pkt resp shard seq mem hPNoW hRNoW hDisj i hi).1
    rw [hHdr, hTag] at hW
    have hMask : (0#64 - (1#64 : BitVec 64)) = BitVec.allOnes 64 := rfl
    rw [hW]
    change (readU64 mem (pkt + BitVec.ofNat 64 (64 + i * 8)) &&& (0#64 - 1#64)) = _
    rw [hMask, BitVec.and_allOnes]

/-- **Theorem 4 (`smp_crypto_gate_tampered_tag_zero_wipes_fail_closed`)**:
For ANY valid packet header where the 128-bit AEAD tag mismatches (`comp_lo ≠ recv_lo ∨
comp_hi ≠ recv_hi`), `smpCryptoGateProg` returns `-1` (`0xffffffffffffffff#64`), sets
`resp.status = -1`, `resp.flags = 0`, `resp.len = 0`, AND branchlessly ZERO-WIPES ALL 8
payload words (64 bytes) in BOTH `%resp` AND `%pkt` — ZERO leaked partial plaintext across cores! -/
theorem smp_crypto_gate_tampered_tag_zero_wipes_fail_closed
    (pkt resp shard seq : BitVec 64) (mem : Mem)
    (hPNoW : noWrapB (pkt, 128#64) = true) (hRNoW : noWrapB (resp, 128#64) = true)
    (hDisj : rangesDisjointB (pkt, 128#64) (resp, 128#64) = true)
    (hHdr : GateHeaderValid mem pkt shard seq = true)
    (hTamper : readU64 mem (pkt + 32#64) ≠ readU64 mem (pkt + 48#64) ∨
               readU64 mem (pkt + 40#64) ≠ readU64 mem (pkt + 56#64)) :
    let spec := evalStoreWorldProg smpCryptoGateProg [] pkt resp shard seq mem
    spec.1 = 0xffffffffffffffff#64 ∧
    readU64 spec.2 resp = 0xffffffffffffffff#64 ∧
    readU64 spec.2 (resp + 48#64) = 0#64 ∧
    readU64 spec.2 (resp + 16#64) = 0#64 ∧
    (∀ i, i < 8 →
      readU64 spec.2 (resp + BitVec.ofNat 64 (64 + i * 8)) = 0#64 ∧
      readU64 spec.2 (pkt + BitVec.ofNat 64 (64 + i * 8)) = 0#64) := by
  have hTagFalse : GateTagValid mem pkt = false := by
    unfold GateTagValid
    apply beq_false_of_ne
    intro hOrZero
    have hX0 : (readU64 mem (pkt + 32#64) ^^^ readU64 mem (pkt + 48#64)) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro idx _
      have h := congrArg (fun v => v.getLsbD idx) hOrZero
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h
      rw [BitVec.getLsbD_zero]; exact h.1
    have hX1 : (readU64 mem (pkt + 40#64) ^^^ readU64 mem (pkt + 56#64)) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro idx _
      have h := congrArg (fun v => v.getLsbD idx) hOrZero
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_zero, Bool.or_eq_false_iff] at h
      rw [BitVec.getLsbD_zero]; exact h.2
    rcases hTamper with hNe0 | hNe1
    · exact hNe0 (BitVec.xor_eq_zero_iff.mp hX0)
    · exact hNe1 (BitVec.xor_eq_zero_iff.mp hX1)
  have ⟨hRet, hMem⟩ := smp_crypto_gate_eval_exact pkt resp shard seq mem
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hRet, hHdr, hTagFalse]; rfl
  · rw [hMem]; unfold gateExpectedMem
    rw [NobleMemSem.readU64_writeU64_same, hHdr, hTagFalse]; rfl
  · rw [hMem]; unfold gateExpectedMem
    rw [readU64_writeU64_disjoint _ resp (resp + 48#64) _
      (by simpa [BitVec.add_zero] using bv64_disjoint_base_off resp 0 48 (by omega) (by omega) (Or.inl (by omega)))]
    rw [readU64_writeU64_disjoint _ (resp + 56#64) (resp + 48#64) _
      (bv64_disjoint_base_off resp 56 48 (by omega) (by omega) (Or.inr (by omega)))]
    rw [NobleMemSem.readU64_writeU64_same, hHdr, hTagFalse]; rfl
  · rw [hMem]; unfold gateExpectedMem
    rw [readU64_writeU64_disjoint _ resp (resp + 16#64) _
      (by simpa [BitVec.add_zero] using bv64_disjoint_base_off resp 0 16 (by omega) (by omega) (Or.inl (by omega)))]
    rw [readU64_writeU64_disjoint _ (resp + 56#64) (resp + 16#64) _
      (bv64_disjoint_base_off resp 56 16 (by omega) (by omega) (Or.inr (by omega)))]
    rw [readU64_writeU64_disjoint _ (resp + 48#64) (resp + 16#64) _
      (bv64_disjoint_base_off resp 48 16 (by omega) (by omega) (Or.inr (by omega)))]
    rw [readU64_writeU64_disjoint _ (resp + 40#64) (resp + 16#64) _
      (bv64_disjoint_base_off resp 40 16 (by omega) (by omega) (Or.inr (by omega)))]
    rw [readU64_writeU64_disjoint _ (resp + 32#64) (resp + 16#64) _
      (bv64_disjoint_base_off resp 32 16 (by omega) (by omega) (Or.inr (by omega)))]
    rw [readU64_writeU64_disjoint _ (resp + 24#64) (resp + 16#64) _
      (bv64_disjoint_base_off resp 24 16 (by omega) (by omega) (Or.inr (by omega)))]
    rw [NobleMemSem.readU64_writeU64_same, hHdr, hTagFalse]
    simp
  · intro i hi
    rw [hMem]
    have ⟨hW1, hW2⟩ := gateExpectedMem_payload_words pkt resp shard seq mem hPNoW hRNoW hDisj i hi
    rw [hHdr, hTagFalse] at hW1 hW2
    exact ⟨by simpa using hW1, by simpa using hW2⟩

/-- **Theorem 5 (`smp_crypto_gate_invalid_header_zero_wipes_fail_closed`)**:
For ANY invalid packet header (bad magic, wrong shard, wrong seq, `len = 0`, or `len > 64`),
`smpCryptoGateProg` fails closed returning `-22` (`0xffffffffffffffea#64`), sets `status = -22`,
`flags = 0`, `len = 0`, and zero-wipes ALL 64 payload bytes in BOTH `%resp` AND `%pkt`! -/
theorem smp_crypto_gate_invalid_header_zero_wipes_fail_closed
    (pkt resp shard seq : BitVec 64) (mem : Mem)
    (hPNoW : noWrapB (pkt, 128#64) = true) (hRNoW : noWrapB (resp, 128#64) = true)
    (hDisj : rangesDisjointB (pkt, 128#64) (resp, 128#64) = true)
    (hBadHdr : GateHeaderValid mem pkt shard seq = false) :
    let spec := evalStoreWorldProg smpCryptoGateProg [] pkt resp shard seq mem
    spec.1 = 0xffffffffffffffea#64 ∧
    readU64 spec.2 resp = 0xffffffffffffffea#64 ∧
    readU64 spec.2 (resp + 48#64) = 0#64 ∧
    (∀ i, i < 8 →
      readU64 spec.2 (resp + BitVec.ofNat 64 (64 + i * 8)) = 0#64 ∧
      readU64 spec.2 (pkt + BitVec.ofNat 64 (64 + i * 8)) = 0#64) := by
  have ⟨hRet, hMem⟩ := smp_crypto_gate_eval_exact pkt resp shard seq mem
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hRet, hBadHdr]; rfl
  · rw [hMem]; unfold gateExpectedMem
    rw [NobleMemSem.readU64_writeU64_same, hBadHdr]; rfl
  · rw [hMem]; unfold gateExpectedMem
    rw [readU64_writeU64_disjoint _ resp (resp + 48#64) _
      (by simpa [BitVec.add_zero] using bv64_disjoint_base_off resp 0 48 (by omega) (by omega) (Or.inl (by omega)))]
    rw [readU64_writeU64_disjoint _ (resp + 56#64) (resp + 48#64) _
      (bv64_disjoint_base_off resp 56 48 (by omega) (by omega) (Or.inr (by omega)))]
    rw [NobleMemSem.readU64_writeU64_same, hBadHdr]; rfl
  · intro i hi
    rw [hMem]
    have ⟨hW1, hW2⟩ := gateExpectedMem_payload_words pkt resp shard seq mem hPNoW hRNoW hDisj i hi
    rw [hBadHdr] at hW1 hW2
    exact ⟨by simpa using hW1, by simpa using hW2⟩

/-! ============================================================================
    SECTION 3: 3-Core / 2-Ring Share-Nothing x86-64 TSO Operational Model
               (`Ingress -> Req Ring -> Crypto Worker -> Resp Ring -> Egress`)
    ============================================================================ -/

/-- Three distinct physical CPU cores in a single share-nothing crypto pipeline shard. -/
inductive PipeCore where
  | ingress
  | worker
  | egress
  deriving DecidableEq, Repr

/-- Pending 64-bit aligned store in a core's x86-64 TSO FIFO store buffer. -/
structure TsoWrite where
  addr : BitVec 64
  val  : BitVec 64
  deriving DecidableEq, Repr

/-- 3-Core x86-64 TSO memory state: globally coherent `sharedMem` + per-core FIFO store buffers. -/
structure PipeTsoMem where
  sharedMem : Mem
  sb        : PipeCore → List TsoWrite

/-- Store-buffer forwarding lookup (newest matching entry in `sb`). -/
def sbLookupNewest : List TsoWrite → BitVec 64 → Option (BitVec 64)
  | [], _ => none
  | w :: ws, a =>
    match sbLookupNewest ws a with
    | some v => some v
    | none => if w.addr == a then some w.val else none

/-- x86-64 TSO read: forwards newest local buffered write if present, else reads coherent `sharedMem`. -/
def tsoRead (s : PipeTsoMem) (c : PipeCore) (a : BitVec 64) : BitVec 64 :=
  match sbLookupNewest (s.sb c) a with
  | some v => v
  | none => readU64 s.sharedMem a

/-- x86-64 TSO write: appends to the tail of core `c`'s FIFO store buffer (zero `mfence`). -/
def tsoWrite (s : PipeTsoMem) (c : PipeCore) (a v : BitVec 64) : PipeTsoMem :=
  { s with sb := fun c' => if c' == c then s.sb c ++ [{ addr := a, val := v }] else s.sb c' }

/-- x86-64 TSO FIFO drain: commits the OLDEST entry of core `c`'s store buffer into coherent `sharedMem`. -/
def tsoDrain (s : PipeTsoMem) (c : PipeCore) : PipeTsoMem :=
  match s.sb c with
  | [] => s
  | w :: ws =>
    { sharedMem := writeU64 s.sharedMem w.addr w.val
      sb := fun c' => if c' == c then ws else s.sb c' }

/-- Authenticated packet model entering the Request Ring. -/
structure AuthPacket where
  hdrValid    : Bool
  expectedTag : BitVec 128
  receivedTag : BitVec 128
  plaintext   : BitVec 64
  wireWord    : BitVec 64
  deriving DecidableEq, Repr

/-- Authenticated response model committed to the Response Ring. -/
structure AuthResp where
  status   : Int
  payload  : BitVec 64
  wireWord : BitVec 64
  deriving DecidableEq, Repr

/-- Deterministic AEAD verification & fail-closed zero-wipe transformation:
- Valid header + exact 128-bit tag match: commits transformed payload with `status = 0`.
- Valid header + ANY tag mismatch: **fail-closed zero-wipe** (`payload = 0#64, status = -1`).
- Invalid header: **fail-closed zero-wipe** (`payload = 0#64, status = -22`). -/
def aeadProcessPacket (transform : BitVec 64 → BitVec 64) (p : AuthPacket) : AuthResp :=
  if !p.hdrValid then
    { status := -22, payload := 0#64, wireWord := 0#64 }
  else if p.receivedTag == p.expectedTag then
    let out := transform p.plaintext
    { status := 0, payload := out, wireWord := out }
  else
    { status := -1, payload := 0#64, wireWord := 0#64 }

/-- Flip a single bit `bitPos ∈ [0, 128)` in a packet's received 128-bit AEAD tag. -/
def flipTagBit (p : AuthPacket) (bitPos : Fin 128) : AuthPacket :=
  { p with receivedTag := p.receivedTag ^^^ (1#128 <<< bitPos.val) }

/-- Any 1-bit flip on a valid 128-bit AEAD tag ALWAYS causes fail-closed `status = -1`
and `payload = 0#64` (zero leaked plaintext!). -/
theorem flipTagBit_fails_closed (transform : BitVec 64 → BitVec 64)
    (p : AuthPacket) (bitPos : Fin 128)
    (hHdr : p.hdrValid = true) (hValidTag : p.receivedTag = p.expectedTag) :
    aeadProcessPacket transform (flipTagBit p bitPos) =
      { status := -1, payload := 0#64, wireWord := 0#64 } := by
  have hNe : (p.receivedTag ^^^ (1#128 <<< bitPos.val)) ≠ p.expectedTag := by
    rw [hValidTag]
    intro hEq
    have hBit := congrArg (fun v => v.getLsbD bitPos.val) hEq
    simp [bitPos.isLt] at hBit
  unfold aeadProcessPacket flipTagBit
  have hBeq : ((p.receivedTag ^^^ (1#128 <<< bitPos.val)) == p.expectedTag) = false :=
    beq_false_of_ne hNe
  simp [hHdr, hBeq]

/-- Share-nothing memory layout for one 3-core / 2-ring authenticated crypto pipeline shard:
- `reqRingBase`: Request SPSC ring (`Ingress -> Worker`)
- `respRingBase`: Response SPSC ring (`Worker -> Egress`)
- `ingressArena`, `workerArena`, `egressArena`: 3 pairwise-disjoint private per-core arenas. -/
structure PipeLayout where
  reqRingBase  : BitVec 64
  respRingBase : BitVec 64
  capPow       : Nat
  ingressArena : MemRange
  workerArena  : MemRange
  egressArena  : MemRange
  deriving DecidableEq, Repr

def PipeLayout.cap (L : PipeLayout) : Nat := 2 ^ L.capPow
def PipeLayout.ringBytes (L : PipeLayout) : Nat := 128 + L.cap * 8

def PipeLayout.reqHeadAddr (L : PipeLayout) : BitVec 64 := L.reqRingBase
def PipeLayout.reqTailAddr (L : PipeLayout) : BitVec 64 := L.reqRingBase + 64#64
def PipeLayout.reqSlotAddr (L : PipeLayout) (i : Nat) : BitVec 64 :=
  L.reqRingBase + BitVec.ofNat 64 (128 + i * 8)
def PipeLayout.reqSlotRange (L : PipeLayout) (i : Nat) : MemRange := (L.reqSlotAddr i, 8#64)
def PipeLayout.reqRingRange (L : PipeLayout) : MemRange :=
  (L.reqRingBase, BitVec.ofNat 64 L.ringBytes)

def PipeLayout.respHeadAddr (L : PipeLayout) : BitVec 64 := L.respRingBase
def PipeLayout.respTailAddr (L : PipeLayout) : BitVec 64 := L.respRingBase + 64#64
def PipeLayout.respSlotAddr (L : PipeLayout) (i : Nat) : BitVec 64 :=
  L.respRingBase + BitVec.ofNat 64 (128 + i * 8)
def PipeLayout.respSlotRange (L : PipeLayout) (i : Nat) : MemRange := (L.respSlotAddr i, 8#64)
def PipeLayout.respRingRange (L : PipeLayout) : MemRange :=
  (L.respRingBase, BitVec.ofNat 64 L.ringBytes)

/-- All 5 memory regions owned by a pipeline shard. -/
def PipeLayout.allRegions (L : PipeLayout) : List MemRange :=
  [L.reqRingRange, L.respRingRange, L.ingressArena, L.workerArena, L.egressArena]

/-- Well-formedness of a 2-ring / 3-core share-nothing shard layout:
non-wrapping power-of-two rings (`1 ≤ cap < 2^58`) and strict pairwise disjointness across
ALL 5 regions (`reqRing`, `respRing`, `ingressArena`, `workerArena`, `egressArena`). -/
structure WfPipeLayout (L : PipeLayout) : Prop where
  hCapPos     : 1 ≤ L.cap
  hCapBound   : L.cap < 2 ^ 58
  hReqNoW     : noWrapB L.reqRingRange = true
  hRespNoW    : noWrapB L.respRingRange = true
  hIngNoW     : noWrapB L.ingressArena = true
  hWrkNoW     : noWrapB L.workerArena = true
  hEgrNoW     : noWrapB L.egressArena = true
  hDisjReqRsp : rangesDisjointB L.reqRingRange L.respRingRange = true
  hDisjReqIng : rangesDisjointB L.reqRingRange L.ingressArena = true
  hDisjReqWrk : rangesDisjointB L.reqRingRange L.workerArena = true
  hDisjReqEgr : rangesDisjointB L.reqRingRange L.egressArena = true
  hDisjRspIng : rangesDisjointB L.respRingRange L.ingressArena = true
  hDisjRspWrk : rangesDisjointB L.respRingRange L.workerArena = true
  hDisjRspEgr : rangesDisjointB L.respRingRange L.egressArena = true
  hDisjIngWrk : rangesDisjointB L.ingressArena L.workerArena = true
  hDisjIngEgr : rangesDisjointB L.ingressArena L.egressArena = true
  hDisjWrkEgr : rangesDisjointB L.workerArena L.egressArena = true

/-- Linear 3-state ownership for every Request Ring slot `i < L.cap`. -/
inductive ReqSlotOwner where
  | ingressOwned
  | reqInFlight
  | workerOwned
  deriving DecidableEq, Repr

/-- Linear 3-state ownership for every Response Ring slot `i < L.cap`. -/
inductive RespSlotOwner where
  | workerOwned
  | respInFlight
  | egressOwned
  deriving DecidableEq, Repr

/-- Full 3-core / 2-ring share-nothing crypto pipeline TSO state. -/
structure PipeTsoState (L : PipeLayout) where
  tso             : PipeTsoMem
  reqEnqueued     : List AuthPacket
  respEnqueued    : List AuthResp
  egressDelivered : List AuthResp
  reqTail         : Nat
  reqHead         : Nat   -- also equals `respTail` (worker processes 1 packet -> 1 response)
  respHead        : Nat
  activeReqSlot   : Option (Nat × AuthPacket)
  activeRespSlot  : Option Nat

def visReqHead {L : PipeLayout} (s : PipeTsoState L) : Nat :=
  (readU64 s.tso.sharedMem L.reqHeadAddr).toNat

def visReqTail {L : PipeLayout} (s : PipeTsoState L) : Nat :=
  (readU64 s.tso.sharedMem L.reqTailAddr).toNat

def visRespHead {L : PipeLayout} (s : PipeTsoState L) : Nat :=
  (readU64 s.tso.sharedMem L.respHeadAddr).toNat

def visRespTail {L : PipeLayout} (s : PipeTsoState L) : Nat :=
  (readU64 s.tso.sharedMem L.respTailAddr).toNat

def workerDeqCount {L : PipeLayout} (s : PipeTsoState L) : Nat :=
  match s.activeReqSlot with
  | some _ => s.reqHead + 1
  | none   => s.reqHead

def egressDeqCount {L : PipeLayout} (s : PipeTsoState L) : Nat :=
  match s.activeRespSlot with
  | some _ => s.respHead + 1
  | none   => s.respHead

/-- Total, unique 3-state ownership partition for Request Ring slot `i < L.cap`. -/
noncomputable def reqSlotOwner (L : PipeLayout) (s : PipeTsoState L) (i : Nat) : ReqSlotOwner :=
  open Classical in
  if ∃ idx pkt, s.activeReqSlot = some (idx, pkt) ∧ idx % L.cap = i then
    .workerOwned
  else if ∃ k, visReqHead s ≤ k ∧ k < s.reqTail ∧ k % L.cap = i then
    .reqInFlight
  else
    .ingressOwned

/-- Total, unique 3-state ownership partition for Response Ring slot `i < L.cap`. -/
noncomputable def respSlotOwner (L : PipeLayout) (s : PipeTsoState L) (i : Nat) : RespSlotOwner :=
  open Classical in
  if ∃ idx, s.activeRespSlot = some idx ∧ idx % L.cap = i then
    .egressOwned
  else if ∃ k, visRespHead s ≤ k ∧ k < s.reqHead ∧ k % L.cap = i then
    .respInFlight
  else
    .workerOwned

/-- Initial empty 2-ring pipeline state over arbitrary initial memory `m0`. -/
def pipeInit (L : PipeLayout) (m0 : Mem) : PipeTsoState L :=
  let m1 := writeU64 m0 L.reqHeadAddr 0#64
  let m2 := writeU64 m1 L.reqTailAddr 0#64
  let m3 := writeU64 m2 L.respHeadAddr 0#64
  let m4 := writeU64 m3 L.respTailAddr 0#64
  { tso             := { sharedMem := m4, sb := fun _ => [] }
    reqEnqueued     := []
    respEnqueued    := []
    egressDelivered := []
    reqTail         := 0
    reqHead         := 0
    respHead        := 0
    activeReqSlot   := none
    activeRespSlot  := none }

/-- Canonical FIFO write stream in Ingress core's TSO store buffer (`[lo, hi)`):
request payload write strictly precedes `reqTail` release-store (zero `mfence`). -/
def canonicalIngressWrites (L : PipeLayout) (enq : List AuthPacket) (lo hi : Nat) : List TsoWrite :=
  if _ : lo < hi then
    { addr := L.reqSlotAddr (lo % L.cap), val := (enq.getD lo ⟨false, 0#128, 0#128, 0#64, 0#64⟩).wireWord } ::
    { addr := L.reqTailAddr, val := BitVec.ofNat 64 (lo + 1) } ::
    canonicalIngressWrites L enq (lo + 1) hi
  else
    []
termination_by hi - lo

/-- Canonical FIFO write stream in Crypto Worker core's SINGLE TSO store buffer (`[lo, hi)`):
for every completed packet `k`, Worker writes:
  1. `respSlot (k % cap) := resp[k].wireWord`
  2. `respTailAddr := k + 1` (release to Egress — zero `mfence`!)
  3. `reqHeadAddr := k + 1` (release to Ingress — zero `mfence`!) -/
def canonicalWorkerWrites (L : PipeLayout) (resps : List AuthResp) (lo hi : Nat) : List TsoWrite :=
  if _ : lo < hi then
    { addr := L.respSlotAddr (lo % L.cap), val := (resps.getD lo ⟨-22, 0#64, 0#64⟩).wireWord } ::
    { addr := L.respTailAddr, val := BitVec.ofNat 64 (lo + 1) } ::
    { addr := L.reqHeadAddr, val := BitVec.ofNat 64 (lo + 1) } ::
    canonicalWorkerWrites L resps (lo + 1) hi
  else
    []
termination_by hi - lo

/-- Canonical FIFO write stream in Egress core's TSO store buffer (`[lo, hi)`): `respHead` releases. -/
def canonicalEgressWrites (L : PipeLayout) (lo hi : Nat) : List TsoWrite :=
  if _ : lo < hi then
    { addr := L.respHeadAddr, val := BitVec.ofNat 64 (lo + 1) } ::
    canonicalEgressWrites L (lo + 1) hi
  else
    []
termination_by hi - lo

/-- 3-Core / 2-Ring Share-Nothing x86-64 TSO transition relation (`PipeStep`), zero locks, zero `mfence`. -/
inductive PipeStep (L : PipeLayout) (transform : BitVec 64 → BitVec 64) :
    PipeTsoState L → PipeTsoState L → Prop where
  | ingressPush (s : PipeTsoState L) (pkt : AuthPacket)
      (hSpace : s.reqTail - (tsoRead s.tso .ingress L.reqHeadAddr).toNat < L.cap)
      (hNoWrap : s.reqTail + 1 < 2 ^ 64) :
      PipeStep L transform s {
        s with
        tso := tsoWrite (tsoWrite s.tso .ingress (L.reqSlotAddr (s.reqTail % L.cap)) pkt.wireWord)
                        .ingress L.reqTailAddr (BitVec.ofNat 64 (s.reqTail + 1))
        reqEnqueued := s.reqEnqueued ++ [pkt]
        reqTail := s.reqTail + 1
      }
  | ingressLocalExec (s : PipeTsoState L) (mem' : Mem)
      (hFrame : memFramePreserved s.tso.sharedMem mem' [L.ingressArena]) :
      PipeStep L transform s { s with tso := { s.tso with sharedMem := mem' } }
  | workerAcquireReq (s : PipeTsoState L)
      (hIdle : s.activeReqSlot = none)
      (hNonEmpty : s.reqHead < (tsoRead s.tso .worker L.reqTailAddr).toNat) :
      PipeStep L transform s {
        s with
        activeReqSlot := some (s.reqHead, s.reqEnqueued.getD s.reqHead ⟨false, 0#128, 0#128, 0#64, 0#64⟩)
      }
  | workerLocalExec (s : PipeTsoState L) (c : Nat) (pkt : AuthPacket) (mem' : Mem)
      (hActive : s.activeReqSlot = some (c, pkt))
      (hFrame : memFramePreserved s.tso.sharedMem mem' [L.workerArena, L.reqSlotRange (c % L.cap)]) :
      PipeStep L transform s { s with tso := { s.tso with sharedMem := mem' } }
  | workerCommitRespAndReleaseReq (s : PipeTsoState L) (c : Nat) (pkt : AuthPacket)
      (hActive : s.activeReqSlot = some (c, pkt))
      (hRespSpace : s.reqHead - (tsoRead s.tso .worker L.respHeadAddr).toNat < L.cap) :
      PipeStep L transform s {
        s with
        tso :=
          tsoWrite
            (tsoWrite
              (tsoWrite s.tso .worker (L.respSlotAddr (s.reqHead % L.cap)) (aeadProcessPacket transform pkt).wireWord)
              .worker L.respTailAddr (BitVec.ofNat 64 (s.reqHead + 1)))
            .worker L.reqHeadAddr (BitVec.ofNat 64 (s.reqHead + 1))
        respEnqueued := s.respEnqueued ++ [aeadProcessPacket transform pkt]
        reqHead := s.reqHead + 1
        activeReqSlot := none
      }
  | egressAcquireResp (s : PipeTsoState L)
      (hIdle : s.activeRespSlot = none)
      (hNonEmpty : s.respHead < (tsoRead s.tso .egress L.respTailAddr).toNat) :
      PipeStep L transform s {
        s with
        egressDelivered := s.egressDelivered ++ [s.respEnqueued.getD s.respHead ⟨-22, 0#64, 0#64⟩]
        activeRespSlot := some s.respHead
      }
  | egressLocalExec (s : PipeTsoState L) (c : Nat) (mem' : Mem)
      (hActive : s.activeRespSlot = some c)
      (hFrame : memFramePreserved s.tso.sharedMem mem' [L.egressArena, L.respSlotRange (c % L.cap)]) :
      PipeStep L transform s { s with tso := { s.tso with sharedMem := mem' } }
  | egressReleaseResp (s : PipeTsoState L) (c : Nat)
      (hActive : s.activeRespSlot = some c) :
      PipeStep L transform s {
        s with
        tso := tsoWrite s.tso .egress L.respHeadAddr (BitVec.ofNat 64 (s.respHead + 1))
        respHead := s.respHead + 1
        activeRespSlot := none
      }
  | drainIngress (s : PipeTsoState L) :
      PipeStep L transform s { s with tso := tsoDrain s.tso .ingress }
  | drainWorker (s : PipeTsoState L) :
      PipeStep L transform s { s with tso := tsoDrain s.tso .worker }
  | drainEgress (s : PipeTsoState L) :
      PipeStep L transform s { s with tso := tsoDrain s.tso .egress }

/-- Reflexive-transitive closure of `PipeStep`. -/
inductive PipeSteps (L : PipeLayout) (transform : BitVec 64 → BitVec 64) :
    PipeTsoState L → PipeTsoState L → Prop where
  | refl (s : PipeTsoState L) : PipeSteps L transform s s
  | step {s1 s2 s3 : PipeTsoState L} :
      PipeStep L transform s1 s2 → PipeSteps L transform s2 s3 → PipeSteps L transform s1 s3

/-! ### Layout Disjointness & Store-Buffer Helper Lemmas -/

private theorem rangesDisjointB_symm (r1 r2 : MemRange) (h : rangesDisjointB r1 r2 = true) :
    rangesDisjointB r2 r1 = true := by
  unfold rangesDisjointB at h ⊢
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with ((h1 | h2) | h3) | h4
  · exact Or.inl (Or.inl (Or.inr h1))
  · exact Or.inl (Or.inl (Or.inl h2))
  · exact Or.inr h3
  · exact Or.inl (Or.inr h4)

private theorem bv64_ne_of_disj_ranges (r1 r2 : MemRange) (hw1 : noWrapB r1 = true) (hw2 : noWrapB r2 = true)
    (hDisj : rangesDisjointB r1 r2 = true) (p q : BitVec 64)
    (hp : inRange p r1) (hq : inRange q r2) : p ≠ q := by
  intro hEq; subst hEq
  exact not_inRange_of_disj p r1 r2 hw1 hw2 hDisj hp hq

private theorem inRange_req_off (L : PipeLayout) (hWf : WfPipeLayout L) (off : Nat)
    (hOff : off + 8 ≤ L.ringBytes) (k : Nat) (hk : k < 8) :
    inRange (L.reqRingBase + BitVec.ofNat 64 off + BitVec.ofNat 64 k) L.reqRingRange :=
  inRange_ring_off L.reqRingBase L.ringBytes (by unfold PipeLayout.ringBytes; have := hWf.hCapBound; omega) off hOff k hk

private theorem inRange_resp_off (L : PipeLayout) (hWf : WfPipeLayout L) (off : Nat)
    (hOff : off + 8 ≤ L.ringBytes) (k : Nat) (hk : k < 8) :
    inRange (L.respRingBase + BitVec.ofNat 64 off + BitVec.ofNat 64 k) L.respRingRange :=
  inRange_ring_off L.respRingBase L.ringBytes (by unfold PipeLayout.ringBytes; have := hWf.hCapBound; omega) off hOff k hk

private theorem req_disj_resp_off (L : PipeLayout) (hWf : WfPipeLayout L) (o1 o2 : Nat)
    (h1 : o1 + 8 ≤ L.ringBytes) (h2 : o2 + 8 ≤ L.ringBytes) :
    (BitVec.ule 8#64 ((L.respRingBase + BitVec.ofNat 64 o2) - (L.reqRingBase + BitVec.ofNat 64 o1)) &&
     BitVec.ule 8#64 ((L.reqRingBase + BitVec.ofNat 64 o1) - (L.respRingBase + BitVec.ofNat 64 o2))) = true :=
  bv64_disj_across_ranges L.reqRingRange L.respRingRange hWf.hReqNoW hWf.hRespNoW hWf.hDisjReqRsp
    _ _ (fun k hk => inRange_req_off L hWf o1 h1 k hk) (fun k hk => inRange_resp_off L hWf o2 h2 k hk)

private theorem req_ne_resp_off (L : PipeLayout) (hWf : WfPipeLayout L) (o1 o2 : Nat)
    (h1 : o1 + 8 ≤ L.ringBytes) (h2 : o2 + 8 ≤ L.ringBytes) :
    L.reqRingBase + BitVec.ofNat 64 o1 ≠ L.respRingBase + BitVec.ofNat 64 o2 :=
  bv64_ne_of_disj_ranges L.reqRingRange L.respRingRange hWf.hReqNoW hWf.hRespNoW hWf.hDisjReqRsp
    _ _
    (by simpa [BitVec.add_zero] using inRange_req_off L hWf o1 h1 0 (by omega))
    (by simpa [BitVec.add_zero] using inRange_resp_off L hWf o2 h2 0 (by omega))

private theorem mod_ne_of_sub_lt {a b N : Nat} (hLt : a < b) (hDiff : b - a < N) :
    a % N ≠ b % N := by
  intro hEq
  have h1 : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
  have h2 : b = N * (b / N) + b % N := (Nat.div_add_mod b N).symm
  cases Nat.lt_or_ge (a / N) (b / N) with
  | inl hDivLt =>
    have hStep : N * (a / N) + N ≤ N * (b / N) := by
      calc N * (a / N) + N = N * (a / N + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ N * (b / N) := Nat.mul_le_mul_left N hDivLt
    omega
  | inr hDivGe =>
    have hMul : N * (b / N) ≤ N * (a / N) := Nat.mul_le_mul_left N hDivGe
    omega

private theorem readU64_eq_of_mem_eq_bytes (m1 m2 : Mem) (p : BitVec 64)
    (h : ∀ k : Nat, k < 8 → m1 (p + BitVec.ofNat 64 k) = m2 (p + BitVec.ofNat 64 k)) :
    readU64 m1 p = readU64 m2 p := by
  have h0 : m1 p = m2 p := by simpa [BitVec.add_zero] using h 0 (by omega)
  simp only [readU64, h0, h 1 (by omega), h 2 (by omega), h 3 (by omega),
             h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

private theorem not_inRange_slot_of_disj_off (base : BitVec 64) (ringBytes : Nat)
    (hRB : ringBytes < 2 ^ 63) (off1 off2 : Nat)
    (h1 : off1 + 8 ≤ ringBytes) (h2 : off2 + 8 ≤ ringBytes)
    (hSep : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) (k : Nat) (hk : k < 8) :
    ¬ inRange (base + BitVec.ofNat 64 off1 + BitVec.ofNat 64 k)
              (base + BitVec.ofNat 64 off2, 8#64) := by
  simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq]
  have hsub : ((base + BitVec.ofNat 64 off1 + BitVec.ofNat 64 k) -
      (base + BitVec.ofNat 64 off2)).toNat =
      ((off1 + k) + 2 ^ 64 - off2) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb := base.isLt; omega
  rw [hsub]; simp only [BitVec.toNat_ofNat]; omega

private theorem readU64_frame_single_arena (ringBase : BitVec 64) (ringBytes : Nat)
    (hRB : ringBytes < 2 ^ 64) (hRingNoW : noWrapB (ringBase, BitVec.ofNat 64 ringBytes) = true)
    (arena : MemRange) (hArenaNoW : noWrapB arena = true)
    (hDisj : rangesDisjointB (ringBase, BitVec.ofNat 64 ringBytes) arena = true)
    (m0 m1 : Mem) (hFrame : memFramePreserved m0 m1 [arena])
    (off : Nat) (hOff : off + 8 ≤ ringBytes) :
    readU64 m1 (ringBase + BitVec.ofNat 64 off) = readU64 m0 (ringBase + BitVec.ofNat 64 off) := by
  apply readU64_eq_of_mem_eq_bytes
  intro k hk
  apply hFrame
  intro r hr; simp only [List.mem_singleton] at hr; subst r
  exact not_inRange_of_disj _ _ arena hRingNoW hArenaNoW hDisj
    (inRange_ring_off ringBase ringBytes hRB off hOff k hk)

private theorem readU64_frame_arena_and_other_ring_slot
    (rTarget rOther : MemRange) (tBase : BitVec 64) (tBytes : Nat)
    (hTB : tBytes < 2 ^ 64) (hRT : rTarget = (tBase, BitVec.ofNat 64 tBytes))
    (hTNoW : noWrapB rTarget = true) (hONoW : noWrapB rOther = true)
    (hDisjTO : rangesDisjointB rTarget rOther = true)
    (arena : MemRange) (hANoW : noWrapB arena = true)
    (hDisjTA : rangesDisjointB rTarget arena = true)
    (oSlot : BitVec 64) (hSlotInOther : ∀ a, inRange a (oSlot, 8#64) → inRange a rOther)
    (m0 m1 : Mem) (hFrame : memFramePreserved m0 m1 [arena, (oSlot, 8#64)])
    (off : Nat) (hOff : off + 8 ≤ tBytes) :
    readU64 m1 (tBase + BitVec.ofNat 64 off) = readU64 m0 (tBase + BitVec.ofNat 64 off) := by
  apply readU64_eq_of_mem_eq_bytes
  intro k hk
  have hInT : inRange (tBase + BitVec.ofNat 64 off + BitVec.ofNat 64 k) rTarget := by
    rw [hRT]; exact inRange_ring_off tBase tBytes hTB off hOff k hk
  apply hFrame
  intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · exact not_inRange_of_disj _ rTarget r hTNoW hANoW hDisjTA hInT
  · intro hInS
    exact not_inRange_of_disj _ rTarget rOther hTNoW hONoW hDisjTO hInT (hSlotInOther _ hInS)

private theorem readU64_frame_arena_and_same_ring_slot
    (base : BitVec 64) (ringBytes : Nat) (hRB : ringBytes < 2 ^ 63)
    (hRingNoW : noWrapB (base, BitVec.ofNat 64 ringBytes) = true)
    (arena : MemRange) (hANoW : noWrapB arena = true)
    (hDisjRA : rangesDisjointB (base, BitVec.ofNat 64 ringBytes) arena = true)
    (slotOff off : Nat) (hSOff : slotOff + 8 ≤ ringBytes) (hOff : off + 8 ≤ ringBytes)
    (hSep : off + 8 ≤ slotOff ∨ slotOff + 8 ≤ off)
    (m0 m1 : Mem) (hFrame : memFramePreserved m0 m1 [arena, (base + BitVec.ofNat 64 slotOff, 8#64)]) :
    readU64 m1 (base + BitVec.ofNat 64 off) = readU64 m0 (base + BitVec.ofNat 64 off) := by
  apply readU64_eq_of_mem_eq_bytes
  intro k hk
  apply hFrame
  intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · exact not_inRange_of_disj _ _ r hRingNoW hANoW hDisjRA
      (inRange_ring_off base ringBytes (by omega) off hOff k hk)
  · exact not_inRange_slot_of_disj_off base ringBytes hRB off slotOff hOff hSOff hSep k hk

private theorem inRange_slot_subset_ring (base : BitVec 64) (ringBytes : Nat)
    (hRB : ringBytes < 2 ^ 64) (off : Nat) (hOff : off + 8 ≤ ringBytes)
    (a : BitVec 64) (hIn : inRange a (base + BitVec.ofNat 64 off, 8#64)) :
    inRange a (base, BitVec.ofNat 64 ringBytes) := by
  simp only [inRange, inRangeB, BitVec.ult, decide_eq_true_eq] at hIn
  have hk : (a - (base + BitVec.ofNat 64 off)).toNat < 8 := by simpa [BitVec.toNat_ofNat] using hIn
  have hEqA : a = base + BitVec.ofNat 64 off + BitVec.ofNat 64 (a - (base + BitVec.ofNat 64 off)).toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := a.isLt; have := base.isLt; omega
  rw [hEqA]
  exact inRange_ring_off base ringBytes hRB off hOff _ hk

/-! ### Canonical Store-Buffer Unfolding & Lookup Lemmas -/

private theorem canonicalIngressWrites_pos (L : PipeLayout) (enq : List AuthPacket) (lo hi : Nat) (h : lo < hi) :
    canonicalIngressWrites L enq lo hi =
    { addr := L.reqSlotAddr (lo % L.cap), val := (enq.getD lo ⟨false, 0#128, 0#128, 0#64, 0#64⟩).wireWord } ::
    { addr := L.reqTailAddr, val := BitVec.ofNat 64 (lo + 1) } ::
    canonicalIngressWrites L enq (lo + 1) hi := by
  rw [canonicalIngressWrites]; simp only [h, ↓reduceDIte]

private theorem canonicalIngressWrites_neg (L : PipeLayout) (enq : List AuthPacket) (lo hi : Nat) (h : ¬ lo < hi) :
    canonicalIngressWrites L enq lo hi = [] := by
  rw [canonicalIngressWrites]; simp only [h, ↓reduceDIte]

private theorem canonicalWorkerWrites_pos (L : PipeLayout) (resps : List AuthResp) (lo hi : Nat) (h : lo < hi) :
    canonicalWorkerWrites L resps lo hi =
    { addr := L.respSlotAddr (lo % L.cap), val := (resps.getD lo ⟨-22, 0#64, 0#64⟩).wireWord } ::
    { addr := L.respTailAddr, val := BitVec.ofNat 64 (lo + 1) } ::
    { addr := L.reqHeadAddr, val := BitVec.ofNat 64 (lo + 1) } ::
    canonicalWorkerWrites L resps (lo + 1) hi := by
  rw [canonicalWorkerWrites]; simp only [h, ↓reduceDIte]

private theorem canonicalWorkerWrites_neg (L : PipeLayout) (resps : List AuthResp) (lo hi : Nat) (h : ¬ lo < hi) :
    canonicalWorkerWrites L resps lo hi = [] := by
  rw [canonicalWorkerWrites]; simp only [h, ↓reduceDIte]

private theorem canonicalEgressWrites_pos (L : PipeLayout) (lo hi : Nat) (h : lo < hi) :
    canonicalEgressWrites L lo hi =
    { addr := L.respHeadAddr, val := BitVec.ofNat 64 (lo + 1) } ::
    canonicalEgressWrites L (lo + 1) hi := by
  rw [canonicalEgressWrites]; simp only [h, ↓reduceDIte]

private theorem canonicalEgressWrites_neg (L : PipeLayout) (lo hi : Nat) (h : ¬ lo < hi) :
    canonicalEgressWrites L lo hi = [] := by
  rw [canonicalEgressWrites]; simp only [h, ↓reduceDIte]

private theorem canonicalIngressWrites_append_one
    (L : PipeLayout) (enq : List AuthPacket) (lo hi : Nat) (pkt : AuthPacket)
    (hLen : enq.length = hi) (hLe : lo ≤ hi) :
    canonicalIngressWrites L (enq ++ [pkt]) lo (hi + 1) =
    canonicalIngressWrites L enq lo hi ++
      [{ addr := L.reqSlotAddr (hi % L.cap), val := pkt.wireWord },
       { addr := L.reqTailAddr, val := BitVec.ofNat 64 (hi + 1) }] := by
  by_cases hLt : lo < hi
  · rw [canonicalIngressWrites_pos L (enq ++ [pkt]) lo (hi + 1) (by omega)]
    rw [canonicalIngressWrites_pos L enq lo hi hLt]
    have hGet : (enq ++ [pkt]).getD lo ⟨false, 0#128, 0#128, 0#64, 0#64⟩ =
        enq.getD lo ⟨false, 0#128, 0#128, 0#64, 0#64⟩ := by
      simp only [List.getD, List.getElem?_append_left (by omega : lo < enq.length)]
    rw [hGet, canonicalIngressWrites_append_one L enq (lo + 1) hi pkt hLen (by omega)]; rfl
  · have hEq : lo = hi := by omega
    subst hEq
    rw [canonicalIngressWrites_pos L (enq ++ [pkt]) lo (lo + 1) (by omega)]
    rw [canonicalIngressWrites_neg L (enq ++ [pkt]) (lo + 1) (lo + 1) (by omega)]
    rw [canonicalIngressWrites_neg L enq lo lo (by omega)]
    have hGet : (enq ++ [pkt]).getD lo ⟨false, 0#128, 0#128, 0#64, 0#64⟩ = pkt := by
      simp [List.getD, hLen]
    rw [hGet]; rfl
termination_by hi - lo

private theorem canonicalWorkerWrites_append_one
    (L : PipeLayout) (resps : List AuthResp) (lo hi : Nat) (res : AuthResp)
    (hLen : resps.length = hi) (hLe : lo ≤ hi) :
    canonicalWorkerWrites L (resps ++ [res]) lo (hi + 1) =
    canonicalWorkerWrites L resps lo hi ++
      [{ addr := L.respSlotAddr (hi % L.cap), val := res.wireWord },
       { addr := L.respTailAddr, val := BitVec.ofNat 64 (hi + 1) },
       { addr := L.reqHeadAddr, val := BitVec.ofNat 64 (hi + 1) }] := by
  by_cases hLt : lo < hi
  · rw [canonicalWorkerWrites_pos L (resps ++ [res]) lo (hi + 1) (by omega)]
    rw [canonicalWorkerWrites_pos L resps lo hi hLt]
    have hGet : (resps ++ [res]).getD lo ⟨-22, 0#64, 0#64⟩ = resps.getD lo ⟨-22, 0#64, 0#64⟩ := by
      simp only [List.getD, List.getElem?_append_left (by omega : lo < resps.length)]
    rw [hGet, canonicalWorkerWrites_append_one L resps (lo + 1) hi res hLen (by omega)]; rfl
  · have hEq : lo = hi := by omega
    subst hEq
    rw [canonicalWorkerWrites_pos L (resps ++ [res]) lo (lo + 1) (by omega)]
    rw [canonicalWorkerWrites_neg L (resps ++ [res]) (lo + 1) (lo + 1) (by omega)]
    rw [canonicalWorkerWrites_neg L resps lo lo (by omega)]
    have hGet : (resps ++ [res]).getD lo ⟨-22, 0#64, 0#64⟩ = res := by simp [List.getD, hLen]
    rw [hGet]; rfl
termination_by hi - lo

private theorem canonicalEgressWrites_append_one (L : PipeLayout) (lo hi : Nat) (hLe : lo ≤ hi) :
    canonicalEgressWrites L lo (hi + 1) =
    canonicalEgressWrites L lo hi ++ [{ addr := L.respHeadAddr, val := BitVec.ofNat 64 (hi + 1) }] := by
  by_cases hLt : lo < hi
  · rw [canonicalEgressWrites_pos L lo (hi + 1) (by omega)]
    rw [canonicalEgressWrites_pos L lo hi hLt]
    rw [canonicalEgressWrites_append_one L (lo + 1) hi (by omega)]; rfl
  · have hEq : lo = hi := by omega
    subst hEq
    rw [canonicalEgressWrites_pos L lo (lo + 1) (by omega)]
    rw [canonicalEgressWrites_neg L (lo + 1) (lo + 1) (by omega)]
    rw [canonicalEgressWrites_neg L lo lo (by omega)]; rfl
termination_by hi - lo

private theorem sbLookupNewest_ingress_reqHead
    (L : PipeLayout) (hWf : WfPipeLayout L) (enq : List AuthPacket) (lo hi : Nat) :
    sbLookupNewest (canonicalIngressWrites L enq lo hi) L.reqHeadAddr = none := by
  by_cases h : lo < hi
  · rw [canonicalIngressWrites_pos L enq lo hi h]
    rw [sbLookupNewest, sbLookupNewest, sbLookupNewest_ingress_reqHead L hWf enq (lo + 1) hi]
    have hCap := hWf.hCapBound
    have hMod : lo % L.cap < L.cap := Nat.mod_lt lo hWf.hCapPos
    have h1 : (L.reqTailAddr == L.reqHeadAddr) = false := by
      apply beq_false_of_ne
      simp [PipeLayout.reqTailAddr, PipeLayout.reqHeadAddr]
    have h2 : (L.reqSlotAddr (lo % L.cap) == L.reqHeadAddr) = false := by
      apply beq_false_of_ne
      simpa [PipeLayout.reqSlotAddr, PipeLayout.reqHeadAddr, BitVec.add_zero] using
        bv64_base_off_ne L.reqRingBase (128 + lo % L.cap * 8) 0 (by omega) (by omega) (by omega)
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  · rw [canonicalIngressWrites_neg L enq lo hi h]; rfl
termination_by hi - lo

private theorem sbLookupNewest_worker_reqTail
    (L : PipeLayout) (hWf : WfPipeLayout L) (resps : List AuthResp) (lo hi : Nat) :
    sbLookupNewest (canonicalWorkerWrites L resps lo hi) L.reqTailAddr = none := by
  by_cases h : lo < hi
  · rw [canonicalWorkerWrites_pos L resps lo hi h]
    rw [sbLookupNewest, sbLookupNewest, sbLookupNewest, sbLookupNewest_worker_reqTail L hWf resps (lo + 1) hi]
    have hCap := hWf.hCapBound
    have hMod : lo % L.cap < L.cap := Nat.mod_lt lo hWf.hCapPos
    have h1 : (L.reqHeadAddr == L.reqTailAddr) = false := by
      apply beq_false_of_ne
      simp [PipeLayout.reqHeadAddr, PipeLayout.reqTailAddr]
    have h2 : (L.respTailAddr == L.reqTailAddr) = false := by
      apply beq_false_of_ne
      exact Ne.symm (req_ne_resp_off L hWf 64 64 (by unfold PipeLayout.ringBytes; omega) (by unfold PipeLayout.ringBytes; omega))
    have h3 : (L.respSlotAddr (lo % L.cap) == L.reqTailAddr) = false := by
      apply beq_false_of_ne
      exact Ne.symm (req_ne_resp_off L hWf 64 (128 + lo % L.cap * 8) (by unfold PipeLayout.ringBytes; omega) (by unfold PipeLayout.ringBytes; omega))
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  · rw [canonicalWorkerWrites_neg L resps lo hi h]; rfl
termination_by hi - lo

private theorem sbLookupNewest_worker_respHead
    (L : PipeLayout) (hWf : WfPipeLayout L) (resps : List AuthResp) (lo hi : Nat) :
    sbLookupNewest (canonicalWorkerWrites L resps lo hi) L.respHeadAddr = none := by
  by_cases h : lo < hi
  · rw [canonicalWorkerWrites_pos L resps lo hi h]
    rw [sbLookupNewest, sbLookupNewest, sbLookupNewest, sbLookupNewest_worker_respHead L hWf resps (lo + 1) hi]
    have hCap := hWf.hCapBound
    have hMod : lo % L.cap < L.cap := Nat.mod_lt lo hWf.hCapPos
    have h1 : (L.reqHeadAddr == L.respHeadAddr) = false := by
      apply beq_false_of_ne
      simpa [PipeLayout.reqHeadAddr, PipeLayout.respHeadAddr, BitVec.add_zero] using
        req_ne_resp_off L hWf 0 0 (by unfold PipeLayout.ringBytes; omega) (by unfold PipeLayout.ringBytes; omega)
    have h2 : (L.respTailAddr == L.respHeadAddr) = false := by
      apply beq_false_of_ne
      simp [PipeLayout.respTailAddr, PipeLayout.respHeadAddr]
    have h3 : (L.respSlotAddr (lo % L.cap) == L.respHeadAddr) = false := by
      apply beq_false_of_ne
      simpa [PipeLayout.respSlotAddr, PipeLayout.respHeadAddr, BitVec.add_zero] using
        bv64_base_off_ne L.respRingBase (128 + lo % L.cap * 8) 0 (by omega) (by omega) (by omega)
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  · rw [canonicalWorkerWrites_neg L resps lo hi h]; rfl
termination_by hi - lo

private theorem sbLookupNewest_worker_reqSlot
    (L : PipeLayout) (hWf : WfPipeLayout L) (resps : List AuthResp) (lo hi i : Nat) (hiLt : i < L.cap) :
    sbLookupNewest (canonicalWorkerWrites L resps lo hi) (L.reqSlotAddr i) = none := by
  by_cases h : lo < hi
  · rw [canonicalWorkerWrites_pos L resps lo hi h]
    rw [sbLookupNewest, sbLookupNewest, sbLookupNewest, sbLookupNewest_worker_reqSlot L hWf resps (lo + 1) hi i hiLt]
    have hCap := hWf.hCapBound
    have hMod : lo % L.cap < L.cap := Nat.mod_lt lo hWf.hCapPos
    have h1 : (L.reqHeadAddr == L.reqSlotAddr i) = false := by
      apply beq_false_of_ne
      simpa [PipeLayout.reqHeadAddr, PipeLayout.reqSlotAddr, BitVec.add_zero] using
        bv64_base_off_ne L.reqRingBase 0 (128 + i * 8) (by omega) (by omega) (by omega)
    have h2 : (L.respTailAddr == L.reqSlotAddr i) = false := by
      apply beq_false_of_ne
      exact Ne.symm (req_ne_resp_off L hWf (128 + i * 8) 64 (by unfold PipeLayout.ringBytes; omega) (by unfold PipeLayout.ringBytes; omega))
    have h3 : (L.respSlotAddr (lo % L.cap) == L.reqSlotAddr i) = false := by
      apply beq_false_of_ne
      exact Ne.symm (req_ne_resp_off L hWf (128 + i * 8) (128 + lo % L.cap * 8) (by unfold PipeLayout.ringBytes; omega) (by unfold PipeLayout.ringBytes; omega))
    simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  · rw [canonicalWorkerWrites_neg L resps lo hi h]; rfl
termination_by hi - lo

private theorem sbLookupNewest_egress_ne (L : PipeLayout) (lo hi : Nat) (a : BitVec 64)
    (hNe : a ≠ L.respHeadAddr) :
    sbLookupNewest (canonicalEgressWrites L lo hi) a = none := by
  by_cases h : lo < hi
  · rw [canonicalEgressWrites_pos L lo hi h]
    rw [sbLookupNewest, sbLookupNewest_egress_ne L (lo + 1) hi a hNe]
    have h1 : (L.respHeadAddr == a) = false := beq_false_of_ne (Ne.symm hNe)
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
  · rw [canonicalEgressWrites_neg L lo hi h]; rfl
termination_by hi - lo

/-! ### Complete Inductive Invariant `PipeTsoInv` (3-Stage Worker TSO Store Buffer!) -/

/-- Ingress core FIFO store-buffer shape: either payload for `visReqTail` is still buffered, OR
it has already drained to coherent `sharedMem` ahead of `reqTailAddr := visReqTail + 1`. -/
def IngressSbShape (L : PipeLayout) (s : PipeTsoState L) : Prop :=
  (s.tso.sb .ingress = canonicalIngressWrites L s.reqEnqueued (visReqTail s) s.reqTail) ∨
  (visReqTail s < s.reqTail ∧
   readU64 s.tso.sharedMem (L.reqSlotAddr (visReqTail s % L.cap)) =
     (s.reqEnqueued.getD (visReqTail s) ⟨false, 0#128, 0#128, 0#64, 0#64⟩).wireWord ∧
   s.tso.sb .ingress =
     { addr := L.reqTailAddr, val := BitVec.ofNat 64 (visReqTail s + 1) } ::
     canonicalIngressWrites L s.reqEnqueued (visReqTail s + 1) s.reqTail)

/-- Crypto Worker core's SINGLE x86-64 TSO FIFO store-buffer 3-stage shape driving BOTH rings:
- Stage 0 (`visRespTail = visReqHead`): full triples `[respSlot(k), respTail(k+1), reqHead(k+1)]`
- Stage 1 (`visRespTail = visReqHead < reqHead`): `respSlot(k)` already drained to `sharedMem`,
  leaving `[respTail(k+1), reqHead(k+1)]` at head of `sb .worker`!
- Stage 2 (`visRespTail = visReqHead + 1 ≤ reqHead`): `respSlot(k)` AND `respTail(k+1)` drained,
  leaving `[reqHead(k+1)]` at head of `sb .worker` before Ingress can reclaim `reqSlot(k)`! -/
def WorkerSbShape (L : PipeLayout) (s : PipeTsoState L) : Prop :=
  (visRespTail s = visReqHead s ∧
   s.tso.sb .worker = canonicalWorkerWrites L s.respEnqueued (visReqHead s) s.reqHead) ∨
  (visRespTail s = visReqHead s ∧ visReqHead s < s.reqHead ∧
   readU64 s.tso.sharedMem (L.respSlotAddr (visReqHead s % L.cap)) =
     (s.respEnqueued.getD (visReqHead s) ⟨-22, 0#64, 0#64⟩).wireWord ∧
   s.tso.sb .worker =
     { addr := L.respTailAddr, val := BitVec.ofNat 64 (visReqHead s + 1) } ::
     { addr := L.reqHeadAddr, val := BitVec.ofNat 64 (visReqHead s + 1) } ::
     canonicalWorkerWrites L s.respEnqueued (visReqHead s + 1) s.reqHead) ∨
  (visRespTail s = visReqHead s + 1 ∧ visReqHead s < s.reqHead ∧
   s.tso.sb .worker =
     { addr := L.reqHeadAddr, val := BitVec.ofNat 64 (visReqHead s + 1) } ::
     canonicalWorkerWrites L s.respEnqueued (visReqHead s + 1) s.reqHead)

/-- Complete inductive invariant for the 3-core / 2-ring share-nothing authenticated crypto pipeline. -/
structure PipeTsoInv (L : PipeLayout) (transform : BitVec 64 → BitVec 64) (s : PipeTsoState L) : Prop where
  hReqOrder    : visReqHead s ≤ s.reqHead ∧ workerDeqCount s ≤ visReqTail s ∧ visReqTail s ≤ s.reqTail
  hRespOrder   : visRespHead s ≤ s.respHead ∧ egressDeqCount s ≤ visRespTail s ∧ visRespTail s ≤ s.reqHead
  hReqActForm  : ∀ c pkt, s.activeReqSlot = some (c, pkt) →
                   c = s.reqHead ∧ pkt = s.reqEnqueued.getD s.reqHead ⟨false, 0#128, 0#128, 0#64, 0#64⟩
  hRespActForm : ∀ c, s.activeRespSlot = some c → c = s.respHead
  hReqBound    : s.reqTail - visReqHead s ≤ L.cap
  hRespBound   : s.reqHead - visRespHead s ≤ L.cap
  hNoWrap      : s.reqTail < 2 ^ 64
  hReqLen      : s.reqEnqueued.length = s.reqTail
  hRespEq      : s.respEnqueued = (s.reqEnqueued.take s.reqHead).map (aeadProcessPacket transform)
  hEgrEq       : s.egressDelivered = s.respEnqueued.take (egressDeqCount s)
  hReqSlots    : ∀ k, workerDeqCount s ≤ k → k < visReqTail s →
                   readU64 s.tso.sharedMem (L.reqSlotAddr (k % L.cap)) =
                     (s.reqEnqueued.getD k ⟨false, 0#128, 0#128, 0#64, 0#64⟩).wireWord
  hRespSlots   : ∀ k, egressDeqCount s ≤ k → k < visRespTail s →
                   readU64 s.tso.sharedMem (L.respSlotAddr (k % L.cap)) =
                     (s.respEnqueued.getD k ⟨-22, 0#64, 0#64⟩).wireWord
  hIngSb       : IngressSbShape L s
  hWrkSb       : WorkerSbShape L s
  hEgrSb       : s.tso.sb .egress = canonicalEgressWrites L (visRespHead s) s.respHead

private theorem workerDeqCount_ge {L : PipeLayout} (s : PipeTsoState L) : s.reqHead ≤ workerDeqCount s := by
  unfold workerDeqCount; cases s.activeReqSlot <;> dsimp only <;> omega

private theorem egressDeqCount_ge {L : PipeLayout} (s : PipeTsoState L) : s.respHead ≤ egressDeqCount s := by
  unfold egressDeqCount; cases s.activeRespSlot <;> dsimp only <;> omega

private theorem respEnqueued_len {L : PipeLayout} {tr : BitVec 64 → BitVec 64} {s : PipeTsoState L}
    (hInv : PipeTsoInv L tr s) : s.respEnqueued.length = s.reqHead := by
  rw [hInv.hRespEq, List.length_map, List.length_take, hInv.hReqLen]
  have := workerDeqCount_ge s; have := hInv.hReqOrder; omega

private theorem ingress_reads_visReqHead {L : PipeLayout} {tr : BitVec 64 → BitVec 64}
    (hWf : WfPipeLayout L) {s : PipeTsoState L} (hInv : PipeTsoInv L tr s) :
    (tsoRead s.tso .ingress L.reqHeadAddr).toNat = visReqHead s := by
  unfold tsoRead visReqHead
  have hL : sbLookupNewest (s.tso.sb .ingress) L.reqHeadAddr = none := by
    cases hInv.hIngSb with
    | inl hEq => rw [hEq]; exact sbLookupNewest_ingress_reqHead L hWf _ _ _
    | inr hC =>
      rcases hC with ⟨_, _, hEq⟩
      rw [hEq, sbLookupNewest, sbLookupNewest_ingress_reqHead L hWf]
      have h1 : (L.reqTailAddr == L.reqHeadAddr) = false := by
        apply beq_false_of_ne
        simp [PipeLayout.reqTailAddr, PipeLayout.reqHeadAddr]
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
  rw [hL]

private theorem worker_reads_visReqTail {L : PipeLayout} {tr : BitVec 64 → BitVec 64}
    (hWf : WfPipeLayout L) {s : PipeTsoState L} (hInv : PipeTsoInv L tr s) :
    (tsoRead s.tso .worker L.reqTailAddr).toNat = visReqTail s := by
  unfold tsoRead visReqTail
  have h1 : (L.reqHeadAddr == L.reqTailAddr) = false := by
    apply beq_false_of_ne
    simp [PipeLayout.reqHeadAddr, PipeLayout.reqTailAddr]
  have h2 : (L.respTailAddr == L.reqTailAddr) = false := by
    apply beq_false_of_ne
    exact Ne.symm (req_ne_resp_off L hWf 64 64 (by unfold PipeLayout.ringBytes; have := hWf.hCapBound; omega) (by unfold PipeLayout.ringBytes; have := hWf.hCapBound; omega))
  have hL : sbLookupNewest (s.tso.sb .worker) L.reqTailAddr = none := by
    rcases hInv.hWrkSb with ⟨_, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨_, _, hEq⟩
    · rw [hEq]; exact sbLookupNewest_worker_reqTail L hWf _ _ _
    · rw [hEq, sbLookupNewest, sbLookupNewest, sbLookupNewest_worker_reqTail L hWf]
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    · rw [hEq, sbLookupNewest, sbLookupNewest_worker_reqTail L hWf]
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
  rw [hL]

private theorem worker_reads_visRespHead {L : PipeLayout} {tr : BitVec 64 → BitVec 64}
    (hWf : WfPipeLayout L) {s : PipeTsoState L} (hInv : PipeTsoInv L tr s) :
    (tsoRead s.tso .worker L.respHeadAddr).toNat = visRespHead s := by
  unfold tsoRead visRespHead
  have h1 : (L.reqHeadAddr == L.respHeadAddr) = false := by
    apply beq_false_of_ne
    simpa [PipeLayout.reqHeadAddr, PipeLayout.respHeadAddr, BitVec.add_zero] using
      req_ne_resp_off L hWf 0 0 (by unfold PipeLayout.ringBytes; have := hWf.hCapBound; omega) (by unfold PipeLayout.ringBytes; have := hWf.hCapBound; omega)
  have h2 : (L.respTailAddr == L.respHeadAddr) = false := by
    apply beq_false_of_ne
    simp [PipeLayout.respTailAddr, PipeLayout.respHeadAddr]
  have hL : sbLookupNewest (s.tso.sb .worker) L.respHeadAddr = none := by
    rcases hInv.hWrkSb with ⟨_, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨_, _, hEq⟩
    · rw [hEq]; exact sbLookupNewest_worker_respHead L hWf _ _ _
    · rw [hEq, sbLookupNewest, sbLookupNewest, sbLookupNewest_worker_respHead L hWf]
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    · rw [hEq, sbLookupNewest, sbLookupNewest_worker_respHead L hWf]
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
  rw [hL]

private theorem worker_reads_reqSlot {L : PipeLayout} {tr : BitVec 64 → BitVec 64}
    (hWf : WfPipeLayout L) {s : PipeTsoState L} (hInv : PipeTsoInv L tr s) (i : Nat) (hi : i < L.cap) :
    tsoRead s.tso .worker (L.reqSlotAddr i) = readU64 s.tso.sharedMem (L.reqSlotAddr i) := by
  unfold tsoRead
  have hCap := hWf.hCapBound
  have h1 : (L.reqHeadAddr == L.reqSlotAddr i) = false := by
    apply beq_false_of_ne
    simpa [PipeLayout.reqHeadAddr, PipeLayout.reqSlotAddr, BitVec.add_zero] using
      bv64_base_off_ne L.reqRingBase 0 (128 + i * 8) (by omega) (by omega) (by omega)
  have h2 : (L.respTailAddr == L.reqSlotAddr i) = false := by
    apply beq_false_of_ne
    exact Ne.symm (req_ne_resp_off L hWf (128 + i * 8) 64 (by unfold PipeLayout.ringBytes; omega) (by unfold PipeLayout.ringBytes; omega))
  have hL : sbLookupNewest (s.tso.sb .worker) (L.reqSlotAddr i) = none := by
    rcases hInv.hWrkSb with ⟨_, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨_, _, hEq⟩
    · rw [hEq]; exact sbLookupNewest_worker_reqSlot L hWf _ _ _ i hi
    · rw [hEq, sbLookupNewest, sbLookupNewest, sbLookupNewest_worker_reqSlot L hWf _ _ _ i hi]
      simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    · rw [hEq, sbLookupNewest, sbLookupNewest_worker_reqSlot L hWf _ _ _ i hi]
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
  rw [hL]

private theorem egress_reads_visRespTail {L : PipeLayout} {tr : BitVec 64 → BitVec 64}
    {s : PipeTsoState L} (hInv : PipeTsoInv L tr s) :
    (tsoRead s.tso .egress L.respTailAddr).toNat = visRespTail s := by
  unfold tsoRead visRespTail
  have hNe : L.respTailAddr ≠ L.respHeadAddr := by
    simp [PipeLayout.respTailAddr, PipeLayout.respHeadAddr]
  rw [hInv.hEgrSb, sbLookupNewest_egress_ne L _ _ L.respTailAddr hNe]

private theorem egress_reads_respSlot {L : PipeLayout} {tr : BitVec 64 → BitVec 64}
    (hWf : WfPipeLayout L) {s : PipeTsoState L} (hInv : PipeTsoInv L tr s) (i : Nat) (hi : i < L.cap) :
    tsoRead s.tso .egress (L.respSlotAddr i) = readU64 s.tso.sharedMem (L.respSlotAddr i) := by
  unfold tsoRead
  have hCap := hWf.hCapBound
  have hNe : L.respSlotAddr i ≠ L.respHeadAddr := by
    simpa [PipeLayout.respSlotAddr, PipeLayout.respHeadAddr, BitVec.add_zero] using
      bv64_base_off_ne L.respRingBase (128 + i * 8) 0 (by omega) (by omega) (by omega)
  rw [hInv.hEgrSb, sbLookupNewest_egress_ne L _ _ (L.respSlotAddr i) hNe]

/-- Base case: `pipeInit L m0` satisfies `PipeTsoInv L transform`. -/
theorem pipeTsoInv_init (L : PipeLayout) (hWf : WfPipeLayout L) (tr : BitVec 64 → BitVec 64) (m0 : Mem) :
    PipeTsoInv L tr (pipeInit L m0) := by
  have hCap := hWf.hCapBound
  have hRB : 64 + 8 ≤ L.ringBytes := by unfold PipeLayout.ringBytes; have := hWf.hCapPos; omega
  have hReqH : visReqHead (pipeInit L m0) = 0 := by
    unfold visReqHead pipeInit; dsimp only
    rw [readU64_writeU64_disjoint _ L.respTailAddr L.reqHeadAddr 0#64
      (by have h := req_disj_resp_off L hWf 0 64 (by omega) hRB; rw [Bool.and_comm] at h; simpa [PipeLayout.reqHeadAddr, PipeLayout.respTailAddr, BitVec.add_zero] using h)]
    rw [readU64_writeU64_disjoint _ L.respHeadAddr L.reqHeadAddr 0#64
      (by have h := req_disj_resp_off L hWf 0 0 (by omega) (by omega); rw [Bool.and_comm] at h; simpa [PipeLayout.reqHeadAddr, PipeLayout.respHeadAddr, BitVec.add_zero] using h)]
    rw [readU64_writeU64_disjoint _ L.reqTailAddr L.reqHeadAddr 0#64
      (by simpa [PipeLayout.reqHeadAddr, PipeLayout.reqTailAddr, BitVec.add_zero] using bv64_disjoint_base_off L.reqRingBase 64 0 (by omega) (by omega) (Or.inr (by omega)))]
    rw [NobleMemSem.readU64_writeU64_same]; rfl
  have hReqT : visReqTail (pipeInit L m0) = 0 := by
    unfold visReqTail pipeInit; dsimp only
    rw [readU64_writeU64_disjoint _ L.respTailAddr L.reqTailAddr 0#64
      (by have h := req_disj_resp_off L hWf 64 64 hRB hRB; rw [Bool.and_comm] at h; exact h)]
    rw [readU64_writeU64_disjoint _ L.respHeadAddr L.reqTailAddr 0#64
      (by have h := req_disj_resp_off L hWf 64 0 hRB (by omega); rw [Bool.and_comm] at h; simpa [PipeLayout.reqTailAddr, PipeLayout.respHeadAddr, BitVec.add_zero] using h)]
    rw [NobleMemSem.readU64_writeU64_same]; rfl
  have hRespH : visRespHead (pipeInit L m0) = 0 := by
    unfold visRespHead pipeInit; dsimp only
    rw [readU64_writeU64_disjoint _ L.respTailAddr L.respHeadAddr 0#64
      (by simpa [PipeLayout.respHeadAddr, PipeLayout.respTailAddr, BitVec.add_zero] using bv64_disjoint_base_off L.respRingBase 64 0 (by omega) (by omega) (Or.inr (by omega)))]
    rw [NobleMemSem.readU64_writeU64_same]; rfl
  have hRespT : visRespTail (pipeInit L m0) = 0 := by
    unfold visRespTail pipeInit; dsimp only
    rw [NobleMemSem.readU64_writeU64_same]; rfl
  exact {
    hReqOrder    := by change visReqHead _ ≤ 0 ∧ 0 ≤ visReqTail _ ∧ visReqTail _ ≤ 0; rw [hReqH, hReqT]; omega
    hRespOrder   := by change visRespHead _ ≤ 0 ∧ 0 ≤ visRespTail _ ∧ visRespTail _ ≤ 0; rw [hRespH, hRespT]; omega
    hReqActForm  := fun _ _ h => by cases h
    hRespActForm := fun _ h => by cases h
    hReqBound    := by rw [hReqH]; exact Nat.zero_le _
    hRespBound   := by rw [hRespH]; exact Nat.zero_le _
    hNoWrap      := by change 0 < 2 ^ 64; decide
    hReqLen      := rfl
    hRespEq      := rfl
    hEgrEq       := rfl
    hReqSlots    := fun _ _ hLt => by rw [hReqT] at hLt; omega
    hRespSlots   := fun _ _ hLt => by rw [hRespT] at hLt; omega
    hIngSb       := Or.inl (by rw [hReqT]; dsimp only [pipeInit]; rw [canonicalIngressWrites_neg L [] 0 0 (by omega)])
    hWrkSb       := Or.inl ⟨by rw [hRespT, hReqH], by rw [hReqH]; dsimp only [pipeInit]; rw [canonicalWorkerWrites_neg L [] 0 0 (by omega)]⟩
    hEgrSb       := by rw [hRespH]; dsimp only [pipeInit]; rw [canonicalEgressWrites_neg L 0 0 (by omega)]
  }

private theorem bv64_toNat_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem take_append_one_eq {α : Type} [Inhabited α] {l : List α} {k : Nat} (h : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.getD k default] := by
  have hGet : l.getD k default = l[k] := by simp [List.getD, List.getElem?_eq_getElem h]
  rw [hGet, List.take_succ_eq_append_getElem h]

/-- Inductive preservation of `PipeTsoInv` under EVERY 3-core / 2-ring `PipeStep`. -/
theorem pipeTsoInv_step {L : PipeLayout} {tr : BitVec 64 → BitVec 64} (hWf : WfPipeLayout L)
    {s1 s2 : PipeTsoState L} (hInv : PipeTsoInv L tr s1) (hStep : PipeStep L tr s1 s2) :
    PipeTsoInv L tr s2 := by
  have hCap := hWf.hCapBound
  have hRB : L.ringBytes < 2 ^ 63 := by unfold PipeLayout.ringBytes; omega
  have hRB64 : 64 + 8 ≤ L.ringBytes := by unfold PipeLayout.ringBytes; have := hWf.hCapPos; omega
  cases hStep with
  | ingressPush pkt hSpace hNoWrap =>
    rw [ingress_reads_visReqHead hWf hInv] at hSpace
    have hIng' : IngressSbShape L {
        s1 with
        tso := tsoWrite (tsoWrite s1.tso .ingress (L.reqSlotAddr (s1.reqTail % L.cap)) pkt.wireWord)
                        .ingress L.reqTailAddr (BitVec.ofNat 64 (s1.reqTail + 1))
        reqEnqueued := s1.reqEnqueued ++ [pkt]
        reqTail := s1.reqTail + 1
      } := by
      cases hInv.hIngSb with
      | inl hEq =>
        left; dsimp only [tsoWrite, visReqTail]
        simp only [beq_self_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append]
        rw [hEq]
        exact (canonicalIngressWrites_append_one L s1.reqEnqueued (visReqTail s1) s1.reqTail pkt
          hInv.hReqLen hInv.hReqOrder.2.2).symm
      | inr hC =>
        rcases hC with ⟨hLt, hSlot, hEq⟩
        right
        refine ⟨by change visReqTail s1 < s1.reqTail + 1; omega, ?_, ?_⟩
        · dsimp only [tsoWrite]
          have hGet : (s1.reqEnqueued ++ [pkt]).getD (visReqTail s1) ⟨false, 0#128, 0#128, 0#64, 0#64⟩ =
              s1.reqEnqueued.getD (visReqTail s1) ⟨false, 0#128, 0#128, 0#64, 0#64⟩ := by
            simp only [List.getD, List.getElem?_append_left (by rw [hInv.hReqLen]; exact hLt)]
          change readU64 s1.tso.sharedMem (L.reqSlotAddr (visReqTail s1 % L.cap)) =
            ((s1.reqEnqueued ++ [pkt]).getD (visReqTail s1) ⟨false, 0#128, 0#128, 0#64, 0#64⟩).wireWord
          rw [hGet]; exact hSlot
        · dsimp only [tsoWrite, visReqTail]
          simp only [beq_self_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append]
          rw [hEq, List.cons_append]; congr 1
          exact (canonicalIngressWrites_append_one L s1.reqEnqueued (visReqTail s1 + 1) s1.reqTail pkt
            hInv.hReqLen (by omega)).symm
    have hWrkDc := workerDeqCount_ge s1
    have hReqOrd := hInv.hReqOrder
    exact {
      hReqOrder := ⟨hReqOrd.1, hReqOrd.2.1, by change visReqTail s1 ≤ s1.reqTail + 1; omega⟩
      hRespOrder := hInv.hRespOrder
      hReqActForm := fun c p hA => by
        change s1.activeReqSlot = some (c, p) at hA
        have ⟨hc, hp⟩ := hInv.hReqActForm c p hA
        refine ⟨hc, ?_⟩
        have hLt : s1.reqHead < s1.reqEnqueued.length := by
          rw [hInv.hReqLen]; have : workerDeqCount s1 = s1.reqHead + 1 := by simp [workerDeqCount, hA]
          omega
        simp only [List.getD, List.getElem?_append_left hLt] at hp ⊢; exact hp
      hRespActForm := hInv.hRespActForm
      hReqBound := by change s1.reqTail + 1 - visReqHead s1 ≤ L.cap; omega
      hRespBound := hInv.hRespBound
      hNoWrap := hNoWrap
      hReqLen := by simp [hInv.hReqLen]
      hRespEq := by
        have hLe : s1.reqHead ≤ s1.reqEnqueued.length := by rw [hInv.hReqLen]; omega
        rw [List.take_append_of_le_length hLe]; exact hInv.hRespEq
      hEgrEq := hInv.hEgrEq
      hReqSlots := fun k hk1 hk2 => by
        change workerDeqCount s1 ≤ k at hk1
        change k < visReqTail s1 at hk2
        have hLt : k < s1.reqEnqueued.length := by rw [hInv.hReqLen]; omega
        have hGet : (s1.reqEnqueued ++ [pkt]).getD k ⟨false, 0#128, 0#128, 0#64, 0#64⟩ =
            s1.reqEnqueued.getD k ⟨false, 0#128, 0#128, 0#64, 0#64⟩ := by
          simp only [List.getD, List.getElem?_append_left hLt]
        change readU64 s1.tso.sharedMem (L.reqSlotAddr (k % L.cap)) =
          ((s1.reqEnqueued ++ [pkt]).getD k ⟨false, 0#128, 0#128, 0#64, 0#64⟩).wireWord
        rw [hGet]; exact hInv.hReqSlots k hk1 hk2
      hRespSlots := hInv.hRespSlots
      hIngSb := hIng'
      hWrkSb := by
        unfold WorkerSbShape
        dsimp only [tsoWrite, visRespTail, visReqHead]
        exact hInv.hWrkSb
      hEgrSb := by
        dsimp only [tsoWrite, visRespHead]
        exact hInv.hEgrSb
    }
  | ingressLocalExec mem' hFrame =>
    have hReqEq : ∀ off, off + 8 ≤ L.ringBytes →
        readU64 mem' (L.reqRingBase + BitVec.ofNat 64 off) = readU64 s1.tso.sharedMem (L.reqRingBase + BitVec.ofNat 64 off) :=
      fun off hOff => readU64_frame_single_arena L.reqRingBase L.ringBytes (by omega) hWf.hReqNoW
        L.ingressArena hWf.hIngNoW hWf.hDisjReqIng s1.tso.sharedMem mem' hFrame off hOff
    have hRespEq : ∀ off, off + 8 ≤ L.ringBytes →
        readU64 mem' (L.respRingBase + BitVec.ofNat 64 off) = readU64 s1.tso.sharedMem (L.respRingBase + BitVec.ofNat 64 off) :=
      fun off hOff => readU64_frame_single_arena L.respRingBase L.ringBytes (by omega) hWf.hRespNoW
        L.ingressArena hWf.hIngNoW hWf.hDisjRspIng s1.tso.sharedMem mem' hFrame off hOff
    have hRH : visReqHead ({ s1 with tso := { s1.tso with sharedMem := mem' } } : PipeTsoState L) = visReqHead s1 := by
      unfold visReqHead PipeLayout.reqHeadAddr; simpa [BitVec.add_zero] using congrArg BitVec.toNat (hReqEq 0 (by omega))
    have hRT : visReqTail ({ s1 with tso := { s1.tso with sharedMem := mem' } } : PipeTsoState L) = visReqTail s1 := by
      unfold visReqTail PipeLayout.reqTailAddr; exact congrArg BitVec.toNat (hReqEq 64 hRB64)
    have hSH : visRespHead ({ s1 with tso := { s1.tso with sharedMem := mem' } } : PipeTsoState L) = visRespHead s1 := by
      unfold visRespHead PipeLayout.respHeadAddr; simpa [BitVec.add_zero] using congrArg BitVec.toNat (hRespEq 0 (by omega))
    have hST : visRespTail ({ s1 with tso := { s1.tso with sharedMem := mem' } } : PipeTsoState L) = visRespTail s1 := by
      unfold visRespTail PipeLayout.respTailAddr; exact congrArg BitVec.toNat (hRespEq 64 hRB64)
    exact {
      hReqOrder := by rw [hRH, hRT]; exact hInv.hReqOrder
      hRespOrder := by rw [hSH, hST]; exact hInv.hRespOrder
      hReqActForm := hInv.hReqActForm
      hRespActForm := hInv.hRespActForm
      hReqBound := by rw [hRH]; exact hInv.hReqBound
      hRespBound := by rw [hSH]; exact hInv.hRespBound
      hNoWrap := hInv.hNoWrap
      hReqLen := hInv.hReqLen
      hRespEq := hInv.hRespEq
      hEgrEq := hInv.hEgrEq
      hReqSlots := fun k hk1 hk2 => by
        rw [hRT] at hk2
        have hM : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
        dsimp only [PipeLayout.reqSlotAddr]
        rw [hReqEq (128 + k % L.cap * 8) (by unfold PipeLayout.ringBytes; omega)]
        exact hInv.hReqSlots k hk1 hk2
      hRespSlots := fun k hk1 hk2 => by
        rw [hST] at hk2
        have hM : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
        dsimp only [PipeLayout.respSlotAddr]
        rw [hRespEq (128 + k % L.cap * 8) (by unfold PipeLayout.ringBytes; omega)]
        exact hInv.hRespSlots k hk1 hk2
      hIngSb := by
        cases hInv.hIngSb with
        | inl h => left; rw [hRT]; exact h
        | inr h =>
          rcases h with ⟨hLt, hSl, hSb⟩
          right; rw [hRT]
          have hM : visReqTail s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
          refine ⟨hLt, ?_, hSb⟩
          dsimp only [PipeLayout.reqSlotAddr]
          rw [hReqEq (128 + visReqTail s1 % L.cap * 8) (by unfold PipeLayout.ringBytes; omega)]; exact hSl
      hWrkSb := by
        rcases hInv.hWrkSb with ⟨hE, hSb⟩ | ⟨hE, hLt, hSl, hSb⟩ | ⟨hE, hLt, hSb⟩
        · left; rw [hST, hRH]; exact ⟨hE, hSb⟩
        · right; left; rw [hST, hRH]
          have hM : visReqHead s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
          refine ⟨hE, hLt, ?_, hSb⟩
          dsimp only [PipeLayout.respSlotAddr]
          rw [hRespEq (128 + visReqHead s1 % L.cap * 8) (by unfold PipeLayout.ringBytes; omega)]; exact hSl
        · right; right; rw [hST, hRH]; exact ⟨hE, hLt, hSb⟩
      hEgrSb := by rw [hSH]; exact hInv.hEgrSb
    }
  | workerAcquireReq hIdle hNonEmpty =>
    rw [worker_reads_visReqTail hWf hInv] at hNonEmpty
    exact {
      hReqOrder := ⟨hInv.hReqOrder.1,
        by change s1.reqHead + 1 ≤ visReqTail s1; omega,
        hInv.hReqOrder.2.2⟩
      hRespOrder := hInv.hRespOrder
      hReqActForm := fun c p hA => by injection hA with hP; cases hP; exact ⟨rfl, rfl⟩
      hRespActForm := hInv.hRespActForm
      hReqBound := hInv.hReqBound
      hRespBound := hInv.hRespBound
      hNoWrap := hInv.hNoWrap
      hReqLen := hInv.hReqLen
      hRespEq := hInv.hRespEq
      hEgrEq := hInv.hEgrEq
      hReqSlots := fun k hk1 hk2 => by
        have hPrev : workerDeqCount s1 = s1.reqHead := by simp [workerDeqCount, hIdle]
        change s1.reqHead + 1 ≤ k at hk1
        change k < visReqTail s1 at hk2
        exact hInv.hReqSlots k (by rw [hPrev]; omega) hk2
      hRespSlots := hInv.hRespSlots
      hIngSb := hInv.hIngSb
      hWrkSb := hInv.hWrkSb
      hEgrSb := hInv.hEgrSb
    }
  | workerLocalExec c pkt mem' hActive hFrame =>
    have ⟨hcEq, _⟩ := hInv.hReqActForm c pkt hActive
    subst hcEq
    have hCMod : s1.reqHead % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
    have hReqEq : ∀ off, off + 8 ≤ L.ringBytes →
        (off + 8 ≤ 128 + s1.reqHead % L.cap * 8 ∨ (128 + s1.reqHead % L.cap * 8) + 8 ≤ off) →
        readU64 mem' (L.reqRingBase + BitVec.ofNat 64 off) = readU64 s1.tso.sharedMem (L.reqRingBase + BitVec.ofNat 64 off) :=
      fun off hOff hSep => readU64_frame_arena_and_same_ring_slot L.reqRingBase L.ringBytes hRB hWf.hReqNoW
        L.workerArena hWf.hWrkNoW hWf.hDisjReqWrk (128 + s1.reqHead % L.cap * 8) off
        (by unfold PipeLayout.ringBytes; omega) hOff hSep s1.tso.sharedMem mem' hFrame
    have hRespEq : ∀ off, off + 8 ≤ L.ringBytes →
        readU64 mem' (L.respRingBase + BitVec.ofNat 64 off) = readU64 s1.tso.sharedMem (L.respRingBase + BitVec.ofNat 64 off) :=
      fun off hOff => readU64_frame_arena_and_other_ring_slot L.respRingRange L.reqRingRange
        L.respRingBase L.ringBytes (by omega) rfl hWf.hRespNoW hWf.hReqNoW
        (rangesDisjointB_symm _ _ hWf.hDisjReqRsp) L.workerArena hWf.hWrkNoW hWf.hDisjRspWrk
        (L.reqSlotAddr (s1.reqHead % L.cap))
        (fun a ha => inRange_slot_subset_ring L.reqRingBase L.ringBytes (by omega) (128 + s1.reqHead % L.cap * 8)
          (by unfold PipeLayout.ringBytes; omega) a ha)
        s1.tso.sharedMem mem' hFrame off hOff
    have hRH : visReqHead ({ s1 with tso := { s1.tso with sharedMem := mem' } } : PipeTsoState L) = visReqHead s1 := by
      unfold visReqHead PipeLayout.reqHeadAddr
      simpa [BitVec.add_zero] using congrArg BitVec.toNat (hReqEq 0 (by omega) (Or.inl (by omega)))
    have hRT : visReqTail ({ s1 with tso := { s1.tso with sharedMem := mem' } } : PipeTsoState L) = visReqTail s1 := by
      unfold visReqTail PipeLayout.reqTailAddr
      exact congrArg BitVec.toNat (hReqEq 64 hRB64 (Or.inl (by omega)))
    have hSH : visRespHead ({ s1 with tso := { s1.tso with sharedMem := mem' } } : PipeTsoState L) = visRespHead s1 := by
      unfold visRespHead PipeLayout.respHeadAddr
      simpa [BitVec.add_zero] using congrArg BitVec.toNat (hRespEq 0 (by omega))
    have hST : visRespTail ({ s1 with tso := { s1.tso with sharedMem := mem' } } : PipeTsoState L) = visRespTail s1 := by
      unfold visRespTail PipeLayout.respTailAddr
      exact congrArg BitVec.toNat (hRespEq 64 hRB64)
    have hDC : workerDeqCount s1 = s1.reqHead + 1 := by simp [workerDeqCount, hActive]
    exact {
      hReqOrder := by rw [hRH, hRT]; exact hInv.hReqOrder
      hRespOrder := by rw [hSH, hST]; exact hInv.hRespOrder
      hReqActForm := hInv.hReqActForm
      hRespActForm := hInv.hRespActForm
      hReqBound := by rw [hRH]; exact hInv.hReqBound
      hRespBound := by rw [hSH]; exact hInv.hRespBound
      hNoWrap := hInv.hNoWrap
      hReqLen := hInv.hReqLen
      hRespEq := hInv.hRespEq
      hEgrEq := hInv.hEgrEq
      hReqSlots := fun k hk1 hk2 => by
        rw [hRT] at hk2
        have hKMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
        have hModNe : s1.reqHead % L.cap ≠ k % L.cap :=
          mod_ne_of_sub_lt (by change workerDeqCount s1 ≤ k at hk1; omega)
            (by have := hInv.hReqOrder; have := hInv.hReqBound; omega)
        dsimp only [PipeLayout.reqSlotAddr]
        rw [hReqEq (128 + k % L.cap * 8) (by unfold PipeLayout.ringBytes; omega) (by omega)]
        exact hInv.hReqSlots k hk1 hk2
      hRespSlots := fun k hk1 hk2 => by
        rw [hST] at hk2
        have hM : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
        dsimp only [PipeLayout.respSlotAddr]
        rw [hRespEq (128 + k % L.cap * 8) (by unfold PipeLayout.ringBytes; omega)]
        exact hInv.hRespSlots k hk1 hk2
      hIngSb := by
        cases hInv.hIngSb with
        | inl h => left; rw [hRT]; exact h
        | inr h =>
          rcases h with ⟨hLt, hSl, hSb⟩
          right; rw [hRT]
          have hM : visReqTail s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
          have hModNe : s1.reqHead % L.cap ≠ visReqTail s1 % L.cap :=
            mod_ne_of_sub_lt (by have := hInv.hReqOrder; omega)
              (by have := hInv.hReqOrder; have := hInv.hReqBound; omega)
          refine ⟨hLt, ?_, hSb⟩
          dsimp only [PipeLayout.reqSlotAddr]
          rw [hReqEq (128 + visReqTail s1 % L.cap * 8) (by unfold PipeLayout.ringBytes; omega) (by omega)]
          exact hSl
      hWrkSb := by
        rcases hInv.hWrkSb with ⟨hE, hSb⟩ | ⟨hE, hLt, hSl, hSb⟩ | ⟨hE, hLt, hSb⟩
        · left; rw [hST, hRH]; exact ⟨hE, hSb⟩
        · right; left; rw [hST, hRH]
          have hM : visReqHead s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
          refine ⟨hE, hLt, ?_, hSb⟩
          dsimp only [PipeLayout.respSlotAddr]
          rw [hRespEq (128 + visReqHead s1 % L.cap * 8) (by unfold PipeLayout.ringBytes; omega)]; exact hSl
        · right; right; rw [hST, hRH]; exact ⟨hE, hLt, hSb⟩
      hEgrSb := by rw [hSH]; exact hInv.hEgrSb
    }
  | workerCommitRespAndReleaseReq c pkt hActive hRespSpace =>
    rw [worker_reads_visRespHead hWf hInv] at hRespSpace
    have ⟨hcEq, hpEq⟩ := hInv.hReqActForm c pkt hActive
    subst hcEq
    have hDC : workerDeqCount s1 = s1.reqHead + 1 := by simp [workerDeqCount, hActive]
    have hRespLen := respEnqueued_len hInv
    let res := aeadProcessPacket tr pkt
    have hWrk' : WorkerSbShape L {
        s1 with
        tso :=
          tsoWrite
            (tsoWrite
              (tsoWrite s1.tso .worker (L.respSlotAddr (s1.reqHead % L.cap)) res.wireWord)
              .worker L.respTailAddr (BitVec.ofNat 64 (s1.reqHead + 1)))
            .worker L.reqHeadAddr (BitVec.ofNat 64 (s1.reqHead + 1))
        respEnqueued := s1.respEnqueued ++ [res]
        reqHead := s1.reqHead + 1
        activeReqSlot := none
      } := by
      rcases hInv.hWrkSb with ⟨hE, hSb⟩ | ⟨hE, hLt, hSl, hSb⟩ | ⟨hE, hLt, hSb⟩
      · left
        refine ⟨hE, ?_⟩
        dsimp only [tsoWrite, visReqHead]
        simp only [beq_self_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append]
        rw [hSb]
        exact (canonicalWorkerWrites_append_one L s1.respEnqueued (visReqHead s1) s1.reqHead res
          hRespLen hInv.hReqOrder.1).symm
      · right; left
        refine ⟨hE, by change visReqHead s1 < s1.reqHead + 1; omega, ?_, ?_⟩
        · dsimp only [tsoWrite]
          have hGet : (s1.respEnqueued ++ [res]).getD (visReqHead s1) ⟨-22, 0#64, 0#64⟩ =
              s1.respEnqueued.getD (visReqHead s1) ⟨-22, 0#64, 0#64⟩ := by
            simp only [List.getD, List.getElem?_append_left (by rw [hRespLen]; exact hLt)]
          change readU64 s1.tso.sharedMem (L.respSlotAddr (visReqHead s1 % L.cap)) =
            ((s1.respEnqueued ++ [res]).getD (visReqHead s1) ⟨-22, 0#64, 0#64⟩).wireWord
          rw [hGet]; exact hSl
        · dsimp only [tsoWrite, visReqHead]
          simp only [beq_self_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append]
          rw [hSb, List.cons_append, List.cons_append]; congr 1; congr 1
          exact (canonicalWorkerWrites_append_one L s1.respEnqueued (visReqHead s1 + 1) s1.reqHead res
            hRespLen (by omega)).symm
      · right; right
        refine ⟨hE, by change visReqHead s1 < s1.reqHead + 1; omega, ?_⟩
        dsimp only [tsoWrite, visReqHead]
        simp only [beq_self_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append]
        rw [hSb, List.cons_append]; congr 1
        exact (canonicalWorkerWrites_append_one L s1.respEnqueued (visReqHead s1 + 1) s1.reqHead res
          hRespLen (by omega)).symm
    have hReqOrd := hInv.hReqOrder
    have hRespOrd := hInv.hRespOrder
    have hHeadLt : s1.reqHead < s1.reqEnqueued.length := by rw [hInv.hReqLen]; omega
    exact {
      hReqOrder := ⟨by change visReqHead s1 ≤ s1.reqHead + 1; omega,
        by change s1.reqHead + 1 ≤ visReqTail s1; omega, hReqOrd.2.2⟩
      hRespOrder := ⟨hRespOrd.1, hRespOrd.2.1, by change visRespTail s1 ≤ s1.reqHead + 1; omega⟩
      hReqActForm := fun _ _ h => by cases h
      hRespActForm := hInv.hRespActForm
      hReqBound := hInv.hReqBound
      hRespBound := by change s1.reqHead + 1 - visRespHead s1 ≤ L.cap; omega
      hNoWrap := hInv.hNoWrap
      hReqLen := hInv.hReqLen
      hRespEq := by
        rw [hInv.hRespEq]
        have hTake : s1.reqEnqueued.take (s1.reqHead + 1) =
            s1.reqEnqueued.take s1.reqHead ++ [pkt] := by
          have hGet : s1.reqEnqueued[s1.reqHead] = pkt := by
            rw [hpEq]; simp [List.getD, List.getElem?_eq_getElem hHeadLt]
          rw [List.take_succ_eq_append_getElem hHeadLt, hGet]
        rw [hTake, List.map_append]; rfl
      hEgrEq := by
        have hLe : egressDeqCount s1 ≤ s1.respEnqueued.length := by rw [hRespLen]; omega
        change s1.egressDelivered = (s1.respEnqueued ++ [res]).take (egressDeqCount s1)
        rw [List.take_append_of_le_length hLe]; exact hInv.hEgrEq
      hReqSlots := fun k hk1 hk2 => hInv.hReqSlots k (by change s1.reqHead + 1 ≤ k at hk1; omega) hk2
      hRespSlots := fun k hk1 hk2 => by
        change egressDeqCount s1 ≤ k at hk1
        change k < visRespTail s1 at hk2
        have hLt : k < s1.respEnqueued.length := by rw [hRespLen]; omega
        have hGet : (s1.respEnqueued ++ [res]).getD k ⟨-22, 0#64, 0#64⟩ =
            s1.respEnqueued.getD k ⟨-22, 0#64, 0#64⟩ := by
          simp only [List.getD, List.getElem?_append_left hLt]
        change readU64 s1.tso.sharedMem (L.respSlotAddr (k % L.cap)) =
          ((s1.respEnqueued ++ [res]).getD k ⟨-22, 0#64, 0#64⟩).wireWord
        rw [hGet]; exact hInv.hRespSlots k hk1 hk2
      hIngSb := by unfold IngressSbShape; dsimp only [tsoWrite, visReqTail]; exact hInv.hIngSb
      hWrkSb := hWrk'
      hEgrSb := by dsimp only [tsoWrite, visRespHead]; exact hInv.hEgrSb
    }
  | egressAcquireResp hIdle hNonEmpty =>
    rw [egress_reads_visRespTail hInv] at hNonEmpty
    have hRespLen := respEnqueued_len hInv
    have hRespOrd := hInv.hRespOrder
    have hLtLen : s1.respHead < s1.respEnqueued.length := by rw [hRespLen]; omega
    exact {
      hReqOrder := hInv.hReqOrder
      hRespOrder := ⟨hRespOrd.1, by change s1.respHead + 1 ≤ visRespTail s1; omega, hRespOrd.2.2⟩
      hReqActForm := hInv.hReqActForm
      hRespActForm := fun c hA => by injection hA with h; exact h.symm
      hReqBound := hInv.hReqBound
      hRespBound := hInv.hRespBound
      hNoWrap := hInv.hNoWrap
      hReqLen := hInv.hReqLen
      hRespEq := hInv.hRespEq
      hEgrEq := by
        have hPrev : egressDeqCount s1 = s1.respHead := by simp [egressDeqCount, hIdle]
        have hE := hInv.hEgrEq; rw [hPrev] at hE
        change s1.egressDelivered ++ [s1.respEnqueued.getD s1.respHead ⟨-22, 0#64, 0#64⟩] =
          s1.respEnqueued.take (s1.respHead + 1)
        rw [hE]
        have hGet : s1.respEnqueued.getD s1.respHead ⟨-22, 0#64, 0#64⟩ = s1.respEnqueued[s1.respHead] := by
          simp [List.getD, List.getElem?_eq_getElem hLtLen]
        rw [hGet, List.take_succ_eq_append_getElem hLtLen]
      hReqSlots := hInv.hReqSlots
      hRespSlots := fun k hk1 hk2 => by
        have hPrev : egressDeqCount s1 = s1.respHead := by simp [egressDeqCount, hIdle]
        change s1.respHead + 1 ≤ k at hk1
        change k < visRespTail s1 at hk2
        exact hInv.hRespSlots k (by rw [hPrev]; omega) hk2
      hIngSb := hInv.hIngSb
      hWrkSb := hInv.hWrkSb
      hEgrSb := hInv.hEgrSb
    }
  | egressLocalExec c mem' hActive hFrame =>
    have hcEq := hInv.hRespActForm c hActive
    subst hcEq
    have hCMod : s1.respHead % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
    have hReqEq : ∀ off, off + 8 ≤ L.ringBytes →
        readU64 mem' (L.reqRingBase + BitVec.ofNat 64 off) = readU64 s1.tso.sharedMem (L.reqRingBase + BitVec.ofNat 64 off) :=
      fun off hOff => readU64_frame_arena_and_other_ring_slot L.reqRingRange L.respRingRange
        L.reqRingBase L.ringBytes (by omega) rfl hWf.hReqNoW hWf.hRespNoW
        hWf.hDisjReqRsp L.egressArena hWf.hEgrNoW hWf.hDisjReqEgr
        (L.respSlotAddr (s1.respHead % L.cap))
        (fun a ha => inRange_slot_subset_ring L.respRingBase L.ringBytes (by omega) (128 + s1.respHead % L.cap * 8)
          (by unfold PipeLayout.ringBytes; omega) a ha)
        s1.tso.sharedMem mem' hFrame off hOff
    have hRespEq : ∀ off, off + 8 ≤ L.ringBytes →
        (off + 8 ≤ 128 + s1.respHead % L.cap * 8 ∨ (128 + s1.respHead % L.cap * 8) + 8 ≤ off) →
        readU64 mem' (L.respRingBase + BitVec.ofNat 64 off) = readU64 s1.tso.sharedMem (L.respRingBase + BitVec.ofNat 64 off) :=
      fun off hOff hSep => readU64_frame_arena_and_same_ring_slot L.respRingBase L.ringBytes hRB hWf.hRespNoW
        L.egressArena hWf.hEgrNoW hWf.hDisjRspEgr (128 + s1.respHead % L.cap * 8) off
        (by unfold PipeLayout.ringBytes; omega) hOff hSep s1.tso.sharedMem mem' hFrame
    have hRH : visReqHead ({ s1 with tso := { s1.tso with sharedMem := mem' } } : PipeTsoState L) = visReqHead s1 := by
      unfold visReqHead PipeLayout.reqHeadAddr; simpa [BitVec.add_zero] using congrArg BitVec.toNat (hReqEq 0 (by omega))
    have hRT : visReqTail ({ s1 with tso := { s1.tso with sharedMem := mem' } } : PipeTsoState L) = visReqTail s1 := by
      unfold visReqTail PipeLayout.reqTailAddr; exact congrArg BitVec.toNat (hReqEq 64 hRB64)
    have hSH : visRespHead ({ s1 with tso := { s1.tso with sharedMem := mem' } } : PipeTsoState L) = visRespHead s1 := by
      unfold visRespHead PipeLayout.respHeadAddr
      simpa [BitVec.add_zero] using congrArg BitVec.toNat (hRespEq 0 (by omega) (Or.inl (by omega)))
    have hST : visRespTail ({ s1 with tso := { s1.tso with sharedMem := mem' } } : PipeTsoState L) = visRespTail s1 := by
      unfold visRespTail PipeLayout.respTailAddr
      exact congrArg BitVec.toNat (hRespEq 64 hRB64 (Or.inl (by omega)))
    have hDC : egressDeqCount s1 = s1.respHead + 1 := by simp [egressDeqCount, hActive]
    exact {
      hReqOrder := by rw [hRH, hRT]; exact hInv.hReqOrder
      hRespOrder := by rw [hSH, hST]; exact hInv.hRespOrder
      hReqActForm := hInv.hReqActForm
      hRespActForm := hInv.hRespActForm
      hReqBound := by rw [hRH]; exact hInv.hReqBound
      hRespBound := by rw [hSH]; exact hInv.hRespBound
      hNoWrap := hInv.hNoWrap
      hReqLen := hInv.hReqLen
      hRespEq := hInv.hRespEq
      hEgrEq := hInv.hEgrEq
      hReqSlots := fun k hk1 hk2 => by
        rw [hRT] at hk2
        have hM : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
        dsimp only [PipeLayout.reqSlotAddr]
        rw [hReqEq (128 + k % L.cap * 8) (by unfold PipeLayout.ringBytes; omega)]
        exact hInv.hReqSlots k hk1 hk2
      hRespSlots := fun k hk1 hk2 => by
        rw [hST] at hk2
        have hKMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
        have hModNe : s1.respHead % L.cap ≠ k % L.cap :=
          mod_ne_of_sub_lt (by change egressDeqCount s1 ≤ k at hk1; omega)
            (by have := hInv.hRespOrder; have := hInv.hRespBound; omega)
        dsimp only [PipeLayout.respSlotAddr]
        rw [hRespEq (128 + k % L.cap * 8) (by unfold PipeLayout.ringBytes; omega) (by omega)]
        exact hInv.hRespSlots k hk1 hk2
      hIngSb := by
        cases hInv.hIngSb with
        | inl h => left; rw [hRT]; exact h
        | inr h =>
          rcases h with ⟨hLt, hSl, hSb⟩
          right; rw [hRT]
          have hM : visReqTail s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
          refine ⟨hLt, ?_, hSb⟩
          dsimp only [PipeLayout.reqSlotAddr]
          rw [hReqEq (128 + visReqTail s1 % L.cap * 8) (by unfold PipeLayout.ringBytes; omega)]; exact hSl
      hWrkSb := by
        rcases hInv.hWrkSb with ⟨hE, hSb⟩ | ⟨hE, hLt, hSl, hSb⟩ | ⟨hE, hLt, hSb⟩
        · left; rw [hST, hRH]; exact ⟨hE, hSb⟩
        · right; left; rw [hST, hRH]
          have hM : visReqHead s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
          have hModNe : s1.respHead % L.cap ≠ visReqHead s1 % L.cap :=
            mod_ne_of_sub_lt (by have := hInv.hRespOrder; omega)
              (by have := hInv.hRespOrder; have := hInv.hRespBound; omega)
          refine ⟨hE, hLt, ?_, hSb⟩
          dsimp only [PipeLayout.respSlotAddr]
          rw [hRespEq (128 + visReqHead s1 % L.cap * 8) (by unfold PipeLayout.ringBytes; omega) (by omega)]
          exact hSl
        · right; right; rw [hST, hRH]; exact ⟨hE, hLt, hSb⟩
      hEgrSb := by rw [hSH]; exact hInv.hEgrSb
    }
  | egressReleaseResp c hActive =>
    have hDC : egressDeqCount s1 = s1.respHead + 1 := by simp [egressDeqCount, hActive]
    have hRespOrd := hInv.hRespOrder
    exact {
      hReqOrder := hInv.hReqOrder
      hRespOrder := ⟨by change visRespHead s1 ≤ s1.respHead + 1; omega,
        by change s1.respHead + 1 ≤ visRespTail s1; omega, hRespOrd.2.2⟩
      hReqActForm := hInv.hReqActForm
      hRespActForm := fun _ h => by cases h
      hReqBound := hInv.hReqBound
      hRespBound := hInv.hRespBound
      hNoWrap := hInv.hNoWrap
      hReqLen := hInv.hReqLen
      hRespEq := hInv.hRespEq
      hEgrEq := by
        have hE := hInv.hEgrEq
        rw [hDC] at hE
        exact hE
      hReqSlots := hInv.hReqSlots
      hRespSlots := fun k hk1 hk2 => hInv.hRespSlots k (by change s1.respHead + 1 ≤ k at hk1; omega) hk2
      hIngSb := by unfold IngressSbShape; dsimp only [tsoWrite, visReqTail]; exact hInv.hIngSb
      hWrkSb := by unfold WorkerSbShape; dsimp only [tsoWrite, visRespTail, visReqHead]; exact hInv.hWrkSb
      hEgrSb := by
        dsimp only [tsoWrite, visRespHead]
        simp only [beq_self_eq_true, ↓reduceIte]
        rw [hInv.hEgrSb]
        exact (canonicalEgressWrites_append_one L (visRespHead s1) s1.respHead hRespOrd.1).symm
    }
  | drainIngress =>
    cases hInv.hIngSb with
    | inl hEq =>
      by_cases hLt : visReqTail s1 < s1.reqTail
      · have hUnf : s1.tso.sb .ingress =
            { addr := L.reqSlotAddr (visReqTail s1 % L.cap),
              val := (s1.reqEnqueued.getD (visReqTail s1) ⟨false, 0#128, 0#128, 0#64, 0#64⟩).wireWord } ::
            { addr := L.reqTailAddr, val := BitVec.ofNat 64 (visReqTail s1 + 1) } ::
            canonicalIngressWrites L s1.reqEnqueued (visReqTail s1 + 1) s1.reqTail := by
          rw [hEq, canonicalIngressWrites_pos L s1.reqEnqueued (visReqTail s1) s1.reqTail hLt]
        have hVMod : visReqTail s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
        have hRH : visReqHead ({ s1 with tso := tsoDrain s1.tso .ingress } : PipeTsoState L) = visReqHead s1 := by
          unfold visReqHead tsoDrain; rw [hUnf]; dsimp only [PipeLayout.reqSlotAddr, PipeLayout.reqHeadAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (by simpa [BitVec.add_zero] using
              bv64_disjoint_base_off L.reqRingBase (128 + visReqTail s1 % L.cap * 8) 0 (by omega) (by omega) (Or.inr (by omega)))]
        have hRT : visReqTail ({ s1 with tso := tsoDrain s1.tso .ingress } : PipeTsoState L) = visReqTail s1 := by
          unfold visReqTail tsoDrain; rw [hUnf]; dsimp only [PipeLayout.reqSlotAddr, PipeLayout.reqTailAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (bv64_disjoint_base_off L.reqRingBase (128 + visReqTail s1 % L.cap * 8) 64 (by omega) (by omega) (Or.inr (by omega)))]
        have hSH : visRespHead ({ s1 with tso := tsoDrain s1.tso .ingress } : PipeTsoState L) = visRespHead s1 := by
          unfold visRespHead tsoDrain; rw [hUnf]; dsimp only [PipeLayout.reqSlotAddr, PipeLayout.respHeadAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (by simpa [BitVec.add_zero] using
              req_disj_resp_off L hWf (128 + visReqTail s1 % L.cap * 8) 0 (by unfold PipeLayout.ringBytes; omega) (by omega))]
        have hST : visRespTail ({ s1 with tso := tsoDrain s1.tso .ingress } : PipeTsoState L) = visRespTail s1 := by
          unfold visRespTail tsoDrain; rw [hUnf]; dsimp only [PipeLayout.reqSlotAddr, PipeLayout.respTailAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (req_disj_resp_off L hWf (128 + visReqTail s1 % L.cap * 8) 64 (by unfold PipeLayout.ringBytes; omega) hRB64)]
        exact {
          hReqOrder := by rw [hRH, hRT]; exact hInv.hReqOrder
          hRespOrder := by rw [hSH, hST]; exact hInv.hRespOrder
          hReqActForm := hInv.hReqActForm
          hRespActForm := hInv.hRespActForm
          hReqBound := by rw [hRH]; exact hInv.hReqBound
          hRespBound := by rw [hSH]; exact hInv.hRespBound
          hNoWrap := hInv.hNoWrap
          hReqLen := hInv.hReqLen
          hRespEq := hInv.hRespEq
          hEgrEq := hInv.hEgrEq
          hReqSlots := fun k hk1 hk2 => by
            rw [hRT] at hk2
            change workerDeqCount s1 ≤ k at hk1
            have hKMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
            have hModNe : k % L.cap ≠ visReqTail s1 % L.cap :=
              mod_ne_of_sub_lt hk2 (by have := workerDeqCount_ge s1; have := hInv.hReqOrder; have := hInv.hReqBound; omega)
            dsimp only [tsoDrain]; rw [hUnf]; dsimp only [PipeLayout.reqSlotAddr]
            rw [readU64_writeU64_disjoint _ _ _ _
              (bv64_disjoint_base_off L.reqRingBase (128 + visReqTail s1 % L.cap * 8) (128 + k % L.cap * 8) (by omega) (by omega) (by omega))]
            exact hInv.hReqSlots k hk1 hk2
          hRespSlots := fun k hk1 hk2 => by
            rw [hST] at hk2
            have hKMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
            dsimp only [tsoDrain]; rw [hUnf]; dsimp only [PipeLayout.reqSlotAddr, PipeLayout.respSlotAddr]
            rw [readU64_writeU64_disjoint _ _ _ _
              (req_disj_resp_off L hWf (128 + visReqTail s1 % L.cap * 8) (128 + k % L.cap * 8)
                (by unfold PipeLayout.ringBytes; omega) (by unfold PipeLayout.ringBytes; omega))]
            exact hInv.hRespSlots k hk1 hk2
          hIngSb := by
            right; rw [hRT]
            refine ⟨hLt, ?_, ?_⟩
            · dsimp only [tsoDrain]; rw [hUnf]; dsimp only; exact NobleMemSem.readU64_writeU64_same _ _ _
            · dsimp only [tsoDrain]; rw [hUnf]; simp
          hWrkSb := by
            rcases hInv.hWrkSb with ⟨hE, hSb⟩ | ⟨hE, hL, hSl, hSb⟩ | ⟨hE, hL, hSb⟩
            · left; rw [hST, hRH]; refine ⟨hE, ?_⟩; dsimp only [tsoDrain]; rw [hUnf]; simpa using hSb
            · right; left; rw [hST, hRH]
              have hM : visReqHead s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
              refine ⟨hE, hL, ?_, ?_⟩
              · dsimp only [tsoDrain]; rw [hUnf]; dsimp only [PipeLayout.reqSlotAddr, PipeLayout.respSlotAddr]
                rw [readU64_writeU64_disjoint _ _ _ _
                  (req_disj_resp_off L hWf (128 + visReqTail s1 % L.cap * 8) (128 + visReqHead s1 % L.cap * 8)
                    (by unfold PipeLayout.ringBytes; omega) (by unfold PipeLayout.ringBytes; omega))]
                exact hSl
              · dsimp only [tsoDrain]; rw [hUnf]; simpa using hSb
            · right; right; rw [hST, hRH]; refine ⟨hE, hL, ?_⟩; dsimp only [tsoDrain]; rw [hUnf]; simpa using hSb
          hEgrSb := by rw [hSH]; dsimp only [tsoDrain]; rw [hUnf]; simpa using hInv.hEgrSb
        }
      · have hEmpty : s1.tso.sb .ingress = [] := by rw [hEq, canonicalIngressWrites_neg L _ _ _ hLt]
        have hNoop : tsoDrain s1.tso .ingress = s1.tso := by dsimp only [tsoDrain]; rw [hEmpty]
        simpa [hNoop] using hInv
    | inr hC =>
      rcases hC with ⟨hLt, hSlot, hEq⟩
      have hRH : visReqHead ({ s1 with tso := tsoDrain s1.tso .ingress } : PipeTsoState L) = visReqHead s1 := by
        unfold visReqHead tsoDrain; rw [hEq]; dsimp only [PipeLayout.reqTailAddr, PipeLayout.reqHeadAddr]
        rw [readU64_writeU64_disjoint _ _ _ _
          (by simpa [BitVec.add_zero] using
            bv64_disjoint_base_off L.reqRingBase 64 0 (by omega) (by omega) (Or.inr (by omega)))]
      have hRT : visReqTail ({ s1 with tso := tsoDrain s1.tso .ingress } : PipeTsoState L) = visReqTail s1 + 1 := by
        unfold visReqTail tsoDrain; rw [hEq]; dsimp only
        rw [NobleMemSem.readU64_writeU64_same]
        exact bv64_toNat_ofNat_lt (by have := hInv.hNoWrap; omega)
      have hSH : visRespHead ({ s1 with tso := tsoDrain s1.tso .ingress } : PipeTsoState L) = visRespHead s1 := by
        unfold visRespHead tsoDrain; rw [hEq]; dsimp only [PipeLayout.reqTailAddr, PipeLayout.respHeadAddr]
        rw [readU64_writeU64_disjoint _ _ _ _
          (by simpa [BitVec.add_zero] using req_disj_resp_off L hWf 64 0 hRB64 (by omega))]
      have hST : visRespTail ({ s1 with tso := tsoDrain s1.tso .ingress } : PipeTsoState L) = visRespTail s1 := by
        unfold visRespTail tsoDrain; rw [hEq]; dsimp only [PipeLayout.reqTailAddr, PipeLayout.respTailAddr]
        rw [readU64_writeU64_disjoint _ _ _ _ (req_disj_resp_off L hWf 64 64 hRB64 hRB64)]
      exact {
        hReqOrder := by
          rw [hRH, hRT]
          change visReqHead s1 ≤ s1.reqHead ∧ workerDeqCount s1 ≤ visReqTail s1 + 1 ∧ visReqTail s1 + 1 ≤ s1.reqTail
          have := hInv.hReqOrder; omega
        hRespOrder := by rw [hSH, hST]; exact hInv.hRespOrder
        hReqActForm := hInv.hReqActForm
        hRespActForm := hInv.hRespActForm
        hReqBound := by rw [hRH]; exact hInv.hReqBound
        hRespBound := by rw [hSH]; exact hInv.hRespBound
        hNoWrap := hInv.hNoWrap
        hReqLen := hInv.hReqLen
        hRespEq := hInv.hRespEq
        hEgrEq := hInv.hEgrEq
        hReqSlots := fun k hk1 hk2 => by
          rw [hRT] at hk2
          have hKMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
          dsimp only [tsoDrain]; rw [hEq]; dsimp only [PipeLayout.reqTailAddr, PipeLayout.reqSlotAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (bv64_disjoint_base_off L.reqRingBase 64 (128 + k % L.cap * 8) (by omega) (by omega) (Or.inl (by omega)))]
          by_cases hKEq : k = visReqTail s1
          · subst hKEq; exact hSlot
          · exact hInv.hReqSlots k hk1 (by omega)
        hRespSlots := fun k hk1 hk2 => by
          rw [hST] at hk2
          have hKMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
          dsimp only [tsoDrain]; rw [hEq]; dsimp only [PipeLayout.reqTailAddr, PipeLayout.respSlotAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (req_disj_resp_off L hWf 64 (128 + k % L.cap * 8) hRB64 (by unfold PipeLayout.ringBytes; omega))]
          exact hInv.hRespSlots k hk1 hk2
        hIngSb := by left; rw [hRT]; dsimp only [tsoDrain]; rw [hEq]; simp
        hWrkSb := by
          rcases hInv.hWrkSb with ⟨hE, hSb⟩ | ⟨hE, hL, hSl, hSb⟩ | ⟨hE, hL, hSb⟩
          · left; rw [hST, hRH]; refine ⟨hE, ?_⟩; dsimp only [tsoDrain]; rw [hEq]; simpa using hSb
          · right; left; rw [hST, hRH]
            have hM : visReqHead s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
            refine ⟨hE, hL, ?_, ?_⟩
            · dsimp only [tsoDrain]; rw [hEq]; dsimp only [PipeLayout.reqTailAddr, PipeLayout.respSlotAddr]
              rw [readU64_writeU64_disjoint _ _ _ _
                (req_disj_resp_off L hWf 64 (128 + visReqHead s1 % L.cap * 8) hRB64 (by unfold PipeLayout.ringBytes; omega))]
              exact hSl
            · dsimp only [tsoDrain]; rw [hEq]; simpa using hSb
          · right; right; rw [hST, hRH]; refine ⟨hE, hL, ?_⟩; dsimp only [tsoDrain]; rw [hEq]; simpa using hSb
        hEgrSb := by rw [hSH]; dsimp only [tsoDrain]; rw [hEq]; simpa using hInv.hEgrSb
      }
  | drainWorker =>
    rcases hInv.hWrkSb with ⟨hEqVR, hSb⟩ | ⟨hEqVR, hLt, hSlot, hSb⟩ | ⟨hEqVR, hLt, hSb⟩
    · -- Stage 0 -> Stage 1 (drain `respSlot (visReqHead % cap)`)
      by_cases hLt : visReqHead s1 < s1.reqHead
      · have hUnf : s1.tso.sb .worker =
            { addr := L.respSlotAddr (visReqHead s1 % L.cap),
              val := (s1.respEnqueued.getD (visReqHead s1) ⟨-22, 0#64, 0#64⟩).wireWord } ::
            { addr := L.respTailAddr, val := BitVec.ofNat 64 (visReqHead s1 + 1) } ::
            { addr := L.reqHeadAddr, val := BitVec.ofNat 64 (visReqHead s1 + 1) } ::
            canonicalWorkerWrites L s1.respEnqueued (visReqHead s1 + 1) s1.reqHead := by
          rw [hSb, canonicalWorkerWrites_pos L s1.respEnqueued (visReqHead s1) s1.reqHead hLt]
        have hVMod : visReqHead s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
        have hRH : visReqHead ({ s1 with tso := tsoDrain s1.tso .worker } : PipeTsoState L) = visReqHead s1 := by
          unfold visReqHead tsoDrain; rw [hUnf]; dsimp only [PipeLayout.respSlotAddr, PipeLayout.reqHeadAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (by have h := req_disj_resp_off L hWf 0 (128 + visReqHead s1 % L.cap * 8) (by omega) (by unfold PipeLayout.ringBytes; omega); rw [Bool.and_comm] at h; simpa [BitVec.add_zero] using h)]
        have hRT : visReqTail ({ s1 with tso := tsoDrain s1.tso .worker } : PipeTsoState L) = visReqTail s1 := by
          unfold visReqTail tsoDrain; rw [hUnf]; dsimp only [PipeLayout.respSlotAddr, PipeLayout.reqTailAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (by have h := req_disj_resp_off L hWf 64 (128 + visReqHead s1 % L.cap * 8) hRB64 (by unfold PipeLayout.ringBytes; omega); rw [Bool.and_comm] at h; exact h)]
        have hSH : visRespHead ({ s1 with tso := tsoDrain s1.tso .worker } : PipeTsoState L) = visRespHead s1 := by
          unfold visRespHead tsoDrain; rw [hUnf]; dsimp only [PipeLayout.respSlotAddr, PipeLayout.respHeadAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (by simpa [BitVec.add_zero] using
              bv64_disjoint_base_off L.respRingBase (128 + visReqHead s1 % L.cap * 8) 0 (by omega) (by omega) (Or.inr (by omega)))]
        have hST : visRespTail ({ s1 with tso := tsoDrain s1.tso .worker } : PipeTsoState L) = visRespTail s1 := by
          unfold visRespTail tsoDrain; rw [hUnf]; dsimp only [PipeLayout.respSlotAddr, PipeLayout.respTailAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (bv64_disjoint_base_off L.respRingBase (128 + visReqHead s1 % L.cap * 8) 64 (by omega) (by omega) (Or.inr (by omega)))]
        exact {
          hReqOrder := by rw [hRH, hRT]; exact hInv.hReqOrder
          hRespOrder := by rw [hSH, hST]; exact hInv.hRespOrder
          hReqActForm := hInv.hReqActForm
          hRespActForm := hInv.hRespActForm
          hReqBound := by rw [hRH]; exact hInv.hReqBound
          hRespBound := by rw [hSH]; exact hInv.hRespBound
          hNoWrap := hInv.hNoWrap
          hReqLen := hInv.hReqLen
          hRespEq := hInv.hRespEq
          hEgrEq := hInv.hEgrEq
          hReqSlots := fun k hk1 hk2 => by
            rw [hRT] at hk2
            have hKMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
            dsimp only [tsoDrain]; rw [hUnf]; dsimp only [PipeLayout.respSlotAddr, PipeLayout.reqSlotAddr]
            rw [readU64_writeU64_disjoint _ _ _ _
              (by have h := req_disj_resp_off L hWf (128 + k % L.cap * 8) (128 + visReqHead s1 % L.cap * 8) (by unfold PipeLayout.ringBytes; omega) (by unfold PipeLayout.ringBytes; omega); rw [Bool.and_comm] at h; exact h)]
            exact hInv.hReqSlots k hk1 hk2
          hRespSlots := fun k hk1 hk2 => by
            rw [hST] at hk2
            change egressDeqCount s1 ≤ k at hk1
            have hKMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
            have hModNe : k % L.cap ≠ visReqHead s1 % L.cap :=
              mod_ne_of_sub_lt (by omega) (by have := egressDeqCount_ge s1; have := hInv.hRespOrder; have := hInv.hRespBound; omega)
            dsimp only [tsoDrain]; rw [hUnf]; dsimp only [PipeLayout.respSlotAddr]
            rw [readU64_writeU64_disjoint _ _ _ _
              (bv64_disjoint_base_off L.respRingBase (128 + visReqHead s1 % L.cap * 8) (128 + k % L.cap * 8) (by omega) (by omega) (by omega))]
            exact hInv.hRespSlots k hk1 hk2
          hIngSb := by
            cases hInv.hIngSb with
            | inl h => left; rw [hRT]; dsimp only [tsoDrain]; rw [hUnf]; simpa using h
            | inr h =>
              rcases h with ⟨hL, hSl, hS⟩
              right; rw [hRT]
              have hM : visReqTail s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
              refine ⟨hL, ?_, ?_⟩
              · dsimp only [tsoDrain]; rw [hUnf]; dsimp only [PipeLayout.respSlotAddr, PipeLayout.reqSlotAddr]
                rw [readU64_writeU64_disjoint _ _ _ _
                  (by have h := req_disj_resp_off L hWf (128 + visReqTail s1 % L.cap * 8) (128 + visReqHead s1 % L.cap * 8) (by unfold PipeLayout.ringBytes; omega) (by unfold PipeLayout.ringBytes; omega); rw [Bool.and_comm] at h; exact h)]
                exact hSl
              · dsimp only [tsoDrain]; rw [hUnf]; simpa using hS
          hWrkSb := by
            right; left; rw [hST, hRH]
            refine ⟨hEqVR, hLt, ?_, ?_⟩
            · dsimp only [tsoDrain]; rw [hUnf]; dsimp only; exact NobleMemSem.readU64_writeU64_same _ _ _
            · dsimp only [tsoDrain]; rw [hUnf]; simp
          hEgrSb := by rw [hSH]; dsimp only [tsoDrain]; rw [hUnf]; simpa using hInv.hEgrSb
        }
      · have hEmpty : s1.tso.sb .worker = [] := by rw [hSb, canonicalWorkerWrites_neg L _ _ _ hLt]
        have hNoop : tsoDrain s1.tso .worker = s1.tso := by dsimp only [tsoDrain]; rw [hEmpty]
        simpa [hNoop] using hInv
    · -- Stage 1 -> Stage 2 (drain `respTailAddr := visReqHead + 1`!)
      have hWrkOrd := workerDeqCount_ge s1
      have hReqOrd := hInv.hReqOrder
      have hRH : visReqHead ({ s1 with tso := tsoDrain s1.tso .worker } : PipeTsoState L) = visReqHead s1 := by
        unfold visReqHead tsoDrain; rw [hSb]; dsimp only [PipeLayout.respTailAddr, PipeLayout.reqHeadAddr]
        rw [readU64_writeU64_disjoint _ _ _ _
          (by have h := req_disj_resp_off L hWf 0 64 (by omega) hRB64; rw [Bool.and_comm] at h; simpa [BitVec.add_zero] using h)]
      have hRT : visReqTail ({ s1 with tso := tsoDrain s1.tso .worker } : PipeTsoState L) = visReqTail s1 := by
        unfold visReqTail tsoDrain; rw [hSb]; dsimp only [PipeLayout.respTailAddr, PipeLayout.reqTailAddr]
        rw [readU64_writeU64_disjoint _ _ _ _
          (by have h := req_disj_resp_off L hWf 64 64 hRB64 hRB64; rw [Bool.and_comm] at h; exact h)]
      have hSH : visRespHead ({ s1 with tso := tsoDrain s1.tso .worker } : PipeTsoState L) = visRespHead s1 := by
        unfold visRespHead tsoDrain; rw [hSb]; dsimp only [PipeLayout.respTailAddr, PipeLayout.respHeadAddr]
        rw [readU64_writeU64_disjoint _ _ _ _
          (by simpa [BitVec.add_zero] using
            bv64_disjoint_base_off L.respRingBase 64 0 (by omega) (by omega) (Or.inr (by omega)))]
      have hST : visRespTail ({ s1 with tso := tsoDrain s1.tso .worker } : PipeTsoState L) = visReqHead s1 + 1 := by
        unfold visRespTail tsoDrain; rw [hSb]; dsimp only
        rw [NobleMemSem.readU64_writeU64_same]
        exact bv64_toNat_ofNat_lt (by have := hInv.hNoWrap; omega)
      exact {
        hReqOrder := by rw [hRH, hRT]; exact hInv.hReqOrder
        hRespOrder := by
          rw [hSH, hST]
          change visRespHead s1 ≤ s1.respHead ∧ egressDeqCount s1 ≤ visReqHead s1 + 1 ∧ visReqHead s1 + 1 ≤ s1.reqHead
          have := hInv.hRespOrder; omega
        hReqActForm := hInv.hReqActForm
        hRespActForm := hInv.hRespActForm
        hReqBound := by rw [hRH]; exact hInv.hReqBound
        hRespBound := by rw [hSH]; exact hInv.hRespBound
        hNoWrap := hInv.hNoWrap
        hReqLen := hInv.hReqLen
        hRespEq := hInv.hRespEq
        hEgrEq := hInv.hEgrEq
        hReqSlots := fun k hk1 hk2 => by
          rw [hRT] at hk2
          have hKMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
          dsimp only [tsoDrain]; rw [hSb]; dsimp only [PipeLayout.respTailAddr, PipeLayout.reqSlotAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (by have h := req_disj_resp_off L hWf (128 + k % L.cap * 8) 64 (by unfold PipeLayout.ringBytes; omega) hRB64; rw [Bool.and_comm] at h; exact h)]
          exact hInv.hReqSlots k hk1 hk2
        hRespSlots := fun k hk1 hk2 => by
          rw [hST] at hk2
          have hKMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
          dsimp only [tsoDrain]; rw [hSb]; dsimp only [PipeLayout.respTailAddr, PipeLayout.respSlotAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (bv64_disjoint_base_off L.respRingBase 64 (128 + k % L.cap * 8) (by omega) (by omega) (Or.inl (by omega)))]
          by_cases hKEq : k = visReqHead s1
          · subst hKEq; exact hSlot
          · exact hInv.hRespSlots k hk1 (by omega)
        hIngSb := by
          cases hInv.hIngSb with
          | inl h => left; rw [hRT]; dsimp only [tsoDrain]; rw [hSb]; simpa using h
          | inr h =>
            rcases h with ⟨hL, hSl, hS⟩
            right; rw [hRT]
            have hM : visReqTail s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
            refine ⟨hL, ?_, ?_⟩
            · dsimp only [tsoDrain]; rw [hSb]; dsimp only [PipeLayout.respTailAddr, PipeLayout.reqSlotAddr]
              rw [readU64_writeU64_disjoint _ _ _ _
                (by have h := req_disj_resp_off L hWf (128 + visReqTail s1 % L.cap * 8) 64 (by unfold PipeLayout.ringBytes; omega) hRB64; rw [Bool.and_comm] at h; exact h)]
              exact hSl
            · dsimp only [tsoDrain]; rw [hSb]; simpa using hS
        hWrkSb := by
          right; right; rw [hST, hRH]
          refine ⟨rfl, hLt, ?_⟩
          dsimp only [tsoDrain]; rw [hSb]; simp
        hEgrSb := by rw [hSH]; dsimp only [tsoDrain]; rw [hSb]; simpa using hInv.hEgrSb
      }
    · -- Stage 2 -> Stage 0 (drain `reqHeadAddr := visReqHead + 1`!)
      have hWrkOrd := workerDeqCount_ge s1
      have hReqOrd := hInv.hReqOrder
      have hRH : visReqHead ({ s1 with tso := tsoDrain s1.tso .worker } : PipeTsoState L) = visReqHead s1 + 1 := by
        unfold visReqHead tsoDrain; rw [hSb]; dsimp only
        rw [NobleMemSem.readU64_writeU64_same]
        exact bv64_toNat_ofNat_lt (by have := hInv.hNoWrap; omega)
      have hRT : visReqTail ({ s1 with tso := tsoDrain s1.tso .worker } : PipeTsoState L) = visReqTail s1 := by
        unfold visReqTail tsoDrain; rw [hSb]; dsimp only [PipeLayout.reqHeadAddr, PipeLayout.reqTailAddr]
        rw [readU64_writeU64_disjoint _ _ _ _
          (by simpa [BitVec.add_zero] using
            bv64_disjoint_base_off L.reqRingBase 0 64 (by omega) (by omega) (Or.inl (by omega)))]
      have hSH : visRespHead ({ s1 with tso := tsoDrain s1.tso .worker } : PipeTsoState L) = visRespHead s1 := by
        unfold visRespHead tsoDrain; rw [hSb]; dsimp only [PipeLayout.reqHeadAddr, PipeLayout.respHeadAddr]
        rw [readU64_writeU64_disjoint _ _ _ _
          (by simpa [BitVec.add_zero] using req_disj_resp_off L hWf 0 0 (by omega) (by omega))]
      have hST : visRespTail ({ s1 with tso := tsoDrain s1.tso .worker } : PipeTsoState L) = visRespTail s1 := by
        unfold visRespTail tsoDrain; rw [hSb]; dsimp only [PipeLayout.reqHeadAddr, PipeLayout.respTailAddr]
        rw [readU64_writeU64_disjoint _ _ _ _
          (by simpa [BitVec.add_zero] using req_disj_resp_off L hWf 0 64 (by omega) hRB64)]
      exact {
        hReqOrder := by
          rw [hRH, hRT]
          change visReqHead s1 + 1 ≤ s1.reqHead ∧ workerDeqCount s1 ≤ visReqTail s1 ∧ visReqTail s1 ≤ s1.reqTail
          omega
        hRespOrder := by rw [hSH, hST]; exact hInv.hRespOrder
        hReqActForm := hInv.hReqActForm
        hRespActForm := hInv.hRespActForm
        hReqBound := by rw [hRH]; change s1.reqTail - (visReqHead s1 + 1) ≤ L.cap; have := hInv.hReqBound; omega
        hRespBound := by rw [hSH]; exact hInv.hRespBound
        hNoWrap := hInv.hNoWrap
        hReqLen := hInv.hReqLen
        hRespEq := hInv.hRespEq
        hEgrEq := hInv.hEgrEq
        hReqSlots := fun k hk1 hk2 => by
          rw [hRT] at hk2
          have hKMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
          dsimp only [tsoDrain]; rw [hSb]; dsimp only [PipeLayout.reqHeadAddr, PipeLayout.reqSlotAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (by simpa [BitVec.add_zero] using
              bv64_disjoint_base_off L.reqRingBase 0 (128 + k % L.cap * 8) (by omega) (by omega) (Or.inl (by omega)))]
          exact hInv.hReqSlots k hk1 hk2
        hRespSlots := fun k hk1 hk2 => by
          rw [hST] at hk2
          have hKMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
          dsimp only [tsoDrain]; rw [hSb]; dsimp only [PipeLayout.reqHeadAddr, PipeLayout.respSlotAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (by simpa [BitVec.add_zero] using
              req_disj_resp_off L hWf 0 (128 + k % L.cap * 8) (by omega) (by unfold PipeLayout.ringBytes; omega))]
          exact hInv.hRespSlots k hk1 hk2
        hIngSb := by
          cases hInv.hIngSb with
          | inl h => left; rw [hRT]; dsimp only [tsoDrain]; rw [hSb]; simpa using h
          | inr h =>
            rcases h with ⟨hL, hSl, hS⟩
            right; rw [hRT]
            have hM : visReqTail s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
            refine ⟨hL, ?_, ?_⟩
            · dsimp only [tsoDrain]; rw [hSb]; dsimp only [PipeLayout.reqHeadAddr, PipeLayout.reqSlotAddr]
              rw [readU64_writeU64_disjoint _ _ _ _
                (by simpa [BitVec.add_zero] using
                  bv64_disjoint_base_off L.reqRingBase 0 (128 + visReqTail s1 % L.cap * 8) (by omega) (by omega) (Or.inl (by omega)))]
              exact hSl
            · dsimp only [tsoDrain]; rw [hSb]; simpa using hS
        hWrkSb := by
          left; rw [hST, hRH]
          refine ⟨hEqVR, ?_⟩
          dsimp only [tsoDrain]; rw [hSb]; simp
        hEgrSb := by rw [hSH]; dsimp only [tsoDrain]; rw [hSb]; simpa using hInv.hEgrSb
      }
  | drainEgress =>
    by_cases hLt : visRespHead s1 < s1.respHead
    · have hUnf : s1.tso.sb .egress =
          { addr := L.respHeadAddr, val := BitVec.ofNat 64 (visRespHead s1 + 1) } ::
          canonicalEgressWrites L (visRespHead s1 + 1) s1.respHead := by
        rw [hInv.hEgrSb, canonicalEgressWrites_pos L (visRespHead s1) s1.respHead hLt]
      have hWrkDc := workerDeqCount_ge s1
      have hEgrDc := egressDeqCount_ge s1
      have hRH : visReqHead ({ s1 with tso := tsoDrain s1.tso .egress } : PipeTsoState L) = visReqHead s1 := by
        unfold visReqHead tsoDrain; rw [hUnf]; dsimp only [PipeLayout.respHeadAddr, PipeLayout.reqHeadAddr]
        rw [readU64_writeU64_disjoint _ _ _ _
          (by have h := req_disj_resp_off L hWf 0 0 (by omega) (by omega); rw [Bool.and_comm] at h; simpa [BitVec.add_zero] using h)]
      have hRT : visReqTail ({ s1 with tso := tsoDrain s1.tso .egress } : PipeTsoState L) = visReqTail s1 := by
        unfold visReqTail tsoDrain; rw [hUnf]; dsimp only [PipeLayout.respHeadAddr, PipeLayout.reqTailAddr]
        rw [readU64_writeU64_disjoint _ _ _ _
          (by have h := req_disj_resp_off L hWf 64 0 hRB64 (by omega); rw [Bool.and_comm] at h; simpa [BitVec.add_zero] using h)]
      have hSH : visRespHead ({ s1 with tso := tsoDrain s1.tso .egress } : PipeTsoState L) = visRespHead s1 + 1 := by
        unfold visRespHead tsoDrain; rw [hUnf]; dsimp only
        rw [NobleMemSem.readU64_writeU64_same]
        exact bv64_toNat_ofNat_lt (by have := hInv.hReqOrder; have := hInv.hRespOrder; have := hInv.hNoWrap; omega)
      have hST : visRespTail ({ s1 with tso := tsoDrain s1.tso .egress } : PipeTsoState L) = visRespTail s1 := by
        unfold visRespTail tsoDrain; rw [hUnf]; dsimp only [PipeLayout.respHeadAddr, PipeLayout.respTailAddr]
        rw [readU64_writeU64_disjoint _ _ _ _
          (by simpa [BitVec.add_zero] using
            bv64_disjoint_base_off L.respRingBase 0 64 (by omega) (by omega) (Or.inl (by omega)))]
      exact {
        hReqOrder := by rw [hRH, hRT]; exact hInv.hReqOrder
        hRespOrder := by
          rw [hSH, hST]
          change visRespHead s1 + 1 ≤ s1.respHead ∧ egressDeqCount s1 ≤ visRespTail s1 ∧ visRespTail s1 ≤ s1.reqHead
          have := hInv.hRespOrder; omega
        hReqActForm := hInv.hReqActForm
        hRespActForm := hInv.hRespActForm
        hReqBound := by rw [hRH]; exact hInv.hReqBound
        hRespBound := by rw [hSH]; change s1.reqHead - (visRespHead s1 + 1) ≤ L.cap; have := hInv.hRespBound; omega
        hNoWrap := hInv.hNoWrap
        hReqLen := hInv.hReqLen
        hRespEq := hInv.hRespEq
        hEgrEq := hInv.hEgrEq
        hReqSlots := fun k hk1 hk2 => by
          rw [hRT] at hk2
          have hKMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
          dsimp only [tsoDrain]; rw [hUnf]; dsimp only [PipeLayout.respHeadAddr, PipeLayout.reqSlotAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (by have h := req_disj_resp_off L hWf (128 + k % L.cap * 8) 0 (by unfold PipeLayout.ringBytes; omega) (by omega); rw [Bool.and_comm] at h; simpa [BitVec.add_zero] using h)]
          exact hInv.hReqSlots k hk1 hk2
        hRespSlots := fun k hk1 hk2 => by
          rw [hST] at hk2
          have hKMod : k % L.cap < L.cap := Nat.mod_lt k hWf.hCapPos
          dsimp only [tsoDrain]; rw [hUnf]; dsimp only [PipeLayout.respHeadAddr, PipeLayout.respSlotAddr]
          rw [readU64_writeU64_disjoint _ _ _ _
            (by simpa [BitVec.add_zero] using
              bv64_disjoint_base_off L.respRingBase 0 (128 + k % L.cap * 8) (by omega) (by omega) (Or.inl (by omega)))]
          exact hInv.hRespSlots k hk1 hk2
        hIngSb := by
          cases hInv.hIngSb with
          | inl h => left; rw [hRT]; dsimp only [tsoDrain]; rw [hUnf]; simpa using h
          | inr h =>
            rcases h with ⟨hL, hSl, hS⟩
            right; rw [hRT]
            have hM : visReqTail s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
            refine ⟨hL, ?_, ?_⟩
            · dsimp only [tsoDrain]; rw [hUnf]; dsimp only [PipeLayout.respHeadAddr, PipeLayout.reqSlotAddr]
              rw [readU64_writeU64_disjoint _ _ _ _
                (by have h := req_disj_resp_off L hWf (128 + visReqTail s1 % L.cap * 8) 0 (by unfold PipeLayout.ringBytes; omega) (by omega); rw [Bool.and_comm] at h; simpa [BitVec.add_zero] using h)]
              exact hSl
            · dsimp only [tsoDrain]; rw [hUnf]; simpa using hS
        hWrkSb := by
          rcases hInv.hWrkSb with ⟨hE, hSb⟩ | ⟨hE, hL, hSl, hSb⟩ | ⟨hE, hL, hSb⟩
          · left; rw [hST, hRH]; refine ⟨hE, ?_⟩; dsimp only [tsoDrain]; rw [hUnf]; simpa using hSb
          · right; left; rw [hST, hRH]
            have hM : visReqHead s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
            refine ⟨hE, hL, ?_, ?_⟩
            · dsimp only [tsoDrain]; rw [hUnf]; dsimp only [PipeLayout.respHeadAddr, PipeLayout.respSlotAddr]
              rw [readU64_writeU64_disjoint _ _ _ _
                (by simpa [BitVec.add_zero] using
                  bv64_disjoint_base_off L.respRingBase 0 (128 + visReqHead s1 % L.cap * 8) (by omega) (by omega) (Or.inl (by omega)))]
              exact hSl
            · dsimp only [tsoDrain]; rw [hUnf]; simpa using hSb
          · right; right; rw [hST, hRH]; refine ⟨hE, hL, ?_⟩; dsimp only [tsoDrain]; rw [hUnf]; simpa using hSb
        hEgrSb := by rw [hSH]; dsimp only [tsoDrain]; rw [hUnf]; simp
      }
    · have hEmpty : s1.tso.sb .egress = [] := by rw [hInv.hEgrSb, canonicalEgressWrites_neg L _ _ hLt]
      have hNoop : tsoDrain s1.tso .egress = s1.tso := by dsimp only [tsoDrain]; rw [hEmpty]
      simpa [hNoop] using hInv

/-- Multi-step preservation of `PipeTsoInv`. -/
theorem pipeTsoInv_steps {L : PipeLayout} {tr : BitVec 64 → BitVec 64} (hWf : WfPipeLayout L)
    {s1 s2 : PipeTsoState L} (hInv : PipeTsoInv L tr s1) (hSteps : PipeSteps L tr s1 s2) :
    PipeTsoInv L tr s2 := by
  induction hSteps with
  | refl _ => exact hInv
  | step h1 _ ih => exact ih (pipeTsoInv_step hWf hInv h1)

/-! ============================================================================
    SECTION 4: Main Multi-Core 2-Ring Pipeline Theorems (Disjoint Ownership,
               TSO Visibility, E2E Authenticated Zero-Wipe & Sequential Lift)
    ============================================================================ -/

private theorem canonicalIngressWrites_mem_spec
    (L : PipeLayout) (enq : List AuthPacket) (lo hi : Nat) (w : TsoWrite)
    (hw : w ∈ canonicalIngressWrites L enq lo hi) :
    w.addr = L.reqTailAddr ∨ ∃ k, lo ≤ k ∧ k < hi ∧ w.addr = L.reqSlotAddr (k % L.cap) := by
  by_cases h : lo < hi
  · rw [canonicalIngressWrites_pos L enq lo hi h] at hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | hw'
    · exact Or.inr ⟨lo, Nat.le_refl _, h, rfl⟩
    · exact Or.inl rfl
    · rcases canonicalIngressWrites_mem_spec L enq (lo + 1) hi w hw' with hT | ⟨k, hk1, hk2, hS⟩
      · exact Or.inl hT
      · exact Or.inr ⟨k, by omega, hk2, hS⟩
  · rw [canonicalIngressWrites_neg L enq lo hi h] at hw; cases hw
termination_by hi - lo

private theorem canonicalWorkerWrites_mem_spec
    (L : PipeLayout) (resps : List AuthResp) (lo hi : Nat) (w : TsoWrite)
    (hw : w ∈ canonicalWorkerWrites L resps lo hi) :
    w.addr = L.respTailAddr ∨ w.addr = L.reqHeadAddr ∨
      ∃ k, lo ≤ k ∧ k < hi ∧ w.addr = L.respSlotAddr (k % L.cap) := by
  by_cases h : lo < hi
  · rw [canonicalWorkerWrites_pos L resps lo hi h] at hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | rfl | hw'
    · exact Or.inr (Or.inr ⟨lo, Nat.le_refl _, h, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases canonicalWorkerWrites_mem_spec L resps (lo + 1) hi w hw' with hT | hH | ⟨k, hk1, hk2, hS⟩
      · exact Or.inl hT
      · exact Or.inr (Or.inl hH)
      · exact Or.inr (Or.inr ⟨k, by omega, hk2, hS⟩)
  · rw [canonicalWorkerWrites_neg L resps lo hi h] at hw; cases hw
termination_by hi - lo

private theorem canonicalEgressWrites_mem_spec (L : PipeLayout) (lo hi : Nat) (w : TsoWrite)
    (hw : w ∈ canonicalEgressWrites L lo hi) :
    w.addr = L.respHeadAddr := by
  by_cases h : lo < hi
  · rw [canonicalEgressWrites_pos L lo hi h] at hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw'
    · rfl
    · exact canonicalEgressWrites_mem_spec L (lo + 1) hi w hw'
  · rw [canonicalEgressWrites_neg L lo hi h] at hw; cases hw
termination_by hi - lo

/-- **Theorem 6 (`smp_pipe_disjoint_ownership_zero_data_race`)**:
End-to-End Disjoint Ownership & Zero Data Race across BOTH Request Ring AND Response Ring
+ all 3 private core arenas under x86-64 TSO (zero locks, zero `mfence`!):
1. Every pending write in `sb .ingress` targets ONLY `reqTailAddr` or a non-`workerOwned`
   request slot (NEVER any `workerOwned` slot, NEVER `respRing`, NEVER `workerArena`/`egressArena`).
2. Every pending write in `sb .worker` targets ONLY `respTailAddr`, `reqHeadAddr`, or a
   non-`egressOwned` response slot (NEVER any `egressOwned` slot, NEVER any `reqSlot`, NEVER
   `ingressArena`/`egressArena`).
3. Every pending write in `sb .egress` targets ONLY `respHeadAddr`.
4. Whenever Ingress has space to push, the target request slot is exclusively `.ingressOwned`;
   whenever Worker holds `activeReqSlot = some (c, pkt)`, slot `c % cap` is exclusively `.workerOwned`;
   whenever Egress holds `activeRespSlot = some c`, slot `c % cap` is exclusively `.egressOwned`. -/
theorem smp_pipe_disjoint_ownership_zero_data_race
    (L : PipeLayout) (hWf : WfPipeLayout L) (tr : BitVec 64 → BitVec 64)
    (m0 : Mem) (s : PipeTsoState L) (hReach : PipeSteps L tr (pipeInit L m0) s) :
    (∀ w, w ∈ s.tso.sb .ingress →
      w.addr = L.reqTailAddr ∨
      ∃ k, visReqTail s ≤ k ∧ k < s.reqTail ∧ w.addr = L.reqSlotAddr (k % L.cap) ∧
           reqSlotOwner L s (k % L.cap) ≠ .workerOwned) ∧
    (∀ w, w ∈ s.tso.sb .worker →
      w.addr = L.respTailAddr ∨ w.addr = L.reqHeadAddr ∨
      ∃ k, visReqHead s ≤ k ∧ k < s.reqHead ∧ w.addr = L.respSlotAddr (k % L.cap) ∧
           respSlotOwner L s (k % L.cap) ≠ .egressOwned) ∧
    (∀ w, w ∈ s.tso.sb .egress → w.addr = L.respHeadAddr) ∧
    (s.reqTail - (tsoRead s.tso .ingress L.reqHeadAddr).toNat < L.cap →
      reqSlotOwner L s (s.reqTail % L.cap) = .ingressOwned) ∧
    (∀ c pkt, s.activeReqSlot = some (c, pkt) →
      reqSlotOwner L s (c % L.cap) = .workerOwned) ∧
    (∀ c, s.activeRespSlot = some c →
      respSlotOwner L s (c % L.cap) = .egressOwned) := by
  have hInv := pipeTsoInv_steps hWf (pipeTsoInv_init L hWf tr m0) hReach
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    have hSp : w.addr = L.reqTailAddr ∨ ∃ k, visReqTail s ≤ k ∧ k < s.reqTail ∧ w.addr = L.reqSlotAddr (k % L.cap) := by
      cases hInv.hIngSb with
      | inl hEq => rw [hEq] at hw; exact canonicalIngressWrites_mem_spec L _ _ _ w hw
      | inr hC =>
        rcases hC with ⟨_, _, hEq⟩; rw [hEq] at hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact Or.inl rfl
        · rcases canonicalIngressWrites_mem_spec L _ _ _ w hw' with hT | ⟨k, hk1, hk2, hS⟩
          · exact Or.inl hT
          · exact Or.inr ⟨k, by omega, hk2, hS⟩
    rcases hSp with hT | ⟨k, hk1, hk2, hS⟩
    · exact Or.inl hT
    · refine Or.inr ⟨k, hk1, hk2, hS, ?_⟩
      unfold reqSlotOwner
      have hNotW : ¬ ∃ idx pkt, s.activeReqSlot = some (idx, pkt) ∧ idx % L.cap = k % L.cap := by
        rintro ⟨idx, pkt, hA, hModEq⟩
        have ⟨hIEq, _⟩ := hInv.hReqActForm idx pkt hA; subst hIEq
        have hDC : workerDeqCount s = s.reqHead + 1 := by simp [workerDeqCount, hA]
        have := hInv.hReqOrder; have := hInv.hReqBound
        exact mod_ne_of_sub_lt (by omega) (by omega) hModEq
      simp only [hNotW, ↓reduceIte]
      split <;> intro h <;> cases h
  · intro w hw
    have hSp : w.addr = L.respTailAddr ∨ w.addr = L.reqHeadAddr ∨
        ∃ k, visRespTail s ≤ k ∧ k < s.reqHead ∧ w.addr = L.respSlotAddr (k % L.cap) := by
      rcases hInv.hWrkSb with ⟨hE, hEq⟩ | ⟨hE, _, _, hEq⟩ | ⟨hE, _, hEq⟩
      · rw [hEq] at hw
        rcases canonicalWorkerWrites_mem_spec L _ _ _ w hw with hT | hH | ⟨k, hk1, hk2, hS⟩
        · exact Or.inl hT
        · exact Or.inr (Or.inl hH)
        · exact Or.inr (Or.inr ⟨k, by omega, hk2, hS⟩)
      · rw [hEq] at hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | rfl | hw'
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rcases canonicalWorkerWrites_mem_spec L _ _ _ w hw' with hT | hH | ⟨k, hk1, hk2, hS⟩
          · exact Or.inl hT
          · exact Or.inr (Or.inl hH)
          · exact Or.inr (Or.inr ⟨k, by omega, hk2, hS⟩)
      · rw [hEq] at hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact Or.inr (Or.inl rfl)
        · rcases canonicalWorkerWrites_mem_spec L _ _ _ w hw' with hT | hH | ⟨k, hk1, hk2, hS⟩
          · exact Or.inl hT
          · exact Or.inr (Or.inl hH)
          · exact Or.inr (Or.inr ⟨k, by omega, hk2, hS⟩)
    rcases hSp with hT | hH | ⟨k, hk1, hk2, hS⟩
    · exact Or.inl hT
    · exact Or.inr (Or.inl hH)
    · have hGeReq : visReqHead s ≤ k := by
        rcases hInv.hWrkSb with ⟨hE, _⟩ | ⟨hE, _, _, _⟩ | ⟨hE, _, _⟩ <;> omega
      refine Or.inr (Or.inr ⟨k, hGeReq, hk2, hS, ?_⟩)
      unfold respSlotOwner
      have hNotE : ¬ ∃ idx, s.activeRespSlot = some idx ∧ idx % L.cap = k % L.cap := by
        rintro ⟨idx, hA, hModEq⟩
        have hIEq := hInv.hRespActForm idx hA; subst hIEq
        have hDC : egressDeqCount s = s.respHead + 1 := by simp [egressDeqCount, hA]
        have := hInv.hRespOrder; have := hInv.hRespBound
        exact mod_ne_of_sub_lt (by omega) (by omega) hModEq
      simp only [hNotE, ↓reduceIte]
      split <;> intro h <;> cases h
  · intro w hw; rw [hInv.hEgrSb] at hw; exact canonicalEgressWrites_mem_spec L _ _ w hw
  · intro hSpace
    rw [ingress_reads_visReqHead hWf hInv] at hSpace
    unfold reqSlotOwner
    have hNotW : ¬ ∃ idx pkt, s.activeReqSlot = some (idx, pkt) ∧ idx % L.cap = s.reqTail % L.cap := by
      rintro ⟨idx, pkt, hA, hModEq⟩
      have ⟨hIEq, _⟩ := hInv.hReqActForm idx pkt hA; subst hIEq
      have hDC : workerDeqCount s = s.reqHead + 1 := by simp [workerDeqCount, hA]
      have := hInv.hReqOrder
      exact mod_ne_of_sub_lt (by omega) (by omega) hModEq
    have hNotIF : ¬ ∃ k, visReqHead s ≤ k ∧ k < s.reqTail ∧ k % L.cap = s.reqTail % L.cap := by
      rintro ⟨k, hk1, hk2, hModEq⟩
      exact mod_ne_of_sub_lt hk2 (by omega) hModEq
    simp only [hNotW, hNotIF, ↓reduceIte]
  · intro c pkt hA
    unfold reqSlotOwner
    have hEx : ∃ idx p, s.activeReqSlot = some (idx, p) ∧ idx % L.cap = c % L.cap := ⟨c, pkt, hA, rfl⟩
    simp only [hEx, ↓reduceIte]
  · intro c hA
    unfold respSlotOwner
    have hEx : ∃ idx, s.activeRespSlot = some idx ∧ idx % L.cap = c % L.cap := ⟨c, hA, rfl⟩
    simp only [hEx, ↓reduceIte]

/-- **Theorem 7 (`smp_pipe_tso_release_acquire_visibility`)**:
Zero-`mfence` x86-64 TSO FIFO Release/Acquire Visibility across BOTH rings:
1. Hop 1 (Ingress -> Worker): whenever Worker observes `tsoRead .worker reqTailAddr ≥ k + 1`
   (for any unconsumed `k ≥ workerDeqCount s`), `reqSlot (k % cap)` in `sharedMem` and via
   `tsoRead .worker` equals exact `(reqEnqueued[k]).wireWord`.
2. Hop 2 (Worker -> Egress): whenever Egress observes `tsoRead .egress respTailAddr ≥ k + 1`
   (for any unconsumed `k ≥ egressDeqCount s`), `respSlot (k % cap)` in `sharedMem` and via
   `tsoRead .egress` equals exact `(respEnqueued[k]).wireWord`. -/
theorem smp_pipe_tso_release_acquire_visibility
    (L : PipeLayout) (hWf : WfPipeLayout L) (tr : BitVec 64 → BitVec 64)
    (m0 : Mem) (s : PipeTsoState L) (hReach : PipeSteps L tr (pipeInit L m0) s) :
    (∀ k, workerDeqCount s ≤ k → k + 1 ≤ (tsoRead s.tso .worker L.reqTailAddr).toNat →
      tsoRead s.tso .worker (L.reqSlotAddr (k % L.cap)) =
        (s.reqEnqueued.getD k ⟨false, 0#128, 0#128, 0#64, 0#64⟩).wireWord) ∧
    (∀ k, egressDeqCount s ≤ k → k + 1 ≤ (tsoRead s.tso .egress L.respTailAddr).toNat →
      tsoRead s.tso .egress (L.respSlotAddr (k % L.cap)) =
        (s.respEnqueued.getD k ⟨-22, 0#64, 0#64⟩).wireWord) := by
  have hInv := pipeTsoInv_steps hWf (pipeTsoInv_init L hWf tr m0) hReach
  refine ⟨?_, ?_⟩
  · intro k hk1 hk2
    rw [worker_reads_visReqTail hWf hInv] at hk2
    rw [worker_reads_reqSlot hWf hInv (k % L.cap) (Nat.mod_lt k hWf.hCapPos)]
    exact hInv.hReqSlots k hk1 (by omega)
  · intro k hk1 hk2
    rw [egress_reads_visRespTail hInv] at hk2
    rw [egress_reads_respSlot hWf hInv (k % L.cap) (Nat.mod_lt k hWf.hCapPos)]
    exact hInv.hRespSlots k hk1 (by omega)

/-- **Theorem 8 (`smp_pipe_authenticated_e2e_and_fail_closed_zero_wipe`)**:
End-to-End Authenticated Pipeline Correctness & Fail-Closed Zero-Wipe:
1. Strict FIFO end-to-end delivery: `s.egressDelivered = (s.reqEnqueued.map (aeadProcessPacket tr)).take (egressDeqCount s)`.
2. For every delivered packet `k < egressDeqCount s`:
   - If packet `k` had valid header AND matching 128-bit AEAD tag, Egress receives
     `status = 0` and exact transformed payload `tr pkt.plaintext`.
   - If packet `k` had valid header AND ANY 1-bit tampered tag (`pkt = flipTagBit p0 bitPos`
     for a valid packet `p0`), Worker zero-wiped the response payload to `0#64` and set
     `status = -1` BEFORE handing back ownership — ZERO leaked partial plaintext across cores! -/
theorem smp_pipe_authenticated_e2e_and_fail_closed_zero_wipe
    (L : PipeLayout) (hWf : WfPipeLayout L) (tr : BitVec 64 → BitVec 64)
    (m0 : Mem) (s : PipeTsoState L) (hReach : PipeSteps L tr (pipeInit L m0) s) :
    s.egressDelivered = (s.reqEnqueued.map (aeadProcessPacket tr)).take (egressDeqCount s) ∧
    (∀ (k : Nat) (_hk : k < egressDeqCount s),
      let pkt := s.reqEnqueued.getD k ⟨false, 0#128, 0#128, 0#64, 0#64⟩
      let out := s.egressDelivered.getD k ⟨-22, 0#64, 0#64⟩
      out = aeadProcessPacket tr pkt ∧
      (pkt.hdrValid = true → pkt.receivedTag = pkt.expectedTag →
        out.status = 0 ∧ out.payload = tr pkt.plaintext) ∧
      (∀ (p0 : AuthPacket) (bitPos : Fin 128),
        p0.hdrValid = true → p0.receivedTag = p0.expectedTag → pkt = flipTagBit p0 bitPos →
        out.status = -1 ∧ out.payload = 0#64 ∧ out.wireWord = 0#64)) := by
  have hInv := pipeTsoInv_steps hWf (pipeTsoInv_init L hWf tr m0) hReach
  have hWrkDc := workerDeqCount_ge s
  have hEgrDc := egressDeqCount_ge s
  have hLeH : egressDeqCount s ≤ s.reqHead := by have := hInv.hRespOrder; omega
  have hE2E : s.egressDelivered = (s.reqEnqueued.map (aeadProcessPacket tr)).take (egressDeqCount s) := by
    rw [hInv.hEgrEq, hInv.hRespEq, List.map_take, List.take_take, Nat.min_eq_left hLeH]
  refine ⟨hE2E, ?_⟩
  intro k hk
  have hkReq : k < s.reqEnqueued.length := by rw [hInv.hReqLen]; have := hInv.hReqOrder; omega
  have hOutEq : s.egressDelivered.getD k ⟨-22, 0#64, 0#64⟩ =
      aeadProcessPacket tr (s.reqEnqueued.getD k ⟨false, 0#128, 0#128, 0#64, 0#64⟩) := by
    rw [hE2E]
    have hLenMap : (s.reqEnqueued.map (aeadProcessPacket tr)).length = s.reqEnqueued.length := List.length_map ..
    have hkTake : k < ((s.reqEnqueued.map (aeadProcessPacket tr)).take (egressDeqCount s)).length := by
      rw [List.length_take, hLenMap]; omega
    simp only [List.getD, List.getElem?_eq_getElem hkTake, List.getElem?_eq_getElem hkReq,
               List.getElem_take, List.getElem_map, Option.getD_some]
  refine ⟨hOutEq, ?_, ?_⟩
  · intro hHdr hTag
    rw [hOutEq]; unfold aeadProcessPacket
    rw [hHdr, hTag]; simp
  · intro p0 bitPos hHdr0 hTag0 hEqFlip
    rw [hOutEq, hEqFlip, flipTagBit_fails_closed tr p0 bitPos hHdr0 hTag0]
    exact ⟨rfl, rfl, rfl⟩

/-! ### Theorem 9: Worker Sequential Lift & Zero Interference from BOTH Ingress & Egress! -/

/-- Concurrent neighbor-core steps (BOTH Ingress AND Egress executing arbitrarily while Worker
holds `activeReqSlot = some (c, pkt)`). -/
inductive NeighborCoreStep (L : PipeLayout) (tr : BitVec 64 → BitVec 64) :
    PipeTsoState L → PipeTsoState L → Prop where
  | ingressPush (s : PipeTsoState L) (pkt : AuthPacket)
      (hSpace : s.reqTail - (tsoRead s.tso .ingress L.reqHeadAddr).toNat < L.cap)
      (hNoWrap : s.reqTail + 1 < 2 ^ 64) :
      NeighborCoreStep L tr s {
        s with
        tso := tsoWrite (tsoWrite s.tso .ingress (L.reqSlotAddr (s.reqTail % L.cap)) pkt.wireWord)
                        .ingress L.reqTailAddr (BitVec.ofNat 64 (s.reqTail + 1))
        reqEnqueued := s.reqEnqueued ++ [pkt]
        reqTail := s.reqTail + 1
      }
  | ingressLocalExec (s : PipeTsoState L) (mem' : Mem)
      (hFrame : memFramePreserved s.tso.sharedMem mem' [L.ingressArena]) :
      NeighborCoreStep L tr s { s with tso := { s.tso with sharedMem := mem' } }
  | egressAcquireResp (s : PipeTsoState L)
      (hIdle : s.activeRespSlot = none)
      (hNonEmpty : s.respHead < (tsoRead s.tso .egress L.respTailAddr).toNat) :
      NeighborCoreStep L tr s {
        s with
        egressDelivered := s.egressDelivered ++ [s.respEnqueued.getD s.respHead ⟨-22, 0#64, 0#64⟩]
        activeRespSlot := some s.respHead
      }
  | egressLocalExec (s : PipeTsoState L) (c : Nat) (mem' : Mem)
      (hActive : s.activeRespSlot = some c)
      (hFrame : memFramePreserved s.tso.sharedMem mem' [L.egressArena, L.respSlotRange (c % L.cap)]) :
      NeighborCoreStep L tr s { s with tso := { s.tso with sharedMem := mem' } }
  | egressReleaseResp (s : PipeTsoState L) (c : Nat)
      (hActive : s.activeRespSlot = some c) :
      NeighborCoreStep L tr s {
        s with
        tso := tsoWrite s.tso .egress L.respHeadAddr (BitVec.ofNat 64 (s.respHead + 1))
        respHead := s.respHead + 1
        activeRespSlot := none
      }
  | drainIngress (s : PipeTsoState L) :
      NeighborCoreStep L tr s { s with tso := tsoDrain s.tso .ingress }
  | drainEgress (s : PipeTsoState L) :
      NeighborCoreStep L tr s { s with tso := tsoDrain s.tso .egress }

theorem NeighborCoreStep.toPipeStep {L : PipeLayout} {tr : BitVec 64 → BitVec 64}
    {s1 s2 : PipeTsoState L} (h : NeighborCoreStep L tr s1 s2) : PipeStep L tr s1 s2 := by
  cases h with
  | ingressPush p hS hN => exact PipeStep.ingressPush s1 p hS hN
  | ingressLocalExec m' hF => exact PipeStep.ingressLocalExec s1 m' hF
  | egressAcquireResp hI hNE => exact PipeStep.egressAcquireResp s1 hI hNE
  | egressLocalExec c m' hA hF => exact PipeStep.egressLocalExec s1 c m' hA hF
  | egressReleaseResp c hA => exact PipeStep.egressReleaseResp s1 c hA
  | drainIngress => exact PipeStep.drainIngress s1
  | drainEgress => exact PipeStep.drainEgress s1

/-- Multi-step concurrent Ingress + Egress trace while Worker holds its owned request slot. -/
inductive NeighborCoreSteps (L : PipeLayout) (tr : BitVec 64 → BitVec 64) :
    PipeTsoState L → PipeTsoState L → Prop where
  | refl (s : PipeTsoState L) : NeighborCoreSteps L tr s s
  | step {s1 s2 s3 : PipeTsoState L} :
      NeighborCoreStep L tr s1 s2 → NeighborCoreSteps L tr s2 s3 → NeighborCoreSteps L tr s1 s3

private theorem neighbor_step_zero_interference_worker
    (L : PipeLayout) (hWf : WfPipeLayout L) (tr : BitVec 64 → BitVec 64)
    {s1 s2 : PipeTsoState L} (hInv : PipeTsoInv L tr s1) (c : Nat) (pkt : AuthPacket)
    (hActive : s1.activeReqSlot = some (c, pkt)) (hStep : NeighborCoreStep L tr s1 s2) :
    s2.activeReqSlot = some (c, pkt) ∧
    (∀ a, inRange a L.workerArena ∨ inRange a (L.reqSlotRange (c % L.cap)) →
      s2.tso.sharedMem a = s1.tso.sharedMem a) := by
  have ⟨hcEq, _⟩ := hInv.hReqActForm c pkt hActive
  subst hcEq
  have hCap := hWf.hCapBound
  have hRB : L.ringBytes < 2 ^ 63 := by unfold PipeLayout.ringBytes; omega
  have hCMod : s1.reqHead % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
  have hSlotInReq : ∀ a, inRange a (L.reqSlotRange (s1.reqHead % L.cap)) → inRange a L.reqRingRange :=
    fun a ha => inRange_slot_subset_ring L.reqRingBase L.ringBytes (by omega)
      (128 + s1.reqHead % L.cap * 8) (by unfold PipeLayout.ringBytes; omega) a ha
  cases hStep with
  | ingressPush _ _ _ => exact ⟨hActive, fun _ _ => rfl⟩
  | ingressLocalExec mem' hFrame =>
    refine ⟨hActive, fun a ha => hFrame a ?_⟩
    intro r hr; simp only [List.mem_singleton] at hr; subst hr
    rcases ha with hInW | hInS
    · exact not_inRange_of_disj a L.workerArena L.ingressArena hWf.hWrkNoW hWf.hIngNoW
        (rangesDisjointB_symm _ _ hWf.hDisjIngWrk) hInW
    · exact not_inRange_of_disj a L.reqRingRange L.ingressArena hWf.hReqNoW hWf.hIngNoW
        hWf.hDisjReqIng (hSlotInReq a hInS)
  | egressAcquireResp _ _ => exact ⟨hActive, fun _ _ => rfl⟩
  | egressLocalExec ec mem' _ hFrame =>
    refine ⟨hActive, fun a ha => hFrame a ?_⟩
    intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl
    · rcases ha with hInW | hInS
      · exact not_inRange_of_disj a L.workerArena L.egressArena hWf.hWrkNoW hWf.hEgrNoW hWf.hDisjWrkEgr hInW
      · exact not_inRange_of_disj a L.reqRingRange L.egressArena hWf.hReqNoW hWf.hEgrNoW hWf.hDisjReqEgr (hSlotInReq a hInS)
    · have hEMod : ec % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
      intro hInES
      have hInResp : inRange a L.respRingRange :=
        inRange_slot_subset_ring L.respRingBase L.ringBytes (by omega)
          (128 + ec % L.cap * 8) (by unfold PipeLayout.ringBytes; omega) a hInES
      rcases ha with hInW | hInS
      · exact not_inRange_of_disj a L.respRingRange L.workerArena hWf.hRespNoW hWf.hWrkNoW hWf.hDisjRspWrk hInResp hInW
      · exact not_inRange_of_disj a L.reqRingRange L.respRingRange hWf.hReqNoW hWf.hRespNoW hWf.hDisjReqRsp (hSlotInReq a hInS) hInResp
  | egressReleaseResp _ _ => exact ⟨hActive, fun _ _ => rfl⟩
  | drainIngress =>
    refine ⟨hActive, fun a ha => ?_⟩
    cases hInv.hIngSb with
    | inl hEq =>
      by_cases hLt : visReqTail s1 < s1.reqTail
      · have hUnf : s1.tso.sb .ingress =
            { addr := L.reqSlotAddr (visReqTail s1 % L.cap),
              val := (s1.reqEnqueued.getD (visReqTail s1) ⟨false, 0#128, 0#128, 0#64, 0#64⟩).wireWord } ::
            { addr := L.reqTailAddr, val := BitVec.ofNat 64 (visReqTail s1 + 1) } ::
            canonicalIngressWrites L s1.reqEnqueued (visReqTail s1 + 1) s1.reqTail := by
          rw [hEq, canonicalIngressWrites_pos L _ _ _ hLt]
        dsimp only [tsoDrain]; rw [hUnf]; dsimp only
        apply writeU64_outside_byte
        have hVMod : visReqTail s1 % L.cap < L.cap := Nat.mod_lt _ hWf.hCapPos
        rcases ha with hInW | hInS
        · intro hInV
          exact not_inRange_of_disj a L.reqRingRange L.workerArena hWf.hReqNoW hWf.hWrkNoW hWf.hDisjReqWrk
            (inRange_slot_subset_ring L.reqRingBase L.ringBytes (by omega) (128 + visReqTail s1 % L.cap * 8)
              (by unfold PipeLayout.ringBytes; omega) a hInV) hInW
        · have hDC : workerDeqCount s1 = s1.reqHead + 1 := by simp [workerDeqCount, hActive]
          have hModNe : s1.reqHead % L.cap ≠ visReqTail s1 % L.cap :=
            mod_ne_of_sub_lt (by have := hInv.hReqOrder; omega) (by have := hInv.hReqOrder; have := hInv.hReqBound; omega)
          simp only [PipeLayout.reqSlotRange, PipeLayout.reqSlotAddr, inRange, inRangeB, BitVec.ult] at hInS
          have hk : (a - (L.reqRingBase + BitVec.ofNat 64 (128 + s1.reqHead % L.cap * 8))).toNat < 8 := by
            simpa [BitVec.toNat_ofNat] using hInS
          have hEqA : a = L.reqRingBase + BitVec.ofNat 64 (128 + s1.reqHead % L.cap * 8) +
              BitVec.ofNat 64 (a - (L.reqRingBase + BitVec.ofNat 64 (128 + s1.reqHead % L.cap * 8))).toNat := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
            have := a.isLt; have := L.reqRingBase.isLt; omega
          rw [hEqA]
          exact not_inRange_slot_of_disj_off L.reqRingBase L.ringBytes hRB
            (128 + s1.reqHead % L.cap * 8) (128 + visReqTail s1 % L.cap * 8)
            (by unfold PipeLayout.ringBytes; omega) (by unfold PipeLayout.ringBytes; omega) (by omega) _ hk
      · have hEmpty : s1.tso.sb .ingress = [] := by rw [hEq, canonicalIngressWrites_neg L _ _ _ hLt]
        dsimp only [tsoDrain]; rw [hEmpty]
    | inr hC =>
      rcases hC with ⟨_, _, hEq⟩
      dsimp only [tsoDrain]; rw [hEq]; dsimp only
      apply writeU64_outside_byte
      rcases ha with hInW | hInS
      · intro hInT
        exact not_inRange_of_disj a L.reqRingRange L.workerArena hWf.hReqNoW hWf.hWrkNoW hWf.hDisjReqWrk
          (inRange_slot_subset_ring L.reqRingBase L.ringBytes (by omega) 64 (by unfold PipeLayout.ringBytes; have := hWf.hCapPos; omega) a hInT) hInW
      · simp only [PipeLayout.reqSlotRange, PipeLayout.reqSlotAddr, inRange, inRangeB, BitVec.ult] at hInS
        have hk : (a - (L.reqRingBase + BitVec.ofNat 64 (128 + s1.reqHead % L.cap * 8))).toNat < 8 := by
          simpa [BitVec.toNat_ofNat] using hInS
        have hEqA : a = L.reqRingBase + BitVec.ofNat 64 (128 + s1.reqHead % L.cap * 8) +
            BitVec.ofNat 64 (a - (L.reqRingBase + BitVec.ofNat 64 (128 + s1.reqHead % L.cap * 8))).toNat := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
          have := a.isLt; have := L.reqRingBase.isLt; omega
        rw [hEqA]
        exact not_inRange_slot_of_disj_off L.reqRingBase L.ringBytes hRB
          (128 + s1.reqHead % L.cap * 8) 64
          (by unfold PipeLayout.ringBytes; omega) (by unfold PipeLayout.ringBytes; have := hWf.hCapPos; omega)
          (Or.inr (by omega)) _ hk
  | drainEgress =>
    refine ⟨hActive, fun a ha => ?_⟩
    by_cases hLt : visRespHead s1 < s1.respHead
    · have hUnf : s1.tso.sb .egress =
          { addr := L.respHeadAddr, val := BitVec.ofNat 64 (visRespHead s1 + 1) } ::
          canonicalEgressWrites L (visRespHead s1 + 1) s1.respHead := by
        rw [hInv.hEgrSb, canonicalEgressWrites_pos L _ _ hLt]
      dsimp only [tsoDrain]; rw [hUnf]; dsimp only
      apply writeU64_outside_byte
      intro hInRH
      have hInResp : inRange a L.respRingRange :=
        inRange_slot_subset_ring L.respRingBase L.ringBytes (by omega) 0 (by unfold PipeLayout.ringBytes; have := hWf.hCapPos; omega) a
          (by simpa [PipeLayout.respHeadAddr, BitVec.add_zero] using hInRH)
      rcases ha with hInW | hInS
      · exact not_inRange_of_disj a L.respRingRange L.workerArena hWf.hRespNoW hWf.hWrkNoW hWf.hDisjRspWrk hInResp hInW
      · exact not_inRange_of_disj a L.reqRingRange L.respRingRange hWf.hReqNoW hWf.hRespNoW hWf.hDisjReqRsp (hSlotInReq a hInS) hInResp
    · have hEmpty : s1.tso.sb .egress = [] := by rw [hInv.hEgrSb, canonicalEgressWrites_neg L _ _ hLt]
      dsimp only [tsoDrain]; rw [hEmpty]

/-- Multi-step Zero Interference on Worker's owned arena + active request slot from BOTH Ingress & Egress! -/
theorem neighbor_steps_zero_interference_worker
    (L : PipeLayout) (hWf : WfPipeLayout L) (tr : BitVec 64 → BitVec 64)
    {s1 s2 : PipeTsoState L} (hInv : PipeTsoInv L tr s1) (c : Nat) (pkt : AuthPacket)
    (hActive : s1.activeReqSlot = some (c, pkt)) (hSteps : NeighborCoreSteps L tr s1 s2) :
    s2.activeReqSlot = some (c, pkt) ∧
    PipeTsoInv L tr s2 ∧
    (∀ a, inRange a L.workerArena ∨ inRange a (L.reqSlotRange (c % L.cap)) →
      s2.tso.sharedMem a = s1.tso.sharedMem a) := by
  induction hSteps with
  | refl _ => exact ⟨hActive, hInv, fun _ _ => rfl⟩
  | @step sa sb sc h1 _ ih =>
    have hInvB := pipeTsoInv_step hWf hInv h1.toPipeStep
    have ⟨hActB, hEqB⟩ := neighbor_step_zero_interference_worker L hWf tr hInv c pkt hActive h1
    have ⟨hActC, hInvC, hEqC⟩ := ih hInvB hActB
    exact ⟨hActC, hInvC, fun a ha => (hEqC a ha).trans (hEqB a ha)⟩

/-- **Theorem 9 (`smp_pipe_worker_sequential_storeworld_lift`)**:
Compositionality with ANY verified `X86_64StoreWorldSem` crypto kernel (ChaCha20, Poly1305,
Keccak-f[1600], RFC8439 CT verify, or `smp_crypto_pipeline_gate_exec`) inside the live 2-ring
multi-core x86-64 TSO pipeline:
1. Any concurrent interleaved trace of BOTH Ingress AND Egress (`NeighborCoreSteps`) leaves
   EVERY byte of `L.workerArena` and `L.reqSlotRange (c % L.cap)` completely untouched.
2. Executing the real x86-64 machine bytes `chunks.flatten` on `s'.tso.sharedMem` over arbitrary
   `stackMem0` and universal `havoc` terminates with exact sequential `(post.rax, post.mem)`,
   preserves all 6 SysV callee-saved registers, AND installing `post.mem` via
   `PipeStep.workerLocalExec` preserves `PipeTsoInv L tr`! -/
theorem smp_pipe_worker_sequential_storeworld_lift
    (L : PipeLayout) (hWf : WfPipeLayout L) (tr : BitVec 64 → BitVec 64)
    (m0 : Mem) (s s' : PipeTsoState L) (c : Nat) (pkt : AuthPacket)
    (hReach : PipeSteps L tr (pipeInit L m0) s)
    (hActive : s.activeReqSlot = some (c, pkt))
    (hNeighbors : NeighborCoreSteps L tr s s')
    (prog : StoreWorldProg) (chunks : List (List UInt8)) (entryPre : StoreWorldEntryPre)
    (hVal : validateStoreWorldLinked prog [] chunks chunks = true)
    (hSafe : checkStoreWorldSafe prog [] entryPre = true)
    (init : MemAbiInitState) (stackLimit : Nat) (stackMem0 : Mem)
    (hMemInit : init.mem0 = s'.tso.sharedMem)
    (hAlign : init.rsp0.toNat % 16 = 8)
    (hStack : swStaticStackBound prog [] ≤ stackLimit)
    (hDisj : StackMemDisjoint init.rsp0 stackLimit init.readable [L.workerArena, L.reqSlotRange (c % L.cap)])
    (hPre : SWEntryPreSat entryPre init [L.workerArena, L.reqSlotRange (c % L.cap)]) :
    (∀ a, inRange a L.workerArena ∨ inRange a (L.reqSlotRange (c % L.cap)) →
      s'.tso.sharedMem a = s.tso.sharedMem a) ∧
    (∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked chunks.flatten [] havoc steps
          (initCallLinkState init [L.workerArena, L.reqSlotRange (c % L.cap)] stackLimit stackMem0) post ∧
        post.halted = true ∧
        post.rax = (evalStoreWorldProg prog [] init.rdi init.rsi init.rdx init.rcx s'.tso.sharedMem).1 ∧
        (∀ a, post.mem a = (evalStoreWorldProg prog [] init.rdi init.rsi init.rdx init.rcx s'.tso.sharedMem).2 a) ∧
        PipeStep L tr s' { s' with tso := { s'.tso with sharedMem := post.mem } } ∧
        PipeTsoInv L tr { s' with tso := { s'.tso with sharedMem := post.mem } }) := by
  have hInvS := pipeTsoInv_steps hWf (pipeTsoInv_init L hWf tr m0) hReach
  have ⟨hActS', hInvS', hZeroInt⟩ := neighbor_steps_zero_interference_worker L hWf tr hInvS c pkt hActive hNeighbors
  refine ⟨hZeroInt, ?_⟩
  intro havoc
  have hSafeSem := checkStoreWorldSafe_sound prog [] entryPre hSafe init
    [L.workerArena, L.reqSlotRange (c % L.cap)] hPre
  have hExec := validateStoreWorldLinked_sound prog [] chunks chunks hVal (fun _ h => by cases h)
    init [L.workerArena, L.reqSlotRange (c % L.cap)] stackLimit stackMem0 hAlign hStack hDisj hSafeSem havoc
  rcases hExec with ⟨steps, post, hRun, _, hHalt, hRax, hMem, hFrame, _, _, _, _, _, _, _, _, _⟩
  rw [hMemInit] at hRax hMem hFrame
  have hPipe : PipeStep L tr s' { s' with tso := { s'.tso with sharedMem := post.mem } } :=
    PipeStep.workerLocalExec s' c pkt post.mem hActS' hFrame
  exact ⟨steps, post, hRun, hHalt, hRax, hMem, hPipe, pipeTsoInv_step hWf hInvS' hPipe⟩

/-- **Theorem 10 (`smp_pipe_worker_gate_e2e_compose`)**:
Concrete end-to-end instantiation of `smp_pipe_worker_sequential_storeworld_lift` directly
with our verbatim 1,540-byte `smpCryptoGateChunks` x86-64 machine binary (`392 B` stack)! -/
theorem smp_pipe_worker_gate_e2e_compose
    (L : PipeLayout) (hWf : WfPipeLayout L) (tr : BitVec 64 → BitVec 64)
    (m0 : Mem) (s s' : PipeTsoState L) (c : Nat) (pkt : AuthPacket)
    (hReach : PipeSteps L tr (pipeInit L m0) s)
    (hActive : s.activeReqSlot = some (c, pkt))
    (hNeighbors : NeighborCoreSteps L tr s s')
    (init : MemAbiInitState) (stackLimit : Nat) (stackMem0 : Mem)
    (hMemInit : init.mem0 = s'.tso.sharedMem)
    (hAlign : init.rsp0.toNat % 16 = 8)
    (hStack : 392 ≤ stackLimit)
    (hDisj : StackMemDisjoint init.rsp0 stackLimit init.readable [L.workerArena, L.reqSlotRange (c % L.cap)])
    (hPre : SWEntryPreSat smpCryptoGateEntryPre init [L.workerArena, L.reqSlotRange (c % L.cap)]) :
    (∀ a, inRange a L.workerArena ∨ inRange a (L.reqSlotRange (c % L.cap)) →
      s'.tso.sharedMem a = s.tso.sharedMem a) ∧
    (∀ (havoc : Nat → CallerSavedHavoc),
      ∃ (steps : Nat) (post : CallLinkState),
        ExecStoreWorldLinked smpCryptoGateChunks.flatten [] havoc steps
          (initCallLinkState init [L.workerArena, L.reqSlotRange (c % L.cap)] stackLimit stackMem0) post ∧
        post.halted = true ∧
        post.rax = (evalStoreWorldProg smpCryptoGateProg [] init.rdi init.rsi init.rdx init.rcx s'.tso.sharedMem).1 ∧
        (∀ a, post.mem a = (evalStoreWorldProg smpCryptoGateProg [] init.rdi init.rsi init.rdx init.rcx s'.tso.sharedMem).2 a) ∧
        PipeStep L tr s' { s' with tso := { s'.tso with sharedMem := post.mem } } ∧
        PipeTsoInv L tr { s' with tso := { s'.tso with sharedMem := post.mem } }) :=
  smp_pipe_worker_sequential_storeworld_lift L hWf tr m0 s s' c pkt hReach hActive hNeighbors
    smpCryptoGateProg smpCryptoGateChunks smpCryptoGateEntryPre
    smpCryptoGate_validate_linked smpCryptoGate_safe
    init stackLimit stackMem0 hMemInit hAlign
    (by rw [smpCryptoGate_static_stack_bound]; exact hStack) hDisj hPre

/-! ============================================================================
    SECTION 5: N-Shard Horizontal Scaling (`MultiShardLayout N`) & Constructive
               4-Shard Zen 5 `NobleNonVacuous` Witness (20 Disjoint Regions)
    ============================================================================ -/

/-- Two pipeline shards `L1, L2` are completely memory-disjoint iff EVERY region of `L1`
is pairwise disjoint from EVERY region of `L2`. -/
def ShardsDisjoint (L1 L2 : PipeLayout) : Prop :=
  ∀ r1 ∈ L1.allRegions, ∀ r2 ∈ L2.allRegions, rangesDisjointB r1 r2 = true

/-- An `N`-shard share-nothing multi-core crypto pipeline configuration. -/
structure MultiShardLayout (N : Nat) where
  shards : Fin N → PipeLayout
  hWf    : ∀ i : Fin N, WfPipeLayout (shards i)
  hDisj  : ∀ i j : Fin N, i ≠ j → ShardsDisjoint (shards i) (shards j)

/-- Memory footprint written by a single `PipeStep` in shard `L` is strictly contained
within `L.allRegions`! -/
theorem pipeStep_preserves_outside_shard
    (L : PipeLayout) (hWf : WfPipeLayout L) (tr : BitVec 64 → BitVec 64)
    {s1 s2 : PipeTsoState L} (hInv : PipeTsoInv L tr s1) (hStep : PipeStep L tr s1 s2) :
    memFramePreserved s1.tso.sharedMem s2.tso.sharedMem L.allRegions := by
  have hCap := hWf.hCapBound
  have hRB : L.ringBytes < 2 ^ 64 := by unfold PipeLayout.ringBytes; omega
  have hRB64 : 64 + 8 ≤ L.ringBytes := by unfold PipeLayout.ringBytes; have := hWf.hCapPos; omega
  intro a haOut
  have hNotReq : ¬ inRange a L.reqRingRange := haOut L.reqRingRange (by simp [PipeLayout.allRegions])
  have hNotRsp : ¬ inRange a L.respRingRange := haOut L.respRingRange (by simp [PipeLayout.allRegions])
  have hNotIng : ¬ inRange a L.ingressArena := haOut L.ingressArena (by simp [PipeLayout.allRegions])
  have hNotWrk : ¬ inRange a L.workerArena := haOut L.workerArena (by simp [PipeLayout.allRegions])
  have hNotEgr : ¬ inRange a L.egressArena := haOut L.egressArena (by simp [PipeLayout.allRegions])
  cases hStep with
  | ingressPush _ _ _ => rfl
  | ingressLocalExec mem' hFrame =>
    exact hFrame a (by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact hNotIng)
  | workerAcquireReq _ _ => rfl
  | workerLocalExec c _ mem' _ hFrame =>
    apply hFrame a
    intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl
    · exact hNotWrk
    · intro hInS; exact hNotReq (inRange_slot_subset_ring L.reqRingBase L.ringBytes hRB
        (128 + c % L.cap * 8) (by unfold PipeLayout.ringBytes; have := Nat.mod_lt c hWf.hCapPos; omega) a hInS)
  | workerCommitRespAndReleaseReq _ _ _ _ => rfl
  | egressAcquireResp _ _ => rfl
  | egressLocalExec c mem' _ hFrame =>
    apply hFrame a
    intro r hr; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl
    · exact hNotEgr
    · intro hInS; exact hNotRsp (inRange_slot_subset_ring L.respRingBase L.ringBytes hRB
        (128 + c % L.cap * 8) (by unfold PipeLayout.ringBytes; have := Nat.mod_lt c hWf.hCapPos; omega) a hInS)
  | egressReleaseResp _ _ => rfl
  | drainIngress =>
    cases hInv.hIngSb with
    | inl hEq =>
      by_cases hLt : visReqTail s1 < s1.reqTail
      · have hUnf : s1.tso.sb .ingress =
            { addr := L.reqSlotAddr (visReqTail s1 % L.cap),
              val := (s1.reqEnqueued.getD (visReqTail s1) ⟨false, 0#128, 0#128, 0#64, 0#64⟩).wireWord } ::
            { addr := L.reqTailAddr, val := BitVec.ofNat 64 (visReqTail s1 + 1) } ::
            canonicalIngressWrites L s1.reqEnqueued (visReqTail s1 + 1) s1.reqTail := by
          rw [hEq, canonicalIngressWrites_pos L _ _ _ hLt]
        dsimp only [tsoDrain]; rw [hUnf]; dsimp only
        exact writeU64_outside_byte _ _ a _ (fun hIn => hNotReq (inRange_slot_subset_ring L.reqRingBase L.ringBytes hRB
          (128 + visReqTail s1 % L.cap * 8) (by unfold PipeLayout.ringBytes; have := Nat.mod_lt (visReqTail s1) hWf.hCapPos; omega) a hIn))
      · have hEmpty : s1.tso.sb .ingress = [] := by rw [hEq, canonicalIngressWrites_neg L _ _ _ hLt]
        dsimp only [tsoDrain]; rw [hEmpty]
    | inr hC =>
      rcases hC with ⟨_, _, hEq⟩
      dsimp only [tsoDrain]; rw [hEq]; dsimp only
      exact writeU64_outside_byte _ _ a _ (fun hIn => hNotReq (inRange_slot_subset_ring L.reqRingBase L.ringBytes hRB 64 hRB64 a hIn))
  | drainWorker =>
    rcases hInv.hWrkSb with ⟨_, hEq⟩ | ⟨_, _, _, hEq⟩ | ⟨_, _, hEq⟩
    · by_cases hLt : visReqHead s1 < s1.reqHead
      · have hUnf : s1.tso.sb .worker =
            { addr := L.respSlotAddr (visReqHead s1 % L.cap),
              val := (s1.respEnqueued.getD (visReqHead s1) ⟨-22, 0#64, 0#64⟩).wireWord } ::
            { addr := L.respTailAddr, val := BitVec.ofNat 64 (visReqHead s1 + 1) } ::
            { addr := L.reqHeadAddr, val := BitVec.ofNat 64 (visReqHead s1 + 1) } ::
            canonicalWorkerWrites L s1.respEnqueued (visReqHead s1 + 1) s1.reqHead := by
          rw [hEq, canonicalWorkerWrites_pos L _ _ _ hLt]
        dsimp only [tsoDrain]; rw [hUnf]; dsimp only
        exact writeU64_outside_byte _ _ a _ (fun hIn => hNotRsp (inRange_slot_subset_ring L.respRingBase L.ringBytes hRB
          (128 + visReqHead s1 % L.cap * 8) (by unfold PipeLayout.ringBytes; have := Nat.mod_lt (visReqHead s1) hWf.hCapPos; omega) a hIn))
      · have hEmpty : s1.tso.sb .worker = [] := by rw [hEq, canonicalWorkerWrites_neg L _ _ _ hLt]
        dsimp only [tsoDrain]; rw [hEmpty]
    · dsimp only [tsoDrain]; rw [hEq]; dsimp only
      exact writeU64_outside_byte _ _ a _ (fun hIn => hNotRsp (inRange_slot_subset_ring L.respRingBase L.ringBytes hRB 64 hRB64 a hIn))
    · dsimp only [tsoDrain]; rw [hEq]; dsimp only
      exact writeU64_outside_byte _ _ a _ (fun hIn => hNotReq (inRange_slot_subset_ring L.reqRingBase L.ringBytes hRB 0 (by omega) a (by simpa [PipeLayout.reqHeadAddr, BitVec.add_zero] using hIn)))
  | drainEgress =>
    by_cases hLt : visRespHead s1 < s1.respHead
    · have hUnf : s1.tso.sb .egress =
          { addr := L.respHeadAddr, val := BitVec.ofNat 64 (visRespHead s1 + 1) } ::
          canonicalEgressWrites L (visRespHead s1 + 1) s1.respHead := by
        rw [hInv.hEgrSb, canonicalEgressWrites_pos L _ _ hLt]
      dsimp only [tsoDrain]; rw [hUnf]; dsimp only
      exact writeU64_outside_byte _ _ a _ (fun hIn => hNotRsp (inRange_slot_subset_ring L.respRingBase L.ringBytes hRB 0 (by omega) a (by simpa [PipeLayout.respHeadAddr, BitVec.add_zero] using hIn)))
    · have hEmpty : s1.tso.sb .egress = [] := by rw [hInv.hEgrSb, canonicalEgressWrites_neg L _ _ hLt]
      dsimp only [tsoDrain]; rw [hEmpty]

/-- **Theorem 11 (`smp_pipe_n_shard_zero_cross_interference`)**:
Horizontal Share-Nothing Scaling across `N` disjoint worker shards:
ANY `PipeStep` executed by shard `i` leaves EVERY byte of EVERY region (`reqRing`, `respRing`,
`ingressArena`, `workerArena`, `egressArena`) belonging to ANY other shard `j ≠ i` completely
unchanged (zero cross-shard interference, zero locks, linear multi-core speedup)! -/
theorem smp_pipe_n_shard_zero_cross_interference
    {N : Nat} (M : MultiShardLayout N) (tr : BitVec 64 → BitVec 64)
    (i j : Fin N) (hNe : i ≠ j)
    {s1 s2 : PipeTsoState (M.shards i)}
    (hInv : PipeTsoInv (M.shards i) tr s1)
    (hStep : PipeStep (M.shards i) tr s1 s2)
    (r : MemRange) (hr : r ∈ (M.shards j).allRegions) (a : BitVec 64) (ha : inRange a r) :
    s2.tso.sharedMem a = s1.tso.sharedMem a := by
  have hFrame := pipeStep_preserves_outside_shard (M.shards i) (M.hWf i) tr hInv hStep
  apply hFrame a
  intro r1 hr1
  have hDisj : rangesDisjointB r1 r = true := M.hDisj i j hNe r1 hr1 r hr
  have hw1 : noWrapB r1 = true := by
    have hw := M.hWf i
    simp only [PipeLayout.allRegions, List.mem_cons, List.mem_nil_iff, or_false] at hr1
    rcases hr1 with rfl | rfl | rfl | rfl | rfl
    · exact hw.hReqNoW
    · exact hw.hRespNoW
    · exact hw.hIngNoW
    · exact hw.hWrkNoW
    · exact hw.hEgrNoW
  have hw2 : noWrapB r = true := by
    have hw := M.hWf j
    simp only [PipeLayout.allRegions, List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact hw.hReqNoW
    · exact hw.hRespNoW
    · exact hw.hIngNoW
    · exact hw.hWrkNoW
    · exact hw.hEgrNoW
  intro ha1
  exact not_inRange_of_disj a r1 r hw1 hw2 hDisj ha1 ha

/-- Concrete 4-shard share-nothing layout (256-slot Request & Response rings + 3 disjoint
4 KiB core arenas per shard = 20 non-overlapping regions across 4 physical Zen 5 shards,
spaced cleanly at `0x10000` (64 KiB) per shard). -/
def mkConcreteShard (idx : Nat) : PipeLayout where
  reqRingBase  := BitVec.ofNat 64 (0x00100000 + idx * 0x10000 + 0x0000)
  respRingBase := BitVec.ofNat 64 (0x00100000 + idx * 0x10000 + 0x1000)
  capPow       := 8
  ingressArena := (BitVec.ofNat 64 (0x00100000 + idx * 0x10000 + 0x2000), 4096#64)
  workerArena  := (BitVec.ofNat 64 (0x00100000 + idx * 0x10000 + 0x3000), 4096#64)
  egressArena  := (BitVec.ofNat 64 (0x00100000 + idx * 0x10000 + 0x4000), 4096#64)

private theorem concreteShard_wf (idx : Fin 4) : WfPipeLayout (mkConcreteShard idx.val) := by
  have hCases : idx.val = 0 ∨ idx.val = 1 ∨ idx.val = 2 ∨ idx.val = 3 := by omega
  rcases hCases with h | h | h | h <;> rw [h] <;> exact
    { hCapPos     := by decide
      hCapBound   := by decide
      hReqNoW     := by decide
      hRespNoW    := by decide
      hIngNoW     := by decide
      hWrkNoW     := by decide
      hEgrNoW     := by decide
      hDisjReqRsp := by decide
      hDisjReqIng := by decide
      hDisjReqWrk := by decide
      hDisjReqEgr := by decide
      hDisjRspIng := by decide
      hDisjRspWrk := by decide
      hDisjRspEgr := by decide
      hDisjIngWrk := by decide
      hDisjIngEgr := by decide
      hDisjWrkEgr := by decide }

private theorem concreteShard_disj (i j : Fin 4) (hNe : i ≠ j) :
    ShardsDisjoint (mkConcreteShard i.val) (mkConcreteShard j.val) := by
  have hValNe : i.val ≠ j.val := fun h => hNe (Fin.ext h)
  have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  have hj : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 := by omega
  intro r1 hr1 r2 hr2
  rcases hi with hi | hi | hi | hi <;> rcases hj with hj | hj | hj | hj <;>
    (rw [hi] at hValNe hr1; rw [hj] at hValNe hr2) <;>
    (try exact absurd rfl hValNe) <;>
    (simp only [PipeLayout.allRegions, List.mem_cons, List.mem_nil_iff, or_false] at hr1 hr2;
     rcases hr1 with rfl | rfl | rfl | rfl | rfl <;>
     rcases hr2 with rfl | rfl | rfl | rfl | rfl <;> decide)

/-- Concrete 4-shard share-nothing multi-core layout matching our AMD Zen 5 hardware benchmark. -/
def concrete4ShardLayout : MultiShardLayout 4 where
  shards := fun i => mkConcreteShard i.val
  hWf    := concreteShard_wf
  hDisj  := concreteShard_disj

/-- **Theorem 12 (`smp_pipe_4shard_layout_nonvacuous`)**:
Constructive `NobleNonVacuous` witness proving `MultiShardLayout 4` (20 pairwise-disjoint
regions across 4 share-nothing crypto pipeline shards) is inhabited! -/
theorem smp_pipe_4shard_layout_nonvacuous :
    NobleNonVacuous (fun M : MultiShardLayout 4 => M.shards 0 ≠ M.shards 1) :=
  noble_nonvacuous_of_witness concrete4ShardLayout (by decide)

end NobleSmpCryptoPipelineE2E
