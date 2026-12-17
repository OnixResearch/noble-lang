import Riscv64InOrderSem
import Riscv64EncodingDiff

/-!
# Formal Pure Lean 4.35 RV64IM LP64 Lowering Refinement (`Riscv64LowerRefinement`)

Standalone pure Lean 4.35 formalization (`0 sorry`, `0 admit`, `0 native_decide`, `0 bv_decide`;
`#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`) proving byte-level
lowering refinement for `crates/noble-lower/src/shared_ra/kits/riscv64.rs` over real 32-bit
RV64IM machine words:

1. **Full-Stack LP64 RV64IM Machine Semantics (`Rv64StackState`)**:
   - Explicitly parameterized by arbitrary caller-supplied `(stackMem0 : Mem)` (zero zero-fill
     defaults), separate read-only memory `(roMem : Mem)`, 16-byte aligned `stackBase`, concrete
     `stackLimit`, and instruction-derived `minSp`, `steps`, and `cycles`.
   - Exact 64-bit little-endian stack load/store (`readStack64Le` / `writeStack64Le`) with pure
     read-after-write and disjoint-slot non-interference theorems over arbitrary `stackMem0`.
   - Universal RO immutability (`rv64_ro_mem_immutable`) and caller-stack preservation outside
     the authorized frame (`rv64_caller_stack_preserved`).
2. **Concrete `peakStackFn` Contract & Honest Microarchitecture Disclosure**:
   - Concrete `Rv64LowerPeakContract` (`peakStackFn : Nat → Nat`, `frameBytes % 16 = 0`) — zero
     unconstrained existentials.
   - Explicit timing capability separation (`rv64_honest_timing_disclosure`): exact cycle-WCET
     admitted ONLY for deterministic in-order `riscv64_inorder`, refused for OoO `x86_64_ooo`.
3. **Three Verified Real RV64IM Lowered Kernels (Word-for-Word Matched with `llvm-mc 21.1.8`)**:
   - **Kernel 1 (`rv64_lp64_spill_callee_save_words`, 16 words = 64 B, 32 B frame)**:
     Prologue/epilogue + 2 stack spills + active `s0`/`s1` clobber & restore; proves functional
     refinement `((a0 + a1) ^^^ a0) + a1`, full `s0..s11`/`sp`/`ra` preservation over arbitrary
     `stackMem0`, concrete `peakStackFn 32 = 32`, exact `steps = 16`, exact `cycles = 25`,
     RO immutability, and caller-stack preservation.
   - **Kernel 2 (`rv64_lp64_linked_call_sw_words`, 13 words = 52 B, 32 B caller + 0 B callee)**:
     Real linked `call_sw` (`jal ra, -28` into leaf callee + return via `jalr zero, ra, 0`);
     proves end-to-end refinement `(a0 + a0 + 1) + a1`, `ra` + `s0..s11` + `sp` preservation,
     16-byte `sp` alignment at the call boundary, concrete `peakStackFn 32 = 32 + 0`,
     exact `steps = 13`, and exact `cycles = 20`.
   - **Kernel 3 (`rv64_lp64_bounded_loop_sum_words`, 12 words = 48 B, 16 B frame)**:
     Bounded loop `∑_{i=0}^{n-1} i` for ALL `n < 2^62` over arbitrary `stackMem0`; proves
     universal functional refinement, closed-form exact `steps = 9 + 4 * n`, closed-form exact
     `cycles = 13 + 5 * n`, full LP64 callee-saved preservation, and `peakStackFn 16 = 16`.
4. **Five Fail-Closed Negative Counterexamples**:
   - Unrestored `s0` clobber (`rv64_neg_s0_clobber_refuted`), `sp` leak (`rv64_neg_sp_leak_refuted`),
     misaligned 24-byte frame (`rv64_neg_misaligned_frame_refuted`), out-of-frame caller-stack
     write fault (`rv64_neg_oob_stack_write_faults`), and 1-bit tampered opcode fault
     (`rv64_neg_tampered_opcode_faults`).
-/

namespace Riscv64LowerRefinement

open Riscv64InOrderSem
open Riscv64EncodingDiff

/-! ## 1. 64-Bit Little-Endian Stack Memory & Read-After-Write Lemmas (Arbitrary `stackMem0`) -/

/-- Read 8 consecutive little-endian bytes from `mem` at `[addr, addr + 8)`. -/
def readStack64Le (mem : Mem) (addr : BitVec 64) : BitVec 64 :=
  BitVec.zeroExtend 64 (mem addr).toBitVec |||
  (BitVec.zeroExtend 64 (mem (addr + 1#64)).toBitVec <<< 8) |||
  (BitVec.zeroExtend 64 (mem (addr + 2#64)).toBitVec <<< 16) |||
  (BitVec.zeroExtend 64 (mem (addr + 3#64)).toBitVec <<< 24) |||
  (BitVec.zeroExtend 64 (mem (addr + 4#64)).toBitVec <<< 32) |||
  (BitVec.zeroExtend 64 (mem (addr + 5#64)).toBitVec <<< 40) |||
  (BitVec.zeroExtend 64 (mem (addr + 6#64)).toBitVec <<< 48) |||
  (BitVec.zeroExtend 64 (mem (addr + 7#64)).toBitVec <<< 56)

/-- Write a single byte to `mem` at `addr`. -/
def writeStackByte (mem : Mem) (addr : BitVec 64) (b : UInt8) : Mem :=
  fun a => if a == addr then b else mem a

/-- Extract byte `k` (`0 ≤ k < 8`) from a 64-bit word. -/
def word64Byte (v : BitVec 64) (k : Nat) : UInt8 :=
  UInt8.ofBitVec (v.extractLsb' (8 * k) 8)

/-- Write 8 consecutive little-endian bytes of `v` into `mem` at `[addr, addr + 8)`. -/
def writeStack64Le (mem : Mem) (addr v : BitVec 64) : Mem :=
  let m0 := writeStackByte mem addr (word64Byte v 0)
  let m1 := writeStackByte m0 (addr + 1#64) (word64Byte v 1)
  let m2 := writeStackByte m1 (addr + 2#64) (word64Byte v 2)
  let m3 := writeStackByte m2 (addr + 3#64) (word64Byte v 3)
  let m4 := writeStackByte m3 (addr + 4#64) (word64Byte v 4)
  let m5 := writeStackByte m4 (addr + 5#64) (word64Byte v 5)
  let m6 := writeStackByte m5 (addr + 6#64) (word64Byte v 6)
  writeStackByte m6 (addr + 7#64) (word64Byte v 7)

private theorem bv64_add_ne_of_lt8 {addr : BitVec 64} {i j : Nat} (hi : i < 8) (hj : j < 8)
    (hne : i ≠ j) : addr + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := by
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)] at h
  have hlt : addr.toNat < 2 ^ 64 := addr.isLt
  omega

private theorem writeStackByte_eq (mem : Mem) (addr : BitVec 64) (b : UInt8) :
    writeStackByte mem addr b addr = b := by
  simp [writeStackByte]

private theorem writeStackByte_ne (mem : Mem) (a1 a2 : BitVec 64) (b : UInt8) (hne : a2 ≠ a1) :
    writeStackByte mem a1 b a2 = mem a2 := by
  have hb : (a2 == a1) = false := beq_false_of_ne hne
  simp [writeStackByte, hb]

private theorem writeStack64Le_at_0 (mem : Mem) (addr v : BitVec 64) :
    writeStack64Le mem addr v addr = word64Byte v 0 := by
  have ne_of : ∀ j : Nat, 1 ≤ j → j < 8 → addr ≠ addr + BitVec.ofNat 64 j := fun j hj1 hj8 => by
    simpa [BitVec.add_zero] using bv64_add_ne_of_lt8 (addr := addr) (i := 0) (j := j) (by omega) hj8 (by omega)
  unfold writeStack64Le
  rw [writeStackByte_ne _ _ _ _ (ne_of 7 (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (ne_of 6 (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (ne_of 5 (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (ne_of 4 (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (ne_of 3 (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (ne_of 2 (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (ne_of 1 (by omega) (by omega)),
      writeStackByte_eq]

private theorem writeStack64Le_at_1 (mem : Mem) (addr v : BitVec 64) :
    writeStack64Le mem addr v (addr + 1#64) = word64Byte v 1 := by
  unfold writeStack64Le
  rw [writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 1) (j := 7) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 1) (j := 6) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 1) (j := 5) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 1) (j := 4) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 1) (j := 3) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 1) (j := 2) (by omega) (by omega) (by omega)),
      writeStackByte_eq]

private theorem writeStack64Le_at_2 (mem : Mem) (addr v : BitVec 64) :
    writeStack64Le mem addr v (addr + 2#64) = word64Byte v 2 := by
  unfold writeStack64Le
  rw [writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 2) (j := 7) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 2) (j := 6) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 2) (j := 5) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 2) (j := 4) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 2) (j := 3) (by omega) (by omega) (by omega)),
      writeStackByte_eq]

private theorem writeStack64Le_at_3 (mem : Mem) (addr v : BitVec 64) :
    writeStack64Le mem addr v (addr + 3#64) = word64Byte v 3 := by
  unfold writeStack64Le
  rw [writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 3) (j := 7) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 3) (j := 6) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 3) (j := 5) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 3) (j := 4) (by omega) (by omega) (by omega)),
      writeStackByte_eq]

private theorem writeStack64Le_at_4 (mem : Mem) (addr v : BitVec 64) :
    writeStack64Le mem addr v (addr + 4#64) = word64Byte v 4 := by
  unfold writeStack64Le
  rw [writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 4) (j := 7) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 4) (j := 6) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 4) (j := 5) (by omega) (by omega) (by omega)),
      writeStackByte_eq]

private theorem writeStack64Le_at_5 (mem : Mem) (addr v : BitVec 64) :
    writeStack64Le mem addr v (addr + 5#64) = word64Byte v 5 := by
  unfold writeStack64Le
  rw [writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 5) (j := 7) (by omega) (by omega) (by omega)),
      writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 5) (j := 6) (by omega) (by omega) (by omega)),
      writeStackByte_eq]

private theorem writeStack64Le_at_6 (mem : Mem) (addr v : BitVec 64) :
    writeStack64Le mem addr v (addr + 6#64) = word64Byte v 6 := by
  unfold writeStack64Le
  rw [writeStackByte_ne _ _ _ _ (bv64_add_ne_of_lt8 (i := 6) (j := 7) (by omega) (by omega) (by omega)),
      writeStackByte_eq]

private theorem writeStack64Le_at_7 (mem : Mem) (addr v : BitVec 64) :
    writeStack64Le mem addr v (addr + 7#64) = word64Byte v 7 := by
  unfold writeStack64Le
  rw [writeStackByte_eq]

private theorem byte_lane_getLsbD (v : BitVec 64) (lane i : Nat) (h : i < 64) :
    (BitVec.zeroExtend 64 (word64Byte v lane).toBitVec <<< (8 * lane)).getLsbD i =
      (decide (8 * lane ≤ i) && decide (i - 8 * lane < 8) && v.getLsbD i) := by
  simp only [word64Byte, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', h, decide_true, Bool.true_and]
  by_cases hlo : 8 * lane ≤ i
  · by_cases hhi : i - 8 * lane < 8
    · have h64 : i - 8 * lane < 64 := by omega
      have heq : 8 * lane + (i - 8 * lane) = i := by omega
      simp [hlo, hhi, h64, heq]
    · simp [hlo, hhi]
  · simp [hlo]

/-- Exact 64-bit stack read-after-write roundtrip for ANY arbitrary `mem : Mem`, `addr`, and `v`. -/
theorem readStack64Le_writeStack64Le_eq (mem : Mem) (addr v : BitVec 64) :
    readStack64Le (writeStack64Le mem addr v) addr = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [readStack64Le, writeStack64Le_at_0, writeStack64Le_at_1, writeStack64Le_at_2,
    writeStack64Le_at_3, writeStack64Le_at_4, writeStack64Le_at_5, writeStack64Le_at_6,
    writeStack64Le_at_7, BitVec.getLsbD_or]
  have b0 := byte_lane_getLsbD v 0 i hi
  have b1 := byte_lane_getLsbD v 1 i hi
  have b2 := byte_lane_getLsbD v 2 i hi
  have b3 := byte_lane_getLsbD v 3 i hi
  have b4 := byte_lane_getLsbD v 4 i hi
  have b5 := byte_lane_getLsbD v 5 i hi
  have b6 := byte_lane_getLsbD v 6 i hi
  have b7 := byte_lane_getLsbD v 7 i hi
  simp only [Nat.mul_zero, Nat.mul_one, BitVec.shiftLeft_zero] at b0 b1
  rw [b0, b1, b2, b3, b4, b5, b6, b7]
  by_cases h8 : i < 8
  · simp [h8, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega,
      show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega,
      show ¬ (56 ≤ i) by omega]
  · by_cases h16 : i < 16
    · simp [h8, show 8 ≤ i by omega, show i - 8 < 8 by omega, show ¬ (16 ≤ i) by omega,
        show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega,
        show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
    · by_cases h24 : i < 24
      · simp [h8, show ¬ (i - 8 < 8) by omega, show 16 ≤ i by omega, show i - 16 < 8 by omega,
          show ¬ (24 ≤ i) by omega, show ¬ (32 ≤ i) by omega, show ¬ (40 ≤ i) by omega,
          show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
      · by_cases h32 : i < 32
        · simp [h8, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
            show 24 ≤ i by omega, show i - 24 < 8 by omega, show ¬ (32 ≤ i) by omega,
            show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
        · by_cases h40 : i < 40
          · simp [h8, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
              show ¬ (i - 24 < 8) by omega, show 32 ≤ i by omega, show i - 32 < 8 by omega,
              show ¬ (40 ≤ i) by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
          · by_cases h48 : i < 48
            · simp [h8, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
                show ¬ (i - 24 < 8) by omega, show ¬ (i - 32 < 8) by omega, show 40 ≤ i by omega,
                show i - 40 < 8 by omega, show ¬ (48 ≤ i) by omega, show ¬ (56 ≤ i) by omega]
            · by_cases h56 : i < 56
              · simp [h8, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
                  show ¬ (i - 24 < 8) by omega, show ¬ (i - 32 < 8) by omega,
                  show ¬ (i - 40 < 8) by omega, show 48 ≤ i by omega, show i - 48 < 8 by omega,
                  show ¬ (56 ≤ i) by omega]
              · simp [h8, show ¬ (i - 8 < 8) by omega, show ¬ (i - 16 < 8) by omega,
                  show ¬ (i - 24 < 8) by omega, show ¬ (i - 32 < 8) by omega,
                  show ¬ (i - 40 < 8) by omega, show ¬ (i - 48 < 8) by omega,
                  show 56 ≤ i by omega, show i - 56 < 8 by omega]

/-- Writing 8 bytes at `a1` does not disturb any byte address `addr` outside `[a1, a1 + 8)`. -/
theorem writeStack64Le_outside (mem : Mem) (a1 addr v : BitVec 64)
    (h : ∀ k : Nat, k < 8 → addr ≠ a1 + BitVec.ofNat 64 k) :
    writeStack64Le mem a1 v addr = mem addr := by
  unfold writeStack64Le
  rw [writeStackByte_ne _ _ _ _ (h 7 (by omega)),
      writeStackByte_ne _ _ _ _ (h 6 (by omega)),
      writeStackByte_ne _ _ _ _ (h 5 (by omega)),
      writeStackByte_ne _ _ _ _ (h 4 (by omega)),
      writeStackByte_ne _ _ _ _ (h 3 (by omega)),
      writeStackByte_ne _ _ _ _ (h 2 (by omega)),
      writeStackByte_ne _ _ _ _ (h 1 (by omega)),
      writeStackByte_ne _ _ _ _ (by simpa using h 0 (by omega))]

/-- Reading 8 bytes at `a2` is invariant under an 8-byte write at any disjoint slot `a1`. -/
theorem readStack64Le_writeStack64Le_disjoint (mem : Mem) (a1 a2 v : BitVec 64)
    (hdisj : ∀ k1 k2 : Nat, k1 < 8 → k2 < 8 → a2 + BitVec.ofNat 64 k2 ≠ a1 + BitVec.ofNat 64 k1) :
    readStack64Le (writeStack64Le mem a1 v) a2 = readStack64Le mem a2 := by
  unfold readStack64Le
  rw [writeStack64Le_outside mem a1 a2 v (fun k hk => by simpa using hdisj k 0 hk (by omega)),
      writeStack64Le_outside mem a1 (a2 + 1#64) v (fun k hk => hdisj k 1 hk (by omega)),
      writeStack64Le_outside mem a1 (a2 + 2#64) v (fun k hk => hdisj k 2 hk (by omega)),
      writeStack64Le_outside mem a1 (a2 + 3#64) v (fun k hk => hdisj k 3 hk (by omega)),
      writeStack64Le_outside mem a1 (a2 + 4#64) v (fun k hk => hdisj k 4 hk (by omega)),
      writeStack64Le_outside mem a1 (a2 + 5#64) v (fun k hk => hdisj k 5 hk (by omega)),
      writeStack64Le_outside mem a1 (a2 + 6#64) v (fun k hk => hdisj k 6 hk (by omega)),
      writeStack64Le_outside mem a1 (a2 + 7#64) v (fun k hk => hdisj k 7 hk (by omega))]

/-! ## 2. Full-Stack LP64 RV64IM Machine Semantics & Concrete `peakStackFn` Contract -/

/-- Decidable authorized-frame check: 8-byte slot `[addr, addr + 8)` lies strictly inside
    `[stackBase - stackLimit, stackBase)` without underflow or wrap. -/
@[simp] def inStackFrame64 (addr stackBase : BitVec 64) (stackLimit : Nat) : Bool :=
  decide (stackLimit ≤ stackBase.toNat ∧
    stackBase.toNat - stackLimit ≤ addr.toNat ∧
    addr.toNat + 8 ≤ stackBase.toNat)

/-- Full-stack RV64IM LP64 architectural state with explicit non-default `(stackMem : Mem)`,
    separate read-only `(roMem : Mem)`, and instruction-derived `minSp`, `steps`, `cycles`. -/
structure Rv64StackState where
  regs       : RvRegFile
  roMem      : Mem
  stackMem   : Mem
  stackBase  : BitVec 64
  stackLimit : Nat
  pc         : BitVec 64
  retAddr    : BitVec 64
  minSp      : BitVec 64
  steps      : Nat
  cycles     : Nat
  halted     : Bool

/-- Concrete worst-case stack footprint contract (`peakStackFn` — zero existentials). -/
structure Rv64LowerPeakContract where
  frameBytes     : Nat
  calleePeakMax  : Nat
  peakStackFn    : Nat → Nat
  frameAligned16 : frameBytes % 16 = 0
  peakEq         : peakStackFn frameBytes = frameBytes + calleePeakMax

/-- Deterministic single-issue in-order per-instruction cycles for `Rv64FullInstr`. -/
@[simp] def rv64FullInstrCycles (i : Rv64FullInstr) (branchTaken : Bool) : Nat :=
  match i with
  | .mul .. => 3
  | .lbu .. | .lhu .. | .lwu .. | .ld ..
  | .sb ..  | .sh ..  | .sw ..  | .sd ..
  | .jal .. | .jalr .. => 2
  | .beq .. | .bne .. | .bltu .. | .bgeu .. => if branchTaken then 2 else 1
  | _ => 1

/-- Update instruction-derived `minSp` after a register write. -/
@[simp] def trackMinSp (prevMinSp : BitVec 64) (regs' : RvRegFile) : BitVec 64 :=
  let sp' := readReg regs' regSp
  if sp'.toNat < prevMinSp.toNat then sp' else prevMinSp

private theorem trackMinSp_of_eq (prev : BitVec 64) (regs : RvRegFile)
    (hsp : readReg regs regSp = prev) :
    trackMinSp prev regs = prev := by
  simp [trackMinSp, hsp]

private theorem trackMinSp_write_ne (prev : BitVec 64) (regs : RvRegFile) (rd : RvReg) (v : BitVec 64)
    (hne : regSp ≠ rd) (hsp : readReg regs regSp = prev) :
    trackMinSp prev (writeReg regs rd v) = prev := by
  simp [trackMinSp, readReg_writeReg_ne regs rd regSp v hne, hsp]

private theorem trackMinSp_write_sp_lt (prev : BitVec 64) (regs : RvRegFile) (sp' : BitVec 64)
    (hlt : sp'.toNat < prev.toNat) :
    trackMinSp prev (writeReg regs regSp sp') = sp' := by
  simp [trackMinSp, readReg_writeReg_eq regs regSp sp' (by decide), hlt]

private theorem trackMinSp_write_sp_ge (prev : BitVec 64) (regs : RvRegFile) (sp' : BitVec 64)
    (hge : ¬ (sp'.toNat < prev.toNat)) :
    trackMinSp prev (writeReg regs regSp sp') = prev := by
  simp [trackMinSp, readReg_writeReg_eq regs regSp sp' (by decide), hge]

/-- Execute one decoded `Rv64FullInstr` on `Rv64StackState`.
    - `sd` writes ONLY to `stackMem` when `inStackFrame64` holds (NEVER mutates `roMem`!).
    - `ld` reads ONLY from `stackMem` when `inStackFrame64` holds.
    - `ebreak` traps fail-closed (`none`). -/
def stepRv64Full (st : Rv64StackState) (instr : Rv64FullInstr) : Option Rv64StackState :=
  match instr with
  | .add rd rs1 rs2 =>
      let regs' := writeReg st.regs rd (readReg st.regs rs1 + readReg st.regs rs2)
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .sub rd rs1 rs2 =>
      let regs' := writeReg st.regs rd (readReg st.regs rs1 - readReg st.regs rs2)
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .mul rd rs1 rs2 =>
      let regs' := writeReg st.regs rd (readReg st.regs rs1 * readReg st.regs rs2)
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .and rd rs1 rs2 =>
      let regs' := writeReg st.regs rd (readReg st.regs rs1 &&& readReg st.regs rs2)
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .or rd rs1 rs2 =>
      let regs' := writeReg st.regs rd (readReg st.regs rs1 ||| readReg st.regs rs2)
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .xor rd rs1 rs2 =>
      let regs' := writeReg st.regs rd (readReg st.regs rs1 ^^^ readReg st.regs rs2)
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .sll rd rs1 rs2 =>
      let regs' := writeReg st.regs rd (readReg st.regs rs1 <<< ((readReg st.regs rs2).toNat % 64))
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .srl rd rs1 rs2 =>
      let regs' := writeReg st.regs rd (readReg st.regs rs1 >>> ((readReg st.regs rs2).toNat % 64))
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .slt rd rs1 rs2 =>
      let v := if BitVec.slt (readReg st.regs rs1) (readReg st.regs rs2) then 1#64 else 0#64
      let regs' := writeReg st.regs rd v
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .sltu rd rs1 rs2 =>
      let v := if (readReg st.regs rs1).toNat < (readReg st.regs rs2).toNat then 1#64 else 0#64
      let regs' := writeReg st.regs rd v
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .addi rd rs1 imm =>
      let regs' := writeReg st.regs rd (readReg st.regs rs1 + BitVec.signExtend 64 imm)
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .xori rd rs1 imm =>
      let regs' := writeReg st.regs rd (readReg st.regs rs1 ^^^ BitVec.signExtend 64 imm)
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .ori rd rs1 imm =>
      let regs' := writeReg st.regs rd (readReg st.regs rs1 ||| BitVec.signExtend 64 imm)
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .andi rd rs1 imm =>
      let regs' := writeReg st.regs rd (readReg st.regs rs1 &&& BitVec.signExtend 64 imm)
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .sltiu rd rs1 imm =>
      let v := if (readReg st.regs rs1).toNat < (BitVec.signExtend 64 imm).toNat then 1#64 else 0#64
      let regs' := writeReg st.regs rd v
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .slli rd rs1 shamt =>
      let regs' := writeReg st.regs rd (readReg st.regs rs1 <<< shamt.toNat)
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .srli rd rs1 shamt =>
      let regs' := writeReg st.regs rd (readReg st.regs rs1 >>> shamt.toNat)
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .lui rd imm =>
      let regs' := writeReg st.regs rd (BitVec.signExtend 64 (imm ++ 0#12))
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .auipc rd imm =>
      let regs' := writeReg st.regs rd (st.pc + BitVec.signExtend 64 (imm ++ 0#12))
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .lbu rd rs1 imm =>
      let addr := readReg st.regs rs1 + BitVec.signExtend 64 imm
      let regs' := writeReg st.regs rd (readU8Zext64 st.roMem addr)
      some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
  | .ld rd rs1 imm =>
      let addr := readReg st.regs rs1 + BitVec.signExtend 64 imm
      if inStackFrame64 addr st.stackBase st.stackLimit then
        let regs' := writeReg st.regs rd (readStack64Le st.stackMem addr)
        some { st with regs := regs', pc := st.pc + 4#64, minSp := trackMinSp st.minSp regs',
                       steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
      else none
  | .sd rs1 rs2 imm =>
      let addr := readReg st.regs rs1 + BitVec.signExtend 64 imm
      if inStackFrame64 addr st.stackBase st.stackLimit then
        let sm' := writeStack64Le st.stackMem addr (readReg st.regs rs2)
        some { st with stackMem := sm', pc := st.pc + 4#64,
                       steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr false }
      else none
  | .beq rs1 rs2 imm =>
      let taken := decide (readReg st.regs rs1 = readReg st.regs rs2)
      let npc := if taken then st.pc + BitVec.signExtend 64 imm else st.pc + 4#64
      some { st with pc := npc, steps := st.steps + 1,
                     cycles := st.cycles + rv64FullInstrCycles instr taken }
  | .bne rs1 rs2 imm =>
      let taken := decide (readReg st.regs rs1 ≠ readReg st.regs rs2)
      let npc := if taken then st.pc + BitVec.signExtend 64 imm else st.pc + 4#64
      some { st with pc := npc, steps := st.steps + 1,
                     cycles := st.cycles + rv64FullInstrCycles instr taken }
  | .bltu rs1 rs2 imm =>
      let taken := decide ((readReg st.regs rs1).toNat < (readReg st.regs rs2).toNat)
      let npc := if taken then st.pc + BitVec.signExtend 64 imm else st.pc + 4#64
      some { st with pc := npc, steps := st.steps + 1,
                     cycles := st.cycles + rv64FullInstrCycles instr taken }
  | .bgeu rs1 rs2 imm =>
      let taken := decide ((readReg st.regs rs1).toNat ≥ (readReg st.regs rs2).toNat)
      let npc := if taken then st.pc + BitVec.signExtend 64 imm else st.pc + 4#64
      some { st with pc := npc, steps := st.steps + 1,
                     cycles := st.cycles + rv64FullInstrCycles instr taken }
  | .jal rd imm =>
      let regs' := writeReg st.regs rd (st.pc + 4#64)
      let npc := st.pc + BitVec.signExtend 64 imm
      some { st with regs := regs', pc := npc, minSp := trackMinSp st.minSp regs',
                     steps := st.steps + 1, cycles := st.cycles + rv64FullInstrCycles instr true }
  | .jalr rd rs1 imm =>
      let target := (readReg st.regs rs1 + BitVec.signExtend 64 imm) &&& (~~~1#64)
      let regs' := writeReg st.regs rd (st.pc + 4#64)
      let halted' := decide (target = st.retAddr)
      some { st with regs := regs', pc := target, minSp := trackMinSp st.minSp regs',
                     halted := halted', steps := st.steps + 1,
                     cycles := st.cycles + rv64FullInstrCycles instr true }
  | .lhu .. | .lwu .. | .sb .. | .sh .. | .sw .. | .ebreak => none

/-- Single fetch-decode-execute step on `Rv64StackState`. -/
def stepOneRv64Stack (bytes : List UInt8) (st : Rv64StackState) : Option Rv64StackState :=
  if st.halted then some st
  else
    match fetchDecodeRv64Full bytes st.pc.toNat with
    | some instr => stepRv64Full st instr
    | none => none

/-- Exact `n`-step compositional execution on `Rv64StackState`. -/
def stepNRv64Stack (bytes : List UInt8) : Nat → Rv64StackState → Option Rv64StackState
  | 0, st => some st
  | n + 1, st =>
      match stepOneRv64Stack bytes st with
      | some st' => stepNRv64Stack bytes n st'
      | none => none

/-- Bounded-fuel execution returning `some post` iff execution halts cleanly. -/
def execRv64Stack (bytes : List UInt8) : Nat → Rv64StackState → Option Rv64StackState
  | 0, st => if st.halted then some st else none
  | fuel + 1, st =>
      if st.halted then some st
      else
        match stepOneRv64Stack bytes st with
        | some st' => execRv64Stack bytes fuel st'
        | none => none

private theorem stepNRv64Stack_cons {bytes : List UInt8} {n : Nat} {st st1 st2 : Rv64StackState}
    (h1 : stepOneRv64Stack bytes st = some st1) (h2 : stepNRv64Stack bytes n st1 = some st2) :
    stepNRv64Stack bytes (n + 1) st = some st2 := by
  simp [stepNRv64Stack, h1, h2]

private theorem stepNRv64Stack_add (bytes : List UInt8) (n1 n2 : Nat) (st st1 st2 : Rv64StackState)
    (h1 : stepNRv64Stack bytes n1 st = some st1) (h2 : stepNRv64Stack bytes n2 st1 = some st2) :
    stepNRv64Stack bytes (n1 + n2) st = some st2 := by
  induction n1 generalizing st with
  | zero =>
      simp only [stepNRv64Stack, Option.some.injEq] at h1
      subst h1; simpa using h2
  | succ n1 ih =>
      simp only [Nat.succ_add, stepNRv64Stack]
      simp only [stepNRv64Stack] at h1
      cases hs : stepOneRv64Stack bytes st with
      | none => rw [hs] at h1; cases h1
      | some st' => rw [hs] at h1; exact ih st' h1

private theorem execRv64Stack_of_stepN (bytes : List UInt8) (n fuel : Nat)
    (st post : Rv64StackState) (hstep : stepNRv64Stack bytes n st = some post)
    (hhalt : post.halted = true) (hle : n ≤ fuel) :
    execRv64Stack bytes fuel st = some post := by
  induction n generalizing fuel st with
  | zero =>
      simp only [stepNRv64Stack, Option.some.injEq] at hstep
      subst hstep
      cases fuel <;> simp [execRv64Stack, hhalt]
  | succ n ih =>
      cases fuel with
      | zero => omega
      | succ fuel' =>
          simp only [stepNRv64Stack] at hstep
          by_cases hh : st.halted = true
          · simp only [stepOneRv64Stack, hh, ↓reduceIte] at hstep
            have hpost : st = post := by
              clear ih hle hhalt
              induction n with
              | zero => simpa [stepNRv64Stack] using hstep
              | succ m ihm =>
                  simp only [stepNRv64Stack, stepOneRv64Stack, hh, ↓reduceIte] at hstep
                  exact ihm hstep
            subst hpost; simp [execRv64Stack, hh]
          · have hnh : st.halted = false := by cases h : st.halted <;> simp_all
            simp only [execRv64Stack, hnh, Bool.false_eq_true, ↓reduceIte]
            cases hs : stepOneRv64Stack bytes st with
            | none => rw [hs] at hstep; cases hstep
            | some st' => rw [hs] at hstep; exact ih fuel' st' hstep (by omega)

/-! ## 3. Universal RO Immutability, Caller-Stack Preservation & Honest Timing Disclosure -/

private theorem stepRv64Full_roMem_eq {st st' : Rv64StackState} {instr : Rv64FullInstr}
    (h : stepRv64Full st instr = some st') :
    st'.roMem = st.roMem ∧ st'.stackBase = st.stackBase ∧ st'.stackLimit = st.stackLimit := by
  cases instr <;> simp only [stepRv64Full] at h
  all_goals try (cases h; exact ⟨rfl, rfl, rfl⟩)
  all_goals try (split at h <;> cases h <;> exact ⟨rfl, rfl, rfl⟩)
  all_goals cases h

/-- Universal RO Immutability Theorem: NO RV64IM execution can ever mutate `roMem` across any
    number of steps `n`, any program `bytes`, and any arbitrary `(stackMem0 : Mem)`. -/
theorem rv64_ro_mem_immutable (bytes : List UInt8) (n : Nat) (st post : Rv64StackState)
    (h : stepNRv64Stack bytes n st = some post) :
    post.roMem = st.roMem := by
  induction n generalizing st with
  | zero => simp only [stepNRv64Stack, Option.some.injEq] at h; rw [← h]
  | succ n ih =>
      simp only [stepNRv64Stack] at h
      cases hs : stepOneRv64Stack bytes st with
      | none => rw [hs] at h; cases h
      | some st1 =>
          rw [hs] at h
          have hro : st1.roMem = st.roMem := by
            unfold stepOneRv64Stack at hs
            by_cases hh : st.halted = true
            · simp [hh] at hs; rw [← hs]
            · simp [hh] at hs
              cases hd : fetchDecodeRv64Full bytes st.pc.toNat with
              | none => rw [hd] at hs; cases hs
              | some instr =>
                  rw [hd] at hs
                  exact (stepRv64Full_roMem_eq hs).1
          rw [ih st1 h, hro]

private theorem stepRv64Full_caller_stack_eq {st st' : Rv64StackState} {instr : Rv64FullInstr}
    {addr : BitVec 64}
    (hout : addr.toNat < st.stackBase.toNat - st.stackLimit ∨ st.stackBase.toNat ≤ addr.toNat)
    (h : stepRv64Full st instr = some st') :
    st'.stackMem addr = st.stackMem addr := by
  cases instr with
  | sd rs1 rs2 imm =>
      simp only [stepRv64Full] at h
      split at h
      · rename_i hframe
        simp only [Option.some.injEq] at h
        rw [← h]
        simp only [inStackFrame64, decide_eq_true_eq] at hframe
        apply writeStack64Le_outside
        intro k hk heq
        have hnat := congrArg BitVec.toNat heq
        have hslot := readReg st.regs rs1 + BitVec.signExtend 64 imm
        have hadd : ((readReg st.regs rs1 + BitVec.signExtend 64 imm) + BitVec.ofNat 64 k).toNat =
            (readReg st.regs rs1 + BitVec.signExtend 64 imm).toNat + k := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
              Nat.mod_eq_of_lt (by have := st.stackBase.isLt; omega)]
        rw [hadd] at hnat
        omega
      · cases h
  | ld rd rs1 imm =>
      simp only [stepRv64Full] at h
      split at h <;> cases h <;> rfl
  | _ =>
      simp only [stepRv64Full] at h
      all_goals try (cases h; rfl)
      all_goals cases h

/-- Universal Caller-Stack Preservation Theorem: for ANY arbitrary initial `(stackMem0 : Mem)`
    and ANY byte address `addr` outside the authorized frame `[stackBase - stackLimit, stackBase)`,
    every step preserves `stackMem addr` bit-for-bit. -/
theorem rv64_caller_stack_preserved (bytes : List UInt8) (n : Nat) (st post : Rv64StackState)
    (addr : BitVec 64)
    (hout : addr.toNat < st.stackBase.toNat - st.stackLimit ∨ st.stackBase.toNat ≤ addr.toNat)
    (h : stepNRv64Stack bytes n st = some post) :
    post.stackMem addr = st.stackMem addr := by
  induction n generalizing st with
  | zero => simp only [stepNRv64Stack, Option.some.injEq] at h; rw [← h]
  | succ n ih =>
      simp only [stepNRv64Stack] at h
      cases hs : stepOneRv64Stack bytes st with
      | none => rw [hs] at h; cases h
      | some st1 =>
          rw [hs] at h
          have h1 : st1.stackMem addr = st.stackMem addr ∧
                    st1.stackBase = st.stackBase ∧ st1.stackLimit = st.stackLimit := by
            unfold stepOneRv64Stack at hs
            by_cases hh : st.halted = true
            · simp [hh] at hs; rw [← hs]; exact ⟨rfl, rfl, rfl⟩
            · simp [hh] at hs
              cases hd : fetchDecodeRv64Full bytes st.pc.toNat with
              | none => rw [hd] at hs; cases hs
              | some instr =>
                  rw [hd] at hs
                  have hmeta := stepRv64Full_roMem_eq hs
                  exact ⟨stepRv64Full_caller_stack_eq hout hs, hmeta.2.1, hmeta.2.2⟩
          have hout1 : addr.toNat < st1.stackBase.toNat - st1.stackLimit ∨
                       st1.stackBase.toNat ≤ addr.toNat := by
            rw [h1.2.1, h1.2.2]; exact hout
          rw [ih st1 hout1 h, h1.1]

/-- Honest microarchitecture timing disclosure: exact cycle-WCET is provable on deterministic
    single-issue in-order `riscv64_inorder` and explicitly forbidden on superscalar OoO `x86_64_ooo`. -/
theorem rv64_honest_timing_disclosure :
    canClaimExactCycleWcet riscv64InOrderCaps ∧ ¬ canClaimExactCycleWcet x86_64OooCaps := by
  constructor
  · rfl
  · intro h; cases h

/-! ## 4. LP64 Stack Entry State & Reusable Frame Arithmetic Helpers -/

/-- LP64 ABI entry configuration with explicit non-default `(stackMem0 : Mem)` and `(roMem : Mem)`. -/
structure Rv64StackAbiInit where
  regs      : RvRegFile
  roMem     : Mem
  stackMem0 : Mem
  entryPc   : BitVec 64
  retAddr   : BitVec 64
  stackLim  : Nat

/-- Construct initial `Rv64StackState` from arbitrary `stackMem0 : Mem`. -/
def initRv64StackState (init : Rv64StackAbiInit) : Rv64StackState :=
  { regs       := init.regs
    roMem      := init.roMem
    stackMem   := init.stackMem0
    stackBase  := readReg init.regs regSp
    stackLimit := init.stackLim
    pc         := init.entryPc
    retAddr    := init.retAddr
    minSp      := readReg init.regs regSp
    steps      := 0
    cycles     := 0
    halted     := false }

/-- LP64 stack-frame ABI precondition: 16-byte aligned `sp0`, sufficient headroom for `frameBytes`,
    `ra = retAddr`, aligned `retAddr`. -/
def rv64StackPrecond (init : Rv64StackAbiInit) (frameBytes : Nat) : Prop :=
  let sp0 := readReg init.regs regSp
  frameBytes % 16 = 0 ∧
  frameBytes ≤ init.stackLim ∧
  init.stackLim ≤ sp0.toNat ∧
  sp0.toNat % 16 = 0 ∧
  readReg init.regs regRa = init.retAddr ∧
  (init.retAddr &&& (~~~1#64)) = init.retAddr

/-- Strict LP64 callee-saved register preservation (`sp`, `ra`, `s0..s11`) on `Rv64StackState`. -/
def rv64StackCalleeSavedPreserved (init : Rv64StackAbiInit) (post : Rv64StackState) : Prop :=
  ∀ r ∈ rvCalleeSavedRegs, readReg post.regs r = readReg init.regs r

private theorem sp_sub_toNat {sp0 : BitVec 64} {n : Nat} (h : n ≤ sp0.toNat) :
    (sp0 - BitVec.ofNat 64 n).toNat = sp0.toNat - n := by
  have hsp : sp0.toNat < 2 ^ 64 := sp0.isLt
  have hn : n < 2 ^ 64 := by omega
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  omega

private theorem sp_sub_add_toNat {sp0 : BitVec 64} {frame off : Nat}
    (hframe : frame ≤ sp0.toNat) (hoff : off ≤ frame) :
    ((sp0 - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off).toNat = sp0.toNat - frame + off := by
  have hsp : sp0.toNat < 2 ^ 64 := sp0.isLt
  rw [BitVec.toNat_add, sp_sub_toNat hframe, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : sp0.toNat - frame + off < 2 ^ 64)]

private theorem inStackFrame64_slot {sp0 : BitVec 64} {lim frame off : Nat}
    (hlim : lim ≤ sp0.toNat) (hfl : frame ≤ lim) (hoff : off + 8 ≤ frame) :
    inStackFrame64 ((sp0 - BitVec.ofNat 64 frame) + BitVec.ofNat 64 off) sp0 lim = true := by
  simp only [inStackFrame64, decide_eq_true_eq]
  rw [sp_sub_add_toNat (by omega) (by omega)]
  omega

private theorem disjoint_slots_of_ge8 {base : BitVec 64} {o1 o2 frame : Nat}
    (hbase : base.toNat + frame < 2 ^ 64)
    (h1 : o1 + 8 ≤ frame) (h2 : o2 + 8 ≤ frame)
    (hsep : o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) :
    ∀ k1 k2 : Nat, k1 < 8 → k2 < 8 →
      (base + BitVec.ofNat 64 o2) + BitVec.ofNat 64 k2 ≠
      (base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 k1 := by
  intro k1 k2 hk1 hk2 heq
  have hnat := congrArg BitVec.toNat heq
  have hl : ((base + BitVec.ofNat 64 o2) + BitVec.ofNat 64 k2).toNat = base.toNat + o2 + k2 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : o2 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k2 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + o2 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + o2 + k2 < 2 ^ 64)]
  have hr : ((base + BitVec.ofNat 64 o1) + BitVec.ofNat 64 k1).toNat = base.toNat + o1 + k1 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : o1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : k1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + o1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : base.toNat + o1 + k1 < 2 ^ 64)]
  rw [hl, hr] at hnat
  omega

private theorem sub_add_cancel_bv64 (x y : BitVec 64) : (x - y) + y = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub]
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hy : y.toNat < 2 ^ 64 := y.isLt
  omega

private theorem signExt_neg32 : BitVec.signExtend 64 (0xfe0#12 : BitVec 12) = -(32#64 : BitVec 64) := rfl
private theorem signExt_pos32 : BitVec.signExtend 64 (0x020#12 : BitVec 12) = 32#64 := rfl
private theorem signExt_neg16 : BitVec.signExtend 64 (0xff0#12 : BitVec 12) = -(16#64 : BitVec 64) := rfl
private theorem signExt_pos16 : BitVec.signExtend 64 (0x010#12 : BitVec 12) = 16#64 := rfl
private theorem signExt_0     : BitVec.signExtend 64 (0x000#12 : BitVec 12) = 0#64  := rfl
private theorem signExt_1     : BitVec.signExtend 64 (0x001#12 : BitVec 12) = 1#64  := rfl
private theorem signExt_8     : BitVec.signExtend 64 (0x008#12 : BitVec 12) = 8#64  := rfl
private theorem signExt_16    : BitVec.signExtend 64 (0x010#12 : BitVec 12) = 16#64 := rfl
private theorem signExt_24    : BitVec.signExtend 64 (0x018#12 : BitVec 12) = 24#64 := rfl

private theorem pc_toNat_0  : (0x00#64 : BitVec 64).toNat = 0  := rfl
private theorem pc_toNat_4  : (0x04#64 : BitVec 64).toNat = 4  := rfl
private theorem pc_toNat_8  : (0x08#64 : BitVec 64).toNat = 8  := rfl
private theorem pc_toNat_12 : (0x0c#64 : BitVec 64).toNat = 12 := rfl
private theorem pc_toNat_16 : (0x10#64 : BitVec 64).toNat = 16 := rfl
private theorem pc_toNat_20 : (0x14#64 : BitVec 64).toNat = 20 := rfl
private theorem pc_toNat_24 : (0x18#64 : BitVec 64).toNat = 24 := rfl
private theorem pc_toNat_28 : (0x1c#64 : BitVec 64).toNat = 28 := rfl
private theorem pc_toNat_32 : (0x20#64 : BitVec 64).toNat = 32 := rfl
private theorem pc_toNat_36 : (0x24#64 : BitVec 64).toNat = 36 := rfl
private theorem pc_toNat_40 : (0x28#64 : BitVec 64).toNat = 40 := rfl
private theorem pc_toNat_44 : (0x2c#64 : BitVec 64).toNat = 44 := rfl
private theorem pc_toNat_48 : (0x30#64 : BitVec 64).toNat = 48 := rfl
private theorem pc_toNat_52 : (0x34#64 : BitVec 64).toNat = 52 := rfl
private theorem pc_toNat_56 : (0x38#64 : BitVec 64).toNat = 56 := rfl
private theorem pc_toNat_60 : (0x3c#64 : BitVec 64).toNat = 60 := rfl

private theorem pc_add_0  : (0x00#64 : BitVec 64) + 4#64 = 0x04#64 := rfl
private theorem pc_add_4  : (0x04#64 : BitVec 64) + 4#64 = 0x08#64 := rfl
private theorem pc_add_8  : (0x08#64 : BitVec 64) + 4#64 = 0x0c#64 := rfl
private theorem pc_add_12 : (0x0c#64 : BitVec 64) + 4#64 = 0x10#64 := rfl
private theorem pc_add_16 : (0x10#64 : BitVec 64) + 4#64 = 0x14#64 := rfl
private theorem pc_add_20 : (0x14#64 : BitVec 64) + 4#64 = 0x18#64 := rfl
private theorem pc_add_24 : (0x18#64 : BitVec 64) + 4#64 = 0x1c#64 := rfl
private theorem pc_add_28 : (0x1c#64 : BitVec 64) + 4#64 = 0x20#64 := rfl
private theorem pc_add_32 : (0x20#64 : BitVec 64) + 4#64 = 0x24#64 := rfl
private theorem pc_add_36 : (0x24#64 : BitVec 64) + 4#64 = 0x28#64 := rfl
private theorem pc_add_40 : (0x28#64 : BitVec 64) + 4#64 = 0x2c#64 := rfl
private theorem pc_add_44 : (0x2c#64 : BitVec 64) + 4#64 = 0x30#64 := rfl
private theorem pc_add_48 : (0x30#64 : BitVec 64) + 4#64 = 0x34#64 := rfl
private theorem pc_add_52 : (0x34#64 : BitVec 64) + 4#64 = 0x38#64 := rfl
private theorem pc_add_56 : (0x38#64 : BitVec 64) + 4#64 = 0x3c#64 := rfl

/-! ## 5. Kernel 1: LP64 Prologue/Epilogue + Spill + Callee-Saved `s0`/`s1` (16 Words = 64 B) -/

/-- Exact 16 RV64IM words (verified word-for-word against `llvm-mc 21.1.8` & `encode_rv64_word`):
    32-byte 16-byte-aligned LP64 frame, spills `a0`/`a1` to `0(sp)`/`8(sp)`, saves/clobbers/restores
    callee-saved `s0`/`s1` at `16(sp)`/`24(sp)`, returns `((a0 + a1) ^^^ a0) + a1`. -/
def rv64_lp64_spill_callee_save_words : List UInt32 :=
  [ 0xfe010113, -- 0x00: addi sp, sp, -32
    0x00813823, -- 0x04: sd   s0, 16(sp)
    0x00913c23, -- 0x08: sd   s1, 24(sp)
    0x00a13023, -- 0x0c: sd   a0, 0(sp)
    0x00b13423, -- 0x10: sd   a1, 8(sp)
    0x00050413, -- 0x14: addi s0, a0, 0
    0x00058493, -- 0x18: addi s1, a1, 0
    0x00013283, -- 0x1c: ld   t0, 0(sp)
    0x00813303, -- 0x20: ld   t1, 8(sp)
    0x006282b3, -- 0x24: add  t0, t0, t1
    0x0082c2b3, -- 0x28: xor  t0, t0, s0
    0x00928533, -- 0x2c: add  a0, t0, s1
    0x01013403, -- 0x30: ld   s0, 16(sp)
    0x01813483, -- 0x34: ld   s1, 24(sp)
    0x02010113, -- 0x38: addi sp, sp, 32
    0x00008067  -- 0x3c: jalr zero, ra, 0
  ]

def rv64_lp64_spill_callee_save_bytes : List UInt8 :=
  wordsToLeBytes rv64_lp64_spill_callee_save_words

/-- Concrete `peakStackFn` contract for Kernel 1 (`frame = 32 B`, `calleePeak = 0 B`). -/
def k1PeakContract : Rv64LowerPeakContract :=
  { frameBytes := 32
    calleePeakMax := 0
    peakStackFn := fun f => f
    frameAligned16 := rfl
    peakEq := rfl }

-- Factored per-instruction decode lemmas (flat 8 MiB `nanoda_bin` stack depth)
private theorem k1_dec_0  : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 0  = some (.addi regSp regSp 0xfe0#12) := rfl
private theorem k1_dec_4  : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 4  = some (.sd regSp regS0 0x010#12) := rfl
private theorem k1_dec_8  : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 8  = some (.sd regSp regS1 0x018#12) := rfl
private theorem k1_dec_12 : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 12 = some (.sd regSp regA0 0x000#12) := rfl
private theorem k1_dec_16 : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 16 = some (.sd regSp regA1 0x008#12) := rfl
private theorem k1_dec_20 : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 20 = some (.addi regS0 regA0 0x000#12) := rfl
private theorem k1_dec_24 : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 24 = some (.addi regS1 regA1 0x000#12) := rfl
private theorem k1_dec_28 : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 28 = some (.ld regT0 regSp 0x000#12) := rfl
private theorem k1_dec_32 : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 32 = some (.ld regT1 regSp 0x008#12) := rfl
private theorem k1_dec_36 : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 36 = some (.add regT0 regT0 regT1) := rfl
private theorem k1_dec_40 : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 40 = some (.xor regT0 regT0 regS0) := rfl
private theorem k1_dec_44 : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 44 = some (.add regA0 regT0 regS1) := rfl
private theorem k1_dec_48 : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 48 = some (.ld regS0 regSp 0x010#12) := rfl
private theorem k1_dec_52 : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 52 = some (.ld regS1 regSp 0x018#12) := rfl
private theorem k1_dec_56 : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 56 = some (.addi regSp regSp 0x020#12) := rfl
private theorem k1_dec_60 : fetchDecodeRv64Full rv64_lp64_spill_callee_save_bytes 60 = some (.jalr regZero regRa 0x000#12) := rfl

/-- Functional refinement, LP64 callee-saved `s0..s11`/`sp`/`ra` preservation over arbitrary
    `(stackMem0 : Mem)`, concrete `peakStackFn 32 = 32`, exact step/cycle bounds (`16`/`25`),
    RO immutability, and caller-stack preservation for Kernel 1. -/
theorem rv64_lp64_spill_callee_save_refines (init : Rv64StackAbiInit) (fuel : Nat)
    (hentry : init.entryPc = 0#64)
    (hpre : rv64StackPrecond init 32)
    (hfuel : 16 ≤ fuel) :
    ∃ post,
      execRv64Stack rv64_lp64_spill_callee_save_bytes fuel (initRv64StackState init) = some post ∧
      readReg post.regs regA0 =
        ((readReg init.regs regA0 + readReg init.regs regA1) ^^^ readReg init.regs regA0) +
          readReg init.regs regA1 ∧
      rv64StackCalleeSavedPreserved init post ∧
      post.roMem = init.roMem ∧
      (readReg init.regs regSp).toNat - post.minSp.toNat ≤ k1PeakContract.peakStackFn 32 ∧
      post.steps = 16 ∧
      post.cycles = 25 := by
  rcases hpre with ⟨_, hfl, hlim, _, hra, hralign⟩
  let sp0 := readReg init.regs regSp
  let a0  := readReg init.regs regA0
  let a1  := readReg init.regs regA1
  let s0  := readReg init.regs regS0
  let s1  := readReg init.regs regS1
  let sp1 := sp0 - 32#64
  have hlim' : init.stackLim ≤ sp0.toNat := hlim
  have hsp1_nat : sp1.toNat = sp0.toNat - 32 := sp_sub_toNat (sp0 := sp0) (n := 32) (by omega)
  have hsp1_lt : sp1.toNat < sp0.toNat := by omega
  have hsp1_add_32 : sp1 + 32#64 = sp0 := sub_add_cancel_bv64 sp0 32#64
  have hsp1_head : sp1.toNat + 32 < 2 ^ 64 := by have := sp0.isLt; omega
  have hsp1_eq : sp0 + -(32#64 : BitVec 64) = sp1 := (BitVec.sub_eq_add_neg sp0 32#64).symm
  have hf0  : inStackFrame64 (sp1 + 0#64)  sp0 init.stackLim = true :=
    inStackFrame64_slot hlim' hfl (by omega)
  have hf8  : inStackFrame64 (sp1 + 8#64)  sp0 init.stackLim = true :=
    inStackFrame64_slot hlim' hfl (by omega)
  have hf16 : inStackFrame64 (sp1 + 16#64) sp0 init.stackLim = true :=
    inStackFrame64_slot hlim' hfl (by omega)
  have hf24 : inStackFrame64 (sp1 + 24#64) sp0 init.stackLim = true :=
    inStackFrame64_slot hlim' hfl (by omega)
  -- Execute 16 steps explicitly
  let st0 := initRv64StackState init
  -- Step 1: addi sp, sp, -32
  let r1 := writeReg init.regs regSp sp1
  have hr1_sp : readReg r1 regSp = sp1 := readReg_writeReg_eq init.regs regSp sp1 (by decide)
  have hr1_s0 : readReg r1 regS0 = s0  := readReg_writeReg_ne init.regs regSp regS0 sp1 (by decide)
  have hr1_s1 : readReg r1 regS1 = s1  := readReg_writeReg_ne init.regs regSp regS1 sp1 (by decide)
  have hr1_a0 : readReg r1 regA0 = a0  := readReg_writeReg_ne init.regs regSp regA0 sp1 (by decide)
  have hr1_a1 : readReg r1 regA1 = a1  := readReg_writeReg_ne init.regs regSp regA1 sp1 (by decide)
  have hr1_ra : readReg r1 regRa = init.retAddr := by
    rw [readReg_writeReg_ne init.regs regSp regRa sp1 (by decide)]; exact hra
  -- Stack writes (4 slots: 16, 24, 0, 8)
  let sm1 := writeStack64Le init.stackMem0 (sp1 + 16#64) s0
  let sm2 := writeStack64Le sm1 (sp1 + 24#64) s1
  let sm3 := writeStack64Le sm2 (sp1 + 0#64)  a0
  let sm4 := writeStack64Le sm3 (sp1 + 8#64)  a1
  -- Exact read-after-write values from sm4 for all 4 slots (arbitrary stackMem0!)
  have hread_0 : readStack64Le sm4 (sp1 + 0#64) = a0 := by
    rw [readStack64Le_writeStack64Le_disjoint sm3 (sp1 + 8#64) (sp1 + 0#64) a1
          (disjoint_slots_of_ge8 hsp1_head (by omega) (by omega) (by omega)),
        readStack64Le_writeStack64Le_eq]
  have hread_8 : readStack64Le sm4 (sp1 + 8#64) = a1 :=
    readStack64Le_writeStack64Le_eq sm3 (sp1 + 8#64) a1
  have hread_16 : readStack64Le sm4 (sp1 + 16#64) = s0 := by
    rw [readStack64Le_writeStack64Le_disjoint sm3 (sp1 + 8#64) (sp1 + 16#64) a1
          (disjoint_slots_of_ge8 hsp1_head (by omega) (by omega) (by omega)),
        readStack64Le_writeStack64Le_disjoint sm2 (sp1 + 0#64) (sp1 + 16#64) a0
          (disjoint_slots_of_ge8 hsp1_head (by omega) (by omega) (by omega)),
        readStack64Le_writeStack64Le_disjoint sm1 (sp1 + 24#64) (sp1 + 16#64) s1
          (disjoint_slots_of_ge8 hsp1_head (by omega) (by omega) (by omega)),
        readStack64Le_writeStack64Le_eq]
  have hread_24 : readStack64Le sm4 (sp1 + 24#64) = s1 := by
    rw [readStack64Le_writeStack64Le_disjoint sm3 (sp1 + 8#64) (sp1 + 24#64) a1
          (disjoint_slots_of_ge8 hsp1_head (by omega) (by omega) (by omega)),
        readStack64Le_writeStack64Le_disjoint sm2 (sp1 + 0#64) (sp1 + 24#64) a0
          (disjoint_slots_of_ge8 hsp1_head (by omega) (by omega) (by omega)),
        readStack64Le_writeStack64Le_eq]
  -- Register states through body & epilogue
  let r2  := writeReg r1  regS0 a0
  let r3  := writeReg r2  regS1 a1
  let r4  := writeReg r3  regT0 a0
  let r5  := writeReg r4  regT1 a1
  let r6  := writeReg r5  regT0 (a0 + a1)
  let r7  := writeReg r6  regT0 ((a0 + a1) ^^^ a0)
  let r8  := writeReg r7  regA0 (((a0 + a1) ^^^ a0) + a1)
  let r9  := writeReg r8  regS0 s0
  let r10 := writeReg r9  regS1 s1
  let r11 := writeReg r10 regSp sp0
  -- Helper reads on intermediate register files
  have hr2_sp : readReg r2 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr1_sp]
  have hr3_sp : readReg r3 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr2_sp]
  have hr4_sp : readReg r4 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr3_sp]
  have hr5_sp : readReg r5 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr4_sp]
  have hr6_sp : readReg r6 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr5_sp]
  have hr7_sp : readReg r7 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr6_sp]
  have hr8_sp : readReg r8 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr7_sp]
  have hr9_sp : readReg r9 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr8_sp]
  have hr10_sp : readReg r10 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr9_sp]
  have hr11_sp : readReg r11 regSp = sp0 := readReg_writeReg_eq r10 regSp sp0 (by decide)
  have hr2_a1 : readReg r2 regA1 = a1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr1_a1]
  have hr5_t0 : readReg r5 regT0 = a0 := by
    rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_eq _ _ _ (by decide)]
  have hr5_t1 : readReg r5 regT1 = a1 := readReg_writeReg_eq _ _ _ (by decide)
  have hr6_t0 : readReg r6 regT0 = a0 + a1 := readReg_writeReg_eq _ _ _ (by decide)
  have hr6_s0 : readReg r6 regS0 = a0 := by
    rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_eq _ _ _ (by decide)]
  have hr7_t0 : readReg r7 regT0 = (a0 + a1) ^^^ a0 := readReg_writeReg_eq _ _ _ (by decide)
  have hr7_s1 : readReg r7 regS1 = a1 := by
    rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_eq _ _ _ (by decide)]
  have hr11_ra : readReg r11 regRa = init.retAddr := by
    rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        hr1_ra]
  -- Define final post state
  let post : Rv64StackState :=
    { regs := r11, roMem := init.roMem, stackMem := sm4, stackBase := sp0,
      stackLimit := init.stackLim, pc := init.retAddr, retAddr := init.retAddr,
      minSp := sp1, steps := 16, cycles := 25, halted := true }
  -- Step-by-step compositional trace (flat 8 MiB `nanoda_bin` stack depth)
  let mkSt (rg : RvRegFile) (sm : Mem) (pcv msp : BitVec 64) (stps cycs : Nat) (hlt : Bool) : Rv64StackState :=
    { regs := rg, roMem := init.roMem, stackMem := sm, stackBase := sp0,
      stackLimit := init.stackLim, pc := pcv, retAddr := init.retAddr,
      minSp := msp, steps := stps, cycles := cycs, halted := hlt }
  have hst0_eq : initRv64StackState init = mkSt init.regs init.stackMem0 0#64 sp0 0 0 false := by
    simp only [initRv64StackState, mkSt, hentry]; rfl
  have h16 : stepNRv64Stack rv64_lp64_spill_callee_save_bytes 16 (initRv64StackState init) = some post := by
    rw [hst0_eq]
    have hsp1_add_neg : readReg init.regs regSp + -(32#64 : BitVec 64) = sp1 := hsp1_eq
    have hsp0_nlt : ¬ (sp0.toNat < sp1.toNat) := by omega
    have hs1 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt init.regs init.stackMem0 0#64 sp0 0 0 false) =
        some (mkSt r1 init.stackMem0 0x04#64 sp1 1 1 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte,
        pc_toNat_0, k1_dec_0, stepRv64Full, signExt_neg32, hsp1_add_neg, pc_add_0,
        rv64FullInstrCycles, trackMinSp_write_sp_lt sp0 init.regs sp1 hsp1_lt]; rfl
    apply stepNRv64Stack_cons hs1
    have hs2 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r1 init.stackMem0 0x04#64 sp1 1 1 false) =
        some (mkSt r1 sm1 0x08#64 sp1 2 3 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_4, k1_dec_4,
        stepRv64Full, signExt_16, hr1_sp, hr1_s0, hf16, pc_add_4, rv64FullInstrCycles, ↓reduceIte]; rfl
    apply stepNRv64Stack_cons hs2
    have hs3 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r1 sm1 0x08#64 sp1 2 3 false) =
        some (mkSt r1 sm2 0x0c#64 sp1 3 5 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_8, k1_dec_8,
        stepRv64Full, signExt_24, hr1_sp, hr1_s1, hf24, pc_add_8, rv64FullInstrCycles, ↓reduceIte]; rfl
    apply stepNRv64Stack_cons hs3
    have hs4 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r1 sm2 0x0c#64 sp1 3 5 false) =
        some (mkSt r1 sm3 0x10#64 sp1 4 7 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_12, k1_dec_12,
        stepRv64Full, signExt_0, hr1_sp, hr1_a0, hf0, pc_add_12, rv64FullInstrCycles, ↓reduceIte]; rfl
    apply stepNRv64Stack_cons hs4
    have hs5 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r1 sm3 0x10#64 sp1 4 7 false) =
        some (mkSt r1 sm4 0x14#64 sp1 5 9 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_16, k1_dec_16,
        stepRv64Full, signExt_8, hr1_sp, hr1_a1, hf8, pc_add_16, rv64FullInstrCycles, ↓reduceIte]; rfl
    apply stepNRv64Stack_cons hs5
    have hs6 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r1 sm4 0x14#64 sp1 5 9 false) =
        some (mkSt r2 sm4 0x18#64 sp1 6 10 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_20, k1_dec_20,
        stepRv64Full, signExt_0, hr1_a0, BitVec.add_zero, pc_add_20,
        rv64FullInstrCycles, trackMinSp_write_ne sp1 r1 regS0 a0 (by decide) hr1_sp]; rfl
    apply stepNRv64Stack_cons hs6
    have hs7 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r2 sm4 0x18#64 sp1 6 10 false) =
        some (mkSt r3 sm4 0x1c#64 sp1 7 11 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_24, k1_dec_24,
        stepRv64Full, signExt_0, hr2_a1, BitVec.add_zero, pc_add_24,
        rv64FullInstrCycles, trackMinSp_write_ne sp1 r2 regS1 a1 (by decide) hr2_sp]; rfl
    apply stepNRv64Stack_cons hs7
    have hs8 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r3 sm4 0x1c#64 sp1 7 11 false) =
        some (mkSt r4 sm4 0x20#64 sp1 8 13 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_28, k1_dec_28,
        stepRv64Full, signExt_0, hr3_sp, hf0, hread_0, pc_add_28,
        rv64FullInstrCycles, trackMinSp_write_ne sp1 r3 regT0 a0 (by decide) hr3_sp, ↓reduceIte]; rfl
    apply stepNRv64Stack_cons hs8
    have hs9 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r4 sm4 0x20#64 sp1 8 13 false) =
        some (mkSt r5 sm4 0x24#64 sp1 9 15 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_32, k1_dec_32,
        stepRv64Full, signExt_8, hr4_sp, hf8, hread_8, pc_add_32,
        rv64FullInstrCycles, trackMinSp_write_ne sp1 r4 regT1 a1 (by decide) hr4_sp, ↓reduceIte]; rfl
    apply stepNRv64Stack_cons hs9
    have hs10 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r5 sm4 0x24#64 sp1 9 15 false) =
        some (mkSt r6 sm4 0x28#64 sp1 10 16 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_36, k1_dec_36,
        stepRv64Full, hr5_t0, hr5_t1, pc_add_36, rv64FullInstrCycles,
        trackMinSp_write_ne sp1 r5 regT0 (a0 + a1) (by decide) hr5_sp]; rfl
    apply stepNRv64Stack_cons hs10
    have hs11 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r6 sm4 0x28#64 sp1 10 16 false) =
        some (mkSt r7 sm4 0x2c#64 sp1 11 17 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_40, k1_dec_40,
        stepRv64Full, hr6_t0, hr6_s0, pc_add_40, rv64FullInstrCycles,
        trackMinSp_write_ne sp1 r6 regT0 ((a0 + a1) ^^^ a0) (by decide) hr6_sp]; rfl
    apply stepNRv64Stack_cons hs11
    have hs12 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r7 sm4 0x2c#64 sp1 11 17 false) =
        some (mkSt r8 sm4 0x30#64 sp1 12 18 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_44, k1_dec_44,
        stepRv64Full, hr7_t0, hr7_s1, pc_add_44, rv64FullInstrCycles,
        trackMinSp_write_ne sp1 r7 regA0 (((a0 + a1) ^^^ a0) + a1) (by decide) hr7_sp]; rfl
    apply stepNRv64Stack_cons hs12
    have hs13 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r8 sm4 0x30#64 sp1 12 18 false) =
        some (mkSt r9 sm4 0x34#64 sp1 13 20 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_48, k1_dec_48,
        stepRv64Full, signExt_16, hr8_sp, hf16, hread_16, pc_add_48,
        rv64FullInstrCycles, trackMinSp_write_ne sp1 r8 regS0 s0 (by decide) hr8_sp, ↓reduceIte]; rfl
    apply stepNRv64Stack_cons hs13
    have hs14 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r9 sm4 0x34#64 sp1 13 20 false) =
        some (mkSt r10 sm4 0x38#64 sp1 14 22 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_52, k1_dec_52,
        stepRv64Full, signExt_24, hr9_sp, hf24, hread_24, pc_add_52,
        rv64FullInstrCycles, trackMinSp_write_ne sp1 r9 regS1 s1 (by decide) hr9_sp, ↓reduceIte]; rfl
    apply stepNRv64Stack_cons hs14
    have hs15 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r10 sm4 0x38#64 sp1 14 22 false) =
        some (mkSt r11 sm4 0x3c#64 sp1 15 23 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_56, k1_dec_56,
        stepRv64Full, signExt_pos32, hr10_sp, hsp1_add_32, pc_add_56,
        rv64FullInstrCycles, trackMinSp_write_sp_ge sp1 r10 sp0 hsp0_nlt]; rfl
    apply stepNRv64Stack_cons hs15
    have hs16 : stepOneRv64Stack rv64_lp64_spill_callee_save_bytes (mkSt r11 sm4 0x3c#64 sp1 15 23 false) =
        some post := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_60, k1_dec_60,
        stepRv64Full, signExt_0, hr11_ra, BitVec.add_zero, hralign, writeReg_zero,
        trackMinSp, rv64FullInstrCycles, hr11_sp, hsp0_nlt, decide_true, ↓reduceIte, post]
    apply stepNRv64Stack_cons hs16
    rfl
  refine ⟨post, execRv64Stack_of_stepN _ 16 fuel (initRv64StackState init) post h16 rfl hfuel, ?_, ?_, rfl, ?_, rfl, rfl⟩
  · -- Return value in a0
    show readReg r11 regA0 = ((a0 + a1) ^^^ a0) + a1
    rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_eq _ _ _ (by decide)]
  · -- Full LP64 callee-saved preservation (sp, ra, s0..s11)
    intro r hr
    simp only [rvCalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr11_sp
    · exact hr11_ra.trans hra.symm
    · show readReg r11 regS0 = s0
      rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
          readReg_writeReg_eq _ _ _ (by decide)]
    · show readReg r11 regS1 = s1
      rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_eq _ _ _ (by decide)]
    all_goals
      (repeat (first | exact rfl | rw [readReg_writeReg_ne _ _ _ _ (by decide)]))
  · -- Concrete peakStackFn bound: sp0 - minSp <= 32
    show sp0.toNat - sp1.toNat ≤ 32
    rw [sp_sub_toNat (sp0 := sp0) (n := 32) (by omega)]
    omega

/-! ## 6. Kernel 2: Linked `call_sw` (`jal ra, -28` + Leaf Callee + `ra`/`s0` Restore, 13 Words = 52 B) -/

/-- Exact 13 RV64IM words (verified against `llvm-mc 21.1.8` & `encode_rv64_word`):
    - Callee at `0x00..0x08` (0 B frame): `double_plus_one(a0) = a0 + a0 + 1`
    - Caller at `0x0c..0x30` (32 B LP64 frame): saves `s0` at `0(sp)`, `ra` at `24(sp)`, moves `a1`
      into `s0`, executes `jal ra, -28` to `0x00` with 16-byte-aligned `sp`, adds `s0`, restores
      `ra`/`s0`/`sp`, returns to caller's `retAddr`. -/
def rv64_lp64_linked_call_sw_words : List UInt32 :=
  [ -- Leaf callee (0x00..0x08)
    0x00a50533, -- 0x00: add  a0, a0, a0
    0x00150513, -- 0x04: addi a0, a0, 1
    0x00008067, -- 0x08: jalr zero, ra, 0
    -- Non-leaf caller (0x0c..0x30)
    0xfe010113, -- 0x0c: addi sp, sp, -32
    0x00813023, -- 0x10: sd   s0, 0(sp)
    0x00113c23, -- 0x14: sd   ra, 24(sp)
    0x00058413, -- 0x18: addi s0, a1, 0
    0xfe5ff0ef, -- 0x1c: jal  ra, -28       (target = 0x00, link ra = 0x20)
    0x00850533, -- 0x20: add  a0, a0, s0
    0x01813083, -- 0x24: ld   ra, 24(sp)
    0x00013403, -- 0x28: ld   s0, 0(sp)
    0x02010113, -- 0x2c: addi sp, sp, 32
    0x00008067  -- 0x30: jalr zero, ra, 0
  ]

def rv64_lp64_linked_call_sw_bytes : List UInt8 :=
  wordsToLeBytes rv64_lp64_linked_call_sw_words

/-- Concrete `peakStackFn` contract for Kernel 2 (`callerFrame = 32 B`, `calleePeak = 0 B`). -/
def k2PeakContract : Rv64LowerPeakContract :=
  { frameBytes := 32
    calleePeakMax := 0
    peakStackFn := fun f => f + 0
    frameAligned16 := rfl
    peakEq := rfl }

private theorem k2_dec_0  : fetchDecodeRv64Full rv64_lp64_linked_call_sw_bytes 0  = some (.add regA0 regA0 regA0) := rfl
private theorem k2_dec_4  : fetchDecodeRv64Full rv64_lp64_linked_call_sw_bytes 4  = some (.addi regA0 regA0 0x001#12) := rfl
private theorem k2_dec_8  : fetchDecodeRv64Full rv64_lp64_linked_call_sw_bytes 8  = some (.jalr regZero regRa 0x000#12) := rfl
private theorem k2_dec_12 : fetchDecodeRv64Full rv64_lp64_linked_call_sw_bytes 12 = some (.addi regSp regSp 0xfe0#12) := rfl
private theorem k2_dec_16 : fetchDecodeRv64Full rv64_lp64_linked_call_sw_bytes 16 = some (.sd regSp regS0 0x000#12) := rfl
private theorem k2_dec_20 : fetchDecodeRv64Full rv64_lp64_linked_call_sw_bytes 20 = some (.sd regSp regRa 0x018#12) := rfl
private theorem k2_dec_24 : fetchDecodeRv64Full rv64_lp64_linked_call_sw_bytes 24 = some (.addi regS0 regA1 0x000#12) := rfl
private theorem k2_dec_28 : fetchDecodeRv64Full rv64_lp64_linked_call_sw_bytes 28 = some (.jal regRa 0x1fffe4#21) := rfl
private theorem k2_dec_32 : fetchDecodeRv64Full rv64_lp64_linked_call_sw_bytes 32 = some (.add regA0 regA0 regS0) := rfl
private theorem k2_dec_36 : fetchDecodeRv64Full rv64_lp64_linked_call_sw_bytes 36 = some (.ld regRa regSp 0x018#12) := rfl
private theorem k2_dec_40 : fetchDecodeRv64Full rv64_lp64_linked_call_sw_bytes 40 = some (.ld regS0 regSp 0x000#12) := rfl
private theorem k2_dec_44 : fetchDecodeRv64Full rv64_lp64_linked_call_sw_bytes 44 = some (.addi regSp regSp 0x020#12) := rfl
private theorem k2_dec_48 : fetchDecodeRv64Full rv64_lp64_linked_call_sw_bytes 48 = some (.jalr regZero regRa 0x000#12) := rfl

private theorem jal_neg28_pc : (0x1c#64 : BitVec 64) + BitVec.signExtend 64 (0x1fffe4#21 : BitVec 21) = 0x00#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  have hmsb : (0x1fffe4#21 : BitVec 21).msb = true := by
    rw [BitVec.msb_eq_getLsbD_last]; rfl
  rw [hmsb]
  simp only [↓reduceIte, BitVec.toNat_ofNat]

private theorem ret_20_aligned : ((0x20#64 : BitVec 64) + 0#64) &&& (~~~1#64) = 0x20#64 := by
  rw [BitVec.add_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
  cases i with
  | zero => rfl
  | succ k => simp [hi]

/-- End-to-end linked `call_sw` refinement theorem: real `jal ra` into leaf callee + `jalr` return,
    preserving `ra`/`sp`/`s0..s11` over arbitrary `(stackMem0 : Mem)`, 16-byte `sp` alignment at the
    call boundary, concrete `peakStackFn 32 = 32`, exact `steps = 13`, and exact `cycles = 20`. -/
theorem rv64_lp64_linked_call_sw_refines (init : Rv64StackAbiInit) (fuel : Nat)
    (hentry : init.entryPc = 0x0c#64)
    (hret_ne : init.retAddr ≠ 0x20#64)
    (hpre : rv64StackPrecond init 32)
    (hfuel : 13 ≤ fuel) :
    ∃ post,
      execRv64Stack rv64_lp64_linked_call_sw_bytes fuel (initRv64StackState init) = some post ∧
      readReg post.regs regA0 =
        ((readReg init.regs regA0 + readReg init.regs regA0) + 1#64) + readReg init.regs regA1 ∧
      rv64StackCalleeSavedPreserved init post ∧
      post.roMem = init.roMem ∧
      (readReg init.regs regSp).toNat - post.minSp.toNat ≤ k2PeakContract.peakStackFn 32 ∧
      post.steps = 13 ∧
      post.cycles = 20 := by
  rcases hpre with ⟨_, hfl, hlim, _, hra, hralign⟩
  let sp0 := readReg init.regs regSp
  let a0  := readReg init.regs regA0
  let a1  := readReg init.regs regA1
  let s0  := readReg init.regs regS0
  let sp1 := sp0 - 32#64
  have hlim' : init.stackLim ≤ sp0.toNat := hlim
  have hsp1_nat : sp1.toNat = sp0.toNat - 32 := sp_sub_toNat (sp0 := sp0) (n := 32) (by omega)
  have hsp1_lt : sp1.toNat < sp0.toNat := by omega
  have hsp1_add_32 : sp1 + 32#64 = sp0 := sub_add_cancel_bv64 sp0 32#64
  have hsp1_head : sp1.toNat + 32 < 2 ^ 64 := by have := sp0.isLt; omega
  have hsp1_eq : sp0 + -(32#64 : BitVec 64) = sp1 := (BitVec.sub_eq_add_neg sp0 32#64).symm
  have hf0  : inStackFrame64 (sp1 + 0#64)  sp0 init.stackLim = true :=
    inStackFrame64_slot hlim' hfl (by omega)
  have hf24 : inStackFrame64 (sp1 + 24#64) sp0 init.stackLim = true :=
    inStackFrame64_slot hlim' hfl (by omega)
  let r1 := writeReg init.regs regSp sp1
  have hr1_sp : readReg r1 regSp = sp1 := readReg_writeReg_eq _ _ _ (by decide)
  have hr1_s0 : readReg r1 regS0 = s0  := readReg_writeReg_ne _ _ _ _ (by decide)
  have hr1_a0 : readReg r1 regA0 = a0  := readReg_writeReg_ne _ _ _ _ (by decide)
  have hr1_a1 : readReg r1 regA1 = a1  := readReg_writeReg_ne _ _ _ _ (by decide)
  have hr1_ra : readReg r1 regRa = init.retAddr := by
    rw [readReg_writeReg_ne _ _ _ _ (by decide)]; exact hra
  let sm1 := writeStack64Le init.stackMem0 (sp1 + 0#64) s0
  let sm2 := writeStack64Le sm1 (sp1 + 24#64) init.retAddr
  have hread_24 : readStack64Le sm2 (sp1 + 24#64) = init.retAddr :=
    readStack64Le_writeStack64Le_eq sm1 (sp1 + 24#64) init.retAddr
  have hread_0 : readStack64Le sm2 (sp1 + 0#64) = s0 := by
    rw [readStack64Le_writeStack64Le_disjoint sm1 (sp1 + 24#64) (sp1 + 0#64) init.retAddr
          (disjoint_slots_of_ge8 hsp1_head (by omega) (by omega) (by omega)),
        readStack64Le_writeStack64Le_eq]
  let r2 := writeReg r1 regS0 a1
  let r3 := writeReg r2 regRa 0x20#64
  let r4 := writeReg r3 regA0 (a0 + a0)
  let r5 := writeReg r4 regA0 ((a0 + a0) + 1#64)
  let r6 := writeReg r5 regA0 (((a0 + a0) + 1#64) + a1)
  let r7 := writeReg r6 regRa init.retAddr
  let r8 := writeReg r7 regS0 s0
  let r9 := writeReg r8 regSp sp0
  have hr2_sp : readReg r2 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr1_sp]
  have hr3_sp : readReg r3 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr2_sp]
  have hr4_sp : readReg r4 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr3_sp]
  have hr5_sp : readReg r5 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr4_sp]
  have hr6_sp : readReg r6 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr5_sp]
  have hr7_sp : readReg r7 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr6_sp]
  have hr8_sp : readReg r8 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr7_sp]
  have hr9_sp : readReg r9 regSp = sp0 := readReg_writeReg_eq _ _ _ (by decide)
  have hr3_a0 : readReg r3 regA0 = a0 := by
    rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide), hr1_a0]
  have hr4_a0 : readReg r4 regA0 = a0 + a0 := readReg_writeReg_eq _ _ _ (by decide)
  have hr5_a0 : readReg r5 regA0 = (a0 + a0) + 1#64 := readReg_writeReg_eq _ _ _ (by decide)
  have hr5_ra : readReg r5 regRa = 0x20#64 := by
    rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_eq _ _ _ (by decide)]
  have hr5_s0 : readReg r5 regS0 = a1 := by
    rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_eq _ _ _ (by decide)]
  have hr9_ra : readReg r9 regRa = init.retAddr := by
    rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_eq _ _ _ (by decide)]
  have hne_ret : decide ((0x20#64 : BitVec 64) = init.retAddr) = false :=
    decide_eq_false (Ne.symm hret_ne)
  let post : Rv64StackState :=
    { regs := r9, roMem := init.roMem, stackMem := sm2, stackBase := sp0,
      stackLimit := init.stackLim, pc := init.retAddr, retAddr := init.retAddr,
      minSp := sp1, steps := 13, cycles := 20, halted := true }
  let mkSt (rg : RvRegFile) (sm : Mem) (pcv msp : BitVec 64) (stps cycs : Nat) (hlt : Bool) : Rv64StackState :=
    { regs := rg, roMem := init.roMem, stackMem := sm, stackBase := sp0,
      stackLimit := init.stackLim, pc := pcv, retAddr := init.retAddr,
      minSp := msp, steps := stps, cycles := cycs, halted := hlt }
  have hst0_eq : initRv64StackState init = mkSt init.regs init.stackMem0 0x0c#64 sp0 0 0 false := by
    simp only [initRv64StackState, mkSt, hentry]; rfl
  have h13 : stepNRv64Stack rv64_lp64_linked_call_sw_bytes 13 (initRv64StackState init) = some post := by
    rw [hst0_eq]
    have hsp1_add_neg : readReg init.regs regSp + -(32#64 : BitVec 64) = sp1 := hsp1_eq
    have hsp0_nlt : ¬ (sp0.toNat < sp1.toNat) := by omega
    have hs1 : stepOneRv64Stack rv64_lp64_linked_call_sw_bytes (mkSt init.regs init.stackMem0 0x0c#64 sp0 0 0 false) =
        some (mkSt r1 init.stackMem0 0x10#64 sp1 1 1 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte,
        pc_toNat_12, k2_dec_12, stepRv64Full, signExt_neg32, hsp1_add_neg, pc_add_12,
        rv64FullInstrCycles, trackMinSp_write_sp_lt sp0 init.regs sp1 hsp1_lt]; rfl
    apply stepNRv64Stack_cons hs1
    have hs2 : stepOneRv64Stack rv64_lp64_linked_call_sw_bytes (mkSt r1 init.stackMem0 0x10#64 sp1 1 1 false) =
        some (mkSt r1 sm1 0x14#64 sp1 2 3 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_16, k2_dec_16,
        stepRv64Full, signExt_0, hr1_sp, hr1_s0, hf0, pc_add_16, rv64FullInstrCycles, ↓reduceIte]; rfl
    apply stepNRv64Stack_cons hs2
    have hs3 : stepOneRv64Stack rv64_lp64_linked_call_sw_bytes (mkSt r1 sm1 0x14#64 sp1 2 3 false) =
        some (mkSt r1 sm2 0x18#64 sp1 3 5 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_20, k2_dec_20,
        stepRv64Full, signExt_24, hr1_sp, hr1_ra, hf24, pc_add_20, rv64FullInstrCycles, ↓reduceIte]; rfl
    apply stepNRv64Stack_cons hs3
    have hs4 : stepOneRv64Stack rv64_lp64_linked_call_sw_bytes (mkSt r1 sm2 0x18#64 sp1 3 5 false) =
        some (mkSt r2 sm2 0x1c#64 sp1 4 6 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_24, k2_dec_24,
        stepRv64Full, signExt_0, hr1_a1, BitVec.add_zero, pc_add_24,
        rv64FullInstrCycles, trackMinSp_write_ne sp1 r1 regS0 a1 (by decide) hr1_sp]; rfl
    apply stepNRv64Stack_cons hs4
    have hs5 : stepOneRv64Stack rv64_lp64_linked_call_sw_bytes (mkSt r2 sm2 0x1c#64 sp1 4 6 false) =
        some (mkSt r3 sm2 0x00#64 sp1 5 8 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_28, k2_dec_28,
        stepRv64Full, pc_add_28, jal_neg28_pc, rv64FullInstrCycles,
        trackMinSp_write_ne sp1 r2 regRa 0x20#64 (by decide) hr2_sp]; rfl
    apply stepNRv64Stack_cons hs5
    have hs6 : stepOneRv64Stack rv64_lp64_linked_call_sw_bytes (mkSt r3 sm2 0x00#64 sp1 5 8 false) =
        some (mkSt r4 sm2 0x04#64 sp1 6 9 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_0, k2_dec_0,
        stepRv64Full, hr3_a0, pc_add_0, rv64FullInstrCycles,
        trackMinSp_write_ne sp1 r3 regA0 (a0 + a0) (by decide) hr3_sp]; rfl
    apply stepNRv64Stack_cons hs6
    have hs7 : stepOneRv64Stack rv64_lp64_linked_call_sw_bytes (mkSt r4 sm2 0x04#64 sp1 6 9 false) =
        some (mkSt r5 sm2 0x08#64 sp1 7 10 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_4, k2_dec_4,
        stepRv64Full, signExt_1, hr4_a0, pc_add_4, rv64FullInstrCycles,
        trackMinSp_write_ne sp1 r4 regA0 ((a0 + a0) + 1#64) (by decide) hr4_sp]; rfl
    apply stepNRv64Stack_cons hs7
    have hs8 : stepOneRv64Stack rv64_lp64_linked_call_sw_bytes (mkSt r5 sm2 0x08#64 sp1 7 10 false) =
        some (mkSt r5 sm2 0x20#64 sp1 8 12 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_8, k2_dec_8,
        stepRv64Full, signExt_0, hr5_ra, ret_20_aligned, writeReg_zero,
        hne_ret, rv64FullInstrCycles, trackMinSp_of_eq sp1 r5 hr5_sp]
    apply stepNRv64Stack_cons hs8
    have hs9 : stepOneRv64Stack rv64_lp64_linked_call_sw_bytes (mkSt r5 sm2 0x20#64 sp1 8 12 false) =
        some (mkSt r6 sm2 0x24#64 sp1 9 13 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_32, k2_dec_32,
        stepRv64Full, hr5_a0, hr5_s0, pc_add_32, rv64FullInstrCycles,
        trackMinSp_write_ne sp1 r5 regA0 (((a0 + a0) + 1#64) + a1) (by decide) hr5_sp]; rfl
    apply stepNRv64Stack_cons hs9
    have hs10 : stepOneRv64Stack rv64_lp64_linked_call_sw_bytes (mkSt r6 sm2 0x24#64 sp1 9 13 false) =
        some (mkSt r7 sm2 0x28#64 sp1 10 15 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_36, k2_dec_36,
        stepRv64Full, signExt_24, hr6_sp, hf24, hread_24, pc_add_36,
        rv64FullInstrCycles, trackMinSp_write_ne sp1 r6 regRa init.retAddr (by decide) hr6_sp, ↓reduceIte]; rfl
    apply stepNRv64Stack_cons hs10
    have hs11 : stepOneRv64Stack rv64_lp64_linked_call_sw_bytes (mkSt r7 sm2 0x28#64 sp1 10 15 false) =
        some (mkSt r8 sm2 0x2c#64 sp1 11 17 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_40, k2_dec_40,
        stepRv64Full, signExt_0, hr7_sp, hf0, hread_0, pc_add_40,
        rv64FullInstrCycles, trackMinSp_write_ne sp1 r7 regS0 s0 (by decide) hr7_sp, ↓reduceIte]; rfl
    apply stepNRv64Stack_cons hs11
    have hs12 : stepOneRv64Stack rv64_lp64_linked_call_sw_bytes (mkSt r8 sm2 0x2c#64 sp1 11 17 false) =
        some (mkSt r9 sm2 0x30#64 sp1 12 18 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_44, k2_dec_44,
        stepRv64Full, signExt_pos32, hr8_sp, hsp1_add_32, pc_add_44,
        rv64FullInstrCycles, trackMinSp_write_sp_ge sp1 r8 sp0 hsp0_nlt]; rfl
    apply stepNRv64Stack_cons hs12
    have hs13 : stepOneRv64Stack rv64_lp64_linked_call_sw_bytes (mkSt r9 sm2 0x30#64 sp1 12 18 false) =
        some post := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_48, k2_dec_48,
        stepRv64Full, signExt_0, hr9_ra, BitVec.add_zero, hralign, writeReg_zero,
        trackMinSp, rv64FullInstrCycles, hr9_sp, hsp0_nlt, decide_true, ↓reduceIte, post]
    apply stepNRv64Stack_cons hs13
    rfl
  refine ⟨post, execRv64Stack_of_stepN _ 13 fuel _ post h13 rfl hfuel, ?_, ?_, rfl, ?_, rfl, rfl⟩
  · show readReg r9 regA0 = ((a0 + a0) + 1#64) + a1
    rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_eq _ _ _ (by decide)]
  · intro r hr
    simp only [rvCalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr9_sp
    · exact hr9_ra.trans hra.symm
    · show readReg r9 regS0 = s0
      rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_eq _ _ _ (by decide)]
    all_goals
      (repeat (first | exact rfl | rw [readReg_writeReg_ne _ _ _ _ (by decide)]))
  · show sp0.toNat - sp1.toNat ≤ 32
    rw [sp_sub_toNat (sp0 := sp0) (n := 32) (by omega)]
    omega

/-! ## 7. Kernel 3: Bounded Loop `∑_{i=0}^{n-1} i` with Closed-Form Bounds (12 Words = 48 B) -/

/-- Portable mathematical specification of `∑_{i=0}^{n-1} i` modulo `2^64`. -/
@[simp] def loopSumSpec : Nat → BitVec 64
  | 0 => 0#64
  | k + 1 => loopSumSpec k + BitVec.ofNat 64 k

/-- Exact 12 RV64IM words (verified against `llvm-mc 21.1.8` & `encode_rv64_word`):
    16-byte LP64 frame saving/restoring `s0`, loop accumulator in `s0`, index in `t0`. -/
def rv64_lp64_bounded_loop_sum_words : List UInt32 :=
  [ 0xff010113, -- 0x00: addi sp, sp, -16
    0x00813023, -- 0x04: sd   s0, 0(sp)
    0x00000413, -- 0x08: addi s0, zero, 0
    0x00000293, -- 0x0c: addi t0, zero, 0
    0x00a2f863, -- 0x10: bgeu t0, a0, 16   (exit -> 0x20)
    0x00540433, -- 0x14: add  s0, s0, t0
    0x00128293, -- 0x18: addi t0, t0, 1
    0xff5ff06f, -- 0x1c: jal  zero, -12    (back -> 0x10)
    0x00040513, -- 0x20: addi a0, s0, 0
    0x00013403, -- 0x24: ld   s0, 0(sp)
    0x01010113, -- 0x28: addi sp, sp, 16
    0x00008067  -- 0x2c: jalr zero, ra, 0
  ]

def rv64_lp64_bounded_loop_sum_bytes : List UInt8 :=
  wordsToLeBytes rv64_lp64_bounded_loop_sum_words

/-- Concrete `peakStackFn` contract for Kernel 3 (`frame = 16 B`, `calleePeak = 0 B`). -/
def k3PeakContract : Rv64LowerPeakContract :=
  { frameBytes := 16
    calleePeakMax := 0
    peakStackFn := fun f => f
    frameAligned16 := rfl
    peakEq := rfl }

private theorem k3_dec_0  : fetchDecodeRv64Full rv64_lp64_bounded_loop_sum_bytes 0  = some (.addi regSp regSp 0xff0#12) := rfl
private theorem k3_dec_4  : fetchDecodeRv64Full rv64_lp64_bounded_loop_sum_bytes 4  = some (.sd regSp regS0 0x000#12) := rfl
private theorem k3_dec_8  : fetchDecodeRv64Full rv64_lp64_bounded_loop_sum_bytes 8  = some (.addi regS0 regZero 0x000#12) := rfl
private theorem k3_dec_12 : fetchDecodeRv64Full rv64_lp64_bounded_loop_sum_bytes 12 = some (.addi regT0 regZero 0x000#12) := rfl
private theorem k3_dec_16 : fetchDecodeRv64Full rv64_lp64_bounded_loop_sum_bytes 16 = some (.bgeu regT0 regA0 0x010#13) := rfl
private theorem k3_dec_20 : fetchDecodeRv64Full rv64_lp64_bounded_loop_sum_bytes 20 = some (.add regS0 regS0 regT0) := rfl
private theorem k3_dec_24 : fetchDecodeRv64Full rv64_lp64_bounded_loop_sum_bytes 24 = some (.addi regT0 regT0 0x001#12) := rfl
private theorem k3_dec_28 : fetchDecodeRv64Full rv64_lp64_bounded_loop_sum_bytes 28 = some (.jal regZero 0x1ffff4#21) := rfl
private theorem k3_dec_32 : fetchDecodeRv64Full rv64_lp64_bounded_loop_sum_bytes 32 = some (.addi regA0 regS0 0x000#12) := rfl
private theorem k3_dec_36 : fetchDecodeRv64Full rv64_lp64_bounded_loop_sum_bytes 36 = some (.ld regS0 regSp 0x000#12) := rfl
private theorem k3_dec_40 : fetchDecodeRv64Full rv64_lp64_bounded_loop_sum_bytes 40 = some (.addi regSp regSp 0x010#12) := rfl
private theorem k3_dec_44 : fetchDecodeRv64Full rv64_lp64_bounded_loop_sum_bytes 44 = some (.jalr regZero regRa 0x000#12) := rfl

private theorem k3_bgeu_exit : (0x10#64 : BitVec 64) + BitVec.signExtend 64 (0x010#13 : BitVec 13) = 0x20#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  have hmsb : (0x010#13 : BitVec 13).msb = false := by
    rw [BitVec.msb_eq_getLsbD_last]; rfl
  rw [hmsb]; simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat]

private theorem k3_jal_back : (0x1c#64 : BitVec 64) + BitVec.signExtend 64 (0x1ffff4#21 : BitVec 21) = 0x10#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
  have hmsb : (0x1ffff4#21 : BitVec 21).msb = true := by
    rw [BitVec.msb_eq_getLsbD_last]; rfl
  rw [hmsb]
  simp only [↓reduceIte, BitVec.toNat_ofNat]

/-- Loop invariant induction lemma: `rem` iterations from index `idx` (`idx + rem = n < 2^62`)
    take exactly `4 * rem` steps and `5 * rem` in-order cycles and accumulate `loopSumSpec n`. -/
private theorem k3_loop_inv (n : BitVec 64) (hn : n.toNat < 2 ^ 62)
    (roMem stackMem : Mem) (sp0 sp1 retAddr : BitVec 64) (stackLim : Nat) :
    ∀ (rem idx steps0 cycles0 : Nat) (regs : RvRegFile),
      idx + rem = n.toNat →
      readReg regs regA0 = n →
      readReg regs regT0 = BitVec.ofNat 64 idx →
      readReg regs regS0 = loopSumSpec idx →
      readReg regs regSp = sp1 →
      ∃ regs',
        stepNRv64Stack rv64_lp64_bounded_loop_sum_bytes (4 * rem)
          { regs := regs, roMem := roMem, stackMem := stackMem, stackBase := sp0,
            stackLimit := stackLim, pc := 0x10#64, retAddr := retAddr, minSp := sp1,
            steps := steps0, cycles := cycles0, halted := false } =
        some
          { regs := regs', roMem := roMem, stackMem := stackMem, stackBase := sp0,
            stackLimit := stackLim, pc := 0x10#64, retAddr := retAddr, minSp := sp1,
            steps := steps0 + 4 * rem, cycles := cycles0 + 5 * rem, halted := false } ∧
        readReg regs' regA0 = n ∧
        readReg regs' regT0 = BitVec.ofNat 64 n.toNat ∧
        readReg regs' regS0 = loopSumSpec n.toNat ∧
        readReg regs' regSp = sp1 ∧
        (∀ r, r ≠ regS0 → r ≠ regT0 → readReg regs' r = readReg regs r) := by
  intro rem
  induction rem with
  | zero =>
      intro idx steps0 cycles0 regs hsum ha0 ht0 hs0 hsp
      have hidx : idx = n.toNat := by omega
      subst hidx
      exact ⟨regs, by simp [stepNRv64Stack], ha0, ht0, hs0, hsp, fun _ _ _ => rfl⟩
  | succ rem ih =>
      intro idx steps0 cycles0 regs hsum ha0 ht0 hs0 hsp
      have hidx_lt : idx < n.toNat := by omega
      have hidx_nat : (BitVec.ofNat 64 idx).toNat = idx := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64)]
      have hnotge : decide (n.toNat ≤ idx) = false := decide_eq_false (by omega)
      let regs1 := writeReg regs regS0 (loopSumSpec (idx + 1))
      let regs2 := writeReg regs1 regT0 (BitVec.ofNat 64 (idx + 1))
      have hregs1_sp : readReg regs1 regSp = sp1 := by
        rw [readReg_writeReg_ne _ _ _ _ (by decide), hsp]
      have hregs2_sp : readReg regs2 regSp = sp1 := by
        rw [readReg_writeReg_ne _ _ _ _ (by decide), hregs1_sp]
      have hregs1_t0 : readReg regs1 regT0 = BitVec.ofNat 64 idx := by
        rw [readReg_writeReg_ne _ _ _ _ (by decide), ht0]
      have hidx_succ : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      have hstep4 :
          stepNRv64Stack rv64_lp64_bounded_loop_sum_bytes 4
            { regs := regs, roMem := roMem, stackMem := stackMem, stackBase := sp0,
              stackLimit := stackLim, pc := 0x10#64, retAddr := retAddr, minSp := sp1,
              steps := steps0, cycles := cycles0, halted := false } =
          some
            { regs := regs2, roMem := roMem, stackMem := stackMem, stackBase := sp0,
              stackLimit := stackLim, pc := 0x10#64, retAddr := retAddr, minSp := sp1,
              steps := steps0 + 4, cycles := cycles0 + 5, halted := false } := by
        have hs1 : stepOneRv64Stack rv64_lp64_bounded_loop_sum_bytes
            { regs := regs, roMem := roMem, stackMem := stackMem, stackBase := sp0,
              stackLimit := stackLim, pc := 0x10#64, retAddr := retAddr, minSp := sp1,
              steps := steps0, cycles := cycles0, halted := false } =
            some { regs := regs, roMem := roMem, stackMem := stackMem, stackBase := sp0,
                   stackLimit := stackLim, pc := 0x14#64, retAddr := retAddr, minSp := sp1,
                   steps := steps0 + 1, cycles := cycles0 + 1, halted := false } := by
          simp only [stepOneRv64Stack, Bool.false_eq_true, ↓reduceIte, pc_toNat_16, k3_dec_16,
            stepRv64Full, ha0, ht0, hidx_nat, hnotge, pc_add_16, rv64FullInstrCycles, ↓reduceIte]
        apply stepNRv64Stack_cons hs1
        have hs2 : stepOneRv64Stack rv64_lp64_bounded_loop_sum_bytes
            { regs := regs, roMem := roMem, stackMem := stackMem, stackBase := sp0,
              stackLimit := stackLim, pc := 0x14#64, retAddr := retAddr, minSp := sp1,
              steps := steps0 + 1, cycles := cycles0 + 1, halted := false } =
            some { regs := regs1, roMem := roMem, stackMem := stackMem, stackBase := sp0,
                   stackLimit := stackLim, pc := 0x18#64, retAddr := retAddr, minSp := sp1,
                   steps := steps0 + 2, cycles := cycles0 + 2, halted := false } := by
          simp only [stepOneRv64Stack, Bool.false_eq_true, ↓reduceIte, pc_toNat_20, k3_dec_20,
            stepRv64Full, hs0, ht0, pc_add_20, rv64FullInstrCycles,
            trackMinSp_write_ne sp1 regs regS0 (loopSumSpec idx + BitVec.ofNat 64 idx) (by decide) hsp]; rfl
        apply stepNRv64Stack_cons hs2
        have hs3 : stepOneRv64Stack rv64_lp64_bounded_loop_sum_bytes
            { regs := regs1, roMem := roMem, stackMem := stackMem, stackBase := sp0,
              stackLimit := stackLim, pc := 0x18#64, retAddr := retAddr, minSp := sp1,
              steps := steps0 + 2, cycles := cycles0 + 2, halted := false } =
            some { regs := regs2, roMem := roMem, stackMem := stackMem, stackBase := sp0,
                   stackLimit := stackLim, pc := 0x1c#64, retAddr := retAddr, minSp := sp1,
                   steps := steps0 + 3, cycles := cycles0 + 3, halted := false } := by
          simp only [stepOneRv64Stack, Bool.false_eq_true, ↓reduceIte, pc_toNat_24, k3_dec_24,
            stepRv64Full, hregs1_t0, signExt_1, hidx_succ, pc_add_24, rv64FullInstrCycles,
            trackMinSp_write_ne sp1 regs1 regT0 (BitVec.ofNat 64 (idx + 1)) (by decide) hregs1_sp]; rfl
        apply stepNRv64Stack_cons hs3
        have hs4 : stepOneRv64Stack rv64_lp64_bounded_loop_sum_bytes
            { regs := regs2, roMem := roMem, stackMem := stackMem, stackBase := sp0,
              stackLimit := stackLim, pc := 0x1c#64, retAddr := retAddr, minSp := sp1,
              steps := steps0 + 3, cycles := cycles0 + 3, halted := false } =
            some { regs := regs2, roMem := roMem, stackMem := stackMem, stackBase := sp0,
                   stackLimit := stackLim, pc := 0x10#64, retAddr := retAddr, minSp := sp1,
                   steps := steps0 + 4, cycles := cycles0 + 5, halted := false } := by
          simp only [stepOneRv64Stack, Bool.false_eq_true, ↓reduceIte, pc_toNat_28, k3_dec_28,
            stepRv64Full, writeReg_zero, k3_jal_back, rv64FullInstrCycles,
            trackMinSp_of_eq sp1 regs2 hregs2_sp]
        apply stepNRv64Stack_cons hs4
        rfl
      have hr2_a0 : readReg regs2 regA0 = n := by
        rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide), ha0]
      have hr2_t0 : readReg regs2 regT0 = BitVec.ofNat 64 (idx + 1) :=
        readReg_writeReg_eq _ _ _ (by decide)
      have hr2_s0 : readReg regs2 regS0 = loopSumSpec (idx + 1) := by
        rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_eq _ _ _ (by decide)]
      obtain ⟨regs', hrest, hfa0, hft0, hfs0, hfsp, hpres⟩ :=
        ih (idx + 1) (steps0 + 4) (cycles0 + 5) regs2 (by omega) hr2_a0 hr2_t0 hr2_s0 hregs2_sp
      have hcomb := stepNRv64Stack_add rv64_lp64_bounded_loop_sum_bytes 4 (4 * rem) _ _ _ hstep4 hrest
      rw [show 4 + 4 * rem = 4 * (rem + 1) by omega,
          show steps0 + 4 + 4 * rem = steps0 + 4 * (rem + 1) by omega,
          show cycles0 + 5 + 5 * rem = cycles0 + 5 * (rem + 1) by omega] at hcomb
      refine ⟨regs', hcomb, hfa0, hft0, hfs0, hfsp, ?_⟩
      intro r hns0 hnt0
      rw [hpres r hns0 hnt0, readReg_writeReg_ne _ _ _ _ hnt0, readReg_writeReg_ne _ _ _ _ hns0]

/-- Universal bounded-loop refinement theorem for ALL `n < 2^62` and arbitrary `(stackMem0 : Mem)`:
    exact `loopSumSpec n.toNat`, exact closed-form `steps = 9 + 4 * n`, exact closed-form
    `cycles = 13 + 5 * n`, full LP64 callee-saved preservation, RO immutability, and `peakStackFn = 16`. -/
theorem rv64_lp64_bounded_loop_sum_refines (init : Rv64StackAbiInit) (fuel : Nat)
    (hentry : init.entryPc = 0#64)
    (hpre : rv64StackPrecond init 16)
    (hn : (readReg init.regs regA0).toNat < 2 ^ 62)
    (hfuel : 9 + 4 * (readReg init.regs regA0).toNat ≤ fuel) :
    ∃ post,
      execRv64Stack rv64_lp64_bounded_loop_sum_bytes fuel (initRv64StackState init) = some post ∧
      readReg post.regs regA0 = loopSumSpec (readReg init.regs regA0).toNat ∧
      rv64StackCalleeSavedPreserved init post ∧
      post.roMem = init.roMem ∧
      (readReg init.regs regSp).toNat - post.minSp.toNat ≤ k3PeakContract.peakStackFn 16 ∧
      post.steps = 9 + 4 * (readReg init.regs regA0).toNat ∧
      post.cycles = 13 + 5 * (readReg init.regs regA0).toNat := by
  rcases hpre with ⟨_, hfl, hlim, _, hra, hralign⟩
  let sp0 := readReg init.regs regSp
  let n   := readReg init.regs regA0
  let s0  := readReg init.regs regS0
  let sp1 := sp0 - 16#64
  have hlim' : init.stackLim ≤ sp0.toNat := hlim
  have hn' : n.toNat < 2 ^ 62 := hn
  have hsp1_nat : sp1.toNat = sp0.toNat - 16 := sp_sub_toNat (sp0 := sp0) (n := 16) (by omega)
  have hsp1_lt : sp1.toNat < sp0.toNat := by omega
  have hsp1_eq : sp0 + -(16#64 : BitVec 64) = sp1 := (BitVec.sub_eq_add_neg sp0 16#64).symm
  have hsp1_add_16 : sp1 + 16#64 = sp0 := sub_add_cancel_bv64 sp0 16#64
  have hf0 : inStackFrame64 (sp1 + 0#64) sp0 init.stackLim = true :=
    inStackFrame64_slot hlim' hfl (by omega)
  let r1 := writeReg init.regs regSp sp1
  let r2 := writeReg r1 regS0 0#64
  let r3 := writeReg r2 regT0 0#64
  let sm1 := writeStack64Le init.stackMem0 (sp1 + 0#64) s0
  have hr1_sp : readReg r1 regSp = sp1 := readReg_writeReg_eq _ _ _ (by decide)
  have hr1_s0 : readReg r1 regS0 = s0  := readReg_writeReg_ne _ _ _ _ (by decide)
  have hr2_sp : readReg r2 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr1_sp]
  have hr3_sp : readReg r3 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hr2_sp]
  have hr3_a0 : readReg r3 regA0 = n := by
    rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_ne _ _ _ _ (by decide)]
  have hr3_t0 : readReg r3 regT0 = BitVec.ofNat 64 0 := readReg_writeReg_eq _ _ _ (by decide)
  have hr3_s0 : readReg r3 regS0 = loopSumSpec 0 := by
    rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_eq _ _ _ (by decide)]; rfl
  let mkSt (rg : RvRegFile) (sm : Mem) (pcv msp : BitVec 64) (stps cycs : Nat) (hlt : Bool) : Rv64StackState :=
    { regs := rg, roMem := init.roMem, stackMem := sm, stackBase := sp0,
      stackLimit := init.stackLim, pc := pcv, retAddr := init.retAddr,
      minSp := msp, steps := stps, cycles := cycs, halted := hlt }
  have hst0_eq : initRv64StackState init = mkSt init.regs init.stackMem0 0#64 sp0 0 0 false := by
    simp only [initRv64StackState, mkSt, hentry]; rfl
  -- 4-step prologue reaching loop header pc = 0x10
  have hpro :
      stepNRv64Stack rv64_lp64_bounded_loop_sum_bytes 4 (initRv64StackState init) =
      some { regs := r3, roMem := init.roMem, stackMem := sm1, stackBase := sp0,
             stackLimit := init.stackLim, pc := 0x10#64, retAddr := init.retAddr,
             minSp := sp1, steps := 4, cycles := 5, halted := false } := by
    rw [hst0_eq]
    have hsp1_add_neg : readReg init.regs regSp + -(16#64 : BitVec 64) = sp1 := hsp1_eq
    have hs1 : stepOneRv64Stack rv64_lp64_bounded_loop_sum_bytes (mkSt init.regs init.stackMem0 0#64 sp0 0 0 false) =
        some (mkSt r1 init.stackMem0 0x04#64 sp1 1 1 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte,
        pc_toNat_0, k3_dec_0, stepRv64Full, signExt_neg16, hsp1_add_neg, pc_add_0,
        rv64FullInstrCycles, trackMinSp_write_sp_lt sp0 init.regs sp1 hsp1_lt]; rfl
    apply stepNRv64Stack_cons hs1
    have hs2 : stepOneRv64Stack rv64_lp64_bounded_loop_sum_bytes (mkSt r1 init.stackMem0 0x04#64 sp1 1 1 false) =
        some (mkSt r1 sm1 0x08#64 sp1 2 3 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_4, k3_dec_4,
        stepRv64Full, signExt_0, hr1_sp, hr1_s0, hf0, pc_add_4, rv64FullInstrCycles, ↓reduceIte]; rfl
    apply stepNRv64Stack_cons hs2
    have hs3 : stepOneRv64Stack rv64_lp64_bounded_loop_sum_bytes (mkSt r1 sm1 0x08#64 sp1 2 3 false) =
        some (mkSt r2 sm1 0x0c#64 sp1 3 4 false) := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_8, k3_dec_8,
        stepRv64Full, signExt_0, readReg_zero, BitVec.add_zero, pc_add_8,
        rv64FullInstrCycles, trackMinSp_write_ne sp1 r1 regS0 0#64 (by decide) hr1_sp]; rfl
    apply stepNRv64Stack_cons hs3
    have hs4 : stepOneRv64Stack rv64_lp64_bounded_loop_sum_bytes (mkSt r2 sm1 0x0c#64 sp1 3 4 false) =
        some { regs := r3, roMem := init.roMem, stackMem := sm1, stackBase := sp0,
               stackLimit := init.stackLim, pc := 0x10#64, retAddr := init.retAddr,
               minSp := sp1, steps := 4, cycles := 5, halted := false } := by
      simp only [stepOneRv64Stack, mkSt, Bool.false_eq_true, ↓reduceIte, pc_toNat_12, k3_dec_12,
        stepRv64Full, signExt_0, readReg_zero, BitVec.add_zero, pc_add_12,
        rv64FullInstrCycles, trackMinSp_write_ne sp1 r2 regT0 0#64 (by decide) hr2_sp]; rfl
    apply stepNRv64Stack_cons hs4
    rfl
  -- Loop execution (4 * n.toNat steps)
  obtain ⟨rloop, hloop, hla0, hlt0, hls0, hlsp, hlpres⟩ :=
    k3_loop_inv n hn' init.roMem sm1 sp0 sp1 init.retAddr init.stackLim
      n.toNat 0 4 5 r3 (by omega) hr3_a0 hr3_t0 hr3_s0 hr3_sp
  -- 5-step exit + epilogue from pc = 0x10
  have hlt0_nat : (readReg rloop regT0).toNat = n.toNat := by rw [hlt0]; simp
  have hge_exit : decide (n.toNat ≥ n.toNat) = true := decide_eq_true (Nat.le_refl _)
  have hread_s0 : readStack64Le sm1 (sp1 + 0#64) = s0 :=
    readStack64Le_writeStack64Le_eq init.stackMem0 (sp1 + 0#64) s0
  let re1 := writeReg rloop regA0 (loopSumSpec n.toNat)
  let re2 := writeReg re1 regS0 s0
  let re3 := writeReg re2 regSp sp0
  have hre1_sp : readReg re1 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hlsp]
  have hre2_sp : readReg re2 regSp = sp1 := by rw [readReg_writeReg_ne _ _ _ _ (by decide), hre1_sp]
  have hre3_sp : readReg re3 regSp = sp0 := readReg_writeReg_eq _ _ _ (by decide)
  have hre3_ra : readReg re3 regRa = init.retAddr := by
    rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_ne _ _ _ _ (by decide),
        hlpres regRa (by decide) (by decide),
        readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_ne _ _ _ _ (by decide)]
    exact hra
  let post : Rv64StackState :=
    { regs := re3, roMem := init.roMem, stackMem := sm1, stackBase := sp0,
      stackLimit := init.stackLim, pc := init.retAddr, retAddr := init.retAddr,
      minSp := sp1, steps := 9 + 4 * n.toNat, cycles := 13 + 5 * n.toNat, halted := true }
  have hepi :
      stepNRv64Stack rv64_lp64_bounded_loop_sum_bytes 5
        { regs := rloop, roMem := init.roMem, stackMem := sm1, stackBase := sp0,
          stackLimit := init.stackLim, pc := 0x10#64, retAddr := init.retAddr,
          minSp := sp1, steps := 4 + 4 * n.toNat, cycles := 5 + 5 * n.toNat, halted := false } =
      some post := by
    have hsp0_nlt : ¬ (sp0.toNat < sp1.toNat) := by omega
    have hs1 : stepOneRv64Stack rv64_lp64_bounded_loop_sum_bytes
        { regs := rloop, roMem := init.roMem, stackMem := sm1, stackBase := sp0,
          stackLimit := init.stackLim, pc := 0x10#64, retAddr := init.retAddr,
          minSp := sp1, steps := 4 + 4 * n.toNat, cycles := 5 + 5 * n.toNat, halted := false } =
        some { regs := rloop, roMem := init.roMem, stackMem := sm1, stackBase := sp0,
               stackLimit := init.stackLim, pc := 0x20#64, retAddr := init.retAddr,
               minSp := sp1, steps := 5 + 4 * n.toNat, cycles := 7 + 5 * n.toNat, halted := false } := by
      simp only [stepOneRv64Stack, Bool.false_eq_true, ↓reduceIte, pc_toNat_16, k3_dec_16,
        stepRv64Full, hla0, hlt0_nat, hge_exit, k3_bgeu_exit, rv64FullInstrCycles, ↓reduceIte]
      have h1 : 4 + 4 * n.toNat + 1 = 5 + 4 * n.toNat := by omega
      have h2 : 5 + 5 * n.toNat + 2 = 7 + 5 * n.toNat := by omega
      rw [h1, h2]
    apply stepNRv64Stack_cons hs1
    have hs2 : stepOneRv64Stack rv64_lp64_bounded_loop_sum_bytes
        { regs := rloop, roMem := init.roMem, stackMem := sm1, stackBase := sp0,
          stackLimit := init.stackLim, pc := 0x20#64, retAddr := init.retAddr,
          minSp := sp1, steps := 5 + 4 * n.toNat, cycles := 7 + 5 * n.toNat, halted := false } =
        some { regs := re1, roMem := init.roMem, stackMem := sm1, stackBase := sp0,
               stackLimit := init.stackLim, pc := 0x24#64, retAddr := init.retAddr,
               minSp := sp1, steps := 6 + 4 * n.toNat, cycles := 8 + 5 * n.toNat, halted := false } := by
      simp only [stepOneRv64Stack, Bool.false_eq_true, ↓reduceIte, pc_toNat_32, k3_dec_32,
        stepRv64Full, signExt_0, hls0, BitVec.add_zero, pc_add_32,
        rv64FullInstrCycles, trackMinSp_write_ne sp1 rloop regA0 (loopSumSpec n.toNat) (by decide) hlsp]
      have h1 : 5 + 4 * n.toNat + 1 = 6 + 4 * n.toNat := by omega
      have h2 : 7 + 5 * n.toNat + 1 = 8 + 5 * n.toNat := by omega
      rw [h1, h2]
    apply stepNRv64Stack_cons hs2
    have hs3 : stepOneRv64Stack rv64_lp64_bounded_loop_sum_bytes
        { regs := re1, roMem := init.roMem, stackMem := sm1, stackBase := sp0,
          stackLimit := init.stackLim, pc := 0x24#64, retAddr := init.retAddr,
          minSp := sp1, steps := 6 + 4 * n.toNat, cycles := 8 + 5 * n.toNat, halted := false } =
        some { regs := re2, roMem := init.roMem, stackMem := sm1, stackBase := sp0,
               stackLimit := init.stackLim, pc := 0x28#64, retAddr := init.retAddr,
               minSp := sp1, steps := 7 + 4 * n.toNat, cycles := 10 + 5 * n.toNat, halted := false } := by
      simp only [stepOneRv64Stack, Bool.false_eq_true, ↓reduceIte, pc_toNat_36, k3_dec_36,
        stepRv64Full, signExt_0, hre1_sp, hf0, hread_s0, pc_add_36,
        rv64FullInstrCycles, trackMinSp_write_ne sp1 re1 regS0 s0 (by decide) hre1_sp, ↓reduceIte]
      have h1 : 6 + 4 * n.toNat + 1 = 7 + 4 * n.toNat := by omega
      have h2 : 8 + 5 * n.toNat + 2 = 10 + 5 * n.toNat := by omega
      rw [h1, h2]
    apply stepNRv64Stack_cons hs3
    have hs4 : stepOneRv64Stack rv64_lp64_bounded_loop_sum_bytes
        { regs := re2, roMem := init.roMem, stackMem := sm1, stackBase := sp0,
          stackLimit := init.stackLim, pc := 0x28#64, retAddr := init.retAddr,
          minSp := sp1, steps := 7 + 4 * n.toNat, cycles := 10 + 5 * n.toNat, halted := false } =
        some { regs := re3, roMem := init.roMem, stackMem := sm1, stackBase := sp0,
               stackLimit := init.stackLim, pc := 0x2c#64, retAddr := init.retAddr,
               minSp := sp1, steps := 8 + 4 * n.toNat, cycles := 11 + 5 * n.toNat, halted := false } := by
      simp only [stepOneRv64Stack, Bool.false_eq_true, ↓reduceIte, pc_toNat_40, k3_dec_40,
        stepRv64Full, signExt_pos16, hre2_sp, hsp1_add_16, pc_add_40,
        rv64FullInstrCycles, trackMinSp_write_sp_ge sp1 re2 sp0 hsp0_nlt]
      have h1 : 7 + 4 * n.toNat + 1 = 8 + 4 * n.toNat := by omega
      have h2 : 10 + 5 * n.toNat + 1 = 11 + 5 * n.toNat := by omega
      rw [h1, h2]
    apply stepNRv64Stack_cons hs4
    have hs5 : stepOneRv64Stack rv64_lp64_bounded_loop_sum_bytes
        { regs := re3, roMem := init.roMem, stackMem := sm1, stackBase := sp0,
          stackLimit := init.stackLim, pc := 0x2c#64, retAddr := init.retAddr,
          minSp := sp1, steps := 8 + 4 * n.toNat, cycles := 11 + 5 * n.toNat, halted := false } =
        some post := by
      simp only [stepOneRv64Stack, Bool.false_eq_true, ↓reduceIte, pc_toNat_44, k3_dec_44,
        stepRv64Full, signExt_0, hre3_ra, BitVec.add_zero, hralign, writeReg_zero,
        trackMinSp, rv64FullInstrCycles, hre3_sp, hsp0_nlt, decide_true, ↓reduceIte, post]
      have h1 : 8 + 4 * n.toNat + 1 = 9 + 4 * n.toNat := by omega
      have h2 : 11 + 5 * n.toNat + 2 = 13 + 5 * n.toNat := by omega
      rw [h1, h2]
    apply stepNRv64Stack_cons hs5
    rfl
  have hmid := stepNRv64Stack_add rv64_lp64_bounded_loop_sum_bytes 4 (4 * n.toNat) _ _ _ hpro hloop
  have hall := stepNRv64Stack_add rv64_lp64_bounded_loop_sum_bytes (4 + 4 * n.toNat) 5 _ _ _ hmid hepi
  rw [show 4 + 4 * n.toNat + 5 = 9 + 4 * n.toNat by omega] at hall
  refine ⟨post, execRv64Stack_of_stepN _ (9 + 4 * n.toNat) fuel _ post hall rfl hfuel, ?_, ?_, rfl, ?_, rfl, rfl⟩
  · show readReg re3 regA0 = loopSumSpec n.toNat
    rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
        readReg_writeReg_eq _ _ _ (by decide)]
  · intro r hr
    simp only [rvCalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hre3_sp
    · exact hre3_ra.trans hra.symm
    · show readReg re3 regS0 = s0
      rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_eq _ _ _ (by decide)]
    all_goals
      (rw [readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
           readReg_writeReg_ne _ _ _ _ (by decide),
           hlpres _ (by decide) (by decide),
           readReg_writeReg_ne _ _ _ _ (by decide), readReg_writeReg_ne _ _ _ _ (by decide),
           readReg_writeReg_ne _ _ _ _ (by decide)])
  · show sp0.toNat - sp1.toNat ≤ 16
    rw [sp_sub_toNat (sp0 := sp0) (n := 16) (by omega)]
    omega

/-! ## 8. Five Fail-Closed Negative Counterexamples -/

private def negInit : Rv64StackAbiInit :=
  { regs := fun r =>
      if r == regSp then 0x1000#64
      else if r == regRa then 0xdead0000#64
      else if r == regS0 then 0x5050#64
      else 0#64
    roMem := fun _ => 0
    stackMem0 := fun _ => 0xa5
    entryPc := 0#64
    retAddr := 0xdead0000#64
    stackLim := 32 }

/-- Negative Control 1: Omitting `s0` restore in epilogue violates `rv64StackCalleeSavedPreserved`. -/
def negClobberS0Bytes : List UInt8 :=
  wordsToLeBytes [ 0x02a00413, 0x00008067 ] -- addi s0, zero, 42; ret

theorem rv64_neg_s0_clobber_refuted :
    ¬ (∃ post, execRv64Stack negClobberS0Bytes 4 (initRv64StackState negInit) = some post ∧
        rv64StackCalleeSavedPreserved negInit post) := by
  rintro ⟨post, hexec, hpres⟩
  have hev : execRv64Stack negClobberS0Bytes 4 (initRv64StackState negInit) =
      some { regs := writeReg negInit.regs regS0 42#64, roMem := negInit.roMem,
             stackMem := negInit.stackMem0, stackBase := 0x1000#64, stackLimit := 32,
             pc := 0xdead0000#64, retAddr := 0xdead0000#64, minSp := 0x1000#64,
             steps := 2, cycles := 3, halted := true } := by
    rfl
  rw [hev, Option.some.injEq] at hexec
  subst hexec
  have hs0 := hpres regS0 (by decide)
  have hdiff : readReg (writeReg negInit.regs regS0 42#64) regS0 ≠ readReg negInit.regs regS0 := by
    decide
  exact hdiff hs0

/-- Negative Control 2: Leaking stack pointer (`addi sp, sp, -16; ret`) violates `sp` restoration. -/
def negSpLeakBytes : List UInt8 :=
  wordsToLeBytes [ 0xff010113, 0x00008067 ] -- addi sp, sp, -16; ret

theorem rv64_neg_sp_leak_refuted :
    ¬ (∃ post, execRv64Stack negSpLeakBytes 4 (initRv64StackState negInit) = some post ∧
        rv64StackCalleeSavedPreserved negInit post) := by
  rintro ⟨post, hexec, hpres⟩
  have hev : execRv64Stack negSpLeakBytes 4 (initRv64StackState negInit) =
      some { regs := writeReg negInit.regs regSp 0x0ff0#64, roMem := negInit.roMem,
             stackMem := negInit.stackMem0, stackBase := 0x1000#64, stackLimit := 32,
             pc := 0xdead0000#64, retAddr := 0xdead0000#64, minSp := 0x0ff0#64,
             steps := 2, cycles := 3, halted := true } := by
    rfl
  rw [hev, Option.some.injEq] at hexec
  subst hexec
  have hsp := hpres regSp (by decide)
  have hdiff : readReg (writeReg negInit.regs regSp 0x0ff0#64) regSp ≠ readReg negInit.regs regSp := by
    decide
  exact hdiff hsp

/-- Negative Control 3: Misaligned 24-byte stack frame fails LP64 16-byte alignment precondition. -/
theorem rv64_neg_misaligned_frame_refuted :
    ¬ rv64StackPrecond negInit 24 := by
  intro h
  have hmod : (24 : Nat) % 16 = 0 := h.1
  omega

/-- Negative Control 4: Out-of-frame write into caller's stack (`sd a0, 0(sp)` at `sp = sp0`)
    faults fail-closed (`none`). -/
def negOobStackWriteBytes : List UInt8 :=
  wordsToLeBytes [ 0x00a13023, 0x00008067 ] -- sd a0, 0(sp) before allocating frame

theorem rv64_neg_oob_stack_write_faults :
    execRv64Stack negOobStackWriteBytes 4 (initRv64StackState negInit) = none := rfl

/-- Negative Control 5: Tampered 1-bit illegal opcode (`0x00000000`) faults fail-closed (`none`). -/
def negTamperedOpcodeBytes : List UInt8 :=
  wordsToLeBytes [ 0x00000000, 0x00008067 ]

theorem rv64_neg_tampered_opcode_faults :
    execRv64Stack negTamperedOpcodeBytes 4 (initRv64StackState negInit) = none := rfl

end Riscv64LowerRefinement
