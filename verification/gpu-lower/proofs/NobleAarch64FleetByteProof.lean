import Aarch64PureSem
import Aarch64NativeRefine

/-!
# Pure Lean 4.35 AArch64 Machine-Byte Refinement Proofs for Fleet Security TCB Kernels
(`NobleAarch64FleetByteProof`)

Standalone pure Lean 4.35 formalization (`0 sorry`, `0 admit`, `0 native_decide`, `0 bv_decide`;
`#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`) proving exact
AArch64 (`ARMv8-A` / `AAPCS64`) machine-byte decoding and semantic refinement directly over the
verbatim 32-bit little-endian instruction words emitted by `noble-lower`'s AArch64 backend
(`lower_nssa_to_aarch64`) for **4 canonical Fleet Security TCB kernels**:

1. **`rfc8439_ct_verify_exec`** (`kernels/crypto/rfc8439_ct_verify.nssa`, 48 words = 192 B,
   `static_stack = 32 B`):
   - Exact RFC 8439 128-bit Poly1305 tag equality verification over arbitrary 128-bit tags and
     arbitrary initial memory `(stackMem0 : Mem)` with explicit `A64MemPolicy`.
   - Proves exact return `0#64` (match, `out[0..16)` preserved) vs `-33` (`0xffffffffffffffdf#64`,
     `out[0..16)` zeroed fail-closed), read-only `tags[0..32)` immutability, `steps ≤ 48`,
     `sp` restoration, and full AAPCS64 callee-saved preservation.
2. **`lms_ct_root_eq_exec`** (`kernels/crypto/lms_ct_root_eq.nssa`, 98 words = 392 B,
   `static_stack = 128 B`):
   - Exact NIST SP 800-208 / RFC 8554 256-bit LMS Merkle root verification gate over arbitrary
     4×u64 candidate & expected roots and arbitrary `(stackMem0 : Mem)`.
   - Proves exact return `0#64` (match, `out[0..8)` preserved) vs `-33` (mismatch, `out[0..8)`
     zeroed fail-closed), read-only `roots[0..64)` immutability, `steps ≤ 98`, `sp` restoration,
     and AAPCS64 callee-saved preservation.
3. **`mlkem1024_ct_select_exec`** (`kernels/crypto/mlkem1024_ct_select.nssa`, 133 words = 532 B,
   `static_stack = 176 B`):
   - Exact NIST FIPS 203 ML-KEM-1024 Fujisaki-Okamoto branchless constant-time implicit-rejection
     32-byte shared-secret selector over arbitrary `(real0..real3, rej0..rej3, ct_eq)` and
     arbitrary `(stackMem0 : Mem)`.
   - Proves exact return `1#64` (`ct_eq = 0`, selects `K'`) vs `0#64` (`ct_eq ≠ 0`, selects
     `K_bar`), **constant-time exact step count `post.steps = 133`** independent of `ct_eq`,
     read-only `keys[0..64)` immutability, `sp` restoration, and AAPCS64 callee-saved preservation.
4. **`rising_tide_promotion_gate`** (`kernels/fleet/rising_tide_promotion_gate.nssa`,
   74 words = 296 B, `static_stack = 64 B`):
   - Exact 7-Law Rising Tide Provenance Promotion Gate over all 6 arbitrary 64-bit register
     arguments and arbitrary `(stackMem0 : Mem)` (zero caller buffer touches).
   - Proves all 7 fail-closed laws (`-6`, `-4`, `-2`, `0` override, `-3`, `-5`, `0` / `-1`),
     `steps ≤ 74`, `sp` restoration, and AAPCS64 callee-saved preservation.
5. **Fail-Closed Negative Controls (1-Bit Instruction Flip Refutations):**
   - Concrete 1-bit flips on emitted words of every kernel are rejected by `decodeA64Ext = none`,
     and mutating a single bit of the emitted word stream causes `allWordsDecodeExt = false`.

Triple-kernel verified: Lean 4.35 + `nanoda_bin` (strict 8 MiB stack) +
`con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

namespace NobleAarch64FleetByteProof

open Aarch64PureSem
open Aarch64NativeRefine

/-! ============================================================================
    SECTION 1: Modular Symbolic-Execution, Memory-Frame & BitVec Combinators
    ============================================================================ -/

private abbrev r5 (n : Nat) (h : n < 32 := by decide) : A64Reg5 := ⟨n, h⟩

/-- Callee-saved register and stack pointer preservation for `A64NRState`. -/
def a64CalleeSavedPreservedNR (init : A64NRInit) (post : A64NRState) : Prop :=
  (∀ s ∈ a64CalleeSavedRegs, post.regs s = init.regs s) ∧ post.sp = init.sp

/-- Non-wrapping byte interval `[base, base + len)` in 64-bit address space. -/
def NonWrapping (base : BitVec 64) (len : Nat) : Prop :=
  base.toNat + len ≤ 2 ^ 64

/-- Pairwise disjointness of two byte intervals `[b1, b1 + l1)` and `[b2, b2 + l2)`. -/
def DisjointRanges (b1 : BitVec 64) (l1 : Nat) (b2 : BitVec 64) (l2 : Nat) : Prop :=
  b1.toNat + l1 ≤ b2.toNat ∨ b2.toNat + l2 ≤ b1.toNat

/-- Check that every 32-bit machine word in `words` decodes cleanly under `decodeA64Ext`. -/
def allWordsDecodeExt (words : List UInt32) : Bool :=
  !words.isEmpty && words.all (fun w => (decodeA64Ext w).isSome)

/-- Execute exactly `n` steps of `stepOneA64ExtLogged` without requiring halting at `n = 0`. -/
def execSteps (pol : A64MemPolicy) (callees : List A64LinkedCalleeSpec)
    (calleeHavoc : A64CalleeHavoc) (bytes : List UInt8) :
    Nat → A64NRState → Option A64NRState
  | 0, st => some st
  | k + 1, st =>
      match stepOneA64ExtLogged pol callees calleeHavoc bytes st with
      | some st' => execSteps pol callees calleeHavoc bytes k st'
      | none => none

private theorem execSteps_add {pol callees havoc bytes}
    {k1 k2 : Nat} {st0 st1 st2 : A64NRState}
    (h1 : execSteps pol callees havoc bytes k1 st0 = some st1)
    (h2 : execSteps pol callees havoc bytes k2 st1 = some st2) :
    execSteps pol callees havoc bytes (k1 + k2) st0 = some st2 := by
  induction k1 generalizing st0 with
  | zero =>
      simp only [execSteps, Option.some.injEq] at h1
      subst h1
      simpa using h2
  | succ k ih =>
      simp only [Nat.succ_add, execSteps] at h1 ⊢
      cases hs : stepOneA64ExtLogged pol callees havoc bytes st0 with
      | none => simp [hs] at h1
      | some st' =>
          simp only [hs] at h1
          exact ih h1

private theorem execSteps_one {pol callees havoc bytes} {st0 st1 : A64NRState}
    (h : stepOneA64ExtLogged pol callees havoc bytes st0 = some st1) :
    execSteps pol callees havoc bytes 1 st0 = some st1 := by
  simp [execSteps, h]

private theorem execSteps_cons {pol callees havoc bytes} {k : Nat} {st0 st1 st2 : A64NRState}
    (h1 : stepOneA64ExtLogged pol callees havoc bytes st0 = some st1)
    (h2 : execSteps pol callees havoc bytes k st1 = some st2) :
    execSteps pol callees havoc bytes (k + 1) st0 = some st2 := by
  simp [execSteps, h1, h2]

private theorem exists_of_execSteps {pol callees havoc bytes k st0 st1}
    {P : A64NRState → Prop}
    (h : execSteps pol callees havoc bytes k st0 = some st1)
    (hp : P st1) :
    ∃ st, execSteps pol callees havoc bytes k st0 = some st ∧ P st :=
  ⟨st1, h, hp⟩

private theorem execA64ExtLogged_halted_eq {pol callees havoc bytes}
    {fuel : Nat} {st : A64NRState} (hh : st.halted = true) :
    execA64ExtLogged pol callees havoc bytes fuel st = some st := by
  cases fuel <;> simp [execA64ExtLogged, hh]

private theorem execSteps_to_execA64ExtLogged {pol callees havoc bytes}
    {k : Nat} {st0 post : A64NRState}
    (hexec : execSteps pol callees havoc bytes k st0 = some post)
    (hhalted : post.halted = true) :
    ∀ fuel, k ≤ fuel → execA64ExtLogged pol callees havoc bytes fuel st0 = some post := by
  induction k generalizing st0 with
  | zero =>
      simp only [execSteps, Option.some.injEq] at hexec
      subst hexec
      intro fuel _
      exact execA64ExtLogged_halted_eq hhalted
  | succ k ih =>
      intro fuel hle
      cases fuel with
      | zero => omega
      | succ f =>
          simp only [execSteps] at hexec
          cases hh0 : st0.halted with
          | true =>
              simp only [stepOneA64ExtLogged, hh0, ↓reduceIte] at hexec
              have hpost : st0 = post := by
                have hstay : ∀ n, execSteps pol callees havoc bytes n st0 = some st0 := by
                  intro n
                  induction n with
                  | zero => rfl
                  | succ m ihm => simp [execSteps, stepOneA64ExtLogged, hh0, ihm]
                rw [hstay k] at hexec
                exact Option.some.inj hexec
              subst hpost
              exact execA64ExtLogged_halted_eq hh0
          | false =>
              cases hs : stepOneA64ExtLogged pol callees havoc bytes st0 with
              | none => simp [hs] at hexec
              | some st1 =>
                  simp only [hs] at hexec
                  simp only [execA64ExtLogged, hh0, Bool.false_eq_true, ↓reduceIte, hs]
                  exact ih hexec f (by omega)

/-! ### Register-File & Callee-Saved Helpers -/

private theorem writeRegZ_eq_nr {regs : A64RegFile} {rd : A64Reg5} {v : BitVec 64} {r : A64Reg}
    (heq : r.val = rd.val) :
    writeRegZ regs rd v r = v := by
  have hlt : rd.val < 31 := by have := r.isLt; omega
  simp only [writeRegZ, hlt, ↓reduceDIte]
  have hfeq : r = ⟨rd.val, hlt⟩ := Fin.ext heq
  simp [hfeq]

private theorem writeRegZ_ne_nr {regs : A64RegFile} {rd : A64Reg5} {v : BitVec 64} {r : A64Reg}
    (hne : r.val ≠ rd.val) :
    writeRegZ regs rd v r = regs r := by
  by_cases hlt : rd.val < 31
  · simp only [writeRegZ, hlt, ↓reduceDIte]
    have hne' : (r == (⟨rd.val, hlt⟩ : A64Reg)) = false := by
      apply beq_false_of_ne
      intro heq
      exact hne (congrArg Fin.val heq)
    simp [hne']
  · simp [writeRegZ, hlt]

private theorem writeRegZ_ne_b {regs : A64RegFile} {rd : A64Reg5} {v : BitVec 64} {r : A64Reg}
    (hne : (r.val == rd.val) = false) :
    writeRegZ regs rd v r = regs r :=
  writeRegZ_ne_nr (fun h => by rw [h, beq_self_eq_true] at hne; cases hne)

private theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)

private theorem readRegZ_writeRegZ_eq {regs : A64RegFile} {rd rn : A64Reg5} {v : BitVec 64}
    (hlt : Nat.blt rd.val 31 = true) (heq : rn.val = rd.val) :
    readRegZ (writeRegZ regs rd v) rn = v := by
  have hlt' : rd.val < 31 := lt_of_blt hlt
  have hrn : rn.val < 31 := by omega
  simp only [readRegZ, hrn, ↓reduceDIte]
  exact writeRegZ_eq_nr heq

private theorem readRegZ_step_ne {regs : A64RegFile} {rd rn : A64Reg5} {v res : BitVec 64}
    (hne : (rn.val == rd.val) = false) (h : readRegZ regs rn = res) :
    readRegZ (writeRegZ regs rd v) rn = res := by
  have hne' : rn.val ≠ rd.val := fun heq => by rw [heq, beq_self_eq_true] at hne; cases hne
  by_cases hrn : rn.val < 31
  · simp only [readRegZ, hrn, ↓reduceDIte] at h ⊢
    rw [writeRegZ_ne_nr hne']
    exact h
  · simp only [readRegZ, hrn, ↓reduceDIte] at h ⊢
    exact h

private theorem readRegSp_writeRegZ_eq {regs : A64RegFile} {sp : BitVec 64} {rd rn : A64Reg5} {v : BitVec 64}
    (hlt : Nat.blt rd.val 31 = true) (heq : rn.val = rd.val) :
    readRegSp (writeRegZ regs rd v) sp rn = v := by
  have hlt' : rd.val < 31 := lt_of_blt hlt
  have hrn : rn.val < 31 := by omega
  simp only [readRegSp, hrn, ↓reduceDIte]
  exact writeRegZ_eq_nr heq

private theorem readRegSp_step_ne {regs : A64RegFile} {sp : BitVec 64} {rd rn : A64Reg5} {v res : BitVec 64}
    (hne : (rn.val == rd.val) = false) (h : readRegSp regs sp rn = res) :
    readRegSp (writeRegZ regs rd v) sp rn = res := by
  have hne' : rn.val ≠ rd.val := fun heq => by rw [heq, beq_self_eq_true] at hne; cases hne
  by_cases hrn : rn.val < 31
  · simp only [readRegSp, hrn, ↓reduceDIte] at h ⊢
    rw [writeRegZ_ne_nr hne']
    exact h
  · simp only [readRegSp, hrn, ↓reduceDIte] at h ⊢
    exact h

private theorem readRegZ_zr (regs : A64RegFile) : readRegZ regs (r5 31) = 0#64 := rfl

private theorem readRegZ_of_reg {regs : A64RegFile} {rn : A64Reg5} {r : A64Reg} {v : BitVec 64}
    (heq : rn.val = r.val) (hv : regs r = v) :
    readRegZ regs rn = v := by
  have hlt : rn.val < 31 := by have := r.isLt; omega
  simp only [readRegZ, hlt, ↓reduceDIte]
  have hfeq : (⟨rn.val, hlt⟩ : A64Reg) = r := Fin.ext heq
  rw [hfeq, hv]

/-! ### Address Arithmetic, Non-Wrapping Disjointness & Memory Policy Lemmas -/

private theorem bv64_add_toNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hk : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [hk]
  exact Nat.mod_eq_of_lt h

private theorem bv64_sub_toNat {a : BitVec 64} {k : Nat} (hge : k ≤ a.toNat) :
    (a - BitVec.ofNat 64 k).toNat = a.toNat - k := by
  have ha : a.toNat < 2 ^ 64 := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hk : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
  rw [hk]
  omega

private theorem bv64_sub_add_cancel {a : BitVec 64} {k : Nat} :
    (a - BitVec.ofNat 64 k) + BitVec.ofNat 64 k = a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have ha := a.isLt
  omega

private theorem readMem64Le_writeMem64Le_slot_ne
    (mem : Mem) (base : BitVec 64) (len off1 off2 : Nat) (val : BitVec 64)
    (hnw : NonWrapping base len)
    (h1 : off1 + 8 ≤ len) (h2 : off2 + 8 ≤ len)
    (hdisj : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    readMem64Le (writeMem64Le mem (base + BitVec.ofNat 64 off2) val) (base + BitVec.ofNat 64 off1) =
    readMem64Le mem (base + BitVec.ofNat 64 off1) := by
  apply readMem64Le_writeMem64Le_disjoint
  intro k j hk hj heq
  have ht := congrArg BitVec.toNat heq
  have ha1 : (base + BitVec.ofNat 64 off1).toNat = base.toNat + off1 :=
    bv64_add_toNat (by unfold NonWrapping at hnw; omega)
  have ha2 : (base + BitVec.ofNat 64 off2).toNat = base.toNat + off2 :=
    bv64_add_toNat (by unfold NonWrapping at hnw; omega)
  rw [bv64_add_toNat (by unfold NonWrapping at hnw; omega), ha1,
      bv64_add_toNat (by unfold NonWrapping at hnw; omega), ha2] at ht
  omega

private theorem readMem64Le_writeMem64Le_disjoint_ranges
    (mem : Mem) (b1 : BitVec 64) (l1 off1 : Nat)
    (b2 : BitVec 64) (l2 off2 : Nat) (val : BitVec 64)
    (hnw1 : NonWrapping b1 l1) (hnw2 : NonWrapping b2 l2)
    (h1 : off1 + 8 ≤ l1) (h2 : off2 + 8 ≤ l2)
    (hdisj : DisjointRanges b1 l1 b2 l2) :
    readMem64Le (writeMem64Le mem (b2 + BitVec.ofNat 64 off2) val) (b1 + BitVec.ofNat 64 off1) =
    readMem64Le mem (b1 + BitVec.ofNat 64 off1) := by
  apply readMem64Le_writeMem64Le_disjoint
  intro k j hk hj heq
  have ht := congrArg BitVec.toNat heq
  have ha1 : (b1 + BitVec.ofNat 64 off1).toNat = b1.toNat + off1 :=
    bv64_add_toNat (by unfold NonWrapping at hnw1; omega)
  have ha2 : (b2 + BitVec.ofNat 64 off2).toNat = b2.toNat + off2 :=
    bv64_add_toNat (by unfold NonWrapping at hnw2; omega)
  rw [bv64_add_toNat (by unfold NonWrapping at hnw1; omega), ha1,
      bv64_add_toNat (by unfold NonWrapping at hnw2; omega), ha2] at ht
  unfold DisjointRanges at hdisj
  omega

private theorem a64CanReadRange_stack (pol : A64MemPolicy) (spBase : BitVec 64)
    (frame off : Nat)
    (hlow : pol.stackLow = spBase)
    (hhigh : pol.stackHigh.toNat = spBase.toNat + frame)
    (hnw : NonWrapping spBase frame)
    (hoff : off + 8 ≤ frame) :
    a64CanReadRange pol (spBase + BitVec.ofNat 64 off) 8 = true := by
  unfold a64CanReadRange a64SpanInRange
  have hnw' : spBase.toNat + frame ≤ 2 ^ 64 := hnw
  have ha : (spBase + BitVec.ofNat 64 off).toNat = spBase.toNat + off :=
    bv64_add_toNat (by omega)
  rw [hlow, hhigh, ha]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  left
  omega

private theorem a64CanWriteRange_stack (pol : A64MemPolicy) (spBase : BitVec 64)
    (frame off : Nat)
    (hlow : pol.stackLow = spBase)
    (hhigh : pol.stackHigh.toNat = spBase.toNat + frame)
    (hnw : NonWrapping spBase frame)
    (hoff : off + 8 ≤ frame) :
    a64CanWriteRange pol (spBase + BitVec.ofNat 64 off) 8 = true := by
  unfold a64CanWriteRange a64SpanInRange
  have hnw' : spBase.toNat + frame ≤ 2 ^ 64 := hnw
  have ha : (spBase + BitVec.ofNat 64 off).toNat = spBase.toNat + off :=
    bv64_add_toNat (by omega)
  rw [hlow, hhigh, ha]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  left
  omega

private theorem a64CanReadRange_region_head (pol : A64MemPolicy)
    (r : A64BufRegion) (rs : List A64BufRegion)
    (hregs : pol.regions = r :: rs)
    (off : Nat) (hnw : NonWrapping r.base r.len) (hoff : off + 8 ≤ r.len) :
    a64CanReadRange pol (r.base + BitVec.ofNat 64 off) 8 = true := by
  unfold a64CanReadRange a64SpanInRange
  have ha : (r.base + BitVec.ofNat 64 off).toNat = r.base.toNat + off :=
    bv64_add_toNat (by unfold NonWrapping at hnw; omega)
  rw [hregs, ha]
  simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq]
  right; left
  unfold NonWrapping at hnw
  omega

private theorem a64CanWriteRange_region_second (pol : A64MemPolicy)
    (r0 r1 : A64BufRegion) (rs : List A64BufRegion)
    (hregs : pol.regions = r0 :: r1 :: rs)
    (hw : r1.writable = true)
    (off : Nat) (hnw : NonWrapping r1.base r1.len) (hoff : off + 8 ≤ r1.len) :
    a64CanWriteRange pol (r1.base + BitVec.ofNat 64 off) 8 = true := by
  unfold a64CanWriteRange a64SpanInRange
  have ha : (r1.base + BitVec.ofNat 64 off).toNat = r1.base.toNat + off :=
    bv64_add_toNat (by unfold NonWrapping at hnw; omega)
  rw [hregs, ha]
  simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  right; right; left
  unfold NonWrapping at hnw
  exact ⟨hw, by omega, by omega, by omega⟩

/-! ### Single-Instruction Symbolic Step Combinators (`stepOneA64ExtLogged`) -/

private theorem bv64_ofNat_toNat_small {pc : Nat} (h : Nat.blt pc 4096 = true) :
    (BitVec.ofNat 64 pc).toNat = pc := by
  have hlt : pc < 4096 := lt_of_blt h
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

private theorem bv64_ofNat_add4_small {pc : Nat} :
    BitVec.ofNat 64 pc + 4#64 = BitVec.ofNat 64 (pc + 4) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem step_subImm_sp {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {imm12 : BitVec 12} {pc : Nat} (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.subImm (r5 31) (r5 31) imm12))) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨regs, sp - BitVec.zeroExtend 64 imm12, BitVec.ofNat 64 (pc + 4), flags, mem,
          retAddr, argSize, steps + 1, false, log⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, stepInstrA64, readRegSp, writeRegSp,
    Nat.lt_irrefl, ↓reduceDIte, bv64_ofNat_add4_small]

private theorem step_addImm_sp {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {imm12 : BitVec 12} {pc : Nat} (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.addImm (r5 31) (r5 31) imm12))) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨regs, sp + BitVec.zeroExtend 64 imm12, BitVec.ofNat 64 (pc + 4), flags, mem,
          retAddr, argSize, steps + 1, false, log⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, stepInstrA64, readRegSp, writeRegSp,
    Nat.lt_irrefl, ↓reduceDIte, bv64_ofNat_add4_small]

private theorem step_movz {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {rd : A64Reg5} {imm16 : BitVec 16} {hw pc : Nat} (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.movz rd imm16 hw))) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨writeRegZ regs rd ((BitVec.zeroExtend 64 imm16) <<< (hw * 16)), sp,
          BitVec.ofNat 64 (pc + 4), flags, mem, retAddr, argSize, steps + 1, false, log⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, stepInstrA64, bv64_ofNat_add4_small]

private theorem step_movn {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {rd : A64Reg5} {imm16 : BitVec 16} {hw pc : Nat} (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.movn rd imm16 hw))) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨writeRegZ regs rd (~~~((BitVec.zeroExtend 64 imm16) <<< (hw * 16))), sp,
          BitVec.ofNat 64 (pc + 4), flags, mem, retAddr, argSize, steps + 1, false, log⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, stepInstrA64, bv64_ofNat_add4_small]

private theorem step_addReg {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {rd rn rm : A64Reg5} {a b : BitVec 64} {pc : Nat} (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.addReg rd rn rm)))
    (ha : readRegZ regs rn = a) (hb : readRegZ regs rm = b) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨writeRegZ regs rd (a + b), sp, BitVec.ofNat 64 (pc + 4), flags, mem,
          retAddr, argSize, steps + 1, false, log⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, stepInstrA64, ha, hb,
    bv64_ofNat_add4_small]

private theorem step_subReg {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {rd rn rm : A64Reg5} {a b : BitVec 64} {pc : Nat} (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.subReg rd rn rm)))
    (ha : readRegZ regs rn = a) (hb : readRegZ regs rm = b) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨writeRegZ regs rd (a - b), sp, BitVec.ofNat 64 (pc + 4), flags, mem,
          retAddr, argSize, steps + 1, false, log⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, stepInstrA64, ha, hb,
    bv64_ofNat_add4_small]

private theorem step_subsReg_zr {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {rn rm : A64Reg5} {a b : BitVec 64} {pc : Nat} (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.subsReg (r5 31) rn rm)))
    (ha : readRegZ regs rn = a) (hb : readRegZ regs rm = b) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨regs, sp, BitVec.ofNat 64 (pc + 4), subFlags64 a b, mem,
          retAddr, argSize, steps + 1, false, log⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, stepInstrA64, writeRegZ,
    Nat.lt_irrefl, ↓reduceDIte, ha, hb, bv64_ofNat_add4_small]

private theorem step_andReg {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {rd rn rm : A64Reg5} {a b : BitVec 64} {pc : Nat} (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.andReg rd rn rm)))
    (ha : readRegZ regs rn = a) (hb : readRegZ regs rm = b) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨writeRegZ regs rd (a &&& b), sp, BitVec.ofNat 64 (pc + 4), flags, mem,
          retAddr, argSize, steps + 1, false, log⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, stepInstrA64, ha, hb,
    bv64_ofNat_add4_small]

private theorem step_orrReg {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {rd rn rm : A64Reg5} {a b : BitVec 64} {pc : Nat} (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.orrReg rd rn rm)))
    (ha : readRegZ regs rn = a) (hb : readRegZ regs rm = b) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨writeRegZ regs rd (a ||| b), sp, BitVec.ofNat 64 (pc + 4), flags, mem,
          retAddr, argSize, steps + 1, false, log⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, stepInstrA64, ha, hb,
    bv64_ofNat_add4_small]

private theorem step_eorReg {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {rd rn rm : A64Reg5} {a b : BitVec 64} {pc : Nat} (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.eorReg rd rn rm)))
    (ha : readRegZ regs rn = a) (hb : readRegZ regs rm = b) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨writeRegZ regs rd (a ^^^ b), sp, BitVec.ofNat 64 (pc + 4), flags, mem,
          retAddr, argSize, steps + 1, false, log⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, stepInstrA64, ha, hb,
    bv64_ofNat_add4_small]

private theorem step_csinc_zr {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {rd : A64Reg5} {cond : A64Cond} {v : BitVec 64} {pc : Nat}
    (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.csinc rd (r5 31) (r5 31) cond)))
    (hv : (if evalCond flags cond then 0#64 else 1#64) = v) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨writeRegZ regs rd v, sp, BitVec.ofNat 64 (pc + 4), flags, mem,
          retAddr, argSize, steps + 1, false, log⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, stepInstrA64, readRegZ,
    Nat.lt_irrefl, ↓reduceDIte, BitVec.zero_add, hv, bv64_ofNat_add4_small]

private theorem bv64_add_zero_shift (x : BitVec 64) :
    x + (BitVec.zeroExtend 64 0#12 <<< 3) = x := by
  have hz : (BitVec.zeroExtend 64 0#12 <<< 3) = 0#64 := rfl
  rw [hz, BitVec.add_zero]

private theorem step_ldrU64 {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {rt rn : A64Reg5} {uimm12 : BitVec 12} {addr v : BitVec 64} {pc : Nat}
    (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.ldrU64 rt rn uimm12)))
    (haddr : readRegSp regs sp rn + (BitVec.zeroExtend 64 uimm12 <<< 3) = addr)
    (hperm : a64CanReadRange pol addr 8 = true)
    (hval : readMem64Le mem addr = v) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨writeRegZ regs rt v, sp, BitVec.ofNat 64 (pc + 4), flags, mem,
          retAddr, argSize, steps + 1, false,
          log ++ [{ isWrite := false, addr := addr, width := 8 }]⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, haddr, hperm, hval,
    bv64_ofNat_add4_small]

private theorem step_strU64 {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {rt rn : A64Reg5} {uimm12 : BitVec 12} {addr v : BitVec 64} {pc : Nat}
    (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.strU64 rt rn uimm12)))
    (haddr : readRegSp regs sp rn + (BitVec.zeroExtend 64 uimm12 <<< 3) = addr)
    (hperm : a64CanWriteRange pol addr 8 = true)
    (hval : readRegZ regs rt = v) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨regs, sp, BitVec.ofNat 64 (pc + 4), flags, writeMem64Le mem addr v,
          retAddr, argSize, steps + 1, false,
          log ++ [{ isWrite := true, addr := addr, width := 8 }]⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, haddr, hperm, hval,
    bv64_ofNat_add4_small]

private theorem step_cbz_taken {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {rt : A64Reg5} {imm19 : BitVec 19} {pc dst : Nat} (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.cbz rt imm19)))
    (hzero : readRegZ regs rt = 0#64)
    (hdst : BitVec.ofNat 64 pc + branchOffset19 imm19 = BitVec.ofNat 64 dst) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨regs, sp, BitVec.ofNat 64 dst, flags, mem, retAddr, argSize, steps + 1, false, log⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, stepInstrA64, hzero,
    beq_self_eq_true, hdst]

private theorem step_cbz_fallthrough {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {rt : A64Reg5} {imm19 : BitVec 19} {pc : Nat} (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.cbz rt imm19)))
    (hnz : readRegZ regs rt ≠ 0#64) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨regs, sp, BitVec.ofNat 64 (pc + 4), flags, mem, retAddr, argSize, steps + 1, false, log⟩ := by
  have hf : (readRegZ regs rt == 0#64) = false := beq_false_of_ne hnz
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, stepInstrA64, hf,
    bv64_ofNat_add4_small]

private theorem step_b {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {imm26 : BitVec 26} {pc dst : Nat} (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.b imm26))
    (hdst : BitVec.ofNat 64 pc + branchOffset26 imm26 = BitVec.ofNat 64 dst) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨regs, sp, BitVec.ofNat 64 dst, flags, mem, retAddr, argSize, steps + 1, false, log⟩ := by
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, hdst]

private theorem step_ret_lr {pol callees havoc bytes}
    {regs : A64RegFile} {sp : BitVec 64} {flags : A64Flags} {mem : Mem}
    {retAddr : BitVec 64} {argSize steps : Nat} {log : List A64MemAccess}
    {pc : Nat} (hpc_lt : Nat.blt pc 4096 = true)
    (hdec : fetchDecodeA64Ext bytes pc = some (.base (.ret (r5 30))))
    (hlr : regs regLr = retAddr) :
    stepOneA64ExtLogged pol callees havoc bytes
      ⟨regs, sp, BitVec.ofNat 64 pc, flags, mem, retAddr, argSize, steps, false, log⟩ =
    some ⟨regs, sp, retAddr, flags, mem, retAddr, argSize, steps + 1, true, log⟩ := by
  have hread : readRegZ regs (r5 30) = retAddr := by
    change regs regLr = retAddr
    exact hlr
  unfold stepOneA64ExtLogged
  rw [bv64_ofNat_toNat_small hpc_lt, hdec]
  simp only [Bool.false_eq_true, ↓reduceIte, stepA64ExtLogged, stepInstrA64, hread, decide_true]

/-! ### BitVec Algebra Lemmas for Crypto & Gate Specs -/

private theorem bv_xor_eq_zero_iff (a b : BitVec 64) : (a ^^^ b = 0#64) ↔ a = b := by
  constructor
  · intro h
    ext i hi
    have hbit := congrArg (fun v : BitVec 64 => v[i]'hi) h
    simp only [BitVec.getElem_xor, BitVec.getElem_zero] at hbit
    cases ha : a[i]'hi <;> cases hb : b[i]'hi <;> simp_all
  · intro h
    subst h
    ext i hi
    simp

private theorem bv_or_eq_zero_iff (a b : BitVec 64) : (a ||| b = 0#64) ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor <;> (
      ext i hi
      have hbit := congrArg (fun v : BitVec 64 => v[i]'hi) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero] at hbit
      cases ha : a[i]'hi <;> cases hb : b[i]'hi <;> simp_all)
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem bv_sub_eq_zero_iff (a b : BitVec 64) : (a - b = 0#64) ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (· + b) h
    simp only [BitVec.sub_add_cancel, BitVec.zero_add] at h1
    exact h1
  · rintro rfl
    exact BitVec.sub_self a

private theorem bv_sub_beq_zero (a b : BitVec 64) : (a - b == 0#64) = (a == b) := by
  by_cases h : a = b
  · subst h; simp [BitVec.sub_self]
  · have hne : a - b ≠ 0#64 := fun hs => h ((bv_sub_eq_zero_iff a b).mp hs)
    rw [beq_false_of_ne hne, beq_false_of_ne h]

private theorem csinc_ne_subFlags (a b : BitVec 64) :
    (if evalCond (subFlags64 a b) .ne then 0#64 else 1#64) =
      (if a == b then 1#64 else 0#64) := by
  unfold evalCond subFlags64
  simp only [bv_sub_beq_zero]
  cases (a == b) <;> rfl

private theorem csinc_eq_subFlags (a b : BitVec 64) :
    (if evalCond (subFlags64 a b) .eq then 0#64 else 1#64) =
      (if a == b then 0#64 else 1#64) := by
  unfold evalCond subFlags64
  simp only [bv_sub_beq_zero]

private theorem csinc_hi_subFlags (a b : BitVec 64) :
    (if evalCond (subFlags64 a b) .hi then 0#64 else 1#64) =
      (if a.toNat ≤ b.toNat then 1#64 else 0#64) := by
  unfold evalCond subFlags64
  simp only [bv_sub_beq_zero]
  by_cases hle : a.toNat ≤ b.toNat
  · by_cases heq : a = b
    · subst heq; simp
    · have hlt : ¬ (a.toNat ≥ b.toNat) := by
        intro hge
        exact heq (BitVec.eq_of_toNat_eq (by omega))
      simp [hle, hlt]
  · have hge : a.toNat ≥ b.toNat := by omega
    have hne : (a == b) = false := beq_false_of_ne (fun h => hle (by rw [h]; exact Nat.le_refl _))
    simp [hle, hge, hne]

private theorem bv_ct_select_eq (ct_eq s r : BitVec 64) :
    r ^^^ ((s ^^^ r) &&& (0#64 - (if ct_eq == 0#64 then 1#64 else 0#64))) =
      (if ct_eq == 0#64 then s else r) := by
  cases (ct_eq == 0#64)
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.sub_zero, BitVec.and_zero, BitVec.xor_zero]
  · simp only [↓reduceIte]
    have hm : (0#64 - 1#64 : BitVec 64) = BitVec.allOnes 64 := rfl
    rw [hm, BitVec.and_allOnes]
    ext i hi
    simp only [BitVec.getElem_xor]
    cases s[i]'hi <;> cases r[i]'hi <;> rfl

private theorem bv_eq_of_sub_eq_zero {a b : BitVec 64} (h : a - b = 0#64) : a = b := by
  have h1 := congrArg (· + b) h
  simpa [BitVec.sub_add_cancel] using h1

private theorem evalCond_eq_subFlags (a b : BitVec 64) :
    evalCond (subFlags64 a b) .eq = (a == b) := by
  simp only [evalCond, subFlags64]
  by_cases h : a = b
  · subst h; simp
  · have hne : (a - b == 0#64) = false := by
      apply beq_false_of_ne
      intro hsub
      exact h (bv_eq_of_sub_eq_zero hsub)
    have hbeq : (a == b) = false := beq_false_of_ne h
    rw [hne, hbeq]

private theorem evalCond_ne_subFlags (a b : BitVec 64) :
    evalCond (subFlags64 a b) .ne = !(a == b) := by
  simp only [evalCond, subFlags64]
  have heq := evalCond_eq_subFlags a b
  simp only [evalCond, subFlags64] at heq
  rw [heq]

private theorem evalCond_hi_subFlags (a b : BitVec 64) :
    evalCond (subFlags64 a b) .hi = decide (b.toNat < a.toNat) := by
  simp only [evalCond, subFlags64]
  by_cases hgt : b.toNat < a.toNat
  · have hge : a.toNat ≥ b.toNat := Nat.le_of_lt hgt
    have hne : a ≠ b := by intro h; subst h; omega
    have hsub : (a - b == 0#64) = false := by
      apply beq_false_of_ne
      intro hs
      exact hne (bv_eq_of_sub_eq_zero hs)
    simp [hgt, hge, hsub]
  · by_cases heq : a = b
    · subst heq; simp
    · have hlt : a.toNat < b.toNat := by
        have hne : a.toNat ≠ b.toNat := fun hn => heq (BitVec.eq_of_toNat_eq hn)
        omega
      have hnge : ¬(a.toNat ≥ b.toNat) := by omega
      simp [hgt, hnge]

/-! ============================================================================
    SECTION 2: Fleet Kernel 1 — `rfc8439_ct_verify_exec` (48 words = 192 B)
    ============================================================================ -/

/-- Exact 32-bit ARM64 machine words emitted by `noble-lower compile-aarch64` for
    `kernels/crypto/rfc8439_ct_verify.nssa` (48 words = 192 B, `static_stack = 32 B`,
    BLAKE3 `18bd92f2c1bbb3e6a221557a69e9a06f7e2c0915965251b81ed6ec4028bd9e49`). -/
def rfc8439CtVerifyWords : List UInt32 := [
  0xd10083ff, 0xd2800004, 0xd2800005, 0xd2800006, 0xd2800007, 0xd2800009,
  0xd280000a, 0xd280000b, 0xd280000c, 0xf90003ff, 0xf90007ff, 0xf9000bff,
  0xf9000fff, 0xd2800004, 0xd2800105, 0xd2800206, 0xd2800307, 0x8b04000d,
  0xf94001a9, 0x8b05000d, 0xf94001aa, 0x8b06000d, 0xf94001ab, 0x8b07000d,
  0xf94001ac, 0xca0b012f, 0xf90003ef, 0xca0c014f, 0xf90007ef, 0xf94003ed,
  0xf94007ee, 0xaa0e01af, 0xf9000bef, 0xd280000d, 0xf9000fed, 0xf9400bed,
  0xb400010d, 0x8b04002d, 0xf90001a4, 0x8b05002d, 0xf90001a4, 0x9280040d,
  0xf9000fed, 0x14000001, 0xf9400fed, 0xaa0d03e0, 0x910083ff, 0xd65f03c0
]

def rfc8439CtVerifyBytes : List UInt8 := wordsToLeBytes rfc8439CtVerifyWords

/-- Portable target-agnostic spec for RFC 8439 128-bit Poly1305 tag verification gate. -/
def rfc8439CtVerifySpec (compLo compHi expLo expHi : BitVec 64) : BitVec 64 :=
  if compLo == expLo && compHi == expHi then 0#64 else 0xffffffffffffffdf#64

private theorem rfc_dec_0  : fetchDecodeA64Ext rfc8439CtVerifyBytes 0   = some (.base (.subImm (r5 31) (r5 31) 32#12)) := rfl
private theorem rfc_dec_1  : fetchDecodeA64Ext rfc8439CtVerifyBytes 4   = some (.base (.movz (r5 4) 0#16 0)) := rfl
private theorem rfc_dec_2  : fetchDecodeA64Ext rfc8439CtVerifyBytes 8   = some (.base (.movz (r5 5) 0#16 0)) := rfl
private theorem rfc_dec_3  : fetchDecodeA64Ext rfc8439CtVerifyBytes 12  = some (.base (.movz (r5 6) 0#16 0)) := rfl
private theorem rfc_dec_4  : fetchDecodeA64Ext rfc8439CtVerifyBytes 16  = some (.base (.movz (r5 7) 0#16 0)) := rfl
private theorem rfc_dec_5  : fetchDecodeA64Ext rfc8439CtVerifyBytes 20  = some (.base (.movz (r5 9) 0#16 0)) := rfl
private theorem rfc_dec_6  : fetchDecodeA64Ext rfc8439CtVerifyBytes 24  = some (.base (.movz (r5 10) 0#16 0)) := rfl
private theorem rfc_dec_7  : fetchDecodeA64Ext rfc8439CtVerifyBytes 28  = some (.base (.movz (r5 11) 0#16 0)) := rfl
private theorem rfc_dec_8  : fetchDecodeA64Ext rfc8439CtVerifyBytes 32  = some (.base (.movz (r5 12) 0#16 0)) := rfl
private theorem rfc_dec_9  : fetchDecodeA64Ext rfc8439CtVerifyBytes 36  = some (.base (.strU64 (r5 31) (r5 31) 0#12)) := rfl
private theorem rfc_dec_10 : fetchDecodeA64Ext rfc8439CtVerifyBytes 40  = some (.base (.strU64 (r5 31) (r5 31) 1#12)) := rfl
private theorem rfc_dec_11 : fetchDecodeA64Ext rfc8439CtVerifyBytes 44  = some (.base (.strU64 (r5 31) (r5 31) 2#12)) := rfl
private theorem rfc_dec_12 : fetchDecodeA64Ext rfc8439CtVerifyBytes 48  = some (.base (.strU64 (r5 31) (r5 31) 3#12)) := rfl
private theorem rfc_dec_13 : fetchDecodeA64Ext rfc8439CtVerifyBytes 52  = some (.base (.movz (r5 4) 0#16 0)) := rfl
private theorem rfc_dec_14 : fetchDecodeA64Ext rfc8439CtVerifyBytes 56  = some (.base (.movz (r5 5) 8#16 0)) := rfl
private theorem rfc_dec_15 : fetchDecodeA64Ext rfc8439CtVerifyBytes 60  = some (.base (.movz (r5 6) 16#16 0)) := rfl
private theorem rfc_dec_16 : fetchDecodeA64Ext rfc8439CtVerifyBytes 64  = some (.base (.movz (r5 7) 24#16 0)) := rfl
private theorem rfc_dec_17 : fetchDecodeA64Ext rfc8439CtVerifyBytes 68  = some (.base (.addReg (r5 13) (r5 0) (r5 4))) := rfl
private theorem rfc_dec_18 : fetchDecodeA64Ext rfc8439CtVerifyBytes 72  = some (.base (.ldrU64 (r5 9) (r5 13) 0#12)) := rfl
private theorem rfc_dec_19 : fetchDecodeA64Ext rfc8439CtVerifyBytes 76  = some (.base (.addReg (r5 13) (r5 0) (r5 5))) := rfl
private theorem rfc_dec_20 : fetchDecodeA64Ext rfc8439CtVerifyBytes 80  = some (.base (.ldrU64 (r5 10) (r5 13) 0#12)) := rfl
private theorem rfc_dec_21 : fetchDecodeA64Ext rfc8439CtVerifyBytes 84  = some (.base (.addReg (r5 13) (r5 0) (r5 6))) := rfl
private theorem rfc_dec_22 : fetchDecodeA64Ext rfc8439CtVerifyBytes 88  = some (.base (.ldrU64 (r5 11) (r5 13) 0#12)) := rfl
private theorem rfc_dec_23 : fetchDecodeA64Ext rfc8439CtVerifyBytes 92  = some (.base (.addReg (r5 13) (r5 0) (r5 7))) := rfl
private theorem rfc_dec_24 : fetchDecodeA64Ext rfc8439CtVerifyBytes 96  = some (.base (.ldrU64 (r5 12) (r5 13) 0#12)) := rfl
private theorem rfc_dec_25 : fetchDecodeA64Ext rfc8439CtVerifyBytes 100 = some (.base (.eorReg (r5 15) (r5 9) (r5 11))) := rfl
private theorem rfc_dec_26 : fetchDecodeA64Ext rfc8439CtVerifyBytes 104 = some (.base (.strU64 (r5 15) (r5 31) 0#12)) := rfl
private theorem rfc_dec_27 : fetchDecodeA64Ext rfc8439CtVerifyBytes 108 = some (.base (.eorReg (r5 15) (r5 10) (r5 12))) := rfl
private theorem rfc_dec_28 : fetchDecodeA64Ext rfc8439CtVerifyBytes 112 = some (.base (.strU64 (r5 15) (r5 31) 1#12)) := rfl
private theorem rfc_dec_29 : fetchDecodeA64Ext rfc8439CtVerifyBytes 116 = some (.base (.ldrU64 (r5 13) (r5 31) 0#12)) := rfl
private theorem rfc_dec_30 : fetchDecodeA64Ext rfc8439CtVerifyBytes 120 = some (.base (.ldrU64 (r5 14) (r5 31) 1#12)) := rfl
private theorem rfc_dec_31 : fetchDecodeA64Ext rfc8439CtVerifyBytes 124 = some (.base (.orrReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem rfc_dec_32 : fetchDecodeA64Ext rfc8439CtVerifyBytes 128 = some (.base (.strU64 (r5 15) (r5 31) 2#12)) := rfl
private theorem rfc_dec_33 : fetchDecodeA64Ext rfc8439CtVerifyBytes 132 = some (.base (.movz (r5 13) 0#16 0)) := rfl
private theorem rfc_dec_34 : fetchDecodeA64Ext rfc8439CtVerifyBytes 136 = some (.base (.strU64 (r5 13) (r5 31) 3#12)) := rfl
private theorem rfc_dec_35 : fetchDecodeA64Ext rfc8439CtVerifyBytes 140 = some (.base (.ldrU64 (r5 13) (r5 31) 2#12)) := rfl
private theorem rfc_dec_36 : fetchDecodeA64Ext rfc8439CtVerifyBytes 144 = some (.base (.cbz (r5 13) 8#19)) := rfl
private theorem rfc_dec_37 : fetchDecodeA64Ext rfc8439CtVerifyBytes 148 = some (.base (.addReg (r5 13) (r5 1) (r5 4))) := rfl
private theorem rfc_dec_38 : fetchDecodeA64Ext rfc8439CtVerifyBytes 152 = some (.base (.strU64 (r5 4) (r5 13) 0#12)) := rfl
private theorem rfc_dec_39 : fetchDecodeA64Ext rfc8439CtVerifyBytes 156 = some (.base (.addReg (r5 13) (r5 1) (r5 5))) := rfl
private theorem rfc_dec_40 : fetchDecodeA64Ext rfc8439CtVerifyBytes 160 = some (.base (.strU64 (r5 4) (r5 13) 0#12)) := rfl
private theorem rfc_dec_41 : fetchDecodeA64Ext rfc8439CtVerifyBytes 164 = some (.base (.movn (r5 13) 32#16 0)) := rfl
private theorem rfc_dec_42 : fetchDecodeA64Ext rfc8439CtVerifyBytes 168 = some (.base (.strU64 (r5 13) (r5 31) 3#12)) := rfl
private theorem rfc_dec_43 : fetchDecodeA64Ext rfc8439CtVerifyBytes 172 = some (.b 1#26) := rfl
private theorem rfc_dec_44 : fetchDecodeA64Ext rfc8439CtVerifyBytes 176 = some (.base (.ldrU64 (r5 13) (r5 31) 3#12)) := rfl
private theorem rfc_dec_45 : fetchDecodeA64Ext rfc8439CtVerifyBytes 180 = some (.base (.orrReg (r5 0) (r5 31) (r5 13))) := rfl
private theorem rfc_dec_46 : fetchDecodeA64Ext rfc8439CtVerifyBytes 184 = some (.base (.addImm (r5 31) (r5 31) 32#12)) := rfl
private theorem rfc_dec_47 : fetchDecodeA64Ext rfc8439CtVerifyBytes 188 = some (.base (.ret (r5 30))) := rfl

/-- Memory policy for `rfc8439_ct_verify_exec`: 32 B stack frame `[sp - 32, sp)`,
    read-only 64 B `%tags` buffer (`x0`), writable 64 B `%out` buffer (`x1`). -/
def rfc8439MemPolicy (init : A64NRInit) : A64MemPolicy :=
  { stackLow  := init.sp - 32#64
    stackHigh := init.sp
    regions   := [ { base := init.regs regX0, len := 64, writable := false },
                   { base := init.regs regX1, len := 64, writable := true } ] }

/-- Chunk 1 of `rfc8439_ct_verify_exec` (insts 0..16): prologue, zero-init, offset constants. -/
private theorem rfc_chunk1 (init : A64NRInit) (havoc : A64CalleeHavoc)
    (hsp : 32 ≤ init.sp.toNat)
    (htagsNw : NonWrapping (init.regs regX0) 64)
    (houtNw : NonWrapping (init.regs regX1) 64)
    (hdStackTags : DisjointRanges (init.sp - 32#64) 32 (init.regs regX0) 64)
    (hdStackOut : DisjointRanges (init.sp - 32#64) 32 (init.regs regX1) 64) :
    let pol := rfc8439MemPolicy init
    let spB := init.sp - 32#64
    ∃ st1,
      execSteps pol [] havoc rfc8439CtVerifyBytes 17 (initA64NRState init) = some st1 ∧
      st1.halted = false ∧
      st1.pc = 68#64 ∧
      st1.sp = spB ∧
      st1.steps = 17 ∧
      st1.retAddr = init.retAddr ∧
      st1.regs regX0 = init.regs regX0 ∧
      st1.regs regX1 = init.regs regX1 ∧
      st1.regs regX4 = 0#64 ∧
      st1.regs regX5 = 8#64 ∧
      st1.regs regX6 = 16#64 ∧
      st1.regs regX7 = 24#64 ∧
      (∀ s ∈ a64CalleeSavedRegs, st1.regs s = init.regs s) ∧
      (∀ off, off + 8 ≤ 64 →
        readMem64Le st1.mem (init.regs regX0 + BitVec.ofNat 64 off) =
        readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 off)) ∧
      (∀ off, off + 8 ≤ 64 →
        readMem64Le st1.mem (init.regs regX1 + BitVec.ofNat 64 off) =
        readMem64Le init.stackMem0 (init.regs regX1 + BitVec.ofNat 64 off)) := by
  intro pol spB
  have hspB_toNat : spB.toNat = init.sp.toNat - 32 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 32 := by
    unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 32 := by
    change init.sp.toNat = spB.toNat + 32; omega
  have hst0 : a64CanWriteRange pol (spB + 0#64) 8 = true :=
    a64CanWriteRange_stack pol spB 32 0 rfl hhigh hspNw (by omega)
  have hst8 : a64CanWriteRange pol (spB + 8#64) 8 = true :=
    a64CanWriteRange_stack pol spB 32 8 rfl hhigh hspNw (by omega)
  have hst16 : a64CanWriteRange pol (spB + 16#64) 8 = true :=
    a64CanWriteRange_stack pol spB 32 16 rfl hhigh hspNw (by omega)
  have hst24 : a64CanWriteRange pol (spB + 24#64) 8 = true :=
    a64CanWriteRange_stack pol spB 32 24 rfl hhigh hspNw (by omega)
  unfold initA64NRState
  apply exists_of_execSteps
  · apply execSteps_cons; · exact step_subImm_sp rfl rfc_dec_0
    apply execSteps_cons; · exact step_movz rfl rfc_dec_1
    apply execSteps_cons; · exact step_movz rfl rfc_dec_2
    apply execSteps_cons; · exact step_movz rfl rfc_dec_3
    apply execSteps_cons; · exact step_movz rfl rfc_dec_4
    apply execSteps_cons; · exact step_movz rfl rfc_dec_5
    apply execSteps_cons; · exact step_movz rfl rfc_dec_6
    apply execSteps_cons; · exact step_movz rfl rfc_dec_7
    apply execSteps_cons; · exact step_movz rfl rfc_dec_8
    apply execSteps_cons; · exact step_strU64 (addr := spB + 0#64)  rfl rfc_dec_9  rfl hst0  rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 8#64)  rfl rfc_dec_10 rfl hst8  rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 16#64) rfl rfc_dec_11 rfl hst16 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 24#64) rfl rfc_dec_12 rfl hst24 rfl
    apply execSteps_cons; · exact step_movz rfl rfc_dec_13
    apply execSteps_cons; · exact step_movz rfl rfc_dec_14
    apply execSteps_cons; · exact step_movz rfl rfc_dec_15
    apply execSteps_one;  exact step_movz rfl rfc_dec_16
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; repeat (rw [writeRegZ_ne_b rfl])
    · dsimp only; repeat (rw [writeRegZ_ne_b rfl])
    · dsimp only
      rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only
      rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only
      rw [writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only
      rw [writeRegZ_eq_nr rfl]; rfl
    · intro s hs
      dsimp only
      have hge : 19 ≤ s.val := by
        simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
    · intro off hoff
      have hd' : DisjointRanges (init.regs regX0) 64 spB 32 := Or.symm hdStackTags
      dsimp only
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 32 24 _ htagsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 32 16 _ htagsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 32 8  _ htagsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 32 0  _ htagsNw hspNw hoff (by omega) hd']
    · intro off hoff
      have hd' : DisjointRanges (init.regs regX1) 64 spB 32 := Or.symm hdStackOut
      dsimp only
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 32 24 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 32 16 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 32 8  _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 32 0  _ houtNw hspNw hoff (by omega) hd']

/-- Chunk 2 of `rfc8439_ct_verify_exec` (insts 17..35): load 4 tag words, XOR/OR into `diff`,
    initialize `rc = 0`, reload `x13 = diff`. -/
private theorem rfc_chunk2 (init : A64NRInit) (havoc : A64CalleeHavoc)
    (st1 : A64NRState)
    (hsp : 32 ≤ init.sp.toNat)
    (htagsNw : NonWrapping (init.regs regX0) 64)
    (houtNw : NonWrapping (init.regs regX1) 64)
    (hdStackOut : DisjointRanges (init.sp - 32#64) 32 (init.regs regX1) 64)
    (hnh : st1.halted = false)
    (hpc : st1.pc = 68#64)
    (hspEq : st1.sp = init.sp - 32#64)
    (hsteps : st1.steps = 17)
    (hret : st1.retAddr = init.retAddr)
    (hx0 : st1.regs regX0 = init.regs regX0)
    (hx1 : st1.regs regX1 = init.regs regX1)
    (hx4 : st1.regs regX4 = 0#64)
    (hx5 : st1.regs regX5 = 8#64)
    (hx6 : st1.regs regX6 = 16#64)
    (hx7 : st1.regs regX7 = 24#64)
    (hcs : ∀ s ∈ a64CalleeSavedRegs, st1.regs s = init.regs s)
    (htags : ∀ off, off + 8 ≤ 64 →
      readMem64Le st1.mem (init.regs regX0 + BitVec.ofNat 64 off) =
      readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 off))
    (hout : ∀ off, off + 8 ≤ 64 →
      readMem64Le st1.mem (init.regs regX1 + BitVec.ofNat 64 off) =
      readMem64Le init.stackMem0 (init.regs regX1 + BitVec.ofNat 64 off)) :
    let pol := rfc8439MemPolicy init
    let spB := init.sp - 32#64
    let compLo := readMem64Le init.stackMem0 (init.regs regX0 + 0#64)
    let compHi := readMem64Le init.stackMem0 (init.regs regX0 + 8#64)
    let expLo  := readMem64Le init.stackMem0 (init.regs regX0 + 16#64)
    let expHi  := readMem64Le init.stackMem0 (init.regs regX0 + 24#64)
    let diff   := (compLo ^^^ expLo) ||| (compHi ^^^ expHi)
    ∃ st2,
      execSteps pol [] havoc rfc8439CtVerifyBytes 19 st1 = some st2 ∧
      st2.halted = false ∧
      st2.pc = 144#64 ∧
      st2.sp = spB ∧
      st2.steps = 36 ∧
      st2.retAddr = init.retAddr ∧
      st2.regs regX1 = init.regs regX1 ∧
      st2.regs regX4 = 0#64 ∧
      st2.regs regX5 = 8#64 ∧
      st2.regs regX13 = diff ∧
      readMem64Le st2.mem (spB + 24#64) = 0#64 ∧
      (∀ s ∈ a64CalleeSavedRegs, st2.regs s = init.regs s) ∧
      (∀ off, off + 8 ≤ 64 →
        readMem64Le st2.mem (init.regs regX1 + BitVec.ofNat 64 off) =
        readMem64Le init.stackMem0 (init.regs regX1 + BitVec.ofNat 64 off)) := by
  intro pol spB compLo compHi expLo expHi diff
  have hspB_toNat : spB.toNat = init.sp.toNat - 32 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 32 := by
    unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 32 := by
    change init.sp.toNat = spB.toNat + 32; omega
  have hrT0 : a64CanReadRange pol (init.regs regX0 + 0#64) 8 = true :=
    a64CanReadRange_region_head pol _ _ rfl 0 htagsNw (by dsimp only; omega)
  have hrT8 : a64CanReadRange pol (init.regs regX0 + 8#64) 8 = true :=
    a64CanReadRange_region_head pol _ _ rfl 8 htagsNw (by dsimp only; omega)
  have hrT16 : a64CanReadRange pol (init.regs regX0 + 16#64) 8 = true :=
    a64CanReadRange_region_head pol _ _ rfl 16 htagsNw (by dsimp only; omega)
  have hrT24 : a64CanReadRange pol (init.regs regX0 + 24#64) 8 = true :=
    a64CanReadRange_region_head pol _ _ rfl 24 htagsNw (by dsimp only; omega)
  have hwS0  : a64CanWriteRange pol (spB + 0#64)  8 = true := a64CanWriteRange_stack pol spB 32 0  rfl hhigh hspNw (by omega)
  have hwS8  : a64CanWriteRange pol (spB + 8#64)  8 = true := a64CanWriteRange_stack pol spB 32 8  rfl hhigh hspNw (by omega)
  have hwS16 : a64CanWriteRange pol (spB + 16#64) 8 = true := a64CanWriteRange_stack pol spB 32 16 rfl hhigh hspNw (by omega)
  have hwS24 : a64CanWriteRange pol (spB + 24#64) 8 = true := a64CanWriteRange_stack pol spB 32 24 rfl hhigh hspNw (by omega)
  have hrS0  : a64CanReadRange  pol (spB + 0#64)  8 = true := a64CanReadRange_stack  pol spB 32 0  rfl hhigh hspNw (by omega)
  have hrS8  : a64CanReadRange  pol (spB + 8#64)  8 = true := a64CanReadRange_stack  pol spB 32 8  rfl hhigh hspNw (by omega)
  have hrS16 : a64CanReadRange  pol (spB + 16#64) 8 = true := a64CanReadRange_stack  pol spB 32 16 rfl hhigh hspNw (by omega)
  cases st1 with
  | mk regs sp pc flags mem retAddr argSize steps halted log =>
    dsimp only at hnh hpc hspEq hsteps hret hx0 hx1 hx4 hx5 hx6 hx7 hcs htags hout
    subst hnh hpc hspEq hsteps hret
    apply exists_of_execSteps
    · apply execSteps_cons
      · apply step_addReg rfl rfc_dec_17
        · exact readRegZ_of_reg rfl hx0
        · exact readRegZ_of_reg rfl hx4
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 0#64) rfl rfc_dec_18
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrT0 (htags 0 (by omega))
      apply execSteps_cons
      · apply step_addReg rfl rfc_dec_19
        · exact readRegZ_step_ne rfl (readRegZ_step_ne rfl (readRegZ_of_reg rfl hx0))
        · exact readRegZ_step_ne rfl (readRegZ_step_ne rfl (readRegZ_of_reg rfl hx5))
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 8#64) rfl rfc_dec_20
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrT8 (htags 8 (by omega))
      apply execSteps_cons
      · apply step_addReg rfl rfc_dec_21
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx6
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 16#64) rfl rfc_dec_22
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrT16 (htags 16 (by omega))
      apply execSteps_cons
      · apply step_addReg rfl rfc_dec_23
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx7
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 24#64) rfl rfc_dec_24
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrT24 (htags 24 (by omega))
      apply execSteps_cons
      · apply step_eorReg rfl rfc_dec_25
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_writeRegZ_eq rfl rfl
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_writeRegZ_eq rfl rfl
      apply execSteps_cons
      · apply step_strU64 (addr := spB + 0#64) rfl rfc_dec_26 rfl hwS0
        exact readRegZ_writeRegZ_eq rfl rfl
      apply execSteps_cons
      · apply step_eorReg rfl rfc_dec_27
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_writeRegZ_eq rfl rfl
        · apply readRegZ_step_ne rfl
          exact readRegZ_writeRegZ_eq rfl rfl
      apply execSteps_cons
      · apply step_strU64 (addr := spB + 8#64) rfl rfc_dec_28 rfl hwS8
        exact readRegZ_writeRegZ_eq rfl rfl
      apply execSteps_cons
      · apply step_ldrU64 (addr := spB + 0#64) rfl rfc_dec_29 rfl hrS0
        rw [readMem64Le_writeMem64Le_slot_ne _ spB 32 0 8 _ hspNw (by omega) (by omega) (by omega),
            readMem64Le_writeMem64Le_eq]
      apply execSteps_cons
      · apply step_ldrU64 (addr := spB + 8#64) rfl rfc_dec_30 rfl hrS8
        rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_cons
      · apply step_orrReg rfl rfc_dec_31
        · apply readRegZ_step_ne rfl
          exact readRegZ_writeRegZ_eq rfl rfl
        · exact readRegZ_writeRegZ_eq rfl rfl
      apply execSteps_cons
      · apply step_strU64 (addr := spB + 16#64) rfl rfc_dec_32 rfl hwS16
        exact readRegZ_writeRegZ_eq rfl rfl
      apply execSteps_cons
      · exact step_movz rfl rfc_dec_33
      apply execSteps_cons
      · apply step_strU64 (addr := spB + 24#64) rfl rfc_dec_34 rfl hwS24
        exact readRegZ_writeRegZ_eq rfl rfl
      apply execSteps_one
      apply step_ldrU64 (addr := spB + 16#64) rfl rfc_dec_35 rfl hrS16
      rw [readMem64Le_writeMem64Le_slot_ne _ spB 32 16 24 _ hspNw (by omega) (by omega) (by omega),
          readMem64Le_writeMem64Le_eq]
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx1
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx4
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx5
      · dsimp only; exact writeRegZ_eq_nr rfl
      · dsimp only; rw [readMem64Le_writeMem64Le_eq]; rfl
      · intro s hs
        dsimp only
        have hge : 19 ≤ s.val := by
          simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
        exact hcs s hs
      · intro off hoff
        have hd' : DisjointRanges (init.regs regX1) 64 spB 32 := Or.symm hdStackOut
        dsimp only
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 32 24 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 32 16 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 32 8  _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 32 0  _ houtNw hspNw hoff (by omega) hd']
        exact hout off hoff

/-- End-to-end AArch64 machine-byte refinement theorem for `rfc8439_ct_verify_exec`
    directly over its exact 48 emitted 32-bit ARM64 instruction words (`192` bytes):
    - Exact return `0#64` iff `comp[0..16) == exp[0..16)`, else `-33` (`0xffffffffffffffdf#64`).
    - On match: `out[0..16)` preserved identically.
    - On mismatch: `out[0..16)` zeroed fail-closed (`0#64`, `0#64`).
    - Read-only `%tags[0..64)` untouched (`execA64ExtLogged_ro_preserved`).
    - Bounded steps (`≤ 48`), `sp` restored, AAPCS64 callee-saved registers preserved. -/
theorem rfc8439_ct_verify_a64_refines_spec (init : A64NRInit) (havoc : A64CalleeHavoc)
    (fuel : Nat) (hfuel : 48 ≤ fuel)
    (hsp : 32 ≤ init.sp.toNat)
    (htagsNw : NonWrapping (init.regs regX0) 64)
    (houtNw : NonWrapping (init.regs regX1) 64)
    (hdStackTags : DisjointRanges (init.sp - 32#64) 32 (init.regs regX0) 64)
    (hdStackOut : DisjointRanges (init.sp - 32#64) 32 (init.regs regX1) 64) :
    let pol := rfc8439MemPolicy init
    let compLo := readMem64Le init.stackMem0 (init.regs regX0 + 0#64)
    let compHi := readMem64Le init.stackMem0 (init.regs regX0 + 8#64)
    let expLo  := readMem64Le init.stackMem0 (init.regs regX0 + 16#64)
    let expHi  := readMem64Le init.stackMem0 (init.regs regX0 + 24#64)
    ∃ post,
      execA64ExtLogged pol [] havoc rfc8439CtVerifyBytes fuel (initA64NRState init) = some post ∧
      post.halted = true ∧
      post.steps ≤ 48 ∧
      post.regs regX0 = rfc8439CtVerifySpec compLo compHi expLo expHi ∧
      (compLo = expLo ∧ compHi = expHi →
        readMem64Le post.mem (init.regs regX1 + 0#64) = readMem64Le init.stackMem0 (init.regs regX1 + 0#64) ∧
        readMem64Le post.mem (init.regs regX1 + 8#64) = readMem64Le init.stackMem0 (init.regs regX1 + 8#64)) ∧
      (¬(compLo = expLo ∧ compHi = expHi) →
        readMem64Le post.mem (init.regs regX1 + 0#64) = 0#64 ∧
        readMem64Le post.mem (init.regs regX1 + 8#64) = 0#64) ∧
      a64CalleeSavedPreservedNR init post := by
  intro pol compLo compHi expLo expHi
  obtain ⟨st1, h1, hnh1, hpc1, hsp1, hst1, hret1, hx0_1, hx1_1, hx4_1, hx5_1, hx6_1, hx7_1, hcs1, htags1, hout1⟩ :=
    rfc_chunk1 init havoc hsp htagsNw houtNw hdStackTags hdStackOut
  obtain ⟨st2, h2, hnh2, hpc2, hsp2, hst2, hret2, hx1_2, hx4_2, hx5_2, hx13_2, hrc2, hcs2, hout2⟩ :=
    rfc_chunk2 init havoc st1 hsp htagsNw houtNw hdStackOut
      hnh1 hpc1 hsp1 hst1 hret1 hx0_1 hx1_1 hx4_1 hx5_1 hx6_1 hx7_1 hcs1 htags1 hout1
  have h12 : execSteps pol [] havoc rfc8439CtVerifyBytes 36 (initA64NRState init) = some st2 :=
    execSteps_add h1 h2
  let spB := init.sp - 32#64
  have hspB_toNat : spB.toNat = init.sp.toNat - 32 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 32 := by unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 32 := by change init.sp.toNat = spB.toNat + 32; omega
  have hrS24 : a64CanReadRange pol (spB + 24#64) 8 = true :=
    a64CanReadRange_stack pol spB 32 24 rfl hhigh hspNw (by omega)
  have hwS24 : a64CanWriteRange pol (spB + 24#64) 8 = true :=
    a64CanWriteRange_stack pol spB 32 24 rfl hhigh hspNw (by omega)
  have hwO0 : a64CanWriteRange pol (init.regs regX1 + 0#64) 8 = true :=
    a64CanWriteRange_region_second pol _ _ [] rfl rfl 0 houtNw (by dsimp only; omega)
  have hwO8 : a64CanWriteRange pol (init.regs regX1 + 8#64) 8 = true :=
    a64CanWriteRange_region_second pol _ _ [] rfl rfl 8 houtNw (by dsimp only; omega)
  have hspRestore : spB + BitVec.zeroExtend 64 32#12 = init.sp := by
    change (init.sp - BitVec.ofNat 64 32) + BitVec.ofNat 64 32 = init.sp
    exact bv64_sub_add_cancel
  let diff := (compLo ^^^ expLo) ||| (compHi ^^^ expHi)
  have hdiff_iff : diff = 0#64 ↔ (compLo = expLo ∧ compHi = expHi) := by
    dsimp only [diff]
    rw [bv_or_eq_zero_iff, bv_xor_eq_zero_iff, bv_xor_eq_zero_iff]
  cases st2 with
  | mk regs sp pc flags mem retAddr argSize steps halted log =>
    dsimp only at hnh2 hpc2 hsp2 hst2 hret2 hx1_2 hx4_2 hx5_2 hx13_2 hrc2 hcs2 hout2
    subst hnh2 hpc2 hsp2 hst2 hret2
    by_cases hmatch : compLo = expLo ∧ compHi = expHi
    · -- Branch 1: `diff = 0` -> `cbz` taken to `0x0b0` (176), 5 more steps (total 41)
      have hdiff0 : diff = 0#64 := hdiff_iff.mpr hmatch
      have hcbz_zero : readRegZ regs (r5 13) = 0#64 := by
        have h13 : readRegZ regs (r5 13) = regs regX13 := rfl
        rw [h13, hx13_2]
        exact hdiff0
      have htail : ∃ post,
          execSteps pol [] havoc rfc8439CtVerifyBytes 5
            { regs := regs, sp := spB, pc := 144#64, flags := flags, mem := mem,
              retAddr := init.retAddr, argSize := argSize, steps := 36, halted := false, log := log } = some post ∧
          post.halted = true ∧
          post.steps = 41 ∧
          post.sp = init.sp ∧
          post.regs regX0 = 0#64 ∧
          post.mem = mem ∧
          (∀ s ∈ a64CalleeSavedRegs, post.regs s = init.regs s) := by
        apply exists_of_execSteps
        · apply execSteps_cons
          · exact step_cbz_taken (dst := 176) rfl rfc_dec_36 hcbz_zero (by decide)
          apply execSteps_cons
          · exact step_ldrU64 (addr := spB + 24#64) rfl rfc_dec_44 rfl hrS24 hrc2
          apply execSteps_cons
          · exact step_orrReg rfl rfc_dec_45 (readRegZ_zr _) (readRegZ_writeRegZ_eq rfl rfl)
          apply execSteps_cons
          · exact step_addImm_sp rfl rfc_dec_46
          apply execSteps_one
          apply step_ret_lr rfl rfc_dec_47
          repeat (rw [writeRegZ_ne_b rfl])
          rw [hcs2 regLr (by simp [a64CalleeSavedRegs, regLr])]
          exact init.lrMatches
        · refine ⟨rfl, rfl, hspRestore, ?_, rfl, ?_⟩
          · dsimp only; rw [writeRegZ_eq_nr rfl]; rfl
          · intro s hs
            dsimp only
            have hge : 19 ≤ s.val := by
              simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
            exact hcs2 s hs
      obtain ⟨post, htail', hhalted', hsteps', hsp', hx0', hmem', hcs'⟩ := htail
      have hall := execSteps_add h12 htail'
      refine ⟨post, execSteps_to_execA64ExtLogged hall hhalted' fuel (by omega), hhalted', by omega, ?_, ?_, ?_, ⟨hcs', hsp'⟩⟩
      · simp only [rfc8439CtVerifySpec, hmatch.1, hmatch.2, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        exact hx0'
      · intro _; rw [hmem']
        exact ⟨hout2 0 (by omega), hout2 8 (by omega)⟩
      · intro hne; exact absurd hmatch hne
    · -- Branch 2: `diff ≠ 0` -> fallthrough, zeroes `out[0..16)`, returns `-33` (total 48 steps)
      have hdiffNe : diff ≠ 0#64 := fun h => hmatch (hdiff_iff.mp h)
      have hcbz_nz : readRegZ regs (r5 13) ≠ 0#64 := by
        have h13 : readRegZ regs (r5 13) = regs regX13 := rfl
        rw [h13, hx13_2]
        exact hdiffNe
      have htail : ∃ post,
          execSteps pol [] havoc rfc8439CtVerifyBytes 12
            { regs := regs, sp := spB, pc := 144#64, flags := flags, mem := mem,
              retAddr := init.retAddr, argSize := argSize, steps := 36, halted := false, log := log } = some post ∧
          post.halted = true ∧
          post.steps = 48 ∧
          post.sp = init.sp ∧
          post.regs regX0 = 0xffffffffffffffdf#64 ∧
          readMem64Le post.mem (init.regs regX1 + 0#64) = 0#64 ∧
          readMem64Le post.mem (init.regs regX1 + 8#64) = 0#64 ∧
          (∀ s ∈ a64CalleeSavedRegs, post.regs s = init.regs s) := by
        apply exists_of_execSteps
        · apply execSteps_cons
          · exact step_cbz_fallthrough rfl rfc_dec_36 hcbz_nz
          apply execSteps_cons
          · apply step_addReg rfl rfc_dec_37
            · exact readRegZ_of_reg rfl hx1_2
            · exact readRegZ_of_reg rfl hx4_2
          apply execSteps_cons
          · exact step_strU64 (addr := init.regs regX1 + 0#64) rfl rfc_dec_38
              (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hwO0
              (readRegZ_step_ne rfl (readRegZ_of_reg rfl hx4_2))
          apply execSteps_cons
          · apply step_addReg rfl rfc_dec_39
            · exact readRegZ_step_ne rfl (readRegZ_of_reg rfl hx1_2)
            · exact readRegZ_step_ne rfl (readRegZ_of_reg rfl hx5_2)
          apply execSteps_cons
          · exact step_strU64 (addr := init.regs regX1 + 8#64) rfl rfc_dec_40
              (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hwO8
              (readRegZ_step_ne rfl (readRegZ_step_ne rfl (readRegZ_of_reg rfl hx4_2)))
          apply execSteps_cons
          · exact step_movn rfl rfc_dec_41
          apply execSteps_cons
          · apply step_strU64 (addr := spB + 24#64) rfl rfc_dec_42 rfl hwS24
            exact readRegZ_writeRegZ_eq rfl rfl
          apply execSteps_cons
          · exact step_b (dst := 176) rfl rfc_dec_43 (by decide)
          apply execSteps_cons
          · apply step_ldrU64 (addr := spB + 24#64) rfl rfc_dec_44 rfl hrS24
            rw [readMem64Le_writeMem64Le_eq]
          apply execSteps_cons
          · exact step_orrReg rfl rfc_dec_45 (readRegZ_zr _) (readRegZ_writeRegZ_eq rfl rfl)
          apply execSteps_cons
          · exact step_addImm_sp rfl rfc_dec_46
          apply execSteps_one
          apply step_ret_lr rfl rfc_dec_47
          repeat (rw [writeRegZ_ne_b rfl])
          rw [hcs2 regLr (by simp [a64CalleeSavedRegs, regLr])]
          exact init.lrMatches
        · refine ⟨rfl, rfl, hspRestore, ?_, ?_, ?_, ?_⟩
          · dsimp only; rw [writeRegZ_eq_nr rfl]; rfl
          · dsimp only
            have hd' : DisjointRanges (init.regs regX1) 64 spB 32 := Or.symm hdStackOut
            rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 0 spB 32 24 _ houtNw hspNw (by omega) (by omega) hd']
            rw [readMem64Le_writeMem64Le_slot_ne _ (init.regs regX1) 64 0 8 _ houtNw (by omega) (by omega) (by omega)]
            rw [readMem64Le_writeMem64Le_eq]
          · dsimp only
            have hd' : DisjointRanges (init.regs regX1) 64 spB 32 := Or.symm hdStackOut
            rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 8 spB 32 24 _ houtNw hspNw (by omega) (by omega) hd']
            rw [readMem64Le_writeMem64Le_eq]
          · intro s hs
            dsimp only
            have hge : 19 ≤ s.val := by
              simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
            exact hcs2 s hs
      obtain ⟨post, htail', hhalted', hsteps', hsp', hx0', ho0', ho8', hcs'⟩ := htail
      have hall := execSteps_add h12 htail'
      have hspecNe : rfc8439CtVerifySpec compLo compHi expLo expHi = 0xffffffffffffffdf#64 := by
        unfold rfc8439CtVerifySpec
        have hf : (compLo == expLo && compHi == expHi) = false := by
          cases h1' : (compLo == expLo) <;> cases h2' : (compHi == expHi)
          · rfl
          · rfl
          · rfl
          · exfalso; exact hmatch ⟨eq_of_beq h1', eq_of_beq h2'⟩
        rw [hf]; rfl
      refine ⟨post, execSteps_to_execA64ExtLogged hall hhalted' fuel (by omega),
        hhalted', by omega, by rw [hx0', hspecNe], fun hm => absurd hm hmatch,
        fun _ => ⟨ho0', ho8'⟩, ⟨hcs', hsp'⟩⟩

/-! ============================================================================
    SECTION 3: Kernel 2 — `lms_ct_root_eq_exec` (98 words = 392 B, stack = 128 B)
    NIST SP 800-208 / RFC 8554 256-bit LMS Merkle Root Constant-Time Verification
    ============================================================================ -/

/-- Pure specification of `lms_ct_root_eq_exec`: returns `0` iff all 4 64-bit limbs of the
    computed 256-bit Merkle root equal the expected root, else `-33` (`0xffffffffffffffdf`). -/
def lmsCtRootEqSpec (c0 c1 c2 c3 e0 e1 e2 e3 : BitVec 64) : BitVec 64 :=
  if (c0 == e0) && (c1 == e1) && (c2 == e2) && (c3 == e3) then 0#64 else 0xffffffffffffffdf#64

-- === lms_ct_root_eq_exec (98 words, 392 B, blake3=da7f9f82b60f2b0cdb277734b00b36604f858ed010b276106177ce4e5048b46d) ===
def lmsCtRootEqWords : List UInt32 := [
  0xd10203ff, 0xd2800004, 0xd2800005, 0xd2800006, 0xd2800007, 0xd2800009,
  0xd280000a, 0xd280000b, 0xd280000c, 0xf90003ff, 0xf90007ff, 0xf9000bff,
  0xf9000fff, 0xf90013ff, 0xf90017ff, 0xf9001bff, 0xf9001fff, 0xf90023ff,
  0xf90027ff, 0xf9002bff, 0xf9002fff, 0xf90033ff, 0xf90037ff, 0xf9003bff,
  0xf9003fff, 0xd2800004, 0xd2800105, 0xd2800206, 0xd2800307, 0xd2800409,
  0xd280050a, 0xd280060b, 0xd280070c, 0x8b04000d, 0xf94001af, 0xf90003ef,
  0x8b05000d, 0xf94001af, 0xf90007ef, 0x8b06000d, 0xf94001af, 0xf9000bef,
  0x8b07000d, 0xf94001af, 0xf9000fef, 0x8b09000d, 0xf94001af, 0xf90013ef,
  0x8b0a000d, 0xf94001af, 0xf90017ef, 0x8b0b000d, 0xf94001af, 0xf9001bef,
  0x8b0c000d, 0xf94001af, 0xf9001fef, 0xf94003ed, 0xf94013ee, 0xca0e01af,
  0xf90023ef, 0xf94007ed, 0xf94017ee, 0xca0e01af, 0xf90027ef, 0xf9400bed,
  0xf9401bee, 0xca0e01af, 0xf9002bef, 0xf9400fed, 0xf9401fee, 0xca0e01af,
  0xf9002fef, 0xf94023ed, 0xf94027ee, 0xaa0e01af, 0xf90033ef, 0xf9402bed,
  0xf9402fee, 0xaa0e01af, 0xf90037ef, 0xf94033ed, 0xf94037ee, 0xaa0e01af,
  0xf9003bef, 0xd280000d, 0xf9003fed, 0xf9403bed, 0xb40000cd, 0x8b04002d,
  0xf90001a4, 0x9280040d, 0xf9003fed, 0x14000001, 0xf9403fed, 0xaa0d03e0,
  0x910203ff, 0xd65f03c0
]
def lmsCtRootEqBytes : List UInt8 := wordsToLeBytes lmsCtRootEqWords
private theorem lms_dec_0 : fetchDecodeA64Ext lmsCtRootEqBytes 0 = some (.base (.subImm (r5 31) (r5 31) 128#12)) := rfl
private theorem lms_dec_1 : fetchDecodeA64Ext lmsCtRootEqBytes 4 = some (.base (.movz (r5 4) 0#16 0)) := rfl
private theorem lms_dec_2 : fetchDecodeA64Ext lmsCtRootEqBytes 8 = some (.base (.movz (r5 5) 0#16 0)) := rfl
private theorem lms_dec_3 : fetchDecodeA64Ext lmsCtRootEqBytes 12 = some (.base (.movz (r5 6) 0#16 0)) := rfl
private theorem lms_dec_4 : fetchDecodeA64Ext lmsCtRootEqBytes 16 = some (.base (.movz (r5 7) 0#16 0)) := rfl
private theorem lms_dec_5 : fetchDecodeA64Ext lmsCtRootEqBytes 20 = some (.base (.movz (r5 9) 0#16 0)) := rfl
private theorem lms_dec_6 : fetchDecodeA64Ext lmsCtRootEqBytes 24 = some (.base (.movz (r5 10) 0#16 0)) := rfl
private theorem lms_dec_7 : fetchDecodeA64Ext lmsCtRootEqBytes 28 = some (.base (.movz (r5 11) 0#16 0)) := rfl
private theorem lms_dec_8 : fetchDecodeA64Ext lmsCtRootEqBytes 32 = some (.base (.movz (r5 12) 0#16 0)) := rfl
private theorem lms_dec_9 : fetchDecodeA64Ext lmsCtRootEqBytes 36 = some (.base (.strU64 (r5 31) (r5 31) 0#12)) := rfl
private theorem lms_dec_10 : fetchDecodeA64Ext lmsCtRootEqBytes 40 = some (.base (.strU64 (r5 31) (r5 31) 1#12)) := rfl
private theorem lms_dec_11 : fetchDecodeA64Ext lmsCtRootEqBytes 44 = some (.base (.strU64 (r5 31) (r5 31) 2#12)) := rfl
private theorem lms_dec_12 : fetchDecodeA64Ext lmsCtRootEqBytes 48 = some (.base (.strU64 (r5 31) (r5 31) 3#12)) := rfl
private theorem lms_dec_13 : fetchDecodeA64Ext lmsCtRootEqBytes 52 = some (.base (.strU64 (r5 31) (r5 31) 4#12)) := rfl
private theorem lms_dec_14 : fetchDecodeA64Ext lmsCtRootEqBytes 56 = some (.base (.strU64 (r5 31) (r5 31) 5#12)) := rfl
private theorem lms_dec_15 : fetchDecodeA64Ext lmsCtRootEqBytes 60 = some (.base (.strU64 (r5 31) (r5 31) 6#12)) := rfl
private theorem lms_dec_16 : fetchDecodeA64Ext lmsCtRootEqBytes 64 = some (.base (.strU64 (r5 31) (r5 31) 7#12)) := rfl
private theorem lms_dec_17 : fetchDecodeA64Ext lmsCtRootEqBytes 68 = some (.base (.strU64 (r5 31) (r5 31) 8#12)) := rfl
private theorem lms_dec_18 : fetchDecodeA64Ext lmsCtRootEqBytes 72 = some (.base (.strU64 (r5 31) (r5 31) 9#12)) := rfl
private theorem lms_dec_19 : fetchDecodeA64Ext lmsCtRootEqBytes 76 = some (.base (.strU64 (r5 31) (r5 31) 10#12)) := rfl
private theorem lms_dec_20 : fetchDecodeA64Ext lmsCtRootEqBytes 80 = some (.base (.strU64 (r5 31) (r5 31) 11#12)) := rfl
private theorem lms_dec_21 : fetchDecodeA64Ext lmsCtRootEqBytes 84 = some (.base (.strU64 (r5 31) (r5 31) 12#12)) := rfl
private theorem lms_dec_22 : fetchDecodeA64Ext lmsCtRootEqBytes 88 = some (.base (.strU64 (r5 31) (r5 31) 13#12)) := rfl
private theorem lms_dec_23 : fetchDecodeA64Ext lmsCtRootEqBytes 92 = some (.base (.strU64 (r5 31) (r5 31) 14#12)) := rfl
private theorem lms_dec_24 : fetchDecodeA64Ext lmsCtRootEqBytes 96 = some (.base (.strU64 (r5 31) (r5 31) 15#12)) := rfl
private theorem lms_dec_25 : fetchDecodeA64Ext lmsCtRootEqBytes 100 = some (.base (.movz (r5 4) 0#16 0)) := rfl
private theorem lms_dec_26 : fetchDecodeA64Ext lmsCtRootEqBytes 104 = some (.base (.movz (r5 5) 8#16 0)) := rfl
private theorem lms_dec_27 : fetchDecodeA64Ext lmsCtRootEqBytes 108 = some (.base (.movz (r5 6) 16#16 0)) := rfl
private theorem lms_dec_28 : fetchDecodeA64Ext lmsCtRootEqBytes 112 = some (.base (.movz (r5 7) 24#16 0)) := rfl
private theorem lms_dec_29 : fetchDecodeA64Ext lmsCtRootEqBytes 116 = some (.base (.movz (r5 9) 32#16 0)) := rfl
private theorem lms_dec_30 : fetchDecodeA64Ext lmsCtRootEqBytes 120 = some (.base (.movz (r5 10) 40#16 0)) := rfl
private theorem lms_dec_31 : fetchDecodeA64Ext lmsCtRootEqBytes 124 = some (.base (.movz (r5 11) 48#16 0)) := rfl
private theorem lms_dec_32 : fetchDecodeA64Ext lmsCtRootEqBytes 128 = some (.base (.movz (r5 12) 56#16 0)) := rfl
private theorem lms_dec_33 : fetchDecodeA64Ext lmsCtRootEqBytes 132 = some (.base (.addReg (r5 13) (r5 0) (r5 4))) := rfl
private theorem lms_dec_34 : fetchDecodeA64Ext lmsCtRootEqBytes 136 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem lms_dec_35 : fetchDecodeA64Ext lmsCtRootEqBytes 140 = some (.base (.strU64 (r5 15) (r5 31) 0#12)) := rfl
private theorem lms_dec_36 : fetchDecodeA64Ext lmsCtRootEqBytes 144 = some (.base (.addReg (r5 13) (r5 0) (r5 5))) := rfl
private theorem lms_dec_37 : fetchDecodeA64Ext lmsCtRootEqBytes 148 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem lms_dec_38 : fetchDecodeA64Ext lmsCtRootEqBytes 152 = some (.base (.strU64 (r5 15) (r5 31) 1#12)) := rfl
private theorem lms_dec_39 : fetchDecodeA64Ext lmsCtRootEqBytes 156 = some (.base (.addReg (r5 13) (r5 0) (r5 6))) := rfl
private theorem lms_dec_40 : fetchDecodeA64Ext lmsCtRootEqBytes 160 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem lms_dec_41 : fetchDecodeA64Ext lmsCtRootEqBytes 164 = some (.base (.strU64 (r5 15) (r5 31) 2#12)) := rfl
private theorem lms_dec_42 : fetchDecodeA64Ext lmsCtRootEqBytes 168 = some (.base (.addReg (r5 13) (r5 0) (r5 7))) := rfl
private theorem lms_dec_43 : fetchDecodeA64Ext lmsCtRootEqBytes 172 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem lms_dec_44 : fetchDecodeA64Ext lmsCtRootEqBytes 176 = some (.base (.strU64 (r5 15) (r5 31) 3#12)) := rfl
private theorem lms_dec_45 : fetchDecodeA64Ext lmsCtRootEqBytes 180 = some (.base (.addReg (r5 13) (r5 0) (r5 9))) := rfl
private theorem lms_dec_46 : fetchDecodeA64Ext lmsCtRootEqBytes 184 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem lms_dec_47 : fetchDecodeA64Ext lmsCtRootEqBytes 188 = some (.base (.strU64 (r5 15) (r5 31) 4#12)) := rfl
private theorem lms_dec_48 : fetchDecodeA64Ext lmsCtRootEqBytes 192 = some (.base (.addReg (r5 13) (r5 0) (r5 10))) := rfl
private theorem lms_dec_49 : fetchDecodeA64Ext lmsCtRootEqBytes 196 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem lms_dec_50 : fetchDecodeA64Ext lmsCtRootEqBytes 200 = some (.base (.strU64 (r5 15) (r5 31) 5#12)) := rfl
private theorem lms_dec_51 : fetchDecodeA64Ext lmsCtRootEqBytes 204 = some (.base (.addReg (r5 13) (r5 0) (r5 11))) := rfl
private theorem lms_dec_52 : fetchDecodeA64Ext lmsCtRootEqBytes 208 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem lms_dec_53 : fetchDecodeA64Ext lmsCtRootEqBytes 212 = some (.base (.strU64 (r5 15) (r5 31) 6#12)) := rfl
private theorem lms_dec_54 : fetchDecodeA64Ext lmsCtRootEqBytes 216 = some (.base (.addReg (r5 13) (r5 0) (r5 12))) := rfl
private theorem lms_dec_55 : fetchDecodeA64Ext lmsCtRootEqBytes 220 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem lms_dec_56 : fetchDecodeA64Ext lmsCtRootEqBytes 224 = some (.base (.strU64 (r5 15) (r5 31) 7#12)) := rfl
private theorem lms_dec_57 : fetchDecodeA64Ext lmsCtRootEqBytes 228 = some (.base (.ldrU64 (r5 13) (r5 31) 0#12)) := rfl
private theorem lms_dec_58 : fetchDecodeA64Ext lmsCtRootEqBytes 232 = some (.base (.ldrU64 (r5 14) (r5 31) 4#12)) := rfl
private theorem lms_dec_59 : fetchDecodeA64Ext lmsCtRootEqBytes 236 = some (.base (.eorReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem lms_dec_60 : fetchDecodeA64Ext lmsCtRootEqBytes 240 = some (.base (.strU64 (r5 15) (r5 31) 8#12)) := rfl
private theorem lms_dec_61 : fetchDecodeA64Ext lmsCtRootEqBytes 244 = some (.base (.ldrU64 (r5 13) (r5 31) 1#12)) := rfl
private theorem lms_dec_62 : fetchDecodeA64Ext lmsCtRootEqBytes 248 = some (.base (.ldrU64 (r5 14) (r5 31) 5#12)) := rfl
private theorem lms_dec_63 : fetchDecodeA64Ext lmsCtRootEqBytes 252 = some (.base (.eorReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem lms_dec_64 : fetchDecodeA64Ext lmsCtRootEqBytes 256 = some (.base (.strU64 (r5 15) (r5 31) 9#12)) := rfl
private theorem lms_dec_65 : fetchDecodeA64Ext lmsCtRootEqBytes 260 = some (.base (.ldrU64 (r5 13) (r5 31) 2#12)) := rfl
private theorem lms_dec_66 : fetchDecodeA64Ext lmsCtRootEqBytes 264 = some (.base (.ldrU64 (r5 14) (r5 31) 6#12)) := rfl
private theorem lms_dec_67 : fetchDecodeA64Ext lmsCtRootEqBytes 268 = some (.base (.eorReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem lms_dec_68 : fetchDecodeA64Ext lmsCtRootEqBytes 272 = some (.base (.strU64 (r5 15) (r5 31) 10#12)) := rfl
private theorem lms_dec_69 : fetchDecodeA64Ext lmsCtRootEqBytes 276 = some (.base (.ldrU64 (r5 13) (r5 31) 3#12)) := rfl
private theorem lms_dec_70 : fetchDecodeA64Ext lmsCtRootEqBytes 280 = some (.base (.ldrU64 (r5 14) (r5 31) 7#12)) := rfl
private theorem lms_dec_71 : fetchDecodeA64Ext lmsCtRootEqBytes 284 = some (.base (.eorReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem lms_dec_72 : fetchDecodeA64Ext lmsCtRootEqBytes 288 = some (.base (.strU64 (r5 15) (r5 31) 11#12)) := rfl
private theorem lms_dec_73 : fetchDecodeA64Ext lmsCtRootEqBytes 292 = some (.base (.ldrU64 (r5 13) (r5 31) 8#12)) := rfl
private theorem lms_dec_74 : fetchDecodeA64Ext lmsCtRootEqBytes 296 = some (.base (.ldrU64 (r5 14) (r5 31) 9#12)) := rfl
private theorem lms_dec_75 : fetchDecodeA64Ext lmsCtRootEqBytes 300 = some (.base (.orrReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem lms_dec_76 : fetchDecodeA64Ext lmsCtRootEqBytes 304 = some (.base (.strU64 (r5 15) (r5 31) 12#12)) := rfl
private theorem lms_dec_77 : fetchDecodeA64Ext lmsCtRootEqBytes 308 = some (.base (.ldrU64 (r5 13) (r5 31) 10#12)) := rfl
private theorem lms_dec_78 : fetchDecodeA64Ext lmsCtRootEqBytes 312 = some (.base (.ldrU64 (r5 14) (r5 31) 11#12)) := rfl
private theorem lms_dec_79 : fetchDecodeA64Ext lmsCtRootEqBytes 316 = some (.base (.orrReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem lms_dec_80 : fetchDecodeA64Ext lmsCtRootEqBytes 320 = some (.base (.strU64 (r5 15) (r5 31) 13#12)) := rfl
private theorem lms_dec_81 : fetchDecodeA64Ext lmsCtRootEqBytes 324 = some (.base (.ldrU64 (r5 13) (r5 31) 12#12)) := rfl
private theorem lms_dec_82 : fetchDecodeA64Ext lmsCtRootEqBytes 328 = some (.base (.ldrU64 (r5 14) (r5 31) 13#12)) := rfl
private theorem lms_dec_83 : fetchDecodeA64Ext lmsCtRootEqBytes 332 = some (.base (.orrReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem lms_dec_84 : fetchDecodeA64Ext lmsCtRootEqBytes 336 = some (.base (.strU64 (r5 15) (r5 31) 14#12)) := rfl
private theorem lms_dec_85 : fetchDecodeA64Ext lmsCtRootEqBytes 340 = some (.base (.movz (r5 13) 0#16 0)) := rfl
private theorem lms_dec_86 : fetchDecodeA64Ext lmsCtRootEqBytes 344 = some (.base (.strU64 (r5 13) (r5 31) 15#12)) := rfl
private theorem lms_dec_87 : fetchDecodeA64Ext lmsCtRootEqBytes 348 = some (.base (.ldrU64 (r5 13) (r5 31) 14#12)) := rfl
private theorem lms_dec_88 : fetchDecodeA64Ext lmsCtRootEqBytes 352 = some (.base (.cbz (r5 13) 6#19)) := rfl
private theorem lms_dec_89 : fetchDecodeA64Ext lmsCtRootEqBytes 356 = some (.base (.addReg (r5 13) (r5 1) (r5 4))) := rfl
private theorem lms_dec_90 : fetchDecodeA64Ext lmsCtRootEqBytes 360 = some (.base (.strU64 (r5 4) (r5 13) 0#12)) := rfl
private theorem lms_dec_91 : fetchDecodeA64Ext lmsCtRootEqBytes 364 = some (.base (.movn (r5 13) 32#16 0)) := rfl
private theorem lms_dec_92 : fetchDecodeA64Ext lmsCtRootEqBytes 368 = some (.base (.strU64 (r5 13) (r5 31) 15#12)) := rfl
private theorem lms_dec_93 : fetchDecodeA64Ext lmsCtRootEqBytes 372 = some (.b 1#26) := rfl
private theorem lms_dec_94 : fetchDecodeA64Ext lmsCtRootEqBytes 376 = some (.base (.ldrU64 (r5 13) (r5 31) 15#12)) := rfl
private theorem lms_dec_95 : fetchDecodeA64Ext lmsCtRootEqBytes 380 = some (.base (.orrReg (r5 0) (r5 31) (r5 13))) := rfl
private theorem lms_dec_96 : fetchDecodeA64Ext lmsCtRootEqBytes 384 = some (.base (.addImm (r5 31) (r5 31) 128#12)) := rfl
private theorem lms_dec_97 : fetchDecodeA64Ext lmsCtRootEqBytes 388 = some (.base (.ret (r5 30))) := rfl

/-- Memory policy for `lms_ct_root_eq_exec`: 128 B stack frame `[sp - 128, sp)`,
    read-only 64 B `%roots` buffer (`x0`), writable 64 B `%out` buffer (`x1`). -/
def lmsCtRootEqMemPolicy (init : A64NRInit) : A64MemPolicy :=
  { stackLow  := init.sp - 128#64
    stackHigh := init.sp
    regions   := [ { base := init.regs regX0, len := 64, writable := false },
                   { base := init.regs regX1, len := 64, writable := true } ] }

/-- Chunk 1 of `lms_ct_root_eq_exec` (insts 0..32): prologue, zero-init 16 stack slots, 8 offsets. -/
private theorem lms_chunk1 (init : A64NRInit) (havoc : A64CalleeHavoc)
    (hsp : 128 ≤ init.sp.toNat)
    (hrootsNw : NonWrapping (init.regs regX0) 64)
    (houtNw : NonWrapping (init.regs regX1) 64)
    (hdStackRoots : DisjointRanges (init.sp - 128#64) 128 (init.regs regX0) 64)
    (hdStackOut : DisjointRanges (init.sp - 128#64) 128 (init.regs regX1) 64) :
    let pol := lmsCtRootEqMemPolicy init
    let spB := init.sp - 128#64
    ∃ st1,
      execSteps pol [] havoc lmsCtRootEqBytes 33 (initA64NRState init) = some st1 ∧
      st1.halted = false ∧
      st1.pc = 132#64 ∧
      st1.sp = spB ∧
      st1.steps = 33 ∧
      st1.retAddr = init.retAddr ∧
      st1.regs regX0 = init.regs regX0 ∧
      st1.regs regX1 = init.regs regX1 ∧
      st1.regs regX4 = 0#64 ∧
      st1.regs regX5 = 8#64 ∧
      st1.regs regX6 = 16#64 ∧
      st1.regs regX7 = 24#64 ∧
      st1.regs regX9 = 32#64 ∧
      st1.regs regX10 = 40#64 ∧
      st1.regs regX11 = 48#64 ∧
      st1.regs regX12 = 56#64 ∧
      (∀ s ∈ a64CalleeSavedRegs, st1.regs s = init.regs s) ∧
      (∀ off, off + 8 ≤ 64 →
        readMem64Le st1.mem (init.regs regX0 + BitVec.ofNat 64 off) =
        readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 off)) ∧
      (∀ off, off + 8 ≤ 64 →
        readMem64Le st1.mem (init.regs regX1 + BitVec.ofNat 64 off) =
        readMem64Le init.stackMem0 (init.regs regX1 + BitVec.ofNat 64 off)) := by
  intro pol spB
  have hspB_toNat : spB.toNat = init.sp.toNat - 128 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 128 := by unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 128 := by change init.sp.toNat = spB.toNat + 128; omega
  have hst0 : a64CanWriteRange pol (spB + 0#64) 8 = true := a64CanWriteRange_stack pol spB 128 0 rfl hhigh hspNw (by omega)
  have hst1 : a64CanWriteRange pol (spB + 8#64) 8 = true := a64CanWriteRange_stack pol spB 128 8 rfl hhigh hspNw (by omega)
  have hst2 : a64CanWriteRange pol (spB + 16#64) 8 = true := a64CanWriteRange_stack pol spB 128 16 rfl hhigh hspNw (by omega)
  have hst3 : a64CanWriteRange pol (spB + 24#64) 8 = true := a64CanWriteRange_stack pol spB 128 24 rfl hhigh hspNw (by omega)
  have hst4 : a64CanWriteRange pol (spB + 32#64) 8 = true := a64CanWriteRange_stack pol spB 128 32 rfl hhigh hspNw (by omega)
  have hst5 : a64CanWriteRange pol (spB + 40#64) 8 = true := a64CanWriteRange_stack pol spB 128 40 rfl hhigh hspNw (by omega)
  have hst6 : a64CanWriteRange pol (spB + 48#64) 8 = true := a64CanWriteRange_stack pol spB 128 48 rfl hhigh hspNw (by omega)
  have hst7 : a64CanWriteRange pol (spB + 56#64) 8 = true := a64CanWriteRange_stack pol spB 128 56 rfl hhigh hspNw (by omega)
  have hst8 : a64CanWriteRange pol (spB + 64#64) 8 = true := a64CanWriteRange_stack pol spB 128 64 rfl hhigh hspNw (by omega)
  have hst9 : a64CanWriteRange pol (spB + 72#64) 8 = true := a64CanWriteRange_stack pol spB 128 72 rfl hhigh hspNw (by omega)
  have hst10 : a64CanWriteRange pol (spB + 80#64) 8 = true := a64CanWriteRange_stack pol spB 128 80 rfl hhigh hspNw (by omega)
  have hst11 : a64CanWriteRange pol (spB + 88#64) 8 = true := a64CanWriteRange_stack pol spB 128 88 rfl hhigh hspNw (by omega)
  have hst12 : a64CanWriteRange pol (spB + 96#64) 8 = true := a64CanWriteRange_stack pol spB 128 96 rfl hhigh hspNw (by omega)
  have hst13 : a64CanWriteRange pol (spB + 104#64) 8 = true := a64CanWriteRange_stack pol spB 128 104 rfl hhigh hspNw (by omega)
  have hst14 : a64CanWriteRange pol (spB + 112#64) 8 = true := a64CanWriteRange_stack pol spB 128 112 rfl hhigh hspNw (by omega)
  have hst15 : a64CanWriteRange pol (spB + 120#64) 8 = true := a64CanWriteRange_stack pol spB 128 120 rfl hhigh hspNw (by omega)
  unfold initA64NRState
  apply exists_of_execSteps
  · apply execSteps_cons; · exact step_subImm_sp rfl lms_dec_0
    apply execSteps_cons; · exact step_movz rfl lms_dec_1
    apply execSteps_cons; · exact step_movz rfl lms_dec_2
    apply execSteps_cons; · exact step_movz rfl lms_dec_3
    apply execSteps_cons; · exact step_movz rfl lms_dec_4
    apply execSteps_cons; · exact step_movz rfl lms_dec_5
    apply execSteps_cons; · exact step_movz rfl lms_dec_6
    apply execSteps_cons; · exact step_movz rfl lms_dec_7
    apply execSteps_cons; · exact step_movz rfl lms_dec_8
    apply execSteps_cons; · exact step_strU64 (addr := spB + 0#64) rfl lms_dec_9 rfl hst0 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 8#64) rfl lms_dec_10 rfl hst1 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 16#64) rfl lms_dec_11 rfl hst2 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 24#64) rfl lms_dec_12 rfl hst3 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 32#64) rfl lms_dec_13 rfl hst4 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 40#64) rfl lms_dec_14 rfl hst5 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 48#64) rfl lms_dec_15 rfl hst6 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 56#64) rfl lms_dec_16 rfl hst7 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 64#64) rfl lms_dec_17 rfl hst8 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 72#64) rfl lms_dec_18 rfl hst9 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 80#64) rfl lms_dec_19 rfl hst10 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 88#64) rfl lms_dec_20 rfl hst11 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 96#64) rfl lms_dec_21 rfl hst12 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 104#64) rfl lms_dec_22 rfl hst13 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 112#64) rfl lms_dec_23 rfl hst14 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 120#64) rfl lms_dec_24 rfl hst15 rfl
    apply execSteps_cons; · exact step_movz rfl lms_dec_25
    apply execSteps_cons; · exact step_movz rfl lms_dec_26
    apply execSteps_cons; · exact step_movz rfl lms_dec_27
    apply execSteps_cons; · exact step_movz rfl lms_dec_28
    apply execSteps_cons; · exact step_movz rfl lms_dec_29
    apply execSteps_cons; · exact step_movz rfl lms_dec_30
    apply execSteps_cons; · exact step_movz rfl lms_dec_31
    apply execSteps_one;  exact step_movz rfl lms_dec_32
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; repeat (rw [writeRegZ_ne_b rfl])
    · dsimp only; repeat (rw [writeRegZ_ne_b rfl])
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_eq_nr rfl]; rfl
    · intro s hs
      dsimp only
      have hge : 19 ≤ s.val := by
        simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
    · intro off hoff
      have hd' : DisjointRanges (init.regs regX0) 64 spB 128 := Or.symm hdStackRoots
      dsimp only
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 120 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 112 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 104 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 96 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 88 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 80 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 72 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 64 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 56 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 48 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 40 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 32 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 24 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 16 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 8 _ hrootsNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 0 _ hrootsNw hspNw hoff (by omega) hd']
    · intro off hoff
      have hd' : DisjointRanges (init.regs regX1) 64 spB 128 := Or.symm hdStackOut
      dsimp only
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 120 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 112 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 104 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 96 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 88 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 80 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 72 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 64 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 56 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 48 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 40 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 32 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 24 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 16 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 8 _ houtNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 0 _ houtNw hspNw hoff (by omega) hd']

/-- Chunk 2 of `lms_ct_root_eq_exec` (insts 33..56): load 8 64-bit limbs from `%roots` to stack. -/
private theorem lms_chunk2 (init : A64NRInit) (havoc : A64CalleeHavoc)
    (st1 : A64NRState)
    (hsp : 128 ≤ init.sp.toNat)
    (hrootsNw : NonWrapping (init.regs regX0) 64)
    (houtNw : NonWrapping (init.regs regX1) 64)
    (hdStackRoots : DisjointRanges (init.sp - 128#64) 128 (init.regs regX0) 64)
    (hdStackOut : DisjointRanges (init.sp - 128#64) 128 (init.regs regX1) 64)
    (hnh : st1.halted = false) (hpc : st1.pc = 132#64) (hspEq : st1.sp = init.sp - 128#64)
    (hsteps : st1.steps = 33) (hret : st1.retAddr = init.retAddr)
    (hx0 : st1.regs regX0 = init.regs regX0) (hx1 : st1.regs regX1 = init.regs regX1)
    (hx4 : st1.regs regX4 = 0#64) (hx5 : st1.regs regX5 = 8#64)
    (hx6 : st1.regs regX6 = 16#64) (hx7 : st1.regs regX7 = 24#64)
    (hx9 : st1.regs regX9 = 32#64) (hx10 : st1.regs regX10 = 40#64)
    (hx11 : st1.regs regX11 = 48#64) (hx12 : st1.regs regX12 = 56#64)
    (hcs : ∀ s ∈ a64CalleeSavedRegs, st1.regs s = init.regs s)
    (hroots : ∀ off, off + 8 ≤ 64 →
      readMem64Le st1.mem (init.regs regX0 + BitVec.ofNat 64 off) =
      readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 off))
    (hout : ∀ off, off + 8 ≤ 64 →
      readMem64Le st1.mem (init.regs regX1 + BitVec.ofNat 64 off) =
      readMem64Le init.stackMem0 (init.regs regX1 + BitVec.ofNat 64 off)) :
    let pol := lmsCtRootEqMemPolicy init
    let spB := init.sp - 128#64
    ∃ st2,
      execSteps pol [] havoc lmsCtRootEqBytes 24 st1 = some st2 ∧
      st2.halted = false ∧
      st2.pc = 228#64 ∧
      st2.sp = spB ∧
      st2.steps = 57 ∧
      st2.retAddr = init.retAddr ∧
      st2.regs regX1 = init.regs regX1 ∧
      st2.regs regX4 = 0#64 ∧
      readMem64Le st2.mem (spB + 0#64)  = readMem64Le init.stackMem0 (init.regs regX0 + 0#64) ∧
      readMem64Le st2.mem (spB + 8#64)  = readMem64Le init.stackMem0 (init.regs regX0 + 8#64) ∧
      readMem64Le st2.mem (spB + 16#64) = readMem64Le init.stackMem0 (init.regs regX0 + 16#64) ∧
      readMem64Le st2.mem (spB + 24#64) = readMem64Le init.stackMem0 (init.regs regX0 + 24#64) ∧
      readMem64Le st2.mem (spB + 32#64) = readMem64Le init.stackMem0 (init.regs regX0 + 32#64) ∧
      readMem64Le st2.mem (spB + 40#64) = readMem64Le init.stackMem0 (init.regs regX0 + 40#64) ∧
      readMem64Le st2.mem (spB + 48#64) = readMem64Le init.stackMem0 (init.regs regX0 + 48#64) ∧
      readMem64Le st2.mem (spB + 56#64) = readMem64Le init.stackMem0 (init.regs regX0 + 56#64) ∧
      (∀ s ∈ a64CalleeSavedRegs, st2.regs s = init.regs s) ∧
      (∀ off, off + 8 ≤ 64 →
        readMem64Le st2.mem (init.regs regX1 + BitVec.ofNat 64 off) =
        readMem64Le init.stackMem0 (init.regs regX1 + BitVec.ofNat 64 off)) := by
  intro pol spB
  have hspB_toNat : spB.toNat = init.sp.toNat - 128 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 128 := by unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 128 := by change init.sp.toNat = spB.toNat + 128; omega
  have hdR : DisjointRanges (init.regs regX0) 64 spB 128 := Or.symm hdStackRoots
  have hrR0 : a64CanReadRange pol (init.regs regX0 + 0#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 0 hrootsNw (by dsimp only; omega)
  have hrR1 : a64CanReadRange pol (init.regs regX0 + 8#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 8 hrootsNw (by dsimp only; omega)
  have hrR2 : a64CanReadRange pol (init.regs regX0 + 16#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 16 hrootsNw (by dsimp only; omega)
  have hrR3 : a64CanReadRange pol (init.regs regX0 + 24#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 24 hrootsNw (by dsimp only; omega)
  have hrR4 : a64CanReadRange pol (init.regs regX0 + 32#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 32 hrootsNw (by dsimp only; omega)
  have hrR5 : a64CanReadRange pol (init.regs regX0 + 40#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 40 hrootsNw (by dsimp only; omega)
  have hrR6 : a64CanReadRange pol (init.regs regX0 + 48#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 48 hrootsNw (by dsimp only; omega)
  have hrR7 : a64CanReadRange pol (init.regs regX0 + 56#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 56 hrootsNw (by dsimp only; omega)
  have hwS0 : a64CanWriteRange pol (spB + 0#64) 8 = true := a64CanWriteRange_stack pol spB 128 0 rfl hhigh hspNw (by omega)
  have hwS1 : a64CanWriteRange pol (spB + 8#64) 8 = true := a64CanWriteRange_stack pol spB 128 8 rfl hhigh hspNw (by omega)
  have hwS2 : a64CanWriteRange pol (spB + 16#64) 8 = true := a64CanWriteRange_stack pol spB 128 16 rfl hhigh hspNw (by omega)
  have hwS3 : a64CanWriteRange pol (spB + 24#64) 8 = true := a64CanWriteRange_stack pol spB 128 24 rfl hhigh hspNw (by omega)
  have hwS4 : a64CanWriteRange pol (spB + 32#64) 8 = true := a64CanWriteRange_stack pol spB 128 32 rfl hhigh hspNw (by omega)
  have hwS5 : a64CanWriteRange pol (spB + 40#64) 8 = true := a64CanWriteRange_stack pol spB 128 40 rfl hhigh hspNw (by omega)
  have hwS6 : a64CanWriteRange pol (spB + 48#64) 8 = true := a64CanWriteRange_stack pol spB 128 48 rfl hhigh hspNw (by omega)
  have hwS7 : a64CanWriteRange pol (spB + 56#64) 8 = true := a64CanWriteRange_stack pol spB 128 56 rfl hhigh hspNw (by omega)
  cases st1 with
  | mk regs sp pc flags mem retAddr argSize steps halted log =>
    dsimp only at hnh hpc hspEq hsteps hret hx0 hx1 hx4 hx5 hx6 hx7 hx9 hx10 hx11 hx12 hcs hroots hout
    subst hnh hpc hspEq hsteps hret
    apply exists_of_execSteps
    ·
      apply execSteps_cons
      · apply step_addReg rfl lms_dec_33
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx4
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 0#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 0#64)) rfl lms_dec_34
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrR0
          (by exact hroots 0 (by omega))
      apply execSteps_cons
      · exact step_strU64 (addr := spB + 0#64) rfl lms_dec_35 rfl hwS0
          (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl lms_dec_36
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx5
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 8#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 8#64)) rfl lms_dec_37
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrR1
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 8 spB 128 0 _ hrootsNw hspNw (by omega) (by omega) hdR]
              exact hroots 8 (by omega))
      apply execSteps_cons
      · exact step_strU64 (addr := spB + 8#64) rfl lms_dec_38 rfl hwS1
          (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl lms_dec_39
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx6
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 16#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 16#64)) rfl lms_dec_40
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrR2
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 16 spB 128 8 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 16 spB 128 0 _ hrootsNw hspNw (by omega) (by omega) hdR]
              exact hroots 16 (by omega))
      apply execSteps_cons
      · exact step_strU64 (addr := spB + 16#64) rfl lms_dec_41 rfl hwS2
          (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl lms_dec_42
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx7
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 24#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 24#64)) rfl lms_dec_43
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrR3
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 24 spB 128 16 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 24 spB 128 8 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 24 spB 128 0 _ hrootsNw hspNw (by omega) (by omega) hdR]
              exact hroots 24 (by omega))
      apply execSteps_cons
      · exact step_strU64 (addr := spB + 24#64) rfl lms_dec_44 rfl hwS3
          (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl lms_dec_45
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx9
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 32#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 32#64)) rfl lms_dec_46
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrR4
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 32 spB 128 24 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 32 spB 128 16 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 32 spB 128 8 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 32 spB 128 0 _ hrootsNw hspNw (by omega) (by omega) hdR]
              exact hroots 32 (by omega))
      apply execSteps_cons
      · exact step_strU64 (addr := spB + 32#64) rfl lms_dec_47 rfl hwS4
          (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl lms_dec_48
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx10
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 40#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 40#64)) rfl lms_dec_49
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrR5
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 40 spB 128 32 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 40 spB 128 24 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 40 spB 128 16 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 40 spB 128 8 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 40 spB 128 0 _ hrootsNw hspNw (by omega) (by omega) hdR]
              exact hroots 40 (by omega))
      apply execSteps_cons
      · exact step_strU64 (addr := spB + 40#64) rfl lms_dec_50 rfl hwS5
          (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl lms_dec_51
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx11
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 48#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 48#64)) rfl lms_dec_52
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrR6
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 48 spB 128 40 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 48 spB 128 32 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 48 spB 128 24 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 48 spB 128 16 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 48 spB 128 8 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 48 spB 128 0 _ hrootsNw hspNw (by omega) (by omega) hdR]
              exact hroots 48 (by omega))
      apply execSteps_cons
      · exact step_strU64 (addr := spB + 48#64) rfl lms_dec_53 rfl hwS6
          (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl lms_dec_54
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx12
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 56#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 56#64)) rfl lms_dec_55
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrR7
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 128 48 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 128 40 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 128 32 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 128 24 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 128 16 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 128 8 _ hrootsNw hspNw (by omega) (by omega) hdR]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 128 0 _ hrootsNw hspNw (by omega) (by omega) hdR]
              exact hroots 56 (by omega))
      apply execSteps_one
      exact step_strU64 (addr := spB + 56#64) rfl lms_dec_56 rfl hwS7
          (readRegZ_writeRegZ_eq rfl rfl)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx1
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx4
      · dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 0 56 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 0 48 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 0 40 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 0 32 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 0 24 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 0 16 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 0 8 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
      · dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 8 56 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 8 48 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 8 40 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 8 32 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 8 24 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 8 16 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
      · dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 16 56 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 16 48 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 16 40 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 16 32 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 16 24 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
      · dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 24 56 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 24 48 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 24 40 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 24 32 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
      · dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 32 56 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 32 48 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 32 40 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
      · dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 40 56 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 40 48 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
      · dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 48 56 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
      · dsimp only; rw [readMem64Le_writeMem64Le_eq]
      · intro s hs
        dsimp only
        have hge : 19 ≤ s.val := by
          simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
        exact hcs s hs
      · intro off hoff
        have hd' : DisjointRanges (init.regs regX1) 64 spB 128 := Or.symm hdStackOut
        dsimp only
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 56 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 48 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 40 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 32 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 24 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 16 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 8 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 0 _ houtNw hspNw hoff (by omega) hd']
        exact hout off hoff

/-- Chunk 3 of `lms_ct_root_eq_exec` (insts 57..87): 4-way XOR + OR-reduction tree into `diff`. -/
private theorem lms_chunk3 (init : A64NRInit) (havoc : A64CalleeHavoc)
    (st2 : A64NRState)
    (hsp : 128 ≤ init.sp.toNat)
    (houtNw : NonWrapping (init.regs regX1) 64)
    (hdStackOut : DisjointRanges (init.sp - 128#64) 128 (init.regs regX1) 64)
    (hnh : st2.halted = false) (hpc : st2.pc = 228#64) (hspEq : st2.sp = init.sp - 128#64)
    (hsteps : st2.steps = 57) (hret : st2.retAddr = init.retAddr)
    (hx1 : st2.regs regX1 = init.regs regX1) (hx4 : st2.regs regX4 = 0#64)
    (hs0 : readMem64Le st2.mem (init.sp - 128#64 + 0#64)  = readMem64Le init.stackMem0 (init.regs regX0 + 0#64))
    (hs1 : readMem64Le st2.mem (init.sp - 128#64 + 8#64)  = readMem64Le init.stackMem0 (init.regs regX0 + 8#64))
    (hs2 : readMem64Le st2.mem (init.sp - 128#64 + 16#64) = readMem64Le init.stackMem0 (init.regs regX0 + 16#64))
    (hs3 : readMem64Le st2.mem (init.sp - 128#64 + 24#64) = readMem64Le init.stackMem0 (init.regs regX0 + 24#64))
    (hs4 : readMem64Le st2.mem (init.sp - 128#64 + 32#64) = readMem64Le init.stackMem0 (init.regs regX0 + 32#64))
    (hs5 : readMem64Le st2.mem (init.sp - 128#64 + 40#64) = readMem64Le init.stackMem0 (init.regs regX0 + 40#64))
    (hs6 : readMem64Le st2.mem (init.sp - 128#64 + 48#64) = readMem64Le init.stackMem0 (init.regs regX0 + 48#64))
    (hs7 : readMem64Le st2.mem (init.sp - 128#64 + 56#64) = readMem64Le init.stackMem0 (init.regs regX0 + 56#64))
    (hcs : ∀ s ∈ a64CalleeSavedRegs, st2.regs s = init.regs s)
    (hout : ∀ off, off + 8 ≤ 64 →
      readMem64Le st2.mem (init.regs regX1 + BitVec.ofNat 64 off) =
      readMem64Le init.stackMem0 (init.regs regX1 + BitVec.ofNat 64 off)) :
    let pol := lmsCtRootEqMemPolicy init
    let spB := init.sp - 128#64
    let c0 := readMem64Le init.stackMem0 (init.regs regX0 + 0#64)
    let c1 := readMem64Le init.stackMem0 (init.regs regX0 + 8#64)
    let c2 := readMem64Le init.stackMem0 (init.regs regX0 + 16#64)
    let c3 := readMem64Le init.stackMem0 (init.regs regX0 + 24#64)
    let e0 := readMem64Le init.stackMem0 (init.regs regX0 + 32#64)
    let e1 := readMem64Le init.stackMem0 (init.regs regX0 + 40#64)
    let e2 := readMem64Le init.stackMem0 (init.regs regX0 + 48#64)
    let e3 := readMem64Le init.stackMem0 (init.regs regX0 + 56#64)
    let diff := ((c0 ^^^ e0) ||| (c1 ^^^ e1)) ||| ((c2 ^^^ e2) ||| (c3 ^^^ e3))
    ∃ st3,
      execSteps pol [] havoc lmsCtRootEqBytes 31 st2 = some st3 ∧
      st3.halted = false ∧
      st3.pc = 352#64 ∧
      st3.sp = spB ∧
      st3.steps = 88 ∧
      st3.retAddr = init.retAddr ∧
      st3.regs regX1 = init.regs regX1 ∧
      st3.regs regX4 = 0#64 ∧
      st3.regs regX13 = diff ∧
      readMem64Le st3.mem (spB + 120#64) = 0#64 ∧
      (∀ s ∈ a64CalleeSavedRegs, st3.regs s = init.regs s) ∧
      (∀ off, off + 8 ≤ 64 →
        readMem64Le st3.mem (init.regs regX1 + BitVec.ofNat 64 off) =
        readMem64Le init.stackMem0 (init.regs regX1 + BitVec.ofNat 64 off)) := by
  intro pol spB c0 c1 c2 c3 e0 e1 e2 e3 diff
  have hspB_toNat : spB.toNat = init.sp.toNat - 128 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 128 := by unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 128 := by change init.sp.toNat = spB.toNat + 128; omega
  have hrS0 : a64CanReadRange pol (spB + 0#64) 8 = true := a64CanReadRange_stack pol spB 128 0 rfl hhigh hspNw (by omega)
  have hrS1 : a64CanReadRange pol (spB + 8#64) 8 = true := a64CanReadRange_stack pol spB 128 8 rfl hhigh hspNw (by omega)
  have hrS2 : a64CanReadRange pol (spB + 16#64) 8 = true := a64CanReadRange_stack pol spB 128 16 rfl hhigh hspNw (by omega)
  have hrS3 : a64CanReadRange pol (spB + 24#64) 8 = true := a64CanReadRange_stack pol spB 128 24 rfl hhigh hspNw (by omega)
  have hrS4 : a64CanReadRange pol (spB + 32#64) 8 = true := a64CanReadRange_stack pol spB 128 32 rfl hhigh hspNw (by omega)
  have hrS5 : a64CanReadRange pol (spB + 40#64) 8 = true := a64CanReadRange_stack pol spB 128 40 rfl hhigh hspNw (by omega)
  have hrS6 : a64CanReadRange pol (spB + 48#64) 8 = true := a64CanReadRange_stack pol spB 128 48 rfl hhigh hspNw (by omega)
  have hrS7 : a64CanReadRange pol (spB + 56#64) 8 = true := a64CanReadRange_stack pol spB 128 56 rfl hhigh hspNw (by omega)
  have hrS8 : a64CanReadRange pol (spB + 64#64) 8 = true := a64CanReadRange_stack pol spB 128 64 rfl hhigh hspNw (by omega)
  have hrS9 : a64CanReadRange pol (spB + 72#64) 8 = true := a64CanReadRange_stack pol spB 128 72 rfl hhigh hspNw (by omega)
  have hrS10 : a64CanReadRange pol (spB + 80#64) 8 = true := a64CanReadRange_stack pol spB 128 80 rfl hhigh hspNw (by omega)
  have hrS11 : a64CanReadRange pol (spB + 88#64) 8 = true := a64CanReadRange_stack pol spB 128 88 rfl hhigh hspNw (by omega)
  have hrS12 : a64CanReadRange pol (spB + 96#64) 8 = true := a64CanReadRange_stack pol spB 128 96 rfl hhigh hspNw (by omega)
  have hrS13 : a64CanReadRange pol (spB + 104#64) 8 = true := a64CanReadRange_stack pol spB 128 104 rfl hhigh hspNw (by omega)
  have hrS14 : a64CanReadRange pol (spB + 112#64) 8 = true := a64CanReadRange_stack pol spB 128 112 rfl hhigh hspNw (by omega)
  have hwS8 : a64CanWriteRange pol (spB + 64#64) 8 = true := a64CanWriteRange_stack pol spB 128 64 rfl hhigh hspNw (by omega)
  have hwS9 : a64CanWriteRange pol (spB + 72#64) 8 = true := a64CanWriteRange_stack pol spB 128 72 rfl hhigh hspNw (by omega)
  have hwS10 : a64CanWriteRange pol (spB + 80#64) 8 = true := a64CanWriteRange_stack pol spB 128 80 rfl hhigh hspNw (by omega)
  have hwS11 : a64CanWriteRange pol (spB + 88#64) 8 = true := a64CanWriteRange_stack pol spB 128 88 rfl hhigh hspNw (by omega)
  have hwS12 : a64CanWriteRange pol (spB + 96#64) 8 = true := a64CanWriteRange_stack pol spB 128 96 rfl hhigh hspNw (by omega)
  have hwS13 : a64CanWriteRange pol (spB + 104#64) 8 = true := a64CanWriteRange_stack pol spB 128 104 rfl hhigh hspNw (by omega)
  have hwS14 : a64CanWriteRange pol (spB + 112#64) 8 = true := a64CanWriteRange_stack pol spB 128 112 rfl hhigh hspNw (by omega)
  have hwS15 : a64CanWriteRange pol (spB + 120#64) 8 = true := a64CanWriteRange_stack pol spB 128 120 rfl hhigh hspNw (by omega)
  cases st2 with
  | mk regs sp pc flags mem retAddr argSize steps halted log =>
    dsimp only at hnh hpc hspEq hsteps hret hx1 hx4 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hcs hout
    subst hnh hpc hspEq hsteps hret
    apply exists_of_execSteps
    · -- XOR 0: slots (0, 4) -> slot 8
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 0#64) rfl lms_dec_57 rfl hrS0 hs0
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 32#64) rfl lms_dec_58 rfl hrS4 hs4
      apply execSteps_cons; · exact step_eorReg rfl lms_dec_59 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 64#64) rfl lms_dec_60 rfl hwS8 (readRegZ_writeRegZ_eq rfl rfl)
      -- XOR 1: slots (1, 5) -> slot 9
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 8#64) (v := c1) rfl lms_dec_61 rfl hrS1 (by rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 8 64 _ hspNw (by omega) (by omega) (by omega)]; exact hs1)
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 40#64) (v := e1) rfl lms_dec_62 rfl hrS5 (by rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 40 64 _ hspNw (by omega) (by omega) (by omega)]; exact hs5)
      apply execSteps_cons; · exact step_eorReg rfl lms_dec_63 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 72#64) rfl lms_dec_64 rfl hwS9 (readRegZ_writeRegZ_eq rfl rfl)
      -- XOR 2: slots (2, 6) -> slot 10
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 16#64) (v := c2) rfl lms_dec_65 rfl hrS2 (by rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 16 72 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_slot_ne _ spB 128 16 64 _ hspNw (by omega) (by omega) (by omega)]; exact hs2)
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 48#64) (v := e2) rfl lms_dec_66 rfl hrS6 (by rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 48 72 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_slot_ne _ spB 128 48 64 _ hspNw (by omega) (by omega) (by omega)]; exact hs6)
      apply execSteps_cons; · exact step_eorReg rfl lms_dec_67 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 80#64) rfl lms_dec_68 rfl hwS10 (readRegZ_writeRegZ_eq rfl rfl)
      -- XOR 3: slots (3, 7) -> slot 11
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 24#64) (v := c3) rfl lms_dec_69 rfl hrS3 (by rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 24 80 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_slot_ne _ spB 128 24 72 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_slot_ne _ spB 128 24 64 _ hspNw (by omega) (by omega) (by omega)]; exact hs3)
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 56#64) (v := e3) rfl lms_dec_70 rfl hrS7 (by rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 56 80 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_slot_ne _ spB 128 56 72 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_slot_ne _ spB 128 56 64 _ hspNw (by omega) (by omega) (by omega)]; exact hs7)
      apply execSteps_cons; · exact step_eorReg rfl lms_dec_71 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 88#64) rfl lms_dec_72 rfl hwS11 (readRegZ_writeRegZ_eq rfl rfl)
      -- OR (8, 9) -> slot 12
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 64#64) rfl lms_dec_73 rfl hrS8; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 64 88 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_slot_ne _ spB 128 64 80 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_slot_ne _ spB 128 64 72 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 72#64) rfl lms_dec_74 rfl hrS9; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 72 88 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_slot_ne _ spB 128 72 80 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · exact step_orrReg rfl lms_dec_75 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 96#64) rfl lms_dec_76 rfl hwS12 (readRegZ_writeRegZ_eq rfl rfl)
      -- OR (10, 11) -> slot 13
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 80#64) rfl lms_dec_77 rfl hrS10; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 80 96 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_slot_ne _ spB 128 80 88 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 88#64) rfl lms_dec_78 rfl hrS11; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 88 96 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · exact step_orrReg rfl lms_dec_79 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 104#64) rfl lms_dec_80 rfl hwS13 (readRegZ_writeRegZ_eq rfl rfl)
      -- OR (12, 13) -> slot 14
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 96#64) rfl lms_dec_81 rfl hrS12; rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 96 104 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 104#64) rfl lms_dec_82 rfl hrS13; rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · exact step_orrReg rfl lms_dec_83 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 112#64) rfl lms_dec_84 rfl hwS14 (readRegZ_writeRegZ_eq rfl rfl)
      -- rc = 0 -> slot 15; load diff -> x13
      apply execSteps_cons; · exact step_movz rfl lms_dec_85
      apply execSteps_cons; · exact step_strU64 (addr := spB + 120#64) rfl lms_dec_86 rfl hwS15 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_one
      apply step_ldrU64 (addr := spB + 112#64) rfl lms_dec_87 rfl hrS14
      rw [readMem64Le_writeMem64Le_slot_ne _ spB 128 112 120 _ hspNw (by omega) (by omega) (by omega),
          readMem64Le_writeMem64Le_eq]
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx1
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx4
      · dsimp only; exact writeRegZ_eq_nr rfl
      · dsimp only; rw [readMem64Le_writeMem64Le_eq]; rfl
      · intro s hs
        dsimp only
        have hge : 19 ≤ s.val := by
          simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
        exact hcs s hs
      · intro off hoff
        have hd' : DisjointRanges (init.regs regX1) 64 spB 128 := Or.symm hdStackOut
        dsimp only
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 120 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 112 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 104 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 96 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 88 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 80 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 72 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 128 64 _ houtNw hspNw hoff (by omega) hd']
        exact hout off hoff

/-- End-to-end AArch64 machine-byte refinement theorem for `lms_ct_root_eq_exec`
    directly over its exact 98 emitted 32-bit ARM64 instruction words (`392` bytes):
    - Exact return `0#64` iff all 4 64-bit limbs of computed root equal expected root, else `-33`.
    - On match: `out[0..8)` preserved identically.
    - On mismatch: `out[0..8)` zeroed fail-closed (`0#64`).
    - Read-only `%roots[0..64)` untouched (`execA64ExtLogged_ro_preserved`).
    - Bounded steps (`≤ 98`), `sp` restored, AAPCS64 callee-saved registers preserved. -/
theorem lms_ct_root_eq_a64_refines_spec (init : A64NRInit) (havoc : A64CalleeHavoc)
    (fuel : Nat) (hfuel : 98 ≤ fuel)
    (hsp : 128 ≤ init.sp.toNat)
    (hrootsNw : NonWrapping (init.regs regX0) 64)
    (houtNw : NonWrapping (init.regs regX1) 64)
    (hdStackRoots : DisjointRanges (init.sp - 128#64) 128 (init.regs regX0) 64)
    (hdStackOut : DisjointRanges (init.sp - 128#64) 128 (init.regs regX1) 64) :
    let pol := lmsCtRootEqMemPolicy init
    let c0 := readMem64Le init.stackMem0 (init.regs regX0 + 0#64)
    let c1 := readMem64Le init.stackMem0 (init.regs regX0 + 8#64)
    let c2 := readMem64Le init.stackMem0 (init.regs regX0 + 16#64)
    let c3 := readMem64Le init.stackMem0 (init.regs regX0 + 24#64)
    let e0 := readMem64Le init.stackMem0 (init.regs regX0 + 32#64)
    let e1 := readMem64Le init.stackMem0 (init.regs regX0 + 40#64)
    let e2 := readMem64Le init.stackMem0 (init.regs regX0 + 48#64)
    let e3 := readMem64Le init.stackMem0 (init.regs regX0 + 56#64)
    ∃ post,
      execA64ExtLogged pol [] havoc lmsCtRootEqBytes fuel (initA64NRState init) = some post ∧
      post.halted = true ∧
      post.steps ≤ 98 ∧
      post.regs regX0 = lmsCtRootEqSpec c0 c1 c2 c3 e0 e1 e2 e3 ∧
      (c0 = e0 ∧ c1 = e1 ∧ c2 = e2 ∧ c3 = e3 →
        readMem64Le post.mem (init.regs regX1 + 0#64) = readMem64Le init.stackMem0 (init.regs regX1 + 0#64)) ∧
      (¬(c0 = e0 ∧ c1 = e1 ∧ c2 = e2 ∧ c3 = e3) →
        readMem64Le post.mem (init.regs regX1 + 0#64) = 0#64) ∧
      a64CalleeSavedPreservedNR init post := by
  intro pol c0 c1 c2 c3 e0 e1 e2 e3
  obtain ⟨st1, h1, hnh1, hpc1, hsp1, hst1, hret1, hx0_1, hx1_1, hx4_1, hx5_1, hx6_1, hx7_1,
          hx9_1, hx10_1, hx11_1, hx12_1, hcs1, hroots1, hout1⟩ :=
    lms_chunk1 init havoc hsp hrootsNw houtNw hdStackRoots hdStackOut
  obtain ⟨st2, h2, hnh2, hpc2, hsp2, hst2, hret2, hx1_2, hx4_2,
          hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hcs2, hout2⟩ :=
    lms_chunk2 init havoc st1 hsp hrootsNw houtNw hdStackRoots hdStackOut
      hnh1 hpc1 hsp1 hst1 hret1 hx0_1 hx1_1 hx4_1 hx5_1 hx6_1 hx7_1 hx9_1 hx10_1 hx11_1 hx12_1 hcs1 hroots1 hout1
  obtain ⟨st3, h3, hnh3, hpc3, hsp3, hst3, hret3, hx1_3, hx4_3, hx13_3, hrc3, hcs3, hout3⟩ :=
    lms_chunk3 init havoc st2 hsp houtNw hdStackOut
      hnh2 hpc2 hsp2 hst2 hret2 hx1_2 hx4_2 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hcs2 hout2
  have h123 : execSteps pol [] havoc lmsCtRootEqBytes 88 (initA64NRState init) = some st3 :=
    execSteps_add (execSteps_add h1 h2) h3
  let spB := init.sp - 128#64
  have hspB_toNat : spB.toNat = init.sp.toNat - 128 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 128 := by unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 128 := by change init.sp.toNat = spB.toNat + 128; omega
  have hrS15 : a64CanReadRange pol (spB + 120#64) 8 = true := a64CanReadRange_stack pol spB 128 120 rfl hhigh hspNw (by omega)
  have hwS15 : a64CanWriteRange pol (spB + 120#64) 8 = true := a64CanWriteRange_stack pol spB 128 120 rfl hhigh hspNw (by omega)
  have hwO0  : a64CanWriteRange pol (init.regs regX1 + 0#64) 8 = true :=
    a64CanWriteRange_region_second pol _ _ [] rfl rfl 0 houtNw (by dsimp only; omega)
  have hspRestore : spB + BitVec.zeroExtend 64 128#12 = init.sp := by
    change (init.sp - BitVec.ofNat 64 128) + BitVec.ofNat 64 128 = init.sp
    exact bv64_sub_add_cancel
  let diff := ((c0 ^^^ e0) ||| (c1 ^^^ e1)) ||| ((c2 ^^^ e2) ||| (c3 ^^^ e3))
  have hdiff_iff : diff = 0#64 ↔ (c0 = e0 ∧ c1 = e1 ∧ c2 = e2 ∧ c3 = e3) := by
    dsimp only [diff]
    rw [bv_or_eq_zero_iff, bv_or_eq_zero_iff, bv_or_eq_zero_iff,
        bv_xor_eq_zero_iff, bv_xor_eq_zero_iff, bv_xor_eq_zero_iff, bv_xor_eq_zero_iff]
    simp [and_assoc]
  cases st3 with
  | mk regs sp pc flags mem retAddr argSize steps halted log =>
    dsimp only at hnh3 hpc3 hsp3 hst3 hret3 hx1_3 hx4_3 hx13_3 hrc3 hcs3 hout3
    subst hnh3 hpc3 hsp3 hst3 hret3
    by_cases hmatch : c0 = e0 ∧ c1 = e1 ∧ c2 = e2 ∧ c3 = e3
    · have hdiff0 : diff = 0#64 := hdiff_iff.mpr hmatch
      have hcbz_zero : readRegZ regs (r5 13) = 0#64 := by
        have h13 : readRegZ regs (r5 13) = regs regX13 := rfl
        rw [h13, hx13_3]; exact hdiff0
      have htail : ∃ post,
          execSteps pol [] havoc lmsCtRootEqBytes 5
            ⟨regs, spB, 352#64, flags, mem, init.retAddr, argSize, 88, false, log⟩ = some post ∧
          post.halted = true ∧ post.steps = 93 ∧ post.sp = init.sp ∧
          post.regs regX0 = 0#64 ∧ post.mem = mem ∧
          (∀ s ∈ a64CalleeSavedRegs, post.regs s = init.regs s) := by
        apply exists_of_execSteps
        · apply execSteps_cons; · exact step_cbz_taken (dst := 376) rfl lms_dec_88 hcbz_zero (by decide)
          apply execSteps_cons; · exact step_ldrU64 (addr := spB + 120#64) rfl lms_dec_94 rfl hrS15 hrc3
          apply execSteps_cons; · exact step_orrReg rfl lms_dec_95 (readRegZ_zr _) (readRegZ_writeRegZ_eq rfl rfl)
          apply execSteps_cons; · exact step_addImm_sp rfl lms_dec_96
          apply execSteps_one
          apply step_ret_lr rfl lms_dec_97
          repeat (rw [writeRegZ_ne_b rfl])
          rw [hcs3 regLr (by simp [a64CalleeSavedRegs, regLr])]
          exact init.lrMatches
        · refine ⟨rfl, rfl, hspRestore, ?_, rfl, ?_⟩
          · dsimp only; rw [writeRegZ_eq_nr rfl]; rfl
          · intro s hs
            dsimp only
            have hge : 19 ≤ s.val := by
              simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
            exact hcs3 s hs
      obtain ⟨post, htail', hhalted', hsteps', hsp', hx0', hmem', hcs'⟩ := htail
      have hall := execSteps_add h123 htail'
      refine ⟨post, execSteps_to_execA64ExtLogged hall hhalted' fuel (by omega), hhalted', by omega, ?_, ?_, ?_, ⟨hcs', hsp'⟩⟩
      · rcases hmatch with ⟨hm0, hm1, hm2, hm3⟩
        simp only [lmsCtRootEqSpec, hm0, hm1, hm2, hm3, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        exact hx0'
      · intro _; rw [hmem']; exact hout3 0 (by omega)
      · intro hne; exact absurd hmatch hne
    · have hdiffNe : diff ≠ 0#64 := fun h => hmatch (hdiff_iff.mp h)
      have hcbz_nz : readRegZ regs (r5 13) ≠ 0#64 := by
        have h13 : readRegZ regs (r5 13) = regs regX13 := rfl
        rw [h13, hx13_3]; exact hdiffNe
      have htail : ∃ post,
          execSteps pol [] havoc lmsCtRootEqBytes 10
            ⟨regs, spB, 352#64, flags, mem, init.retAddr, argSize, 88, false, log⟩ = some post ∧
          post.halted = true ∧ post.steps = 98 ∧ post.sp = init.sp ∧
          post.regs regX0 = 0xffffffffffffffdf#64 ∧
          readMem64Le post.mem (init.regs regX1 + 0#64) = 0#64 ∧
          (∀ s ∈ a64CalleeSavedRegs, post.regs s = init.regs s) := by
        apply exists_of_execSteps
        · apply execSteps_cons; · exact step_cbz_fallthrough rfl lms_dec_88 hcbz_nz
          apply execSteps_cons; · exact step_addReg rfl lms_dec_89 (readRegZ_of_reg rfl hx1_3) (readRegZ_of_reg rfl hx4_3)
          apply execSteps_cons; · exact step_strU64 (addr := init.regs regX1 + 0#64) rfl lms_dec_90 (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hwO0 (readRegZ_step_ne rfl (readRegZ_of_reg rfl hx4_3))
          apply execSteps_cons; · exact step_movn rfl lms_dec_91
          apply execSteps_cons; · exact step_strU64 (addr := spB + 120#64) rfl lms_dec_92 rfl hwS15 (readRegZ_writeRegZ_eq rfl rfl)
          apply execSteps_cons; · exact step_b (dst := 376) rfl lms_dec_93 (by decide)
          apply execSteps_cons; · apply step_ldrU64 (addr := spB + 120#64) rfl lms_dec_94 rfl hrS15; rw [readMem64Le_writeMem64Le_eq]
          apply execSteps_cons; · exact step_orrReg rfl lms_dec_95 (readRegZ_zr _) (readRegZ_writeRegZ_eq rfl rfl)
          apply execSteps_cons; · exact step_addImm_sp rfl lms_dec_96
          apply execSteps_one
          apply step_ret_lr rfl lms_dec_97
          repeat (rw [writeRegZ_ne_b rfl])
          rw [hcs3 regLr (by simp [a64CalleeSavedRegs, regLr])]
          exact init.lrMatches
        · refine ⟨rfl, rfl, hspRestore, ?_, ?_, ?_⟩
          · dsimp only; rw [writeRegZ_eq_nr rfl]; rfl
          · dsimp only
            have hd' : DisjointRanges (init.regs regX1) 64 spB 128 := Or.symm hdStackOut
            rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 0 spB 128 120 _ houtNw hspNw (by omega) (by omega) hd']
            rw [readMem64Le_writeMem64Le_eq]
          · intro s hs
            dsimp only
            have hge : 19 ≤ s.val := by
              simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
            exact hcs3 s hs
      obtain ⟨post, htail', hhalted', hsteps', hsp', hx0', ho0', hcs'⟩ := htail
      have hall := execSteps_add h123 htail'
      have hspecNe : lmsCtRootEqSpec c0 c1 c2 c3 e0 e1 e2 e3 = 0xffffffffffffffdf#64 := by
        unfold lmsCtRootEqSpec
        have hf : ((c0 == e0) && (c1 == e1) && (c2 == e2) && (c3 == e3)) = false := by
          cases h0' : (c0 == e0) <;> cases h1' : (c1 == e1) <;> cases h2' : (c2 == e2) <;> cases h3' : (c3 == e3)
          all_goals try rfl
          exfalso; exact hmatch ⟨eq_of_beq h0', eq_of_beq h1', eq_of_beq h2', eq_of_beq h3'⟩
        rw [hf]; rfl
      refine ⟨post, execSteps_to_execA64ExtLogged hall hhalted' fuel (by omega),
        hhalted', by omega, by rw [hx0', hspecNe], fun hm => absurd hm hmatch,
        fun _ => ho0', ⟨hcs', hsp'⟩⟩


/-! ============================================================================
    SECTION 4: Kernel 3 — `mlkem1024_ct_select_exec` (133 words = 532 B, stack = 176 B)
    NIST FIPS 203 ML-KEM-1024 Fujisaki-Okamoto Branchless CT Shared-Secret Selector
    ============================================================================ -/

/-- Pure return specification of `mlkem1024_ct_select_exec`: `1` if `ct_eq == 0`, else `0`. -/
def mlkemCtSelectRetSpec (ct_eq : BitVec 64) : BitVec 64 :=
  if ct_eq == 0#64 then 1#64 else 0#64

/-- Pure word-selection specification of `mlkem1024_ct_select_exec`: selects `shared` iff `ct_eq == 0`. -/
def mlkemCtSelectWordSpec (ct_eq shared rej : BitVec 64) : BitVec 64 :=
  if ct_eq == 0#64 then shared else rej

-- === mlkem1024_ct_select_exec (133 words, 532 B, blake3=c153a1432d099fe814a4c5b9a7e563fe9f8f5b06d16cfc60880853281ac55591) ===
def mlkemCtSelectWords : List UInt32 := [
  0xd102c3ff, 0xd2800004, 0xd2800005, 0xd2800006, 0xd2800007, 0xd2800009,
  0xd280000a, 0xd280000b, 0xd280000c, 0xf90003ff, 0xf90007ff, 0xf9000bff,
  0xf9000fff, 0xf90013ff, 0xf90017ff, 0xf9001bff, 0xf9001fff, 0xf90023ff,
  0xf90027ff, 0xf9002bff, 0xf9002fff, 0xf90033ff, 0xf90037ff, 0xf9003bff,
  0xf9003fff, 0xf90043ff, 0xf90047ff, 0xf9004bff, 0xf9004fff, 0xf90053ff,
  0xf90057ff, 0xd2800004, 0xd2800105, 0xd2800206, 0xd2800307, 0xd2800409,
  0xd280050a, 0xd280060b, 0xd280070c, 0xeb04005f, 0x9a9f17ef, 0xf90003ef,
  0xf94003ee, 0xcb0e008f, 0xf90007ef, 0x8b04000d, 0xf94001af, 0xf9000bef,
  0x8b05000d, 0xf94001af, 0xf9000fef, 0x8b06000d, 0xf94001af, 0xf90013ef,
  0x8b07000d, 0xf94001af, 0xf90017ef, 0x8b09000d, 0xf94001af, 0xf9001bef,
  0x8b0a000d, 0xf94001af, 0xf9001fef, 0x8b0b000d, 0xf94001af, 0xf90023ef,
  0x8b0c000d, 0xf94001af, 0xf90027ef, 0xf9400bed, 0xf9401bee, 0xca0e01af,
  0xf9002bef, 0xf9402bed, 0xf94007ee, 0x8a0e01af, 0xf9002fef, 0xf9401bed,
  0xf9402fee, 0xca0e01af, 0xf90033ef, 0x8b04002d, 0xf94033ef, 0xf90001af,
  0xf9400fed, 0xf9401fee, 0xca0e01af, 0xf90037ef, 0xf94037ed, 0xf94007ee,
  0x8a0e01af, 0xf9003bef, 0xf9401fed, 0xf9403bee, 0xca0e01af, 0xf9003fef,
  0x8b05002d, 0xf9403fef, 0xf90001af, 0xf94013ed, 0xf94023ee, 0xca0e01af,
  0xf90043ef, 0xf94043ed, 0xf94007ee, 0x8a0e01af, 0xf90047ef, 0xf94023ed,
  0xf94047ee, 0xca0e01af, 0xf9004bef, 0x8b06002d, 0xf9404bef, 0xf90001af,
  0xf94017ed, 0xf94027ee, 0xca0e01af, 0xf9004fef, 0xf9404fed, 0xf94007ee,
  0x8a0e01af, 0xf90053ef, 0xf94027ed, 0xf94053ee, 0xca0e01af, 0xf90057ef,
  0x8b07002d, 0xf94057ef, 0xf90001af, 0xf94003ed, 0xaa0d03e0, 0x9102c3ff,
  0xd65f03c0
]
def mlkemCtSelectBytes : List UInt8 := wordsToLeBytes mlkemCtSelectWords
private theorem kem_dec_0 : fetchDecodeA64Ext mlkemCtSelectBytes 0 = some (.base (.subImm (r5 31) (r5 31) 176#12)) := rfl
private theorem kem_dec_1 : fetchDecodeA64Ext mlkemCtSelectBytes 4 = some (.base (.movz (r5 4) 0#16 0)) := rfl
private theorem kem_dec_2 : fetchDecodeA64Ext mlkemCtSelectBytes 8 = some (.base (.movz (r5 5) 0#16 0)) := rfl
private theorem kem_dec_3 : fetchDecodeA64Ext mlkemCtSelectBytes 12 = some (.base (.movz (r5 6) 0#16 0)) := rfl
private theorem kem_dec_4 : fetchDecodeA64Ext mlkemCtSelectBytes 16 = some (.base (.movz (r5 7) 0#16 0)) := rfl
private theorem kem_dec_5 : fetchDecodeA64Ext mlkemCtSelectBytes 20 = some (.base (.movz (r5 9) 0#16 0)) := rfl
private theorem kem_dec_6 : fetchDecodeA64Ext mlkemCtSelectBytes 24 = some (.base (.movz (r5 10) 0#16 0)) := rfl
private theorem kem_dec_7 : fetchDecodeA64Ext mlkemCtSelectBytes 28 = some (.base (.movz (r5 11) 0#16 0)) := rfl
private theorem kem_dec_8 : fetchDecodeA64Ext mlkemCtSelectBytes 32 = some (.base (.movz (r5 12) 0#16 0)) := rfl
private theorem kem_dec_9 : fetchDecodeA64Ext mlkemCtSelectBytes 36 = some (.base (.strU64 (r5 31) (r5 31) 0#12)) := rfl
private theorem kem_dec_10 : fetchDecodeA64Ext mlkemCtSelectBytes 40 = some (.base (.strU64 (r5 31) (r5 31) 1#12)) := rfl
private theorem kem_dec_11 : fetchDecodeA64Ext mlkemCtSelectBytes 44 = some (.base (.strU64 (r5 31) (r5 31) 2#12)) := rfl
private theorem kem_dec_12 : fetchDecodeA64Ext mlkemCtSelectBytes 48 = some (.base (.strU64 (r5 31) (r5 31) 3#12)) := rfl
private theorem kem_dec_13 : fetchDecodeA64Ext mlkemCtSelectBytes 52 = some (.base (.strU64 (r5 31) (r5 31) 4#12)) := rfl
private theorem kem_dec_14 : fetchDecodeA64Ext mlkemCtSelectBytes 56 = some (.base (.strU64 (r5 31) (r5 31) 5#12)) := rfl
private theorem kem_dec_15 : fetchDecodeA64Ext mlkemCtSelectBytes 60 = some (.base (.strU64 (r5 31) (r5 31) 6#12)) := rfl
private theorem kem_dec_16 : fetchDecodeA64Ext mlkemCtSelectBytes 64 = some (.base (.strU64 (r5 31) (r5 31) 7#12)) := rfl
private theorem kem_dec_17 : fetchDecodeA64Ext mlkemCtSelectBytes 68 = some (.base (.strU64 (r5 31) (r5 31) 8#12)) := rfl
private theorem kem_dec_18 : fetchDecodeA64Ext mlkemCtSelectBytes 72 = some (.base (.strU64 (r5 31) (r5 31) 9#12)) := rfl
private theorem kem_dec_19 : fetchDecodeA64Ext mlkemCtSelectBytes 76 = some (.base (.strU64 (r5 31) (r5 31) 10#12)) := rfl
private theorem kem_dec_20 : fetchDecodeA64Ext mlkemCtSelectBytes 80 = some (.base (.strU64 (r5 31) (r5 31) 11#12)) := rfl
private theorem kem_dec_21 : fetchDecodeA64Ext mlkemCtSelectBytes 84 = some (.base (.strU64 (r5 31) (r5 31) 12#12)) := rfl
private theorem kem_dec_22 : fetchDecodeA64Ext mlkemCtSelectBytes 88 = some (.base (.strU64 (r5 31) (r5 31) 13#12)) := rfl
private theorem kem_dec_23 : fetchDecodeA64Ext mlkemCtSelectBytes 92 = some (.base (.strU64 (r5 31) (r5 31) 14#12)) := rfl
private theorem kem_dec_24 : fetchDecodeA64Ext mlkemCtSelectBytes 96 = some (.base (.strU64 (r5 31) (r5 31) 15#12)) := rfl
private theorem kem_dec_25 : fetchDecodeA64Ext mlkemCtSelectBytes 100 = some (.base (.strU64 (r5 31) (r5 31) 16#12)) := rfl
private theorem kem_dec_26 : fetchDecodeA64Ext mlkemCtSelectBytes 104 = some (.base (.strU64 (r5 31) (r5 31) 17#12)) := rfl
private theorem kem_dec_27 : fetchDecodeA64Ext mlkemCtSelectBytes 108 = some (.base (.strU64 (r5 31) (r5 31) 18#12)) := rfl
private theorem kem_dec_28 : fetchDecodeA64Ext mlkemCtSelectBytes 112 = some (.base (.strU64 (r5 31) (r5 31) 19#12)) := rfl
private theorem kem_dec_29 : fetchDecodeA64Ext mlkemCtSelectBytes 116 = some (.base (.strU64 (r5 31) (r5 31) 20#12)) := rfl
private theorem kem_dec_30 : fetchDecodeA64Ext mlkemCtSelectBytes 120 = some (.base (.strU64 (r5 31) (r5 31) 21#12)) := rfl
private theorem kem_dec_31 : fetchDecodeA64Ext mlkemCtSelectBytes 124 = some (.base (.movz (r5 4) 0#16 0)) := rfl
private theorem kem_dec_32 : fetchDecodeA64Ext mlkemCtSelectBytes 128 = some (.base (.movz (r5 5) 8#16 0)) := rfl
private theorem kem_dec_33 : fetchDecodeA64Ext mlkemCtSelectBytes 132 = some (.base (.movz (r5 6) 16#16 0)) := rfl
private theorem kem_dec_34 : fetchDecodeA64Ext mlkemCtSelectBytes 136 = some (.base (.movz (r5 7) 24#16 0)) := rfl
private theorem kem_dec_35 : fetchDecodeA64Ext mlkemCtSelectBytes 140 = some (.base (.movz (r5 9) 32#16 0)) := rfl
private theorem kem_dec_36 : fetchDecodeA64Ext mlkemCtSelectBytes 144 = some (.base (.movz (r5 10) 40#16 0)) := rfl
private theorem kem_dec_37 : fetchDecodeA64Ext mlkemCtSelectBytes 148 = some (.base (.movz (r5 11) 48#16 0)) := rfl
private theorem kem_dec_38 : fetchDecodeA64Ext mlkemCtSelectBytes 152 = some (.base (.movz (r5 12) 56#16 0)) := rfl
private theorem kem_dec_39 : fetchDecodeA64Ext mlkemCtSelectBytes 156 = some (.base (.subsReg (r5 31) (r5 2) (r5 4))) := rfl
private theorem kem_dec_40 : fetchDecodeA64Ext mlkemCtSelectBytes 160 = some (.base (.csinc (r5 15) (r5 31) (r5 31) .ne)) := rfl
private theorem kem_dec_41 : fetchDecodeA64Ext mlkemCtSelectBytes 164 = some (.base (.strU64 (r5 15) (r5 31) 0#12)) := rfl
private theorem kem_dec_42 : fetchDecodeA64Ext mlkemCtSelectBytes 168 = some (.base (.ldrU64 (r5 14) (r5 31) 0#12)) := rfl
private theorem kem_dec_43 : fetchDecodeA64Ext mlkemCtSelectBytes 172 = some (.base (.subReg (r5 15) (r5 4) (r5 14))) := rfl
private theorem kem_dec_44 : fetchDecodeA64Ext mlkemCtSelectBytes 176 = some (.base (.strU64 (r5 15) (r5 31) 1#12)) := rfl
private theorem kem_dec_45 : fetchDecodeA64Ext mlkemCtSelectBytes 180 = some (.base (.addReg (r5 13) (r5 0) (r5 4))) := rfl
private theorem kem_dec_46 : fetchDecodeA64Ext mlkemCtSelectBytes 184 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem kem_dec_47 : fetchDecodeA64Ext mlkemCtSelectBytes 188 = some (.base (.strU64 (r5 15) (r5 31) 2#12)) := rfl
private theorem kem_dec_48 : fetchDecodeA64Ext mlkemCtSelectBytes 192 = some (.base (.addReg (r5 13) (r5 0) (r5 5))) := rfl
private theorem kem_dec_49 : fetchDecodeA64Ext mlkemCtSelectBytes 196 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem kem_dec_50 : fetchDecodeA64Ext mlkemCtSelectBytes 200 = some (.base (.strU64 (r5 15) (r5 31) 3#12)) := rfl
private theorem kem_dec_51 : fetchDecodeA64Ext mlkemCtSelectBytes 204 = some (.base (.addReg (r5 13) (r5 0) (r5 6))) := rfl
private theorem kem_dec_52 : fetchDecodeA64Ext mlkemCtSelectBytes 208 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem kem_dec_53 : fetchDecodeA64Ext mlkemCtSelectBytes 212 = some (.base (.strU64 (r5 15) (r5 31) 4#12)) := rfl
private theorem kem_dec_54 : fetchDecodeA64Ext mlkemCtSelectBytes 216 = some (.base (.addReg (r5 13) (r5 0) (r5 7))) := rfl
private theorem kem_dec_55 : fetchDecodeA64Ext mlkemCtSelectBytes 220 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem kem_dec_56 : fetchDecodeA64Ext mlkemCtSelectBytes 224 = some (.base (.strU64 (r5 15) (r5 31) 5#12)) := rfl
private theorem kem_dec_57 : fetchDecodeA64Ext mlkemCtSelectBytes 228 = some (.base (.addReg (r5 13) (r5 0) (r5 9))) := rfl
private theorem kem_dec_58 : fetchDecodeA64Ext mlkemCtSelectBytes 232 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem kem_dec_59 : fetchDecodeA64Ext mlkemCtSelectBytes 236 = some (.base (.strU64 (r5 15) (r5 31) 6#12)) := rfl
private theorem kem_dec_60 : fetchDecodeA64Ext mlkemCtSelectBytes 240 = some (.base (.addReg (r5 13) (r5 0) (r5 10))) := rfl
private theorem kem_dec_61 : fetchDecodeA64Ext mlkemCtSelectBytes 244 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem kem_dec_62 : fetchDecodeA64Ext mlkemCtSelectBytes 248 = some (.base (.strU64 (r5 15) (r5 31) 7#12)) := rfl
private theorem kem_dec_63 : fetchDecodeA64Ext mlkemCtSelectBytes 252 = some (.base (.addReg (r5 13) (r5 0) (r5 11))) := rfl
private theorem kem_dec_64 : fetchDecodeA64Ext mlkemCtSelectBytes 256 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem kem_dec_65 : fetchDecodeA64Ext mlkemCtSelectBytes 260 = some (.base (.strU64 (r5 15) (r5 31) 8#12)) := rfl
private theorem kem_dec_66 : fetchDecodeA64Ext mlkemCtSelectBytes 264 = some (.base (.addReg (r5 13) (r5 0) (r5 12))) := rfl
private theorem kem_dec_67 : fetchDecodeA64Ext mlkemCtSelectBytes 268 = some (.base (.ldrU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem kem_dec_68 : fetchDecodeA64Ext mlkemCtSelectBytes 272 = some (.base (.strU64 (r5 15) (r5 31) 9#12)) := rfl
private theorem kem_dec_69 : fetchDecodeA64Ext mlkemCtSelectBytes 276 = some (.base (.ldrU64 (r5 13) (r5 31) 2#12)) := rfl
private theorem kem_dec_70 : fetchDecodeA64Ext mlkemCtSelectBytes 280 = some (.base (.ldrU64 (r5 14) (r5 31) 6#12)) := rfl
private theorem kem_dec_71 : fetchDecodeA64Ext mlkemCtSelectBytes 284 = some (.base (.eorReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem kem_dec_72 : fetchDecodeA64Ext mlkemCtSelectBytes 288 = some (.base (.strU64 (r5 15) (r5 31) 10#12)) := rfl
private theorem kem_dec_73 : fetchDecodeA64Ext mlkemCtSelectBytes 292 = some (.base (.ldrU64 (r5 13) (r5 31) 10#12)) := rfl
private theorem kem_dec_74 : fetchDecodeA64Ext mlkemCtSelectBytes 296 = some (.base (.ldrU64 (r5 14) (r5 31) 1#12)) := rfl
private theorem kem_dec_75 : fetchDecodeA64Ext mlkemCtSelectBytes 300 = some (.base (.andReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem kem_dec_76 : fetchDecodeA64Ext mlkemCtSelectBytes 304 = some (.base (.strU64 (r5 15) (r5 31) 11#12)) := rfl
private theorem kem_dec_77 : fetchDecodeA64Ext mlkemCtSelectBytes 308 = some (.base (.ldrU64 (r5 13) (r5 31) 6#12)) := rfl
private theorem kem_dec_78 : fetchDecodeA64Ext mlkemCtSelectBytes 312 = some (.base (.ldrU64 (r5 14) (r5 31) 11#12)) := rfl
private theorem kem_dec_79 : fetchDecodeA64Ext mlkemCtSelectBytes 316 = some (.base (.eorReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem kem_dec_80 : fetchDecodeA64Ext mlkemCtSelectBytes 320 = some (.base (.strU64 (r5 15) (r5 31) 12#12)) := rfl
private theorem kem_dec_81 : fetchDecodeA64Ext mlkemCtSelectBytes 324 = some (.base (.addReg (r5 13) (r5 1) (r5 4))) := rfl
private theorem kem_dec_82 : fetchDecodeA64Ext mlkemCtSelectBytes 328 = some (.base (.ldrU64 (r5 15) (r5 31) 12#12)) := rfl
private theorem kem_dec_83 : fetchDecodeA64Ext mlkemCtSelectBytes 332 = some (.base (.strU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem kem_dec_84 : fetchDecodeA64Ext mlkemCtSelectBytes 336 = some (.base (.ldrU64 (r5 13) (r5 31) 3#12)) := rfl
private theorem kem_dec_85 : fetchDecodeA64Ext mlkemCtSelectBytes 340 = some (.base (.ldrU64 (r5 14) (r5 31) 7#12)) := rfl
private theorem kem_dec_86 : fetchDecodeA64Ext mlkemCtSelectBytes 344 = some (.base (.eorReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem kem_dec_87 : fetchDecodeA64Ext mlkemCtSelectBytes 348 = some (.base (.strU64 (r5 15) (r5 31) 13#12)) := rfl
private theorem kem_dec_88 : fetchDecodeA64Ext mlkemCtSelectBytes 352 = some (.base (.ldrU64 (r5 13) (r5 31) 13#12)) := rfl
private theorem kem_dec_89 : fetchDecodeA64Ext mlkemCtSelectBytes 356 = some (.base (.ldrU64 (r5 14) (r5 31) 1#12)) := rfl
private theorem kem_dec_90 : fetchDecodeA64Ext mlkemCtSelectBytes 360 = some (.base (.andReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem kem_dec_91 : fetchDecodeA64Ext mlkemCtSelectBytes 364 = some (.base (.strU64 (r5 15) (r5 31) 14#12)) := rfl
private theorem kem_dec_92 : fetchDecodeA64Ext mlkemCtSelectBytes 368 = some (.base (.ldrU64 (r5 13) (r5 31) 7#12)) := rfl
private theorem kem_dec_93 : fetchDecodeA64Ext mlkemCtSelectBytes 372 = some (.base (.ldrU64 (r5 14) (r5 31) 14#12)) := rfl
private theorem kem_dec_94 : fetchDecodeA64Ext mlkemCtSelectBytes 376 = some (.base (.eorReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem kem_dec_95 : fetchDecodeA64Ext mlkemCtSelectBytes 380 = some (.base (.strU64 (r5 15) (r5 31) 15#12)) := rfl
private theorem kem_dec_96 : fetchDecodeA64Ext mlkemCtSelectBytes 384 = some (.base (.addReg (r5 13) (r5 1) (r5 5))) := rfl
private theorem kem_dec_97 : fetchDecodeA64Ext mlkemCtSelectBytes 388 = some (.base (.ldrU64 (r5 15) (r5 31) 15#12)) := rfl
private theorem kem_dec_98 : fetchDecodeA64Ext mlkemCtSelectBytes 392 = some (.base (.strU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem kem_dec_99 : fetchDecodeA64Ext mlkemCtSelectBytes 396 = some (.base (.ldrU64 (r5 13) (r5 31) 4#12)) := rfl
private theorem kem_dec_100 : fetchDecodeA64Ext mlkemCtSelectBytes 400 = some (.base (.ldrU64 (r5 14) (r5 31) 8#12)) := rfl
private theorem kem_dec_101 : fetchDecodeA64Ext mlkemCtSelectBytes 404 = some (.base (.eorReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem kem_dec_102 : fetchDecodeA64Ext mlkemCtSelectBytes 408 = some (.base (.strU64 (r5 15) (r5 31) 16#12)) := rfl
private theorem kem_dec_103 : fetchDecodeA64Ext mlkemCtSelectBytes 412 = some (.base (.ldrU64 (r5 13) (r5 31) 16#12)) := rfl
private theorem kem_dec_104 : fetchDecodeA64Ext mlkemCtSelectBytes 416 = some (.base (.ldrU64 (r5 14) (r5 31) 1#12)) := rfl
private theorem kem_dec_105 : fetchDecodeA64Ext mlkemCtSelectBytes 420 = some (.base (.andReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem kem_dec_106 : fetchDecodeA64Ext mlkemCtSelectBytes 424 = some (.base (.strU64 (r5 15) (r5 31) 17#12)) := rfl
private theorem kem_dec_107 : fetchDecodeA64Ext mlkemCtSelectBytes 428 = some (.base (.ldrU64 (r5 13) (r5 31) 8#12)) := rfl
private theorem kem_dec_108 : fetchDecodeA64Ext mlkemCtSelectBytes 432 = some (.base (.ldrU64 (r5 14) (r5 31) 17#12)) := rfl
private theorem kem_dec_109 : fetchDecodeA64Ext mlkemCtSelectBytes 436 = some (.base (.eorReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem kem_dec_110 : fetchDecodeA64Ext mlkemCtSelectBytes 440 = some (.base (.strU64 (r5 15) (r5 31) 18#12)) := rfl
private theorem kem_dec_111 : fetchDecodeA64Ext mlkemCtSelectBytes 444 = some (.base (.addReg (r5 13) (r5 1) (r5 6))) := rfl
private theorem kem_dec_112 : fetchDecodeA64Ext mlkemCtSelectBytes 448 = some (.base (.ldrU64 (r5 15) (r5 31) 18#12)) := rfl
private theorem kem_dec_113 : fetchDecodeA64Ext mlkemCtSelectBytes 452 = some (.base (.strU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem kem_dec_114 : fetchDecodeA64Ext mlkemCtSelectBytes 456 = some (.base (.ldrU64 (r5 13) (r5 31) 5#12)) := rfl
private theorem kem_dec_115 : fetchDecodeA64Ext mlkemCtSelectBytes 460 = some (.base (.ldrU64 (r5 14) (r5 31) 9#12)) := rfl
private theorem kem_dec_116 : fetchDecodeA64Ext mlkemCtSelectBytes 464 = some (.base (.eorReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem kem_dec_117 : fetchDecodeA64Ext mlkemCtSelectBytes 468 = some (.base (.strU64 (r5 15) (r5 31) 19#12)) := rfl
private theorem kem_dec_118 : fetchDecodeA64Ext mlkemCtSelectBytes 472 = some (.base (.ldrU64 (r5 13) (r5 31) 19#12)) := rfl
private theorem kem_dec_119 : fetchDecodeA64Ext mlkemCtSelectBytes 476 = some (.base (.ldrU64 (r5 14) (r5 31) 1#12)) := rfl
private theorem kem_dec_120 : fetchDecodeA64Ext mlkemCtSelectBytes 480 = some (.base (.andReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem kem_dec_121 : fetchDecodeA64Ext mlkemCtSelectBytes 484 = some (.base (.strU64 (r5 15) (r5 31) 20#12)) := rfl
private theorem kem_dec_122 : fetchDecodeA64Ext mlkemCtSelectBytes 488 = some (.base (.ldrU64 (r5 13) (r5 31) 9#12)) := rfl
private theorem kem_dec_123 : fetchDecodeA64Ext mlkemCtSelectBytes 492 = some (.base (.ldrU64 (r5 14) (r5 31) 20#12)) := rfl
private theorem kem_dec_124 : fetchDecodeA64Ext mlkemCtSelectBytes 496 = some (.base (.eorReg (r5 15) (r5 13) (r5 14))) := rfl
private theorem kem_dec_125 : fetchDecodeA64Ext mlkemCtSelectBytes 500 = some (.base (.strU64 (r5 15) (r5 31) 21#12)) := rfl
private theorem kem_dec_126 : fetchDecodeA64Ext mlkemCtSelectBytes 504 = some (.base (.addReg (r5 13) (r5 1) (r5 7))) := rfl
private theorem kem_dec_127 : fetchDecodeA64Ext mlkemCtSelectBytes 508 = some (.base (.ldrU64 (r5 15) (r5 31) 21#12)) := rfl
private theorem kem_dec_128 : fetchDecodeA64Ext mlkemCtSelectBytes 512 = some (.base (.strU64 (r5 15) (r5 13) 0#12)) := rfl
private theorem kem_dec_129 : fetchDecodeA64Ext mlkemCtSelectBytes 516 = some (.base (.ldrU64 (r5 13) (r5 31) 0#12)) := rfl
private theorem kem_dec_130 : fetchDecodeA64Ext mlkemCtSelectBytes 520 = some (.base (.orrReg (r5 0) (r5 31) (r5 13))) := rfl
private theorem kem_dec_131 : fetchDecodeA64Ext mlkemCtSelectBytes 524 = some (.base (.addImm (r5 31) (r5 31) 176#12)) := rfl
private theorem kem_dec_132 : fetchDecodeA64Ext mlkemCtSelectBytes 528 = some (.base (.ret (r5 30))) := rfl

/-- Memory policy for `mlkem1024_ct_select_exec`: 176 B stack frame `[sp - 176, sp)`,
    read-only 64 B `%keys` buffer (`x0`), writable 64 B `%out` buffer (`x1`). -/
def mlkemCtSelectMemPolicy (init : A64NRInit) : A64MemPolicy :=
  { stackLow  := init.sp - 176#64
    stackHigh := init.sp
    regions   := [ { base := init.regs regX0, len := 64, writable := false },
                   { base := init.regs regX1, len := 64, writable := true } ] }

/-- Chunk 1 of `mlkem1024_ct_select_exec` (insts 0..38): prologue, 22 stack zero stores, 8 offsets. -/
private theorem kem_chunk1 (init : A64NRInit) (havoc : A64CalleeHavoc)
    (hsp : 176 ≤ init.sp.toNat)
    (hkeysNw : NonWrapping (init.regs regX0) 64)
    (hdStackKeys : DisjointRanges (init.sp - 176#64) 176 (init.regs regX0) 64) :
    let pol := mlkemCtSelectMemPolicy init
    let spB := init.sp - 176#64
    ∃ st1,
      execSteps pol [] havoc mlkemCtSelectBytes 39 (initA64NRState init) = some st1 ∧
      st1.halted = false ∧ st1.pc = 156#64 ∧ st1.sp = spB ∧ st1.steps = 39 ∧
      st1.retAddr = init.retAddr ∧
      st1.regs regX0 = init.regs regX0 ∧ st1.regs regX1 = init.regs regX1 ∧
      st1.regs regX2 = init.regs regX2 ∧
      st1.regs regX4 = 0#64 ∧ st1.regs regX5 = 8#64 ∧
      st1.regs regX6 = 16#64 ∧ st1.regs regX7 = 24#64 ∧
      st1.regs regX9 = 32#64 ∧ st1.regs regX10 = 40#64 ∧
      st1.regs regX11 = 48#64 ∧ st1.regs regX12 = 56#64 ∧
      (∀ s ∈ a64CalleeSavedRegs, st1.regs s = init.regs s) ∧
      (∀ off, off + 8 ≤ 64 →
        readMem64Le st1.mem (init.regs regX0 + BitVec.ofNat 64 off) =
        readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 off)) := by
  intro pol spB
  have hspB_toNat : spB.toNat = init.sp.toNat - 176 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 176 := by unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 176 := by change init.sp.toNat = spB.toNat + 176; omega
  have hst0 : a64CanWriteRange pol (spB + 0#64) 8 = true := a64CanWriteRange_stack pol spB 176 0 rfl hhigh hspNw (by omega)
  have hst1 : a64CanWriteRange pol (spB + 8#64) 8 = true := a64CanWriteRange_stack pol spB 176 8 rfl hhigh hspNw (by omega)
  have hst2 : a64CanWriteRange pol (spB + 16#64) 8 = true := a64CanWriteRange_stack pol spB 176 16 rfl hhigh hspNw (by omega)
  have hst3 : a64CanWriteRange pol (spB + 24#64) 8 = true := a64CanWriteRange_stack pol spB 176 24 rfl hhigh hspNw (by omega)
  have hst4 : a64CanWriteRange pol (spB + 32#64) 8 = true := a64CanWriteRange_stack pol spB 176 32 rfl hhigh hspNw (by omega)
  have hst5 : a64CanWriteRange pol (spB + 40#64) 8 = true := a64CanWriteRange_stack pol spB 176 40 rfl hhigh hspNw (by omega)
  have hst6 : a64CanWriteRange pol (spB + 48#64) 8 = true := a64CanWriteRange_stack pol spB 176 48 rfl hhigh hspNw (by omega)
  have hst7 : a64CanWriteRange pol (spB + 56#64) 8 = true := a64CanWriteRange_stack pol spB 176 56 rfl hhigh hspNw (by omega)
  have hst8 : a64CanWriteRange pol (spB + 64#64) 8 = true := a64CanWriteRange_stack pol spB 176 64 rfl hhigh hspNw (by omega)
  have hst9 : a64CanWriteRange pol (spB + 72#64) 8 = true := a64CanWriteRange_stack pol spB 176 72 rfl hhigh hspNw (by omega)
  have hst10 : a64CanWriteRange pol (spB + 80#64) 8 = true := a64CanWriteRange_stack pol spB 176 80 rfl hhigh hspNw (by omega)
  have hst11 : a64CanWriteRange pol (spB + 88#64) 8 = true := a64CanWriteRange_stack pol spB 176 88 rfl hhigh hspNw (by omega)
  have hst12 : a64CanWriteRange pol (spB + 96#64) 8 = true := a64CanWriteRange_stack pol spB 176 96 rfl hhigh hspNw (by omega)
  have hst13 : a64CanWriteRange pol (spB + 104#64) 8 = true := a64CanWriteRange_stack pol spB 176 104 rfl hhigh hspNw (by omega)
  have hst14 : a64CanWriteRange pol (spB + 112#64) 8 = true := a64CanWriteRange_stack pol spB 176 112 rfl hhigh hspNw (by omega)
  have hst15 : a64CanWriteRange pol (spB + 120#64) 8 = true := a64CanWriteRange_stack pol spB 176 120 rfl hhigh hspNw (by omega)
  have hst16 : a64CanWriteRange pol (spB + 128#64) 8 = true := a64CanWriteRange_stack pol spB 176 128 rfl hhigh hspNw (by omega)
  have hst17 : a64CanWriteRange pol (spB + 136#64) 8 = true := a64CanWriteRange_stack pol spB 176 136 rfl hhigh hspNw (by omega)
  have hst18 : a64CanWriteRange pol (spB + 144#64) 8 = true := a64CanWriteRange_stack pol spB 176 144 rfl hhigh hspNw (by omega)
  have hst19 : a64CanWriteRange pol (spB + 152#64) 8 = true := a64CanWriteRange_stack pol spB 176 152 rfl hhigh hspNw (by omega)
  have hst20 : a64CanWriteRange pol (spB + 160#64) 8 = true := a64CanWriteRange_stack pol spB 176 160 rfl hhigh hspNw (by omega)
  have hst21 : a64CanWriteRange pol (spB + 168#64) 8 = true := a64CanWriteRange_stack pol spB 176 168 rfl hhigh hspNw (by omega)
  unfold initA64NRState
  apply exists_of_execSteps
  · apply execSteps_cons; · exact step_subImm_sp rfl kem_dec_0
    apply execSteps_cons; · exact step_movz rfl kem_dec_1
    apply execSteps_cons; · exact step_movz rfl kem_dec_2
    apply execSteps_cons; · exact step_movz rfl kem_dec_3
    apply execSteps_cons; · exact step_movz rfl kem_dec_4
    apply execSteps_cons; · exact step_movz rfl kem_dec_5
    apply execSteps_cons; · exact step_movz rfl kem_dec_6
    apply execSteps_cons; · exact step_movz rfl kem_dec_7
    apply execSteps_cons; · exact step_movz rfl kem_dec_8
    apply execSteps_cons; · exact step_strU64 (addr := spB + 0#64) rfl kem_dec_9 rfl hst0 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 8#64) rfl kem_dec_10 rfl hst1 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 16#64) rfl kem_dec_11 rfl hst2 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 24#64) rfl kem_dec_12 rfl hst3 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 32#64) rfl kem_dec_13 rfl hst4 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 40#64) rfl kem_dec_14 rfl hst5 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 48#64) rfl kem_dec_15 rfl hst6 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 56#64) rfl kem_dec_16 rfl hst7 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 64#64) rfl kem_dec_17 rfl hst8 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 72#64) rfl kem_dec_18 rfl hst9 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 80#64) rfl kem_dec_19 rfl hst10 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 88#64) rfl kem_dec_20 rfl hst11 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 96#64) rfl kem_dec_21 rfl hst12 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 104#64) rfl kem_dec_22 rfl hst13 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 112#64) rfl kem_dec_23 rfl hst14 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 120#64) rfl kem_dec_24 rfl hst15 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 128#64) rfl kem_dec_25 rfl hst16 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 136#64) rfl kem_dec_26 rfl hst17 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 144#64) rfl kem_dec_27 rfl hst18 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 152#64) rfl kem_dec_28 rfl hst19 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 160#64) rfl kem_dec_29 rfl hst20 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 168#64) rfl kem_dec_30 rfl hst21 rfl
    apply execSteps_cons; · exact step_movz rfl kem_dec_31
    apply execSteps_cons; · exact step_movz rfl kem_dec_32
    apply execSteps_cons; · exact step_movz rfl kem_dec_33
    apply execSteps_cons; · exact step_movz rfl kem_dec_34
    apply execSteps_cons; · exact step_movz rfl kem_dec_35
    apply execSteps_cons; · exact step_movz rfl kem_dec_36
    apply execSteps_cons; · exact step_movz rfl kem_dec_37
    apply execSteps_one;  exact step_movz rfl kem_dec_38
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; repeat (rw [writeRegZ_ne_b rfl])
    · dsimp only; repeat (rw [writeRegZ_ne_b rfl])
    · dsimp only; repeat (rw [writeRegZ_ne_b rfl])
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_eq_nr rfl]; rfl
    · intro s hs
      dsimp only
      have hge : 19 ≤ s.val := by
        simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
    · intro off hoff
      have hd' : DisjointRanges (init.regs regX0) 64 spB 176 := Or.symm hdStackKeys
      dsimp only
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 168 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 160 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 152 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 144 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 136 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 128 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 120 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 112 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 104 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 96 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 88 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 80 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 72 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 64 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 56 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 48 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 40 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 32 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 24 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 16 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 8 _ hkeysNw hspNw hoff (by omega) hd']
      rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 0 _ hkeysNw hspNw hoff (by omega) hd']

/-- Chunk 2 of `mlkem1024_ct_select_exec` (insts 39..68): compute `is_ok`, `mask`, load 8 key limbs. -/
private theorem kem_chunk2 (init : A64NRInit) (havoc : A64CalleeHavoc)
    (st1 : A64NRState)
    (hsp : 176 ≤ init.sp.toNat)
    (hkeysNw : NonWrapping (init.regs regX0) 64)
    (hdStackKeys : DisjointRanges (init.sp - 176#64) 176 (init.regs regX0) 64)
    (hnh : st1.halted = false) (hpc : st1.pc = 156#64) (hspEq : st1.sp = init.sp - 176#64)
    (hsteps : st1.steps = 39) (hret : st1.retAddr = init.retAddr)
    (hx0 : st1.regs regX0 = init.regs regX0) (hx1 : st1.regs regX1 = init.regs regX1)
    (hx2 : st1.regs regX2 = init.regs regX2)
    (hx4 : st1.regs regX4 = 0#64) (hx5 : st1.regs regX5 = 8#64)
    (hx6 : st1.regs regX6 = 16#64) (hx7 : st1.regs regX7 = 24#64)
    (hx9 : st1.regs regX9 = 32#64) (hx10 : st1.regs regX10 = 40#64)
    (hx11 : st1.regs regX11 = 48#64) (hx12 : st1.regs regX12 = 56#64)
    (hcs : ∀ s ∈ a64CalleeSavedRegs, st1.regs s = init.regs s)
    (hkeys : ∀ off, off + 8 ≤ 64 →
      readMem64Le st1.mem (init.regs regX0 + BitVec.ofNat 64 off) =
      readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 off)) :
    let pol := mlkemCtSelectMemPolicy init
    let spB := init.sp - 176#64
    ∃ st2,
      execSteps pol [] havoc mlkemCtSelectBytes 30 st1 = some st2 ∧
      st2.halted = false ∧ st2.pc = 276#64 ∧ st2.sp = spB ∧ st2.steps = 69 ∧
      st2.retAddr = init.retAddr ∧
      st2.regs regX1 = init.regs regX1 ∧
      st2.regs regX4 = 0#64 ∧ st2.regs regX5 = 8#64 ∧
      st2.regs regX6 = 16#64 ∧ st2.regs regX7 = 24#64 ∧
      (∀ k, k < 10 →
        readMem64Le st2.mem (spB + BitVec.ofNat 64 (8 * k)) =
          match k with
          | 0 => if init.regs regX2 == 0#64 then 1#64 else 0#64
          | 1 => 0#64 - (if init.regs regX2 == 0#64 then 1#64 else 0#64)
          | k' + 2 => readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 (8 * k'))) ∧
      (∀ s ∈ a64CalleeSavedRegs, st2.regs s = init.regs s) := by
  intro pol spB
  have hspB_toNat : spB.toNat = init.sp.toNat - 176 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 176 := by unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 176 := by change init.sp.toNat = spB.toNat + 176; omega
  have hdK : DisjointRanges (init.regs regX0) 64 spB 176 := Or.symm hdStackKeys
  have hrS0 : a64CanReadRange pol (spB + 0#64) 8 = true := a64CanReadRange_stack pol spB 176 0 rfl hhigh hspNw (by omega)
  have hrK0 : a64CanReadRange pol (init.regs regX0 + 0#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 0 hkeysNw (by dsimp only; omega)
  have hrK1 : a64CanReadRange pol (init.regs regX0 + 8#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 8 hkeysNw (by dsimp only; omega)
  have hrK2 : a64CanReadRange pol (init.regs regX0 + 16#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 16 hkeysNw (by dsimp only; omega)
  have hrK3 : a64CanReadRange pol (init.regs regX0 + 24#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 24 hkeysNw (by dsimp only; omega)
  have hrK4 : a64CanReadRange pol (init.regs regX0 + 32#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 32 hkeysNw (by dsimp only; omega)
  have hrK5 : a64CanReadRange pol (init.regs regX0 + 40#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 40 hkeysNw (by dsimp only; omega)
  have hrK6 : a64CanReadRange pol (init.regs regX0 + 48#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 48 hkeysNw (by dsimp only; omega)
  have hrK7 : a64CanReadRange pol (init.regs regX0 + 56#64) 8 = true := a64CanReadRange_region_head pol _ _ rfl 56 hkeysNw (by dsimp only; omega)
  have hwS0 : a64CanWriteRange pol (spB + 0#64) 8 = true := a64CanWriteRange_stack pol spB 176 0 rfl hhigh hspNw (by omega)
  have hwS1 : a64CanWriteRange pol (spB + 8#64) 8 = true := a64CanWriteRange_stack pol spB 176 8 rfl hhigh hspNw (by omega)
  have hwS2 : a64CanWriteRange pol (spB + 16#64) 8 = true := a64CanWriteRange_stack pol spB 176 16 rfl hhigh hspNw (by omega)
  have hwS3 : a64CanWriteRange pol (spB + 24#64) 8 = true := a64CanWriteRange_stack pol spB 176 24 rfl hhigh hspNw (by omega)
  have hwS4 : a64CanWriteRange pol (spB + 32#64) 8 = true := a64CanWriteRange_stack pol spB 176 32 rfl hhigh hspNw (by omega)
  have hwS5 : a64CanWriteRange pol (spB + 40#64) 8 = true := a64CanWriteRange_stack pol spB 176 40 rfl hhigh hspNw (by omega)
  have hwS6 : a64CanWriteRange pol (spB + 48#64) 8 = true := a64CanWriteRange_stack pol spB 176 48 rfl hhigh hspNw (by omega)
  have hwS7 : a64CanWriteRange pol (spB + 56#64) 8 = true := a64CanWriteRange_stack pol spB 176 56 rfl hhigh hspNw (by omega)
  have hwS8 : a64CanWriteRange pol (spB + 64#64) 8 = true := a64CanWriteRange_stack pol spB 176 64 rfl hhigh hspNw (by omega)
  have hwS9 : a64CanWriteRange pol (spB + 72#64) 8 = true := a64CanWriteRange_stack pol spB 176 72 rfl hhigh hspNw (by omega)
  cases st1 with
  | mk regs sp pc flags mem retAddr argSize steps halted log =>
    dsimp only at hnh hpc hspEq hsteps hret hx0 hx1 hx2 hx4 hx5 hx6 hx7 hx9 hx10 hx11 hx12 hcs hkeys
    subst hnh hpc hspEq hsteps hret
    apply exists_of_execSteps
    · apply execSteps_cons; · exact step_subsReg_zr rfl kem_dec_39 (readRegZ_of_reg rfl hx2) (readRegZ_of_reg rfl hx4)
      apply execSteps_cons; · exact step_csinc_zr rfl kem_dec_40 (csinc_ne_subFlags (init.regs regX2) 0#64)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 0#64) rfl kem_dec_41 rfl hwS0 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 0#64) rfl kem_dec_42 rfl hrS0; rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · exact step_subReg rfl kem_dec_43 (readRegZ_step_ne rfl (readRegZ_step_ne rfl (readRegZ_of_reg rfl hx4))) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 8#64) rfl kem_dec_44 rfl hwS1 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl kem_dec_45
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx4
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 0#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 0#64)) rfl kem_dec_46
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrK0
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 0 spB 176 8 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 0 spB 176 0 _ hkeysNw hspNw (by omega) (by omega) hdK]
              exact hkeys 0 (by omega))
      apply execSteps_cons
      · exact step_strU64 (addr := spB + 16#64) rfl kem_dec_47 rfl hwS2
          (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl kem_dec_48
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx5
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 8#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 8#64)) rfl kem_dec_49
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrK1
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 8 spB 176 16 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 8 spB 176 8 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 8 spB 176 0 _ hkeysNw hspNw (by omega) (by omega) hdK]
              exact hkeys 8 (by omega))
      apply execSteps_cons
      · exact step_strU64 (addr := spB + 24#64) rfl kem_dec_50 rfl hwS3
          (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl kem_dec_51
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx6
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 16#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 16#64)) rfl kem_dec_52
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrK2
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 16 spB 176 24 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 16 spB 176 16 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 16 spB 176 8 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 16 spB 176 0 _ hkeysNw hspNw (by omega) (by omega) hdK]
              exact hkeys 16 (by omega))
      apply execSteps_cons
      · exact step_strU64 (addr := spB + 32#64) rfl kem_dec_53 rfl hwS4
          (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl kem_dec_54
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx7
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 24#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 24#64)) rfl kem_dec_55
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrK3
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 24 spB 176 32 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 24 spB 176 24 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 24 spB 176 16 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 24 spB 176 8 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 24 spB 176 0 _ hkeysNw hspNw (by omega) (by omega) hdK]
              exact hkeys 24 (by omega))
      apply execSteps_cons
      · exact step_strU64 (addr := spB + 40#64) rfl kem_dec_56 rfl hwS5
          (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl kem_dec_57
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx9
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 32#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 32#64)) rfl kem_dec_58
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrK4
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 32 spB 176 40 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 32 spB 176 32 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 32 spB 176 24 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 32 spB 176 16 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 32 spB 176 8 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 32 spB 176 0 _ hkeysNw hspNw (by omega) (by omega) hdK]
              exact hkeys 32 (by omega))
      apply execSteps_cons
      · exact step_strU64 (addr := spB + 48#64) rfl kem_dec_59 rfl hwS6
          (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl kem_dec_60
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx10
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 40#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 40#64)) rfl kem_dec_61
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrK5
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 40 spB 176 48 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 40 spB 176 40 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 40 spB 176 32 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 40 spB 176 24 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 40 spB 176 16 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 40 spB 176 8 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 40 spB 176 0 _ hkeysNw hspNw (by omega) (by omega) hdK]
              exact hkeys 40 (by omega))
      apply execSteps_cons
      · exact step_strU64 (addr := spB + 56#64) rfl kem_dec_62 rfl hwS7
          (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl kem_dec_63
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx11
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 48#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 48#64)) rfl kem_dec_64
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrK6
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 48 spB 176 56 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 48 spB 176 48 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 48 spB 176 40 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 48 spB 176 32 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 48 spB 176 24 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 48 spB 176 16 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 48 spB 176 8 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 48 spB 176 0 _ hkeysNw hspNw (by omega) (by omega) hdK]
              exact hkeys 48 (by omega))
      apply execSteps_cons
      · exact step_strU64 (addr := spB + 64#64) rfl kem_dec_65 rfl hwS8
          (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl kem_dec_66
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx0
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx12
      apply execSteps_cons
      · exact step_ldrU64 (addr := init.regs regX0 + 56#64) (v := readMem64Le init.stackMem0 (init.regs regX0 + 56#64)) rfl kem_dec_67
          (by rw [readRegSp_writeRegZ_eq rfl rfl, bv64_add_zero_shift]) hrK7
          (by rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 176 64 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 176 56 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 176 48 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 176 40 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 176 32 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 176 24 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 176 16 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 176 8 _ hkeysNw hspNw (by omega) (by omega) hdK]
              rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 56 spB 176 0 _ hkeysNw hspNw (by omega) (by omega) hdK]
              exact hkeys 56 (by omega))
      apply execSteps_one
      exact step_strU64 (addr := spB + 72#64) rfl kem_dec_68 rfl hwS9
          (readRegZ_writeRegZ_eq rfl rfl)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx1
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx4
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx5
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx6
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx7
      · intro k hk
        match k with
        | 0 => dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 0 72 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 0 64 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 0 56 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 0 48 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 0 40 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 0 32 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 0 24 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 0 16 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 0 8 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
        | 1 => dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 8 72 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 8 64 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 8 56 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 8 48 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 8 40 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 8 32 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 8 24 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 8 16 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
        | 2 => dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 16 72 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 16 64 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 16 56 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 16 48 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 16 40 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 16 32 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 16 24 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
        | 3 => dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 24 72 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 24 64 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 24 56 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 24 48 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 24 40 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 24 32 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
        | 4 => dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 32 72 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 32 64 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 32 56 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 32 48 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 32 40 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
        | 5 => dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 40 72 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 40 64 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 40 56 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 40 48 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
        | 6 => dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 48 72 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 48 64 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 48 56 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
        | 7 => dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 56 72 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 56 64 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
        | 8 => dsimp only; rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 64 72 _ hspNw (by omega) (by omega) (by omega)]; rw [readMem64Le_writeMem64Le_eq]
        | 9 => dsimp only; rw [readMem64Le_writeMem64Le_eq]
        | k' + 10 => omega
      · intro s hs
        dsimp only
        have hge : 19 ≤ s.val := by
          simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
        exact hcs s hs

/-- Lane 0 of `mlkem1024_ct_select_exec` (insts 69..83): branchless CT word select for limb 0. -/
private theorem kem_lane0 (init : A64NRInit) (havoc : A64CalleeHavoc)
    (st : A64NRState)
    (hsp : 176 ≤ init.sp.toNat)
    (houtNw : NonWrapping (init.regs regX1) 64)
    (hdStackOut : DisjointRanges (init.sp - 176#64) 176 (init.regs regX1) 64)
    (hnh : st.halted = false) (hpc : st.pc = 276#64) (hspEq : st.sp = init.sp - 176#64)
    (hsteps : st.steps = 69) (hret : st.retAddr = init.retAddr)
    (hx1 : st.regs regX1 = init.regs regX1)
    (hx4 : st.regs regX4 = 0#64) (hx5 : st.regs regX5 = 8#64)
    (hx6 : st.regs regX6 = 16#64) (hx7 : st.regs regX7 = 24#64)
    (hslots : ∀ k, k < 10 →
      readMem64Le st.mem (init.sp - 176#64 + BitVec.ofNat 64 (8 * k)) =
        match k with
        | 0 => if init.regs regX2 == 0#64 then 1#64 else 0#64
        | 1 => 0#64 - (if init.regs regX2 == 0#64 then 1#64 else 0#64)
        | k' + 2 => readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 (8 * k')))
    (hcs : ∀ s ∈ a64CalleeSavedRegs, st.regs s = init.regs s) :
    let pol := mlkemCtSelectMemPolicy init
    let spB := init.sp - 176#64
    let ct := init.regs regX2
    let sW := readMem64Le init.stackMem0 (init.regs regX0 + 0#64)
    let rW := readMem64Le init.stackMem0 (init.regs regX0 + 32#64)
    ∃ st',
      execSteps pol [] havoc mlkemCtSelectBytes 15 st = some st' ∧
      st'.halted = false ∧
      st'.pc = 336#64 ∧
      st'.sp = spB ∧
      st'.steps = 84 ∧
      st'.retAddr = init.retAddr ∧
      st'.regs regX1 = init.regs regX1 ∧
      st'.regs regX4 = 0#64 ∧ st'.regs regX5 = 8#64 ∧
      st'.regs regX6 = 16#64 ∧ st'.regs regX7 = 24#64 ∧
      readMem64Le st'.mem (init.regs regX1 + 0#64) = mlkemCtSelectWordSpec ct sW rW ∧
      (∀ off, off + 8 ≤ 64 → (off + 8 ≤ 0 ∨ 0 + 8 ≤ off) →
        readMem64Le st'.mem (init.regs regX1 + BitVec.ofNat 64 off) =
        readMem64Le st.mem (init.regs regX1 + BitVec.ofNat 64 off)) ∧
      (∀ k, k < 10 →
        readMem64Le st'.mem (spB + BitVec.ofNat 64 (8 * k)) =
          match k with
          | 0 => if ct == 0#64 then 1#64 else 0#64
          | 1 => 0#64 - (if ct == 0#64 then 1#64 else 0#64)
          | k' + 2 => readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 (8 * k'))) ∧
      (∀ s ∈ a64CalleeSavedRegs, st'.regs s = init.regs s) := by
  intro pol spB ct sW rW
  have hspB_toNat : spB.toNat = init.sp.toNat - 176 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 176 := by unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 176 := by change init.sp.toNat = spB.toNat + 176; omega
  have hrS  : a64CanReadRange  pol (spB + 16#64) 8 = true := a64CanReadRange_stack  pol spB 176 16 rfl hhigh hspNw (by omega)
  have hrR  : a64CanReadRange  pol (spB + 48#64) 8 = true := a64CanReadRange_stack  pol spB 176 48 rfl hhigh hspNw (by omega)
  have hrM  : a64CanReadRange  pol (spB + 8#64) 8 = true := a64CanReadRange_stack  pol spB 176 8 rfl hhigh hspNw (by omega)
  have hrT0 : a64CanReadRange  pol (spB + 80#64) 8 = true := a64CanReadRange_stack  pol spB 176 80 rfl hhigh hspNw (by omega)
  have hrT1 : a64CanReadRange  pol (spB + 88#64) 8 = true := a64CanReadRange_stack  pol spB 176 88 rfl hhigh hspNw (by omega)
  have hrT2 : a64CanReadRange  pol (spB + 96#64) 8 = true := a64CanReadRange_stack  pol spB 176 96 rfl hhigh hspNw (by omega)
  have hwT0 : a64CanWriteRange pol (spB + 80#64) 8 = true := a64CanWriteRange_stack pol spB 176 80 rfl hhigh hspNw (by omega)
  have hwT1 : a64CanWriteRange pol (spB + 88#64) 8 = true := a64CanWriteRange_stack pol spB 176 88 rfl hhigh hspNw (by omega)
  have hwT2 : a64CanWriteRange pol (spB + 96#64) 8 = true := a64CanWriteRange_stack pol spB 176 96 rfl hhigh hspNw (by omega)
  have hwO  : a64CanWriteRange pol (init.regs regX1 + 0#64) 8 = true :=
    a64CanWriteRange_region_second pol _ _ [] rfl rfl 0 houtNw (by dsimp only; omega)
  cases st with
  | mk regs sp pc flags mem retAddr argSize steps halted log =>
    dsimp only at hnh hpc hspEq hsteps hret hx1 hx4 hx5 hx6 hx7 hslots hcs
    subst hnh hpc hspEq hsteps hret
    have hvS : readMem64Le mem (spB + 16#64) = sW := hslots 2 (by omega)
    have hvR : readMem64Le mem (spB + 48#64) = rW := hslots 6 (by omega)
    have hvM : readMem64Le mem (spB + 8#64) = 0#64 - (if ct == 0#64 then 1#64 else 0#64) := hslots 1 (by omega)
    apply exists_of_execSteps
    · apply execSteps_cons; · exact step_ldrU64 (addr := spB + 16#64) rfl kem_dec_69 rfl hrS hvS
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 48#64) rfl kem_dec_70 rfl hrR hvR
      apply execSteps_cons; · exact step_eorReg rfl kem_dec_71 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 80#64) rfl kem_dec_72 rfl hwT0 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 80#64) rfl kem_dec_73 rfl hrT0; rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 8#64) (v := 0#64 - (if ct == 0#64 then 1#64 else 0#64)) rfl kem_dec_74 rfl hrM (by rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 8 80 _ hspNw (by omega) (by omega) (by omega)]; exact hvM)
      apply execSteps_cons; · exact step_andReg rfl kem_dec_75 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 88#64) rfl kem_dec_76 rfl hwT1 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 48#64) (v := rW) rfl kem_dec_77 rfl hrR (by rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 48 88 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_slot_ne _ spB 176 48 80 _ hspNw (by omega) (by omega) (by omega)]; exact hvR)
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 88#64) rfl kem_dec_78 rfl hrT1; rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · exact step_eorReg rfl kem_dec_79 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 96#64) rfl kem_dec_80 rfl hwT2 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl kem_dec_81
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx1
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx4
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 96#64) rfl kem_dec_82 rfl hrT2; rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_one
      exact step_strU64 (addr := init.regs regX1 + 0#64) rfl kem_dec_83
        (by rw [readRegSp_step_ne rfl (readRegSp_writeRegZ_eq rfl rfl), bv64_add_zero_shift]) hwO
        (readRegZ_writeRegZ_eq rfl rfl)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx1
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx4
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx5
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx6
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx7
      · dsimp only; rw [readMem64Le_writeMem64Le_eq]; exact bv_ct_select_eq ct sW rW
      · intro off hoff hne
        have hd' : DisjointRanges (init.regs regX1) 64 spB 176 := Or.symm hdStackOut
        dsimp only
        rw [readMem64Le_writeMem64Le_slot_ne _ (init.regs regX1) 64 off 0 _ houtNw hoff (by omega) hne]
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 96 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 88 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 80 _ houtNw hspNw hoff (by omega) hd']
      · intro k hk
        dsimp only
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 176 (8 * k) (init.regs regX1) 64 0 _ hspNw houtNw (by omega) (by omega) hdStackOut]
        rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 (8 * k) 96 _ hspNw (by omega) (by omega) (by omega)]
        rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 (8 * k) 88 _ hspNw (by omega) (by omega) (by omega)]
        rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 (8 * k) 80 _ hspNw (by omega) (by omega) (by omega)]
        exact hslots k hk
      · intro s hs
        dsimp only
        have hge : 19 ≤ s.val := by
          simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
        exact hcs s hs

/-- Lane 1 of `mlkem1024_ct_select_exec` (insts 84..98): branchless CT word select for limb 1. -/
private theorem kem_lane1 (init : A64NRInit) (havoc : A64CalleeHavoc)
    (st : A64NRState)
    (hsp : 176 ≤ init.sp.toNat)
    (houtNw : NonWrapping (init.regs regX1) 64)
    (hdStackOut : DisjointRanges (init.sp - 176#64) 176 (init.regs regX1) 64)
    (hnh : st.halted = false) (hpc : st.pc = 336#64) (hspEq : st.sp = init.sp - 176#64)
    (hsteps : st.steps = 84) (hret : st.retAddr = init.retAddr)
    (hx1 : st.regs regX1 = init.regs regX1)
    (hx4 : st.regs regX4 = 0#64) (hx5 : st.regs regX5 = 8#64)
    (hx6 : st.regs regX6 = 16#64) (hx7 : st.regs regX7 = 24#64)
    (hslots : ∀ k, k < 10 →
      readMem64Le st.mem (init.sp - 176#64 + BitVec.ofNat 64 (8 * k)) =
        match k with
        | 0 => if init.regs regX2 == 0#64 then 1#64 else 0#64
        | 1 => 0#64 - (if init.regs regX2 == 0#64 then 1#64 else 0#64)
        | k' + 2 => readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 (8 * k')))
    (hcs : ∀ s ∈ a64CalleeSavedRegs, st.regs s = init.regs s) :
    let pol := mlkemCtSelectMemPolicy init
    let spB := init.sp - 176#64
    let ct := init.regs regX2
    let sW := readMem64Le init.stackMem0 (init.regs regX0 + 8#64)
    let rW := readMem64Le init.stackMem0 (init.regs regX0 + 40#64)
    ∃ st',
      execSteps pol [] havoc mlkemCtSelectBytes 15 st = some st' ∧
      st'.halted = false ∧
      st'.pc = 396#64 ∧
      st'.sp = spB ∧
      st'.steps = 99 ∧
      st'.retAddr = init.retAddr ∧
      st'.regs regX1 = init.regs regX1 ∧
      st'.regs regX4 = 0#64 ∧ st'.regs regX5 = 8#64 ∧
      st'.regs regX6 = 16#64 ∧ st'.regs regX7 = 24#64 ∧
      readMem64Le st'.mem (init.regs regX1 + 8#64) = mlkemCtSelectWordSpec ct sW rW ∧
      (∀ off, off + 8 ≤ 64 → (off + 8 ≤ 8 ∨ 8 + 8 ≤ off) →
        readMem64Le st'.mem (init.regs regX1 + BitVec.ofNat 64 off) =
        readMem64Le st.mem (init.regs regX1 + BitVec.ofNat 64 off)) ∧
      (∀ k, k < 10 →
        readMem64Le st'.mem (spB + BitVec.ofNat 64 (8 * k)) =
          match k with
          | 0 => if ct == 0#64 then 1#64 else 0#64
          | 1 => 0#64 - (if ct == 0#64 then 1#64 else 0#64)
          | k' + 2 => readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 (8 * k'))) ∧
      (∀ s ∈ a64CalleeSavedRegs, st'.regs s = init.regs s) := by
  intro pol spB ct sW rW
  have hspB_toNat : spB.toNat = init.sp.toNat - 176 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 176 := by unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 176 := by change init.sp.toNat = spB.toNat + 176; omega
  have hrS  : a64CanReadRange  pol (spB + 24#64) 8 = true := a64CanReadRange_stack  pol spB 176 24 rfl hhigh hspNw (by omega)
  have hrR  : a64CanReadRange  pol (spB + 56#64) 8 = true := a64CanReadRange_stack  pol spB 176 56 rfl hhigh hspNw (by omega)
  have hrM  : a64CanReadRange  pol (spB + 8#64) 8 = true := a64CanReadRange_stack  pol spB 176 8 rfl hhigh hspNw (by omega)
  have hrT0 : a64CanReadRange  pol (spB + 104#64) 8 = true := a64CanReadRange_stack  pol spB 176 104 rfl hhigh hspNw (by omega)
  have hrT1 : a64CanReadRange  pol (spB + 112#64) 8 = true := a64CanReadRange_stack  pol spB 176 112 rfl hhigh hspNw (by omega)
  have hrT2 : a64CanReadRange  pol (spB + 120#64) 8 = true := a64CanReadRange_stack  pol spB 176 120 rfl hhigh hspNw (by omega)
  have hwT0 : a64CanWriteRange pol (spB + 104#64) 8 = true := a64CanWriteRange_stack pol spB 176 104 rfl hhigh hspNw (by omega)
  have hwT1 : a64CanWriteRange pol (spB + 112#64) 8 = true := a64CanWriteRange_stack pol spB 176 112 rfl hhigh hspNw (by omega)
  have hwT2 : a64CanWriteRange pol (spB + 120#64) 8 = true := a64CanWriteRange_stack pol spB 176 120 rfl hhigh hspNw (by omega)
  have hwO  : a64CanWriteRange pol (init.regs regX1 + 8#64) 8 = true :=
    a64CanWriteRange_region_second pol _ _ [] rfl rfl 8 houtNw (by dsimp only; omega)
  cases st with
  | mk regs sp pc flags mem retAddr argSize steps halted log =>
    dsimp only at hnh hpc hspEq hsteps hret hx1 hx4 hx5 hx6 hx7 hslots hcs
    subst hnh hpc hspEq hsteps hret
    have hvS : readMem64Le mem (spB + 24#64) = sW := hslots 3 (by omega)
    have hvR : readMem64Le mem (spB + 56#64) = rW := hslots 7 (by omega)
    have hvM : readMem64Le mem (spB + 8#64) = 0#64 - (if ct == 0#64 then 1#64 else 0#64) := hslots 1 (by omega)
    apply exists_of_execSteps
    · apply execSteps_cons; · exact step_ldrU64 (addr := spB + 24#64) rfl kem_dec_84 rfl hrS hvS
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 56#64) rfl kem_dec_85 rfl hrR hvR
      apply execSteps_cons; · exact step_eorReg rfl kem_dec_86 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 104#64) rfl kem_dec_87 rfl hwT0 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 104#64) rfl kem_dec_88 rfl hrT0; rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 8#64) (v := 0#64 - (if ct == 0#64 then 1#64 else 0#64)) rfl kem_dec_89 rfl hrM (by rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 8 104 _ hspNw (by omega) (by omega) (by omega)]; exact hvM)
      apply execSteps_cons; · exact step_andReg rfl kem_dec_90 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 112#64) rfl kem_dec_91 rfl hwT1 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 56#64) (v := rW) rfl kem_dec_92 rfl hrR (by rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 56 112 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_slot_ne _ spB 176 56 104 _ hspNw (by omega) (by omega) (by omega)]; exact hvR)
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 112#64) rfl kem_dec_93 rfl hrT1; rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · exact step_eorReg rfl kem_dec_94 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 120#64) rfl kem_dec_95 rfl hwT2 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl kem_dec_96
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx1
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx5
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 120#64) rfl kem_dec_97 rfl hrT2; rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_one
      exact step_strU64 (addr := init.regs regX1 + 8#64) rfl kem_dec_98
        (by rw [readRegSp_step_ne rfl (readRegSp_writeRegZ_eq rfl rfl), bv64_add_zero_shift]) hwO
        (readRegZ_writeRegZ_eq rfl rfl)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx1
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx4
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx5
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx6
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx7
      · dsimp only; rw [readMem64Le_writeMem64Le_eq]; exact bv_ct_select_eq ct sW rW
      · intro off hoff hne
        have hd' : DisjointRanges (init.regs regX1) 64 spB 176 := Or.symm hdStackOut
        dsimp only
        rw [readMem64Le_writeMem64Le_slot_ne _ (init.regs regX1) 64 off 8 _ houtNw hoff (by omega) hne]
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 120 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 112 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 104 _ houtNw hspNw hoff (by omega) hd']
      · intro k hk
        dsimp only
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 176 (8 * k) (init.regs regX1) 64 8 _ hspNw houtNw (by omega) (by omega) hdStackOut]
        rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 (8 * k) 120 _ hspNw (by omega) (by omega) (by omega)]
        rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 (8 * k) 112 _ hspNw (by omega) (by omega) (by omega)]
        rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 (8 * k) 104 _ hspNw (by omega) (by omega) (by omega)]
        exact hslots k hk
      · intro s hs
        dsimp only
        have hge : 19 ≤ s.val := by
          simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
        exact hcs s hs

/-- Lane 2 of `mlkem1024_ct_select_exec` (insts 99..113): branchless CT word select for limb 2. -/
private theorem kem_lane2 (init : A64NRInit) (havoc : A64CalleeHavoc)
    (st : A64NRState)
    (hsp : 176 ≤ init.sp.toNat)
    (houtNw : NonWrapping (init.regs regX1) 64)
    (hdStackOut : DisjointRanges (init.sp - 176#64) 176 (init.regs regX1) 64)
    (hnh : st.halted = false) (hpc : st.pc = 396#64) (hspEq : st.sp = init.sp - 176#64)
    (hsteps : st.steps = 99) (hret : st.retAddr = init.retAddr)
    (hx1 : st.regs regX1 = init.regs regX1)
    (hx4 : st.regs regX4 = 0#64) (hx5 : st.regs regX5 = 8#64)
    (hx6 : st.regs regX6 = 16#64) (hx7 : st.regs regX7 = 24#64)
    (hslots : ∀ k, k < 10 →
      readMem64Le st.mem (init.sp - 176#64 + BitVec.ofNat 64 (8 * k)) =
        match k with
        | 0 => if init.regs regX2 == 0#64 then 1#64 else 0#64
        | 1 => 0#64 - (if init.regs regX2 == 0#64 then 1#64 else 0#64)
        | k' + 2 => readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 (8 * k')))
    (hcs : ∀ s ∈ a64CalleeSavedRegs, st.regs s = init.regs s) :
    let pol := mlkemCtSelectMemPolicy init
    let spB := init.sp - 176#64
    let ct := init.regs regX2
    let sW := readMem64Le init.stackMem0 (init.regs regX0 + 16#64)
    let rW := readMem64Le init.stackMem0 (init.regs regX0 + 48#64)
    ∃ st',
      execSteps pol [] havoc mlkemCtSelectBytes 15 st = some st' ∧
      st'.halted = false ∧
      st'.pc = 456#64 ∧
      st'.sp = spB ∧
      st'.steps = 114 ∧
      st'.retAddr = init.retAddr ∧
      st'.regs regX1 = init.regs regX1 ∧
      st'.regs regX4 = 0#64 ∧ st'.regs regX5 = 8#64 ∧
      st'.regs regX6 = 16#64 ∧ st'.regs regX7 = 24#64 ∧
      readMem64Le st'.mem (init.regs regX1 + 16#64) = mlkemCtSelectWordSpec ct sW rW ∧
      (∀ off, off + 8 ≤ 64 → (off + 8 ≤ 16 ∨ 16 + 8 ≤ off) →
        readMem64Le st'.mem (init.regs regX1 + BitVec.ofNat 64 off) =
        readMem64Le st.mem (init.regs regX1 + BitVec.ofNat 64 off)) ∧
      (∀ k, k < 10 →
        readMem64Le st'.mem (spB + BitVec.ofNat 64 (8 * k)) =
          match k with
          | 0 => if ct == 0#64 then 1#64 else 0#64
          | 1 => 0#64 - (if ct == 0#64 then 1#64 else 0#64)
          | k' + 2 => readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 (8 * k'))) ∧
      (∀ s ∈ a64CalleeSavedRegs, st'.regs s = init.regs s) := by
  intro pol spB ct sW rW
  have hspB_toNat : spB.toNat = init.sp.toNat - 176 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 176 := by unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 176 := by change init.sp.toNat = spB.toNat + 176; omega
  have hrS  : a64CanReadRange  pol (spB + 32#64) 8 = true := a64CanReadRange_stack  pol spB 176 32 rfl hhigh hspNw (by omega)
  have hrR  : a64CanReadRange  pol (spB + 64#64) 8 = true := a64CanReadRange_stack  pol spB 176 64 rfl hhigh hspNw (by omega)
  have hrM  : a64CanReadRange  pol (spB + 8#64) 8 = true := a64CanReadRange_stack  pol spB 176 8 rfl hhigh hspNw (by omega)
  have hrT0 : a64CanReadRange  pol (spB + 128#64) 8 = true := a64CanReadRange_stack  pol spB 176 128 rfl hhigh hspNw (by omega)
  have hrT1 : a64CanReadRange  pol (spB + 136#64) 8 = true := a64CanReadRange_stack  pol spB 176 136 rfl hhigh hspNw (by omega)
  have hrT2 : a64CanReadRange  pol (spB + 144#64) 8 = true := a64CanReadRange_stack  pol spB 176 144 rfl hhigh hspNw (by omega)
  have hwT0 : a64CanWriteRange pol (spB + 128#64) 8 = true := a64CanWriteRange_stack pol spB 176 128 rfl hhigh hspNw (by omega)
  have hwT1 : a64CanWriteRange pol (spB + 136#64) 8 = true := a64CanWriteRange_stack pol spB 176 136 rfl hhigh hspNw (by omega)
  have hwT2 : a64CanWriteRange pol (spB + 144#64) 8 = true := a64CanWriteRange_stack pol spB 176 144 rfl hhigh hspNw (by omega)
  have hwO  : a64CanWriteRange pol (init.regs regX1 + 16#64) 8 = true :=
    a64CanWriteRange_region_second pol _ _ [] rfl rfl 16 houtNw (by dsimp only; omega)
  cases st with
  | mk regs sp pc flags mem retAddr argSize steps halted log =>
    dsimp only at hnh hpc hspEq hsteps hret hx1 hx4 hx5 hx6 hx7 hslots hcs
    subst hnh hpc hspEq hsteps hret
    have hvS : readMem64Le mem (spB + 32#64) = sW := hslots 4 (by omega)
    have hvR : readMem64Le mem (spB + 64#64) = rW := hslots 8 (by omega)
    have hvM : readMem64Le mem (spB + 8#64) = 0#64 - (if ct == 0#64 then 1#64 else 0#64) := hslots 1 (by omega)
    apply exists_of_execSteps
    · apply execSteps_cons; · exact step_ldrU64 (addr := spB + 32#64) rfl kem_dec_99 rfl hrS hvS
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 64#64) rfl kem_dec_100 rfl hrR hvR
      apply execSteps_cons; · exact step_eorReg rfl kem_dec_101 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 128#64) rfl kem_dec_102 rfl hwT0 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 128#64) rfl kem_dec_103 rfl hrT0; rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 8#64) (v := 0#64 - (if ct == 0#64 then 1#64 else 0#64)) rfl kem_dec_104 rfl hrM (by rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 8 128 _ hspNw (by omega) (by omega) (by omega)]; exact hvM)
      apply execSteps_cons; · exact step_andReg rfl kem_dec_105 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 136#64) rfl kem_dec_106 rfl hwT1 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 64#64) (v := rW) rfl kem_dec_107 rfl hrR (by rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 64 136 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_slot_ne _ spB 176 64 128 _ hspNw (by omega) (by omega) (by omega)]; exact hvR)
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 136#64) rfl kem_dec_108 rfl hrT1; rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · exact step_eorReg rfl kem_dec_109 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 144#64) rfl kem_dec_110 rfl hwT2 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl kem_dec_111
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx1
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx6
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 144#64) rfl kem_dec_112 rfl hrT2; rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_one
      exact step_strU64 (addr := init.regs regX1 + 16#64) rfl kem_dec_113
        (by rw [readRegSp_step_ne rfl (readRegSp_writeRegZ_eq rfl rfl), bv64_add_zero_shift]) hwO
        (readRegZ_writeRegZ_eq rfl rfl)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx1
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx4
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx5
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx6
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx7
      · dsimp only; rw [readMem64Le_writeMem64Le_eq]; exact bv_ct_select_eq ct sW rW
      · intro off hoff hne
        have hd' : DisjointRanges (init.regs regX1) 64 spB 176 := Or.symm hdStackOut
        dsimp only
        rw [readMem64Le_writeMem64Le_slot_ne _ (init.regs regX1) 64 off 16 _ houtNw hoff (by omega) hne]
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 144 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 136 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 128 _ houtNw hspNw hoff (by omega) hd']
      · intro k hk
        dsimp only
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 176 (8 * k) (init.regs regX1) 64 16 _ hspNw houtNw (by omega) (by omega) hdStackOut]
        rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 (8 * k) 144 _ hspNw (by omega) (by omega) (by omega)]
        rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 (8 * k) 136 _ hspNw (by omega) (by omega) (by omega)]
        rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 (8 * k) 128 _ hspNw (by omega) (by omega) (by omega)]
        exact hslots k hk
      · intro s hs
        dsimp only
        have hge : 19 ≤ s.val := by
          simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
        exact hcs s hs

/-- Lane 3 of `mlkem1024_ct_select_exec` (insts 114..128): branchless CT word select for limb 3. -/
private theorem kem_lane3 (init : A64NRInit) (havoc : A64CalleeHavoc)
    (st : A64NRState)
    (hsp : 176 ≤ init.sp.toNat)
    (houtNw : NonWrapping (init.regs regX1) 64)
    (hdStackOut : DisjointRanges (init.sp - 176#64) 176 (init.regs regX1) 64)
    (hnh : st.halted = false) (hpc : st.pc = 456#64) (hspEq : st.sp = init.sp - 176#64)
    (hsteps : st.steps = 114) (hret : st.retAddr = init.retAddr)
    (hx1 : st.regs regX1 = init.regs regX1)
    (hx4 : st.regs regX4 = 0#64) (hx5 : st.regs regX5 = 8#64)
    (hx6 : st.regs regX6 = 16#64) (hx7 : st.regs regX7 = 24#64)
    (hslots : ∀ k, k < 10 →
      readMem64Le st.mem (init.sp - 176#64 + BitVec.ofNat 64 (8 * k)) =
        match k with
        | 0 => if init.regs regX2 == 0#64 then 1#64 else 0#64
        | 1 => 0#64 - (if init.regs regX2 == 0#64 then 1#64 else 0#64)
        | k' + 2 => readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 (8 * k')))
    (hcs : ∀ s ∈ a64CalleeSavedRegs, st.regs s = init.regs s) :
    let pol := mlkemCtSelectMemPolicy init
    let spB := init.sp - 176#64
    let ct := init.regs regX2
    let sW := readMem64Le init.stackMem0 (init.regs regX0 + 24#64)
    let rW := readMem64Le init.stackMem0 (init.regs regX0 + 56#64)
    ∃ st',
      execSteps pol [] havoc mlkemCtSelectBytes 15 st = some st' ∧
      st'.halted = false ∧
      st'.pc = 516#64 ∧
      st'.sp = spB ∧
      st'.steps = 129 ∧
      st'.retAddr = init.retAddr ∧
      st'.regs regX1 = init.regs regX1 ∧
      st'.regs regX4 = 0#64 ∧ st'.regs regX5 = 8#64 ∧
      st'.regs regX6 = 16#64 ∧ st'.regs regX7 = 24#64 ∧
      readMem64Le st'.mem (init.regs regX1 + 24#64) = mlkemCtSelectWordSpec ct sW rW ∧
      (∀ off, off + 8 ≤ 64 → (off + 8 ≤ 24 ∨ 24 + 8 ≤ off) →
        readMem64Le st'.mem (init.regs regX1 + BitVec.ofNat 64 off) =
        readMem64Le st.mem (init.regs regX1 + BitVec.ofNat 64 off)) ∧
      (∀ k, k < 10 →
        readMem64Le st'.mem (spB + BitVec.ofNat 64 (8 * k)) =
          match k with
          | 0 => if ct == 0#64 then 1#64 else 0#64
          | 1 => 0#64 - (if ct == 0#64 then 1#64 else 0#64)
          | k' + 2 => readMem64Le init.stackMem0 (init.regs regX0 + BitVec.ofNat 64 (8 * k'))) ∧
      (∀ s ∈ a64CalleeSavedRegs, st'.regs s = init.regs s) := by
  intro pol spB ct sW rW
  have hspB_toNat : spB.toNat = init.sp.toNat - 176 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 176 := by unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 176 := by change init.sp.toNat = spB.toNat + 176; omega
  have hrS  : a64CanReadRange  pol (spB + 40#64) 8 = true := a64CanReadRange_stack  pol spB 176 40 rfl hhigh hspNw (by omega)
  have hrR  : a64CanReadRange  pol (spB + 72#64) 8 = true := a64CanReadRange_stack  pol spB 176 72 rfl hhigh hspNw (by omega)
  have hrM  : a64CanReadRange  pol (spB + 8#64) 8 = true := a64CanReadRange_stack  pol spB 176 8 rfl hhigh hspNw (by omega)
  have hrT0 : a64CanReadRange  pol (spB + 152#64) 8 = true := a64CanReadRange_stack  pol spB 176 152 rfl hhigh hspNw (by omega)
  have hrT1 : a64CanReadRange  pol (spB + 160#64) 8 = true := a64CanReadRange_stack  pol spB 176 160 rfl hhigh hspNw (by omega)
  have hrT2 : a64CanReadRange  pol (spB + 168#64) 8 = true := a64CanReadRange_stack  pol spB 176 168 rfl hhigh hspNw (by omega)
  have hwT0 : a64CanWriteRange pol (spB + 152#64) 8 = true := a64CanWriteRange_stack pol spB 176 152 rfl hhigh hspNw (by omega)
  have hwT1 : a64CanWriteRange pol (spB + 160#64) 8 = true := a64CanWriteRange_stack pol spB 176 160 rfl hhigh hspNw (by omega)
  have hwT2 : a64CanWriteRange pol (spB + 168#64) 8 = true := a64CanWriteRange_stack pol spB 176 168 rfl hhigh hspNw (by omega)
  have hwO  : a64CanWriteRange pol (init.regs regX1 + 24#64) 8 = true :=
    a64CanWriteRange_region_second pol _ _ [] rfl rfl 24 houtNw (by dsimp only; omega)
  cases st with
  | mk regs sp pc flags mem retAddr argSize steps halted log =>
    dsimp only at hnh hpc hspEq hsteps hret hx1 hx4 hx5 hx6 hx7 hslots hcs
    subst hnh hpc hspEq hsteps hret
    have hvS : readMem64Le mem (spB + 40#64) = sW := hslots 5 (by omega)
    have hvR : readMem64Le mem (spB + 72#64) = rW := hslots 9 (by omega)
    have hvM : readMem64Le mem (spB + 8#64) = 0#64 - (if ct == 0#64 then 1#64 else 0#64) := hslots 1 (by omega)
    apply exists_of_execSteps
    · apply execSteps_cons; · exact step_ldrU64 (addr := spB + 40#64) rfl kem_dec_114 rfl hrS hvS
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 72#64) rfl kem_dec_115 rfl hrR hvR
      apply execSteps_cons; · exact step_eorReg rfl kem_dec_116 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 152#64) rfl kem_dec_117 rfl hwT0 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 152#64) rfl kem_dec_118 rfl hrT0; rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 8#64) (v := 0#64 - (if ct == 0#64 then 1#64 else 0#64)) rfl kem_dec_119 rfl hrM (by rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 8 152 _ hspNw (by omega) (by omega) (by omega)]; exact hvM)
      apply execSteps_cons; · exact step_andReg rfl kem_dec_120 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 160#64) rfl kem_dec_121 rfl hwT1 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_ldrU64 (addr := spB + 72#64) (v := rW) rfl kem_dec_122 rfl hrR (by rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 72 160 _ hspNw (by omega) (by omega) (by omega), readMem64Le_writeMem64Le_slot_ne _ spB 176 72 152 _ hspNw (by omega) (by omega) (by omega)]; exact hvR)
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 160#64) rfl kem_dec_123 rfl hrT1; rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_cons; · exact step_eorReg rfl kem_dec_124 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons; · exact step_strU64 (addr := spB + 168#64) rfl kem_dec_125 rfl hwT2 (readRegZ_writeRegZ_eq rfl rfl)
      apply execSteps_cons
      · apply step_addReg rfl kem_dec_126
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx1
        · repeat (apply readRegZ_step_ne rfl)
          exact readRegZ_of_reg rfl hx7
      apply execSteps_cons; · apply step_ldrU64 (addr := spB + 168#64) rfl kem_dec_127 rfl hrT2; rw [readMem64Le_writeMem64Le_eq]
      apply execSteps_one
      exact step_strU64 (addr := init.regs regX1 + 24#64) rfl kem_dec_128
        (by rw [readRegSp_step_ne rfl (readRegSp_writeRegZ_eq rfl rfl), bv64_add_zero_shift]) hwO
        (readRegZ_writeRegZ_eq rfl rfl)
    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx1
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx4
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx5
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx6
      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx7
      · dsimp only; rw [readMem64Le_writeMem64Le_eq]; exact bv_ct_select_eq ct sW rW
      · intro off hoff hne
        have hd' : DisjointRanges (init.regs regX1) 64 spB 176 := Or.symm hdStackOut
        dsimp only
        rw [readMem64Le_writeMem64Le_slot_ne _ (init.regs regX1) 64 off 24 _ houtNw hoff (by omega) hne]
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 168 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 160 _ houtNw hspNw hoff (by omega) hd']
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 64 off spB 176 152 _ houtNw hspNw hoff (by omega) hd']
      · intro k hk
        dsimp only
        rw [readMem64Le_writeMem64Le_disjoint_ranges _ _ 176 (8 * k) (init.regs regX1) 64 24 _ hspNw houtNw (by omega) (by omega) hdStackOut]
        rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 (8 * k) 168 _ hspNw (by omega) (by omega) (by omega)]
        rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 (8 * k) 160 _ hspNw (by omega) (by omega) (by omega)]
        rw [readMem64Le_writeMem64Le_slot_ne _ spB 176 (8 * k) 152 _ hspNw (by omega) (by omega) (by omega)]
        exact hslots k hk
      · intro s hs
        dsimp only
        have hge : 19 ≤ s.val := by
          simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
        exact hcs s hs


/-- End-to-end AArch64 machine-byte refinement theorem for `mlkem1024_ct_select_exec`
    directly over its exact 133 emitted 32-bit ARM64 instruction words (`532` bytes):
    - Exact return `1#64` iff `ct_eq == 0`, else `0#64`.
    - Exact branchless selection of all 4 64-bit shared-secret limbs (`out[0..32)`).
    - **Constant-time exact step count `post.steps = 133`** independent of `ct_eq`.
    - Read-only `%keys[0..64)` untouched (`execA64ExtLogged_ro_preserved`).
    - `sp` restored, AAPCS64 callee-saved registers preserved. -/
theorem mlkem1024_ct_select_a64_refines_spec (init : A64NRInit) (havoc : A64CalleeHavoc)
    (fuel : Nat) (hfuel : 133 ≤ fuel)
    (hsp : 176 ≤ init.sp.toNat)
    (hkeysNw : NonWrapping (init.regs regX0) 64)
    (houtNw : NonWrapping (init.regs regX1) 64)
    (hdStackKeys : DisjointRanges (init.sp - 176#64) 176 (init.regs regX0) 64)
    (hdStackOut : DisjointRanges (init.sp - 176#64) 176 (init.regs regX1) 64) :
    let pol := mlkemCtSelectMemPolicy init
    let ct := init.regs regX2
    let s0 := readMem64Le init.stackMem0 (init.regs regX0 + 0#64)
    let s1 := readMem64Le init.stackMem0 (init.regs regX0 + 8#64)
    let s2 := readMem64Le init.stackMem0 (init.regs regX0 + 16#64)
    let s3 := readMem64Le init.stackMem0 (init.regs regX0 + 24#64)
    let r0 := readMem64Le init.stackMem0 (init.regs regX0 + 32#64)
    let r1 := readMem64Le init.stackMem0 (init.regs regX0 + 40#64)
    let r2 := readMem64Le init.stackMem0 (init.regs regX0 + 48#64)
    let r3 := readMem64Le init.stackMem0 (init.regs regX0 + 56#64)
    ∃ post,
      execA64ExtLogged pol [] havoc mlkemCtSelectBytes fuel (initA64NRState init) = some post ∧
      post.halted = true ∧
      post.steps = 133 ∧
      post.regs regX0 = mlkemCtSelectRetSpec ct ∧
      readMem64Le post.mem (init.regs regX1 + 0#64)  = mlkemCtSelectWordSpec ct s0 r0 ∧
      readMem64Le post.mem (init.regs regX1 + 8#64)  = mlkemCtSelectWordSpec ct s1 r1 ∧
      readMem64Le post.mem (init.regs regX1 + 16#64) = mlkemCtSelectWordSpec ct s2 r2 ∧
      readMem64Le post.mem (init.regs regX1 + 24#64) = mlkemCtSelectWordSpec ct s3 r3 ∧
      a64CalleeSavedPreservedNR init post := by
  intro pol ct s0 s1 s2 s3 r0 r1 r2 r3
  obtain ⟨st1, h1, hnh1, hpc1, hsp1, hst1, hret1, hx0_1, hx1_1, hx2_1,
          hx4_1, hx5_1, hx6_1, hx7_1, hx9_1, hx10_1, hx11_1, hx12_1, hcs1, hkeys1⟩ :=
    kem_chunk1 init havoc hsp hkeysNw hdStackKeys
  obtain ⟨st2, h2, hnh2, hpc2, hsp2, hst2, hret2, hx1_2,
          hx4_2, hx5_2, hx6_2, hx7_2, hslots2, hcs2⟩ :=
    kem_chunk2 init havoc st1 hsp hkeysNw hdStackKeys
      hnh1 hpc1 hsp1 hst1 hret1 hx0_1 hx1_1 hx2_1 hx4_1 hx5_1 hx6_1 hx7_1 hx9_1 hx10_1 hx11_1 hx12_1 hcs1 hkeys1
  obtain ⟨st3, h3, hnh3, hpc3, hsp3, hst3, hret3, hx1_3,
          hx4_3, hx5_3, hx6_3, hx7_3, ho0_3, _hpres3, hslots3, hcs3⟩ :=
    kem_lane0 init havoc st2 hsp houtNw hdStackOut hnh2 hpc2 hsp2 hst2 hret2 hx1_2 hx4_2 hx5_2 hx6_2 hx7_2 hslots2 hcs2
  obtain ⟨st4, h4, hnh4, hpc4, hsp4, hst4, hret4, hx1_4,
          hx4_4, hx5_4, hx6_4, hx7_4, ho1_4, hpres4, hslots4, hcs4⟩ :=
    kem_lane1 init havoc st3 hsp houtNw hdStackOut hnh3 hpc3 hsp3 hst3 hret3 hx1_3 hx4_3 hx5_3 hx6_3 hx7_3 hslots3 hcs3
  obtain ⟨st5, h5, hnh5, hpc5, hsp5, hst5, hret5, hx1_5,
          hx4_5, hx5_5, hx6_5, hx7_5, ho2_5, hpres5, hslots5, hcs5⟩ :=
    kem_lane2 init havoc st4 hsp houtNw hdStackOut hnh4 hpc4 hsp4 hst4 hret4 hx1_4 hx4_4 hx5_4 hx6_4 hx7_4 hslots4 hcs4
  obtain ⟨st6, h6, hnh6, hpc6, hsp6, hst6, hret6, _hx1_6,
          _hx4_6, _hx5_6, _hx6_6, _hx7_6, ho3_6, hpres6, hslots6, hcs6⟩ :=
    kem_lane3 init havoc st5 hsp houtNw hdStackOut hnh5 hpc5 hsp5 hst5 hret5 hx1_5 hx4_5 hx5_5 hx6_5 hx7_5 hslots5 hcs5
  have h16 : execSteps pol [] havoc mlkemCtSelectBytes 129 (initA64NRState init) = some st6 :=
    execSteps_add (execSteps_add (execSteps_add (execSteps_add (execSteps_add h1 h2) h3) h4) h5) h6
  let spB := init.sp - 176#64
  have hspB_toNat : spB.toNat = init.sp.toNat - 176 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 176 := by unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 176 := by change init.sp.toNat = spB.toNat + 176; omega
  have hrS0 : a64CanReadRange pol (spB + 0#64) 8 = true := a64CanReadRange_stack pol spB 176 0 rfl hhigh hspNw (by omega)
  have hspRestore : spB + BitVec.zeroExtend 64 176#12 = init.sp := by
    change (init.sp - BitVec.ofNat 64 176) + BitVec.ofNat 64 176 = init.sp
    exact bv64_sub_add_cancel
  have ho0_6 : readMem64Le st6.mem (init.regs regX1 + 0#64) = mlkemCtSelectWordSpec ct s0 r0 := by
    rw [hpres6 0 (by omega) (by omega), hpres5 0 (by omega) (by omega), hpres4 0 (by omega) (by omega), ho0_3]
  have ho1_6 : readMem64Le st6.mem (init.regs regX1 + 8#64) = mlkemCtSelectWordSpec ct s1 r1 := by
    rw [hpres6 8 (by omega) (by omega), hpres5 8 (by omega) (by omega), ho1_4]
  have ho2_6 : readMem64Le st6.mem (init.regs regX1 + 16#64) = mlkemCtSelectWordSpec ct s2 r2 := by
    rw [hpres6 16 (by omega) (by omega), ho2_5]
  have hvIsOk : readMem64Le st6.mem (spB + 0#64) = mlkemCtSelectRetSpec ct := hslots6 0 (by omega)
  cases st6 with
  | mk regs sp pc flags mem retAddr argSize steps halted log =>
    dsimp only at hnh6 hpc6 hsp6 hst6 hret6 ho0_6 ho1_6 ho2_6 ho3_6 hvIsOk hcs6
    subst hnh6 hpc6 hsp6 hst6 hret6
    have hepi : ∃ post,
        execSteps pol [] havoc mlkemCtSelectBytes 4
          ⟨regs, spB, 516#64, flags, mem, init.retAddr, argSize, 129, false, log⟩ = some post ∧
        post.halted = true ∧ post.steps = 133 ∧ post.sp = init.sp ∧
        post.regs regX0 = mlkemCtSelectRetSpec ct ∧ post.mem = mem ∧
        (∀ s ∈ a64CalleeSavedRegs, post.regs s = init.regs s) := by
      apply exists_of_execSteps
      · apply execSteps_cons; · exact step_ldrU64 (addr := spB + 0#64) rfl kem_dec_129 rfl hrS0 hvIsOk
        apply execSteps_cons; · exact step_orrReg rfl kem_dec_130 (readRegZ_zr _) (readRegZ_writeRegZ_eq rfl rfl)
        apply execSteps_cons; · exact step_addImm_sp rfl kem_dec_131
        apply execSteps_one
        apply step_ret_lr rfl kem_dec_132
        repeat (rw [writeRegZ_ne_b rfl])
        rw [hcs6 regLr (by simp [a64CalleeSavedRegs, regLr])]
        exact init.lrMatches
      · refine ⟨rfl, rfl, hspRestore, ?_, rfl, ?_⟩
        · dsimp only; rw [writeRegZ_eq_nr rfl]; exact BitVec.zero_or
        · intro s hs
          dsimp only
          have hge : 19 ≤ s.val := by
            simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
          exact hcs6 s hs
    obtain ⟨post, hepi', hhalted', hsteps', hsp', hx0', hmem', hcs'⟩ := hepi
    have hall := execSteps_add h16 hepi'
    refine ⟨post, execSteps_to_execA64ExtLogged hall hhalted' fuel (by omega),
      hhalted', hsteps', hx0',
      by rw [hmem']; exact ho0_6, by rw [hmem']; exact ho1_6,
      by rw [hmem']; exact ho2_6, by rw [hmem']; exact ho3_6,
      ⟨hcs', hsp'⟩⟩


/-! ============================================================================
    SECTION 5: Kernel 4 — `rising_tide_promotion_gate` (74 words = 296 B, stack = 64 B)
    7-Law Fail-Closed Rising Tide Provenance Promotion Gate (`fleet-decision-antilockout-tcb`)
    ============================================================================ -/

/-- Pure 7-law Rising Tide Provenance Promotion Gate specification:
    - Law 0: `empty_non_claims > 1 ∨ hardware_override > 1` -> `-6` (`0xfffffffffffffffa`)
    - Law 1: `empty_non_claims ≠ 0` -> `-4` (`0xfffffffffffffffc`)
    - Law 2: `substituted_mask ≠ 0` -> `-2` (`0xfffffffffffffffe`)
    - Law 3: `hardware_override = 1` -> `0` (break-glass ALLOW)
    - Law 4: `stale_mask ≠ 0` -> `-3` (`0xfffffffffffffffd`)
    - Law 5: `required_mask = 0` -> `-5` (`0xfffffffffffffffb`)
    - Law 6: `(verified_mask &&& required_mask) = required_mask` -> `0`, else `-1` (`0xffffffffffffffff`). -/
def risingTideGateSpec (req ver sub stale empNc hwOv : BitVec 64) : BitVec 64 :=
  if !(empNc.toNat ≤ 1 && hwOv.toNat ≤ 1) then 0xfffffffffffffffa#64
  else if empNc != 0#64 then 0xfffffffffffffffc#64
  else if sub != 0#64 then 0xfffffffffffffffe#64
  else if hwOv == 1#64 then 0#64
  else if stale != 0#64 then 0xfffffffffffffffd#64
  else if req == 0#64 then 0xfffffffffffffffb#64
  else if (ver &&& req) == req then 0#64
  else 0xffffffffffffffff#64

-- === rising_tide_promotion_gate (74 words, 296 B, blake3=caea9d007eefde00bce24be1b1de7da97b9c96920b4b89e5965506f6cde4dd89) ===
def risingTideGateWords : List UInt32 := [
  0xd10103ff, 0xd2800006, 0xd2800007, 0xd2800009, 0xd280000a, 0xd280000b,
  0xd280000c, 0xf90003ff, 0xf90007ff, 0xf9000bff, 0xf9000fff, 0xf90013ff,
  0xf90017ff, 0xf9001bff, 0xd2800006, 0xd2800027, 0x92800009, 0xeb07009f,
  0x9a9f87ea, 0xeb0700bf, 0x9a9f87eb, 0x8a0b014c, 0xb400060c, 0xeb06009f,
  0x9a9f07ef, 0xf90003ef, 0xf94003ed, 0xb400006d, 0x92800069, 0x14000028,
  0xeb06005f, 0x9a9f07ef, 0xf90007ef, 0xf94007ed, 0xb400006d, 0x92800029,
  0x14000021, 0xeb0700bf, 0x9a9f17ef, 0xf9000bef, 0xf9400bed, 0xb400006d,
  0xd2800009, 0x1400001a, 0xeb06007f, 0x9a9f07ef, 0xf9000fef, 0xf9400fed,
  0xb400006d, 0x92800049, 0x14000013, 0xeb06001f, 0x9a9f17ef, 0xf90013ef,
  0xf94013ed, 0xb400006d, 0x92800089, 0x1400000c, 0x8a00002f, 0xf90017ef,
  0xf94017ed, 0xeb0001bf, 0x9a9f17ef, 0xf9001bef, 0xf9401bed, 0xb400006d,
  0xd2800009, 0x14000002, 0x92800009, 0x14000002, 0x928000a9, 0xaa0903e0,
  0x910103ff, 0xd65f03c0
]
def risingTideGateBytes : List UInt8 := wordsToLeBytes risingTideGateWords
private theorem rt_dec_0 : fetchDecodeA64Ext risingTideGateBytes 0 = some (.base (.subImm (r5 31) (r5 31) 64#12)) := rfl
private theorem rt_dec_1 : fetchDecodeA64Ext risingTideGateBytes 4 = some (.base (.movz (r5 6) 0#16 0)) := rfl
private theorem rt_dec_2 : fetchDecodeA64Ext risingTideGateBytes 8 = some (.base (.movz (r5 7) 0#16 0)) := rfl
private theorem rt_dec_3 : fetchDecodeA64Ext risingTideGateBytes 12 = some (.base (.movz (r5 9) 0#16 0)) := rfl
private theorem rt_dec_4 : fetchDecodeA64Ext risingTideGateBytes 16 = some (.base (.movz (r5 10) 0#16 0)) := rfl
private theorem rt_dec_5 : fetchDecodeA64Ext risingTideGateBytes 20 = some (.base (.movz (r5 11) 0#16 0)) := rfl
private theorem rt_dec_6 : fetchDecodeA64Ext risingTideGateBytes 24 = some (.base (.movz (r5 12) 0#16 0)) := rfl
private theorem rt_dec_7 : fetchDecodeA64Ext risingTideGateBytes 28 = some (.base (.strU64 (r5 31) (r5 31) 0#12)) := rfl
private theorem rt_dec_8 : fetchDecodeA64Ext risingTideGateBytes 32 = some (.base (.strU64 (r5 31) (r5 31) 1#12)) := rfl
private theorem rt_dec_9 : fetchDecodeA64Ext risingTideGateBytes 36 = some (.base (.strU64 (r5 31) (r5 31) 2#12)) := rfl
private theorem rt_dec_10 : fetchDecodeA64Ext risingTideGateBytes 40 = some (.base (.strU64 (r5 31) (r5 31) 3#12)) := rfl
private theorem rt_dec_11 : fetchDecodeA64Ext risingTideGateBytes 44 = some (.base (.strU64 (r5 31) (r5 31) 4#12)) := rfl
private theorem rt_dec_12 : fetchDecodeA64Ext risingTideGateBytes 48 = some (.base (.strU64 (r5 31) (r5 31) 5#12)) := rfl
private theorem rt_dec_13 : fetchDecodeA64Ext risingTideGateBytes 52 = some (.base (.strU64 (r5 31) (r5 31) 6#12)) := rfl
private theorem rt_dec_14 : fetchDecodeA64Ext risingTideGateBytes 56 = some (.base (.movz (r5 6) 0#16 0)) := rfl
private theorem rt_dec_15 : fetchDecodeA64Ext risingTideGateBytes 60 = some (.base (.movz (r5 7) 1#16 0)) := rfl
private theorem rt_dec_16 : fetchDecodeA64Ext risingTideGateBytes 64 = some (.base (.movn (r5 9) 0#16 0)) := rfl
private theorem rt_dec_17 : fetchDecodeA64Ext risingTideGateBytes 68 = some (.base (.subsReg (r5 31) (r5 4) (r5 7))) := rfl
private theorem rt_dec_18 : fetchDecodeA64Ext risingTideGateBytes 72 = some (.base (.csinc (r5 10) (r5 31) (r5 31) .hi)) := rfl
private theorem rt_dec_19 : fetchDecodeA64Ext risingTideGateBytes 76 = some (.base (.subsReg (r5 31) (r5 5) (r5 7))) := rfl
private theorem rt_dec_20 : fetchDecodeA64Ext risingTideGateBytes 80 = some (.base (.csinc (r5 11) (r5 31) (r5 31) .hi)) := rfl
private theorem rt_dec_21 : fetchDecodeA64Ext risingTideGateBytes 84 = some (.base (.andReg (r5 12) (r5 10) (r5 11))) := rfl
private theorem rt_dec_22 : fetchDecodeA64Ext risingTideGateBytes 88 = some (.base (.cbz (r5 12) 48#19)) := rfl
private theorem rt_dec_23 : fetchDecodeA64Ext risingTideGateBytes 92 = some (.base (.subsReg (r5 31) (r5 4) (r5 6))) := rfl
private theorem rt_dec_24 : fetchDecodeA64Ext risingTideGateBytes 96 = some (.base (.csinc (r5 15) (r5 31) (r5 31) .eq)) := rfl
private theorem rt_dec_25 : fetchDecodeA64Ext risingTideGateBytes 100 = some (.base (.strU64 (r5 15) (r5 31) 0#12)) := rfl
private theorem rt_dec_26 : fetchDecodeA64Ext risingTideGateBytes 104 = some (.base (.ldrU64 (r5 13) (r5 31) 0#12)) := rfl
private theorem rt_dec_27 : fetchDecodeA64Ext risingTideGateBytes 108 = some (.base (.cbz (r5 13) 3#19)) := rfl
private theorem rt_dec_28 : fetchDecodeA64Ext risingTideGateBytes 112 = some (.base (.movn (r5 9) 3#16 0)) := rfl
private theorem rt_dec_29 : fetchDecodeA64Ext risingTideGateBytes 116 = some (.b 40#26) := rfl
private theorem rt_dec_30 : fetchDecodeA64Ext risingTideGateBytes 120 = some (.base (.subsReg (r5 31) (r5 2) (r5 6))) := rfl
private theorem rt_dec_31 : fetchDecodeA64Ext risingTideGateBytes 124 = some (.base (.csinc (r5 15) (r5 31) (r5 31) .eq)) := rfl
private theorem rt_dec_32 : fetchDecodeA64Ext risingTideGateBytes 128 = some (.base (.strU64 (r5 15) (r5 31) 1#12)) := rfl
private theorem rt_dec_33 : fetchDecodeA64Ext risingTideGateBytes 132 = some (.base (.ldrU64 (r5 13) (r5 31) 1#12)) := rfl
private theorem rt_dec_34 : fetchDecodeA64Ext risingTideGateBytes 136 = some (.base (.cbz (r5 13) 3#19)) := rfl
private theorem rt_dec_35 : fetchDecodeA64Ext risingTideGateBytes 140 = some (.base (.movn (r5 9) 1#16 0)) := rfl
private theorem rt_dec_36 : fetchDecodeA64Ext risingTideGateBytes 144 = some (.b 33#26) := rfl
private theorem rt_dec_37 : fetchDecodeA64Ext risingTideGateBytes 148 = some (.base (.subsReg (r5 31) (r5 5) (r5 7))) := rfl
private theorem rt_dec_38 : fetchDecodeA64Ext risingTideGateBytes 152 = some (.base (.csinc (r5 15) (r5 31) (r5 31) .ne)) := rfl
private theorem rt_dec_39 : fetchDecodeA64Ext risingTideGateBytes 156 = some (.base (.strU64 (r5 15) (r5 31) 2#12)) := rfl
private theorem rt_dec_40 : fetchDecodeA64Ext risingTideGateBytes 160 = some (.base (.ldrU64 (r5 13) (r5 31) 2#12)) := rfl
private theorem rt_dec_41 : fetchDecodeA64Ext risingTideGateBytes 164 = some (.base (.cbz (r5 13) 3#19)) := rfl
private theorem rt_dec_42 : fetchDecodeA64Ext risingTideGateBytes 168 = some (.base (.movz (r5 9) 0#16 0)) := rfl
private theorem rt_dec_43 : fetchDecodeA64Ext risingTideGateBytes 172 = some (.b 26#26) := rfl
private theorem rt_dec_44 : fetchDecodeA64Ext risingTideGateBytes 176 = some (.base (.subsReg (r5 31) (r5 3) (r5 6))) := rfl
private theorem rt_dec_45 : fetchDecodeA64Ext risingTideGateBytes 180 = some (.base (.csinc (r5 15) (r5 31) (r5 31) .eq)) := rfl
private theorem rt_dec_46 : fetchDecodeA64Ext risingTideGateBytes 184 = some (.base (.strU64 (r5 15) (r5 31) 3#12)) := rfl
private theorem rt_dec_47 : fetchDecodeA64Ext risingTideGateBytes 188 = some (.base (.ldrU64 (r5 13) (r5 31) 3#12)) := rfl
private theorem rt_dec_48 : fetchDecodeA64Ext risingTideGateBytes 192 = some (.base (.cbz (r5 13) 3#19)) := rfl
private theorem rt_dec_49 : fetchDecodeA64Ext risingTideGateBytes 196 = some (.base (.movn (r5 9) 2#16 0)) := rfl
private theorem rt_dec_50 : fetchDecodeA64Ext risingTideGateBytes 200 = some (.b 19#26) := rfl
private theorem rt_dec_51 : fetchDecodeA64Ext risingTideGateBytes 204 = some (.base (.subsReg (r5 31) (r5 0) (r5 6))) := rfl
private theorem rt_dec_52 : fetchDecodeA64Ext risingTideGateBytes 208 = some (.base (.csinc (r5 15) (r5 31) (r5 31) .ne)) := rfl
private theorem rt_dec_53 : fetchDecodeA64Ext risingTideGateBytes 212 = some (.base (.strU64 (r5 15) (r5 31) 4#12)) := rfl
private theorem rt_dec_54 : fetchDecodeA64Ext risingTideGateBytes 216 = some (.base (.ldrU64 (r5 13) (r5 31) 4#12)) := rfl
private theorem rt_dec_55 : fetchDecodeA64Ext risingTideGateBytes 220 = some (.base (.cbz (r5 13) 3#19)) := rfl
private theorem rt_dec_56 : fetchDecodeA64Ext risingTideGateBytes 224 = some (.base (.movn (r5 9) 4#16 0)) := rfl
private theorem rt_dec_57 : fetchDecodeA64Ext risingTideGateBytes 228 = some (.b 12#26) := rfl
private theorem rt_dec_58 : fetchDecodeA64Ext risingTideGateBytes 232 = some (.base (.andReg (r5 15) (r5 1) (r5 0))) := rfl
private theorem rt_dec_59 : fetchDecodeA64Ext risingTideGateBytes 236 = some (.base (.strU64 (r5 15) (r5 31) 5#12)) := rfl
private theorem rt_dec_60 : fetchDecodeA64Ext risingTideGateBytes 240 = some (.base (.ldrU64 (r5 13) (r5 31) 5#12)) := rfl
private theorem rt_dec_61 : fetchDecodeA64Ext risingTideGateBytes 244 = some (.base (.subsReg (r5 31) (r5 13) (r5 0))) := rfl
private theorem rt_dec_62 : fetchDecodeA64Ext risingTideGateBytes 248 = some (.base (.csinc (r5 15) (r5 31) (r5 31) .ne)) := rfl
private theorem rt_dec_63 : fetchDecodeA64Ext risingTideGateBytes 252 = some (.base (.strU64 (r5 15) (r5 31) 6#12)) := rfl
private theorem rt_dec_64 : fetchDecodeA64Ext risingTideGateBytes 256 = some (.base (.ldrU64 (r5 13) (r5 31) 6#12)) := rfl
private theorem rt_dec_65 : fetchDecodeA64Ext risingTideGateBytes 260 = some (.base (.cbz (r5 13) 3#19)) := rfl
private theorem rt_dec_66 : fetchDecodeA64Ext risingTideGateBytes 264 = some (.base (.movz (r5 9) 0#16 0)) := rfl
private theorem rt_dec_67 : fetchDecodeA64Ext risingTideGateBytes 268 = some (.b 2#26) := rfl
private theorem rt_dec_68 : fetchDecodeA64Ext risingTideGateBytes 272 = some (.base (.movn (r5 9) 0#16 0)) := rfl
private theorem rt_dec_69 : fetchDecodeA64Ext risingTideGateBytes 276 = some (.b 2#26) := rfl
private theorem rt_dec_70 : fetchDecodeA64Ext risingTideGateBytes 280 = some (.base (.movn (r5 9) 5#16 0)) := rfl
private theorem rt_dec_71 : fetchDecodeA64Ext risingTideGateBytes 284 = some (.base (.orrReg (r5 0) (r5 31) (r5 9))) := rfl
private theorem rt_dec_72 : fetchDecodeA64Ext risingTideGateBytes 288 = some (.base (.addImm (r5 31) (r5 31) 64#12)) := rfl
private theorem rt_dec_73 : fetchDecodeA64Ext risingTideGateBytes 292 = some (.base (.ret (r5 30))) := rfl

/-- Memory policy for `rising_tide_promotion_gate`: 64 B stack frame `[sp - 64, sp)`, zero caller buffers. -/
def risingTideGateMemPolicy (init : A64NRInit) : A64MemPolicy :=
  { stackLow  := init.sp - 64#64
    stackHigh := init.sp
    regions   := [] }

/-- Shared 3-step epilogue of `rising_tide_promotion_gate` (`pc = 284`, insts 71..73). -/
private theorem rt_epilogue (init : A64NRInit) (havoc : A64CalleeHavoc)
    (st : A64NRState) (res : BitVec 64)
    (hnh : st.halted = false) (hpc : st.pc = 284#64) (hspEq : st.sp = init.sp - 64#64)
    (hret : st.retAddr = init.retAddr) (hx9 : st.regs regX9 = res)
    (hcs : ∀ s ∈ a64CalleeSavedRegs, st.regs s = init.regs s) :
    let pol := risingTideGateMemPolicy init
    ∃ post,
      execSteps pol [] havoc risingTideGateBytes 3 st = some post ∧
      post.halted = true ∧ post.steps = st.steps + 3 ∧ post.sp = init.sp ∧
      post.regs regX0 = res ∧
      (∀ s ∈ a64CalleeSavedRegs, post.regs s = init.regs s) := by
  intro pol
  have hspRestore : (init.sp - 64#64) + BitVec.zeroExtend 64 64#12 = init.sp := by
    change (init.sp - BitVec.ofNat 64 64) + BitVec.ofNat 64 64 = init.sp
    exact bv64_sub_add_cancel
  cases st with
  | mk regs sp pc flags mem retAddr argSize steps halted log =>
    dsimp only at hnh hpc hspEq hret hx9 hcs
    subst hnh hpc hspEq hret
    apply exists_of_execSteps
    · apply execSteps_cons; · exact step_orrReg rfl rt_dec_71 (readRegZ_zr _) (readRegZ_of_reg rfl hx9)
      apply execSteps_cons; · exact step_addImm_sp rfl rt_dec_72
      apply execSteps_one
      apply step_ret_lr rfl rt_dec_73
      rw [writeRegZ_ne_b rfl, hcs regLr (by simp [a64CalleeSavedRegs, regLr])]
      exact init.lrMatches
    · refine ⟨rfl, rfl, hspRestore, ?_, ?_⟩
      · dsimp only; rw [writeRegZ_eq_nr rfl]; exact BitVec.zero_or
      · intro s hs
        dsimp only
        have hge : 19 ≤ s.val := by
          simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)]
        exact hcs s hs

/-- Chunk 1 of `rising_tide_promotion_gate` (insts 0..21): prologue, stack init, Law 0 flag check. -/
private theorem rt_chunk1 (init : A64NRInit) (havoc : A64CalleeHavoc)
    (hsp : 64 ≤ init.sp.toNat) :
    let pol := risingTideGateMemPolicy init
    let spB := init.sp - 64#64
    let fOk := (if (init.regs regX4).toNat ≤ 1 then 1#64 else 0#64) &&&
               (if (init.regs regX5).toNat ≤ 1 then 1#64 else 0#64)
    ∃ st1,
      execSteps pol [] havoc risingTideGateBytes 22 (initA64NRState init) = some st1 ∧
      st1.halted = false ∧ st1.pc = 88#64 ∧ st1.sp = spB ∧ st1.steps = 22 ∧
      st1.retAddr = init.retAddr ∧
      st1.regs regX0 = init.regs regX0 ∧ st1.regs regX1 = init.regs regX1 ∧
      st1.regs regX2 = init.regs regX2 ∧ st1.regs regX3 = init.regs regX3 ∧
      st1.regs regX4 = init.regs regX4 ∧ st1.regs regX5 = init.regs regX5 ∧
      st1.regs regX6 = 0#64 ∧ st1.regs regX7 = 1#64 ∧
      st1.regs regX12 = fOk ∧
      (∀ s ∈ a64CalleeSavedRegs, st1.regs s = init.regs s) := by
  intro pol spB fOk
  have hspB_toNat : spB.toNat = init.sp.toNat - 64 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 64 := by unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 64 := by change init.sp.toNat = spB.toNat + 64; omega
  have hst0 : a64CanWriteRange pol (spB + 0#64) 8 = true := a64CanWriteRange_stack pol spB 64 0 rfl hhigh hspNw (by omega)
  have hst1 : a64CanWriteRange pol (spB + 8#64) 8 = true := a64CanWriteRange_stack pol spB 64 8 rfl hhigh hspNw (by omega)
  have hst2 : a64CanWriteRange pol (spB + 16#64) 8 = true := a64CanWriteRange_stack pol spB 64 16 rfl hhigh hspNw (by omega)
  have hst3 : a64CanWriteRange pol (spB + 24#64) 8 = true := a64CanWriteRange_stack pol spB 64 24 rfl hhigh hspNw (by omega)
  have hst4 : a64CanWriteRange pol (spB + 32#64) 8 = true := a64CanWriteRange_stack pol spB 64 32 rfl hhigh hspNw (by omega)
  have hst5 : a64CanWriteRange pol (spB + 40#64) 8 = true := a64CanWriteRange_stack pol spB 64 40 rfl hhigh hspNw (by omega)
  have hst6 : a64CanWriteRange pol (spB + 48#64) 8 = true := a64CanWriteRange_stack pol spB 64 48 rfl hhigh hspNw (by omega)
  unfold initA64NRState
  apply exists_of_execSteps
  · apply execSteps_cons; · exact step_subImm_sp rfl rt_dec_0
    apply execSteps_cons; · exact step_movz rfl rt_dec_1
    apply execSteps_cons; · exact step_movz rfl rt_dec_2
    apply execSteps_cons; · exact step_movz rfl rt_dec_3
    apply execSteps_cons; · exact step_movz rfl rt_dec_4
    apply execSteps_cons; · exact step_movz rfl rt_dec_5
    apply execSteps_cons; · exact step_movz rfl rt_dec_6
    apply execSteps_cons; · exact step_strU64 (addr := spB + 0#64) rfl rt_dec_7 rfl hst0 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 8#64) rfl rt_dec_8 rfl hst1 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 16#64) rfl rt_dec_9 rfl hst2 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 24#64) rfl rt_dec_10 rfl hst3 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 32#64) rfl rt_dec_11 rfl hst4 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 40#64) rfl rt_dec_12 rfl hst5 rfl
    apply execSteps_cons; · exact step_strU64 (addr := spB + 48#64) rfl rt_dec_13 rfl hst6 rfl
    apply execSteps_cons; · exact step_movz rfl rt_dec_14
    apply execSteps_cons; · exact step_movz rfl rt_dec_15
    apply execSteps_cons; · exact step_movn rfl rt_dec_16
    apply execSteps_cons
    · apply step_subsReg_zr rfl rt_dec_17
      · repeat (apply readRegZ_step_ne rfl)
        exact readRegZ_of_reg (r := regX4) rfl rfl
      · apply readRegZ_step_ne rfl; exact readRegZ_writeRegZ_eq rfl rfl
    apply execSteps_cons
    · exact step_csinc_zr rfl rt_dec_18 (by simpa using csinc_hi_subFlags (init.regs regX4) 1#64)
    apply execSteps_cons
    · apply step_subsReg_zr rfl rt_dec_19
      · repeat (apply readRegZ_step_ne rfl)
        exact readRegZ_of_reg (r := regX5) rfl rfl
      · repeat (apply readRegZ_step_ne rfl)
        exact readRegZ_writeRegZ_eq rfl rfl
    apply execSteps_cons
    · exact step_csinc_zr rfl rt_dec_20 (by simpa using csinc_hi_subFlags (init.regs regX5) 1#64)
    apply execSteps_one
    exact step_andReg rfl rt_dec_21 (readRegZ_step_ne rfl (readRegZ_writeRegZ_eq rfl rfl)) (readRegZ_writeRegZ_eq rfl rfl)
  · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only; repeat (rw [writeRegZ_ne_b rfl])
    · dsimp only; repeat (rw [writeRegZ_ne_b rfl])
    · dsimp only; repeat (rw [writeRegZ_ne_b rfl])
    · dsimp only; repeat (rw [writeRegZ_ne_b rfl])
    · dsimp only; repeat (rw [writeRegZ_ne_b rfl])
    · dsimp only; repeat (rw [writeRegZ_ne_b rfl])
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; rw [writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_ne_b rfl, writeRegZ_eq_nr rfl]; rfl
    · dsimp only; exact writeRegZ_eq_nr rfl
    · intro s hs
      dsimp only
      have hge : 19 ≤ s.val := by
        simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])

/-- End-to-end AArch64 machine-byte refinement theorem for `rising_tide_promotion_gate`
    directly over its exact 74 emitted 32-bit ARM64 instruction words (`296` bytes):
    - Proves exact equivalence with all 7 fail-closed Rising Tide laws over all 6 arbitrary
      64-bit register arguments `(x0..x5)` and arbitrary initial `(stackMem0 : Mem)`.
    - Bounded steps (`≤ 74`), `sp` restored, AAPCS64 callee-saved registers preserved. -/
theorem rising_tide_promotion_gate_a64_refines_spec (init : A64NRInit) (havoc : A64CalleeHavoc)
    (fuel : Nat) (hfuel : 74 ≤ fuel)
    (hsp : 64 ≤ init.sp.toNat) :
    let pol := risingTideGateMemPolicy init
    ∃ post,
      execA64ExtLogged pol [] havoc risingTideGateBytes fuel (initA64NRState init) = some post ∧
      post.halted = true ∧
      post.steps ≤ 74 ∧
      post.regs regX0 = risingTideGateSpec
        (init.regs regX0) (init.regs regX1) (init.regs regX2)
        (init.regs regX3) (init.regs regX4) (init.regs regX5) ∧
      a64CalleeSavedPreservedNR init post := by
  intro pol
  obtain ⟨st1, h1, hnh1, hpc1, hsp1, hst1, hret1, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx12, hcs1⟩ :=
    rt_chunk1 init havoc hsp
  let spB := init.sp - 64#64
  have hspB_toNat : spB.toNat = init.sp.toNat - 64 := bv64_sub_toNat hsp
  have hspNw : NonWrapping spB 64 := by unfold NonWrapping; have := init.sp.isLt; omega
  have hhigh : pol.stackHigh.toNat = spB.toNat + 64 := by change init.sp.toNat = spB.toNat + 64; omega
  have hwS0 : a64CanWriteRange pol (spB + 0#64) 8 = true := a64CanWriteRange_stack pol spB 64 0 rfl hhigh hspNw (by omega)
  have hwS1 : a64CanWriteRange pol (spB + 8#64) 8 = true := a64CanWriteRange_stack pol spB 64 8 rfl hhigh hspNw (by omega)
  have hwS2 : a64CanWriteRange pol (spB + 16#64) 8 = true := a64CanWriteRange_stack pol spB 64 16 rfl hhigh hspNw (by omega)
  have hwS3 : a64CanWriteRange pol (spB + 24#64) 8 = true := a64CanWriteRange_stack pol spB 64 24 rfl hhigh hspNw (by omega)
  have hwS4 : a64CanWriteRange pol (spB + 32#64) 8 = true := a64CanWriteRange_stack pol spB 64 32 rfl hhigh hspNw (by omega)
  have hwS5 : a64CanWriteRange pol (spB + 40#64) 8 = true := a64CanWriteRange_stack pol spB 64 40 rfl hhigh hspNw (by omega)
  have hwS6 : a64CanWriteRange pol (spB + 48#64) 8 = true := a64CanWriteRange_stack pol spB 64 48 rfl hhigh hspNw (by omega)
  have hrS0 : a64CanReadRange  pol (spB + 0#64) 8 = true := a64CanReadRange_stack  pol spB 64 0 rfl hhigh hspNw (by omega)
  have hrS1 : a64CanReadRange  pol (spB + 8#64) 8 = true := a64CanReadRange_stack  pol spB 64 8 rfl hhigh hspNw (by omega)
  have hrS2 : a64CanReadRange  pol (spB + 16#64) 8 = true := a64CanReadRange_stack  pol spB 64 16 rfl hhigh hspNw (by omega)
  have hrS3 : a64CanReadRange  pol (spB + 24#64) 8 = true := a64CanReadRange_stack  pol spB 64 24 rfl hhigh hspNw (by omega)
  have hrS4 : a64CanReadRange  pol (spB + 32#64) 8 = true := a64CanReadRange_stack  pol spB 64 32 rfl hhigh hspNw (by omega)
  have hrS5 : a64CanReadRange  pol (spB + 40#64) 8 = true := a64CanReadRange_stack  pol spB 64 40 rfl hhigh hspNw (by omega)
  have hrS6 : a64CanReadRange  pol (spB + 48#64) 8 = true := a64CanReadRange_stack  pol spB 64 48 rfl hhigh hspNw (by omega)
  cases st1 with
  | mk regs sp pc flags mem retAddr argSize steps halted log =>
    dsimp only at hnh1 hpc1 hsp1 hst1 hret1 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx12 hcs1
    subst hnh1 hpc1 hsp1 hst1 hret1
    by_cases hfl : (init.regs regX4).toNat ≤ 1 ∧ (init.regs regX5).toNat ≤ 1
    · -- Law 0 passed: flagsOk = 1#64 ≠ 0 -> fallthrough to pc = 92
      have hfOk1 : readRegZ regs (r5 12) = 1#64 := by
        have h12 : readRegZ regs (r5 12) = regs regX12 := rfl
        rw [h12, hx12]; simp [hfl.1, hfl.2]
      have hfOkNz : readRegZ regs (r5 12) ≠ 0#64 := by rw [hfOk1]; decide
      -- Execute Law 1 check (insts 22..26 -> pc=108)
      have hL1 : ∃ stL1,
          execSteps pol [] havoc risingTideGateBytes 5
            ⟨regs, spB, 88#64, flags, mem, init.retAddr, argSize, 22, false, log⟩ = some stL1 ∧
          stL1.halted = false ∧ stL1.pc = 108#64 ∧ stL1.sp = spB ∧ stL1.steps = 27 ∧
          stL1.retAddr = init.retAddr ∧
          stL1.regs regX0 = init.regs regX0 ∧ stL1.regs regX1 = init.regs regX1 ∧
          stL1.regs regX2 = init.regs regX2 ∧ stL1.regs regX3 = init.regs regX3 ∧
          stL1.regs regX5 = init.regs regX5 ∧ stL1.regs regX6 = 0#64 ∧ stL1.regs regX7 = 1#64 ∧
          stL1.regs regX13 = (if init.regs regX4 == 0#64 then 0#64 else 1#64) ∧
          (∀ s ∈ a64CalleeSavedRegs, stL1.regs s = init.regs s) := by
        apply exists_of_execSteps
        · apply execSteps_cons; · exact step_cbz_fallthrough rfl rt_dec_22 hfOkNz
          apply execSteps_cons; · exact step_subsReg_zr rfl rt_dec_23 (readRegZ_of_reg rfl hx4) (readRegZ_of_reg rfl hx6)
          apply execSteps_cons; · exact step_csinc_zr rfl rt_dec_24 (csinc_eq_subFlags (init.regs regX4) 0#64)
          apply execSteps_cons; · exact step_strU64 (addr := spB + 0#64) rfl rt_dec_25 rfl hwS0 (readRegZ_writeRegZ_eq rfl rfl)
          apply execSteps_one;  apply step_ldrU64 (addr := spB + 0#64) rfl rt_dec_26 rfl hrS0; rw [readMem64Le_writeMem64Le_eq]
        · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx0
          · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx1
          · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx2
          · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx3
          · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx5
          · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx6
          · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx7
          · dsimp only; exact writeRegZ_eq_nr rfl
          · intro s hs; dsimp only
            have hge : 19 ≤ s.val := by
              simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
            exact hcs1 s hs
      obtain ⟨stL1, hL1', hnhL1, hpcL1, hspL1, hstL1, hretL1, hx0_1, hx1_1, hx2_1, hx3_1, hx5_1, hx6_1, hx7_1, hx13_1, hcsL1⟩ := hL1
      have hToL1 := execSteps_add h1 hL1'
      cases stL1 with
      | mk regs1 sp1 pc1 flags1 mem1 retAddr1 argSize1 steps1 halted1 log1 =>
        dsimp only at hnhL1 hpcL1 hspL1 hstL1 hretL1 hx0_1 hx1_1 hx2_1 hx3_1 hx5_1 hx6_1 hx7_1 hx13_1 hcsL1
        subst hnhL1 hpcL1 hspL1 hstL1 hretL1
        by_cases hnc : init.regs regX4 ≠ 0#64
        · -- Law 1 triggered: empNc != 0 -> -4 (`0xfffffffffffffffc`)
          have hnz : readRegZ regs1 (r5 13) ≠ 0#64 := by
            have h13 : readRegZ regs1 (r5 13) = regs1 regX13 := rfl
            rw [h13, hx13_1, beq_false_of_ne hnc]; decide
          have hmid : ∃ stE,
              execSteps pol [] havoc risingTideGateBytes 4
                ⟨regs1, spB, 108#64, flags1, mem1, init.retAddr, argSize1, 27, false, log1⟩ = some stE ∧
              stE.halted = false ∧ stE.pc = 284#64 ∧ stE.sp = spB ∧ stE.steps = 31 ∧
              stE.retAddr = init.retAddr ∧ stE.regs regX9 = 0xfffffffffffffffc#64 ∧
              (∀ s ∈ a64CalleeSavedRegs, stE.regs s = init.regs s) := by
            apply exists_of_execSteps
            · apply execSteps_cons; · exact step_cbz_fallthrough rfl rt_dec_27 hnz
              apply execSteps_cons; · exact step_movn rfl rt_dec_28
              apply execSteps_cons; · exact step_b (dst := 276) rfl rt_dec_29 (by decide)
              apply execSteps_one;  exact step_b (dst := 284) rfl rt_dec_69 (by decide)
            · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
              · dsimp only; rw [writeRegZ_eq_nr rfl]; rfl
              · intro s hs; dsimp only
                have hge : 19 ≤ s.val := by
                  simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
                  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)]; exact hcsL1 s hs
          obtain ⟨stE, hmid', hnhE, hpcE, hspE, hstE, hretE, hx9E, hcsE⟩ := hmid
          obtain ⟨post, hepi, hhP, hstP, hspP, hx0P, hcsP⟩ := rt_epilogue init havoc stE _ hnhE hpcE hspE hretE hx9E hcsE
          have hall := execSteps_add (execSteps_add hToL1 hmid') hepi
          have hspec : risingTideGateSpec (init.regs regX0) (init.regs regX1) (init.regs regX2) (init.regs regX3) (init.regs regX4) (init.regs regX5) = 0xfffffffffffffffc#64 := by
            unfold risingTideGateSpec; simp [hfl.1, hfl.2, bne_iff_ne, hnc]
          exact ⟨post, execSteps_to_execA64ExtLogged hall hhP fuel (by omega), hhP, by omega, by rw [hx0P, hspec], ⟨hcsP, hspP⟩⟩
        · -- Law 1 passed (empNc == 0) -> cbz taken to pc=120, execute Law 2 (insts 27, 30..33 -> pc=136)
          have hncEq : init.regs regX4 = 0#64 := Classical.byContradiction hnc
          have hz1 : readRegZ regs1 (r5 13) = 0#64 := by
            have h13 : readRegZ regs1 (r5 13) = regs1 regX13 := rfl
            rw [h13, hx13_1, hncEq]; rfl
          have hL2 : ∃ stL2,
              execSteps pol [] havoc risingTideGateBytes 5
                ⟨regs1, spB, 108#64, flags1, mem1, init.retAddr, argSize1, 27, false, log1⟩ = some stL2 ∧
              stL2.halted = false ∧ stL2.pc = 136#64 ∧ stL2.sp = spB ∧ stL2.steps = 32 ∧
              stL2.retAddr = init.retAddr ∧
              stL2.regs regX0 = init.regs regX0 ∧ stL2.regs regX1 = init.regs regX1 ∧
              stL2.regs regX3 = init.regs regX3 ∧ stL2.regs regX5 = init.regs regX5 ∧
              stL2.regs regX6 = 0#64 ∧ stL2.regs regX7 = 1#64 ∧
              stL2.regs regX13 = (if init.regs regX2 == 0#64 then 0#64 else 1#64) ∧
              (∀ s ∈ a64CalleeSavedRegs, stL2.regs s = init.regs s) := by
            apply exists_of_execSteps
            · apply execSteps_cons; · exact step_cbz_taken (dst := 120) rfl rt_dec_27 hz1 (by decide)
              apply execSteps_cons; · exact step_subsReg_zr rfl rt_dec_30 (readRegZ_of_reg rfl hx2_1) (readRegZ_of_reg rfl hx6_1)
              apply execSteps_cons; · exact step_csinc_zr rfl rt_dec_31 (csinc_eq_subFlags (init.regs regX2) 0#64)
              apply execSteps_cons; · exact step_strU64 (addr := spB + 8#64) rfl rt_dec_32 rfl hwS1 (readRegZ_writeRegZ_eq rfl rfl)
              apply execSteps_one;  apply step_ldrU64 (addr := spB + 8#64) rfl rt_dec_33 rfl hrS1; rw [readMem64Le_writeMem64Le_eq]
            · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx0_1
              · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx1_1
              · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx3_1
              · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx5_1
              · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx6_1
              · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx7_1
              · dsimp only; exact writeRegZ_eq_nr rfl
              · intro s hs; dsimp only
                have hge : 19 ≤ s.val := by
                  simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
                  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
                exact hcsL1 s hs
          obtain ⟨stL2, hL2', hnhL2, hpcL2, hspL2, hstL2, hretL2, hx0_2, hx1_2, hx3_2, hx5_2, hx6_2, hx7_2, hx13_2, hcsL2⟩ := hL2
          have hToL2 := execSteps_add hToL1 hL2'
          cases stL2 with
          | mk regs2 sp2 pc2 flags2 mem2 retAddr2 argSize2 steps2 halted2 log2 =>
            dsimp only at hnhL2 hpcL2 hspL2 hstL2 hretL2 hx0_2 hx1_2 hx3_2 hx5_2 hx6_2 hx7_2 hx13_2 hcsL2
            subst hnhL2 hpcL2 hspL2 hstL2 hretL2
            by_cases hsub : init.regs regX2 ≠ 0#64
            · -- Law 2 triggered: sub != 0 -> -2 (`0xfffffffffffffffe`)
              have hnz : readRegZ regs2 (r5 13) ≠ 0#64 := by
                have h13 : readRegZ regs2 (r5 13) = regs2 regX13 := rfl
                rw [h13, hx13_2, beq_false_of_ne hsub]; decide
              have hmid : ∃ stE,
                  execSteps pol [] havoc risingTideGateBytes 4
                    ⟨regs2, spB, 136#64, flags2, mem2, init.retAddr, argSize2, 32, false, log2⟩ = some stE ∧
                  stE.halted = false ∧ stE.pc = 284#64 ∧ stE.sp = spB ∧ stE.steps = 36 ∧
                  stE.retAddr = init.retAddr ∧ stE.regs regX9 = 0xfffffffffffffffe#64 ∧
                  (∀ s ∈ a64CalleeSavedRegs, stE.regs s = init.regs s) := by
                apply exists_of_execSteps
                · apply execSteps_cons; · exact step_cbz_fallthrough rfl rt_dec_34 hnz
                  apply execSteps_cons; · exact step_movn rfl rt_dec_35
                  apply execSteps_cons; · exact step_b (dst := 276) rfl rt_dec_36 (by decide)
                  apply execSteps_one;  exact step_b (dst := 284) rfl rt_dec_69 (by decide)
                · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
                  · dsimp only; rw [writeRegZ_eq_nr rfl]; rfl
                  · intro s hs; dsimp only
                    have hge : 19 ≤ s.val := by
                      simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
                      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                    rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)]; exact hcsL2 s hs
              obtain ⟨stE, hmid', hnhE, hpcE, hspE, hstE, hretE, hx9E, hcsE⟩ := hmid
              obtain ⟨post, hepi, hhP, hstP, hspP, hx0P, hcsP⟩ := rt_epilogue init havoc stE _ hnhE hpcE hspE hretE hx9E hcsE
              have hall := execSteps_add (execSteps_add hToL2 hmid') hepi
              have hspec : risingTideGateSpec (init.regs regX0) (init.regs regX1) (init.regs regX2) (init.regs regX3) (init.regs regX4) (init.regs regX5) = 0xfffffffffffffffe#64 := by
                unfold risingTideGateSpec; simp [hfl.2, hncEq, bne_iff_ne, hsub]
              exact ⟨post, execSteps_to_execA64ExtLogged hall hhP fuel (by omega), hhP, by omega, by rw [hx0P, hspec], ⟨hcsP, hspP⟩⟩
            · -- Law 2 passed (sub == 0) -> cbz taken to pc=148, execute Law 3 (insts 34, 37..40 -> pc=164)
              have hsubEq : init.regs regX2 = 0#64 := Classical.byContradiction hsub
              have hz2 : readRegZ regs2 (r5 13) = 0#64 := by
                have h13 : readRegZ regs2 (r5 13) = regs2 regX13 := rfl
                rw [h13, hx13_2, hsubEq]; rfl
              have hL3 : ∃ stL3,
                  execSteps pol [] havoc risingTideGateBytes 5
                    ⟨regs2, spB, 136#64, flags2, mem2, init.retAddr, argSize2, 32, false, log2⟩ = some stL3 ∧
                  stL3.halted = false ∧ stL3.pc = 164#64 ∧ stL3.sp = spB ∧ stL3.steps = 37 ∧
                  stL3.retAddr = init.retAddr ∧
                  stL3.regs regX0 = init.regs regX0 ∧ stL3.regs regX1 = init.regs regX1 ∧
                  stL3.regs regX3 = init.regs regX3 ∧ stL3.regs regX6 = 0#64 ∧
                  stL3.regs regX13 = (if init.regs regX5 == 1#64 then 1#64 else 0#64) ∧
                  (∀ s ∈ a64CalleeSavedRegs, stL3.regs s = init.regs s) := by
                apply exists_of_execSteps
                · apply execSteps_cons; · exact step_cbz_taken (dst := 148) rfl rt_dec_34 hz2 (by decide)
                  apply execSteps_cons; · exact step_subsReg_zr rfl rt_dec_37 (readRegZ_of_reg rfl hx5_2) (readRegZ_of_reg rfl hx7_2)
                  apply execSteps_cons; · exact step_csinc_zr rfl rt_dec_38 (csinc_ne_subFlags (init.regs regX5) 1#64)
                  apply execSteps_cons; · exact step_strU64 (addr := spB + 16#64) rfl rt_dec_39 rfl hwS2 (readRegZ_writeRegZ_eq rfl rfl)
                  apply execSteps_one;  apply step_ldrU64 (addr := spB + 16#64) rfl rt_dec_40 rfl hrS2; rw [readMem64Le_writeMem64Le_eq]
                · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
                  · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx0_2
                  · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx1_2
                  · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx3_2
                  · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx6_2
                  · dsimp only; exact writeRegZ_eq_nr rfl
                  · intro s hs; dsimp only
                    have hge : 19 ≤ s.val := by
                      simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
                      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                    repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
                    exact hcsL2 s hs
              obtain ⟨stL3, hL3', hnhL3, hpcL3, hspL3, hstL3, hretL3, hx0_3, hx1_3, hx3_3, hx6_3, hx13_3, hcsL3⟩ := hL3
              have hToL3 := execSteps_add hToL2 hL3'
              cases stL3 with
              | mk regs3 sp3 pc3 flags3 mem3 retAddr3 argSize3 steps3 halted3 log3 =>
                dsimp only at hnhL3 hpcL3 hspL3 hstL3 hretL3 hx0_3 hx1_3 hx3_3 hx6_3 hx13_3 hcsL3
                subst hnhL3 hpcL3 hspL3 hstL3 hretL3
                by_cases hov : init.regs regX5 = 1#64
                · -- Law 3 triggered: hardware_override = 1 -> 0#64 (ALLOW)
                  have hnz : readRegZ regs3 (r5 13) ≠ 0#64 := by
                    have h13 : readRegZ regs3 (r5 13) = regs3 regX13 := rfl
                    rw [h13, hx13_3, hov]; decide
                  have hmid : ∃ stE,
                      execSteps pol [] havoc risingTideGateBytes 4
                        ⟨regs3, spB, 164#64, flags3, mem3, init.retAddr, argSize3, 37, false, log3⟩ = some stE ∧
                      stE.halted = false ∧ stE.pc = 284#64 ∧ stE.sp = spB ∧ stE.steps = 41 ∧
                      stE.retAddr = init.retAddr ∧ stE.regs regX9 = 0#64 ∧
                      (∀ s ∈ a64CalleeSavedRegs, stE.regs s = init.regs s) := by
                    apply exists_of_execSteps
                    · apply execSteps_cons; · exact step_cbz_fallthrough rfl rt_dec_41 hnz
                      apply execSteps_cons; · exact step_movz rfl rt_dec_42
                      apply execSteps_cons; · exact step_b (dst := 276) rfl rt_dec_43 (by decide)
                      apply execSteps_one;  exact step_b (dst := 284) rfl rt_dec_69 (by decide)
                    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
                      · dsimp only; rw [writeRegZ_eq_nr rfl]; rfl
                      · intro s hs; dsimp only
                        have hge : 19 ≤ s.val := by
                          simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
                          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                        rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)]; exact hcsL3 s hs
                  obtain ⟨stE, hmid', hnhE, hpcE, hspE, hstE, hretE, hx9E, hcsE⟩ := hmid
                  obtain ⟨post, hepi, hhP, hstP, hspP, hx0P, hcsP⟩ := rt_epilogue init havoc stE _ hnhE hpcE hspE hretE hx9E hcsE
                  have hall := execSteps_add (execSteps_add hToL3 hmid') hepi
                  have hspec : risingTideGateSpec (init.regs regX0) (init.regs regX1) (init.regs regX2) (init.regs regX3) (init.regs regX4) (init.regs regX5) = 0#64 := by
                    unfold risingTideGateSpec; simp [hncEq, hsubEq, hov]
                  exact ⟨post, execSteps_to_execA64ExtLogged hall hhP fuel (by omega), hhP, by omega, by rw [hx0P, hspec], ⟨hcsP, hspP⟩⟩
                · -- Law 3 not taken -> cbz to pc=176, execute Law 4 (insts 41, 44..47 -> pc=192)
                  have hz3 : readRegZ regs3 (r5 13) = 0#64 := by
                    have h13 : readRegZ regs3 (r5 13) = regs3 regX13 := rfl
                    rw [h13, hx13_3, beq_false_of_ne hov]; rfl
                  have hL4 : ∃ stL4,
                      execSteps pol [] havoc risingTideGateBytes 5
                        ⟨regs3, spB, 164#64, flags3, mem3, init.retAddr, argSize3, 37, false, log3⟩ = some stL4 ∧
                      stL4.halted = false ∧ stL4.pc = 192#64 ∧ stL4.sp = spB ∧ stL4.steps = 42 ∧
                      stL4.retAddr = init.retAddr ∧
                      stL4.regs regX0 = init.regs regX0 ∧ stL4.regs regX1 = init.regs regX1 ∧
                      stL4.regs regX6 = 0#64 ∧
                      stL4.regs regX13 = (if init.regs regX3 == 0#64 then 0#64 else 1#64) ∧
                      (∀ s ∈ a64CalleeSavedRegs, stL4.regs s = init.regs s) := by
                    apply exists_of_execSteps
                    · apply execSteps_cons; · exact step_cbz_taken (dst := 176) rfl rt_dec_41 hz3 (by decide)
                      apply execSteps_cons; · exact step_subsReg_zr rfl rt_dec_44 (readRegZ_of_reg rfl hx3_3) (readRegZ_of_reg rfl hx6_3)
                      apply execSteps_cons; · exact step_csinc_zr rfl rt_dec_45 (csinc_eq_subFlags (init.regs regX3) 0#64)
                      apply execSteps_cons; · exact step_strU64 (addr := spB + 24#64) rfl rt_dec_46 rfl hwS3 (readRegZ_writeRegZ_eq rfl rfl)
                      apply execSteps_one;  apply step_ldrU64 (addr := spB + 24#64) rfl rt_dec_47 rfl hrS3; rw [readMem64Le_writeMem64Le_eq]
                    · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
                      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx0_3
                      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx1_3
                      · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx6_3
                      · dsimp only; exact writeRegZ_eq_nr rfl
                      · intro s hs; dsimp only
                        have hge : 19 ≤ s.val := by
                          simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
                          rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                        repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
                        exact hcsL3 s hs
                  obtain ⟨stL4, hL4', hnhL4, hpcL4, hspL4, hstL4, hretL4, hx0_4, hx1_4, hx6_4, hx13_4, hcsL4⟩ := hL4
                  have hToL4 := execSteps_add hToL3 hL4'
                  cases stL4 with
                  | mk regs4 sp4 pc4 flags4 mem4 retAddr4 argSize4 steps4 halted4 log4 =>
                    dsimp only at hnhL4 hpcL4 hspL4 hstL4 hretL4 hx0_4 hx1_4 hx6_4 hx13_4 hcsL4
                    subst hnhL4 hpcL4 hspL4 hstL4 hretL4
                    by_cases hst : init.regs regX3 ≠ 0#64
                    · -- Law 4 triggered: stale_mask != 0 -> -3 (`0xfffffffffffffffd`)
                      have hnz : readRegZ regs4 (r5 13) ≠ 0#64 := by
                        have h13 : readRegZ regs4 (r5 13) = regs4 regX13 := rfl
                        rw [h13, hx13_4, beq_false_of_ne hst]; decide
                      have hmid : ∃ stE,
                          execSteps pol [] havoc risingTideGateBytes 4
                            ⟨regs4, spB, 192#64, flags4, mem4, init.retAddr, argSize4, 42, false, log4⟩ = some stE ∧
                          stE.halted = false ∧ stE.pc = 284#64 ∧ stE.sp = spB ∧ stE.steps = 46 ∧
                          stE.retAddr = init.retAddr ∧ stE.regs regX9 = 0xfffffffffffffffd#64 ∧
                          (∀ s ∈ a64CalleeSavedRegs, stE.regs s = init.regs s) := by
                        apply exists_of_execSteps
                        · apply execSteps_cons; · exact step_cbz_fallthrough rfl rt_dec_48 hnz
                          apply execSteps_cons; · exact step_movn rfl rt_dec_49
                          apply execSteps_cons; · exact step_b (dst := 276) rfl rt_dec_50 (by decide)
                          apply execSteps_one;  exact step_b (dst := 284) rfl rt_dec_69 (by decide)
                        · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
                          · dsimp only; rw [writeRegZ_eq_nr rfl]; rfl
                          · intro s hs; dsimp only
                            have hge : 19 ≤ s.val := by
                              simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
                              rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                            rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)]; exact hcsL4 s hs
                      obtain ⟨stE, hmid', hnhE, hpcE, hspE, hstE, hretE, hx9E, hcsE⟩ := hmid
                      obtain ⟨post, hepi, hhP, hstP, hspP, hx0P, hcsP⟩ := rt_epilogue init havoc stE _ hnhE hpcE hspE hretE hx9E hcsE
                      have hall := execSteps_add (execSteps_add hToL4 hmid') hepi
                      have hspec : risingTideGateSpec (init.regs regX0) (init.regs regX1) (init.regs regX2) (init.regs regX3) (init.regs regX4) (init.regs regX5) = 0xfffffffffffffffd#64 := by
                        unfold risingTideGateSpec; simp [hfl.2, hncEq, hsubEq, hov, bne_iff_ne, hst]
                      exact ⟨post, execSteps_to_execA64ExtLogged hall hhP fuel (by omega), hhP, by omega, by rw [hx0P, hspec], ⟨hcsP, hspP⟩⟩
                    · -- Law 4 passed (stale == 0) -> cbz to pc=204, execute Law 5 (insts 48, 51..54 -> pc=220)
                      have hstEq : init.regs regX3 = 0#64 := Classical.byContradiction hst
                      have hz4 : readRegZ regs4 (r5 13) = 0#64 := by
                        have h13 : readRegZ regs4 (r5 13) = regs4 regX13 := rfl
                        rw [h13, hx13_4, hstEq]; rfl
                      have hL5 : ∃ stL5,
                          execSteps pol [] havoc risingTideGateBytes 5
                            ⟨regs4, spB, 192#64, flags4, mem4, init.retAddr, argSize4, 42, false, log4⟩ = some stL5 ∧
                          stL5.halted = false ∧ stL5.pc = 220#64 ∧ stL5.sp = spB ∧ stL5.steps = 47 ∧
                          stL5.retAddr = init.retAddr ∧
                          stL5.regs regX0 = init.regs regX0 ∧ stL5.regs regX1 = init.regs regX1 ∧
                          stL5.regs regX13 = (if init.regs regX0 == 0#64 then 1#64 else 0#64) ∧
                          (∀ s ∈ a64CalleeSavedRegs, stL5.regs s = init.regs s) := by
                        apply exists_of_execSteps
                        · apply execSteps_cons; · exact step_cbz_taken (dst := 204) rfl rt_dec_48 hz4 (by decide)
                          apply execSteps_cons; · exact step_subsReg_zr rfl rt_dec_51 (readRegZ_of_reg rfl hx0_4) (readRegZ_of_reg rfl hx6_4)
                          apply execSteps_cons; · exact step_csinc_zr rfl rt_dec_52 (csinc_ne_subFlags (init.regs regX0) 0#64)
                          apply execSteps_cons; · exact step_strU64 (addr := spB + 32#64) rfl rt_dec_53 rfl hwS4 (readRegZ_writeRegZ_eq rfl rfl)
                          apply execSteps_one;  apply step_ldrU64 (addr := spB + 32#64) rfl rt_dec_54 rfl hrS4; rw [readMem64Le_writeMem64Le_eq]
                        · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
                          · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx0_4
                          · dsimp only; repeat (rw [writeRegZ_ne_b rfl]); exact hx1_4
                          · dsimp only; exact writeRegZ_eq_nr rfl
                          · intro s hs; dsimp only
                            have hge : 19 ≤ s.val := by
                              simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
                              rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                            repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
                            exact hcsL4 s hs
                      obtain ⟨stL5, hL5', hnhL5, hpcL5, hspL5, hstL5, hretL5, hx0_5, hx1_5, hx13_5, hcsL5⟩ := hL5
                      have hToL5 := execSteps_add hToL4 hL5'
                      cases stL5 with
                      | mk regs5 sp5 pc5 flags5 mem5 retAddr5 argSize5 steps5 halted5 log5 =>
                        dsimp only at hnhL5 hpcL5 hspL5 hstL5 hretL5 hx0_5 hx1_5 hx13_5 hcsL5
                        subst hnhL5 hpcL5 hspL5 hstL5 hretL5
                        by_cases hreq : init.regs regX0 = 0#64
                        · -- Law 5 triggered: required_mask == 0 -> -5 (`0xfffffffffffffffb`)
                          have hnz : readRegZ regs5 (r5 13) ≠ 0#64 := by
                            have h13 : readRegZ regs5 (r5 13) = regs5 regX13 := rfl
                            rw [h13, hx13_5, hreq]; decide
                          have hmid : ∃ stE,
                              execSteps pol [] havoc risingTideGateBytes 4
                                ⟨regs5, spB, 220#64, flags5, mem5, init.retAddr, argSize5, 47, false, log5⟩ = some stE ∧
                              stE.halted = false ∧ stE.pc = 284#64 ∧ stE.sp = spB ∧ stE.steps = 51 ∧
                              stE.retAddr = init.retAddr ∧ stE.regs regX9 = 0xfffffffffffffffb#64 ∧
                              (∀ s ∈ a64CalleeSavedRegs, stE.regs s = init.regs s) := by
                            apply exists_of_execSteps
                            · apply execSteps_cons; · exact step_cbz_fallthrough rfl rt_dec_55 hnz
                              apply execSteps_cons; · exact step_movn rfl rt_dec_56
                              apply execSteps_cons; · exact step_b (dst := 276) rfl rt_dec_57 (by decide)
                              apply execSteps_one;  exact step_b (dst := 284) rfl rt_dec_69 (by decide)
                            · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
                              · dsimp only; rw [writeRegZ_eq_nr rfl]; rfl
                              · intro s hs; dsimp only
                                have hge : 19 ≤ s.val := by
                                  simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
                                  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                                rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)]; exact hcsL5 s hs
                          obtain ⟨stE, hmid', hnhE, hpcE, hspE, hstE, hretE, hx9E, hcsE⟩ := hmid
                          obtain ⟨post, hepi, hhP, hstP, hspP, hx0P, hcsP⟩ := rt_epilogue init havoc stE _ hnhE hpcE hspE hretE hx9E hcsE
                          have hall := execSteps_add (execSteps_add hToL5 hmid') hepi
                          have hspec : risingTideGateSpec (init.regs regX0) (init.regs regX1) (init.regs regX2) (init.regs regX3) (init.regs regX4) (init.regs regX5) = 0xfffffffffffffffb#64 := by
                            unfold risingTideGateSpec; simp [hfl.2, hncEq, hsubEq, hov, hstEq, hreq]
                          exact ⟨post, execSteps_to_execA64ExtLogged hall hhP fuel (by omega), hhP, by omega, by rw [hx0P, hspec], ⟨hcsP, hspP⟩⟩
                        · -- Law 5 passed (req != 0) -> cbz to pc=232, execute Law 6 (insts 55, 58..64 -> pc=260)
                          have hz5 : readRegZ regs5 (r5 13) = 0#64 := by
                            have h13 : readRegZ regs5 (r5 13) = regs5 regX13 := rfl
                            rw [h13, hx13_5, beq_false_of_ne hreq]; rfl
                          have hL6 : ∃ stL6,
                              execSteps pol [] havoc risingTideGateBytes 8
                                ⟨regs5, spB, 220#64, flags5, mem5, init.retAddr, argSize5, 47, false, log5⟩ = some stL6 ∧
                              stL6.halted = false ∧ stL6.pc = 260#64 ∧ stL6.sp = spB ∧ stL6.steps = 55 ∧
                              stL6.retAddr = init.retAddr ∧
                              stL6.regs regX13 = (if (init.regs regX1 &&& init.regs regX0) == init.regs regX0 then 1#64 else 0#64) ∧
                              (∀ s ∈ a64CalleeSavedRegs, stL6.regs s = init.regs s) := by
                            apply exists_of_execSteps
                            · apply execSteps_cons; · exact step_cbz_taken (dst := 232) rfl rt_dec_55 hz5 (by decide)
                              apply execSteps_cons; · exact step_andReg rfl rt_dec_58 (readRegZ_of_reg rfl hx1_5) (readRegZ_of_reg rfl hx0_5)
                              apply execSteps_cons; · exact step_strU64 (addr := spB + 40#64) rfl rt_dec_59 rfl hwS5 (readRegZ_writeRegZ_eq rfl rfl)
                              apply execSteps_cons; · apply step_ldrU64 (addr := spB + 40#64) rfl rt_dec_60 rfl hrS5; rw [readMem64Le_writeMem64Le_eq]
                              apply execSteps_cons; · exact step_subsReg_zr rfl rt_dec_61 (readRegZ_writeRegZ_eq rfl rfl) (readRegZ_step_ne rfl (readRegZ_step_ne rfl (readRegZ_of_reg rfl hx0_5)))
                              apply execSteps_cons; · exact step_csinc_zr rfl rt_dec_62 (csinc_ne_subFlags (init.regs regX1 &&& init.regs regX0) (init.regs regX0))
                              apply execSteps_cons; · exact step_strU64 (addr := spB + 48#64) rfl rt_dec_63 rfl hwS6 (readRegZ_writeRegZ_eq rfl rfl)
                              apply execSteps_one;  apply step_ldrU64 (addr := spB + 48#64) rfl rt_dec_64 rfl hrS6; rw [readMem64Le_writeMem64Le_eq]
                            · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
                              · dsimp only; exact writeRegZ_eq_nr rfl
                              · intro s hs; dsimp only
                                have hge : 19 ≤ s.val := by
                                  simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
                                  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                                repeat (rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)])
                                exact hcsL5 s hs
                          obtain ⟨stL6, hL6', hnhL6, hpcL6, hspL6, hstL6, hretL6, hx13_6, hcsL6⟩ := hL6
                          have hToL6 := execSteps_add hToL5 hL6'
                          cases stL6 with
                          | mk regs6 sp6 pc6 flags6 mem6 retAddr6 argSize6 steps6 halted6 log6 =>
                            dsimp only at hnhL6 hpcL6 hspL6 hstL6 hretL6 hx13_6 hcsL6
                            subst hnhL6 hpcL6 hspL6 hstL6 hretL6
                            by_cases hcov : (init.regs regX1 &&& init.regs regX0) = init.regs regX0
                            · -- Law 6 ALLOW -> 0#64 (cbz fallthrough -> movz x9, 0 -> b 276 -> b 284)
                              have hnz : readRegZ regs6 (r5 13) ≠ 0#64 := by
                                have h13 : readRegZ regs6 (r5 13) = regs6 regX13 := rfl
                                rw [h13, hx13_6, hcov]; simp
                              have hmid : ∃ stE,
                                  execSteps pol [] havoc risingTideGateBytes 4
                                    ⟨regs6, spB, 260#64, flags6, mem6, init.retAddr, argSize6, 55, false, log6⟩ = some stE ∧
                                  stE.halted = false ∧ stE.pc = 284#64 ∧ stE.sp = spB ∧ stE.steps = 59 ∧
                                  stE.retAddr = init.retAddr ∧ stE.regs regX9 = 0#64 ∧
                                  (∀ s ∈ a64CalleeSavedRegs, stE.regs s = init.regs s) := by
                                apply exists_of_execSteps
                                · apply execSteps_cons; · exact step_cbz_fallthrough rfl rt_dec_65 hnz
                                  apply execSteps_cons; · exact step_movz rfl rt_dec_66
                                  apply execSteps_cons; · exact step_b (dst := 276) rfl rt_dec_67 (by decide)
                                  apply execSteps_one;  exact step_b (dst := 284) rfl rt_dec_69 (by decide)
                                · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
                                  · dsimp only; rw [writeRegZ_eq_nr rfl]; rfl
                                  · intro s hs; dsimp only
                                    have hge : 19 ≤ s.val := by
                                      simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
                                      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                                    rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)]; exact hcsL6 s hs
                              obtain ⟨stE, hmid', hnhE, hpcE, hspE, hstE, hretE, hx9E, hcsE⟩ := hmid
                              obtain ⟨post, hepi, hhP, hstP, hspP, hx0P, hcsP⟩ := rt_epilogue init havoc stE _ hnhE hpcE hspE hretE hx9E hcsE
                              have hall := execSteps_add (execSteps_add hToL6 hmid') hepi
                              have hspec : risingTideGateSpec (init.regs regX0) (init.regs regX1) (init.regs regX2) (init.regs regX3) (init.regs regX4) (init.regs regX5) = 0#64 := by
                                unfold risingTideGateSpec; simp [hfl.2, hncEq, hsubEq, hov, hstEq, hreq, hcov]
                              exact ⟨post, execSteps_to_execA64ExtLogged hall hhP fuel (by omega), hhP, by omega, by rw [hx0P, hspec], ⟨hcsP, hspP⟩⟩
                            · -- Law 6 DENY -> -1 (`0xffffffffffffffff`) (cbz taken to 272 -> movn x9, 0 -> b 284)
                              have hz6 : readRegZ regs6 (r5 13) = 0#64 := by
                                have h13 : readRegZ regs6 (r5 13) = regs6 regX13 := rfl
                                rw [h13, hx13_6, beq_false_of_ne hcov]; rfl
                              have hmid : ∃ stE,
                                  execSteps pol [] havoc risingTideGateBytes 3
                                    ⟨regs6, spB, 260#64, flags6, mem6, init.retAddr, argSize6, 55, false, log6⟩ = some stE ∧
                                  stE.halted = false ∧ stE.pc = 284#64 ∧ stE.sp = spB ∧ stE.steps = 58 ∧
                                  stE.retAddr = init.retAddr ∧ stE.regs regX9 = 0xffffffffffffffff#64 ∧
                                  (∀ s ∈ a64CalleeSavedRegs, stE.regs s = init.regs s) := by
                                apply exists_of_execSteps
                                · apply execSteps_cons; · exact step_cbz_taken (dst := 272) rfl rt_dec_65 hz6 (by decide)
                                  apply execSteps_cons; · exact step_movn rfl rt_dec_68
                                  apply execSteps_one;  exact step_b (dst := 284) rfl rt_dec_69 (by decide)
                                · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
                                  · dsimp only; rw [writeRegZ_eq_nr rfl]; rfl
                                  · intro s hs; dsimp only
                                    have hge : 19 ≤ s.val := by
                                      simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
                                      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
                                    rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)]; exact hcsL6 s hs
                              obtain ⟨stE, hmid', hnhE, hpcE, hspE, hstE, hretE, hx9E, hcsE⟩ := hmid
                              obtain ⟨post, hepi, hhP, hstP, hspP, hx0P, hcsP⟩ := rt_epilogue init havoc stE _ hnhE hpcE hspE hretE hx9E hcsE
                              have hall := execSteps_add (execSteps_add hToL6 hmid') hepi
                              have hspec : risingTideGateSpec (init.regs regX0) (init.regs regX1) (init.regs regX2) (init.regs regX3) (init.regs regX4) (init.regs regX5) = 0xffffffffffffffff#64 := by
                                unfold risingTideGateSpec; simp [hfl.2, hncEq, hsubEq, hov, hstEq, hreq, hcov]
                              exact ⟨post, execSteps_to_execA64ExtLogged hall hhP fuel (by omega), hhP, by omega, by rw [hx0P, hspec], ⟨hcsP, hspP⟩⟩
    · -- Law 0 triggered: flagsOk = 0#64 -> cbz taken to pc=280 -> movn x9, #5 (-6) -> epilogue
      have hfOk0 : readRegZ regs (r5 12) = 0#64 := by
        have h12 : readRegZ regs (r5 12) = regs regX12 := rfl
        rw [h12, hx12]
        by_cases h4 : (init.regs regX4).toNat ≤ 1
        · have h5 : ¬ (init.regs regX5).toNat ≤ 1 := fun h5 => hfl ⟨h4, h5⟩
          simp [h4, h5]
        · simp [h4]
      have hmid : ∃ stE,
          execSteps pol [] havoc risingTideGateBytes 2
            ⟨regs, spB, 88#64, flags, mem, init.retAddr, argSize, 22, false, log⟩ = some stE ∧
          stE.halted = false ∧ stE.pc = 284#64 ∧ stE.sp = spB ∧ stE.steps = 24 ∧
          stE.retAddr = init.retAddr ∧ stE.regs regX9 = 0xfffffffffffffffa#64 ∧
          (∀ s ∈ a64CalleeSavedRegs, stE.regs s = init.regs s) := by
        apply exists_of_execSteps
        · apply execSteps_cons; · exact step_cbz_taken (dst := 280) rfl rt_dec_22 hfOk0 (by decide)
          apply execSteps_one;  exact step_movn rfl rt_dec_70
        · refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
          · dsimp only; rw [writeRegZ_eq_nr rfl]; rfl
          · intro s hs; dsimp only
            have hge : 19 ≤ s.val := by
              simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
            rw [writeRegZ_ne_nr (by dsimp only [r5]; omega)]; exact hcs1 s hs
      obtain ⟨stE, hmid', hnhE, hpcE, hspE, hstE, hretE, hx9E, hcsE⟩ := hmid
      obtain ⟨post, hepi, hhP, hstP, hspP, hx0P, hcsP⟩ := rt_epilogue init havoc stE _ hnhE hpcE hspE hretE hx9E hcsE
      have hall := execSteps_add (execSteps_add h1 hmid') hepi
      have hspec : risingTideGateSpec (init.regs regX0) (init.regs regX1) (init.regs regX2) (init.regs regX3) (init.regs regX4) (init.regs regX5) = 0xfffffffffffffffa#64 := by
        unfold risingTideGateSpec
        have hbf : (decide ((init.regs regX4).toNat ≤ 1) && decide ((init.regs regX5).toNat ≤ 1)) = false := by
          by_cases h4 : (init.regs regX4).toNat ≤ 1
          · have h5 : ¬ (init.regs regX5).toNat ≤ 1 := fun h5 => hfl ⟨h4, h5⟩
            simp [h4, h5]
          · simp [h4]
        simp [hbf]
      exact ⟨post, execSteps_to_execA64ExtLogged hall hhP fuel (by omega), hhP, by omega, by rw [hx0P, hspec], ⟨hcsP, hspP⟩⟩


/-! ============================================================================
    SECTION 6: Whole-Image Decode Witness & Fail-Closed 1-Bit Flip Negative Controls
    ============================================================================ -/

theorem rfc8439_ct_verify_a64_all_words_decode :
    allWordsDecodeExt rfc8439CtVerifyWords = true := rfl

theorem lms_ct_root_eq_a64_all_words_decode :
    allWordsDecodeExt lmsCtRootEqWords = true := rfl

theorem mlkem1024_ct_select_a64_all_words_decode :
    allWordsDecodeExt mlkemCtSelectWords = true := rfl

theorem rising_tide_promotion_gate_a64_all_words_decode :
    allWordsDecodeExt risingTideGateWords = true := rfl

/-- Negative Control 1 (`rfc8439_ct_verify_exec`): flipping bit 31 (`0x80000000`) of emitted
    prologue word 0 (`0xd10083ff` -> `0x510083ff`, 32-bit `sf=0`) is refuted fail-closed. -/
theorem neg_rfc8439_1bit_flip_refuted :
    decodeA64Ext (0xd10083ff ^^^ 0x80000000) = none ∧
    allWordsDecodeExt ((0xd10083ff ^^^ 0x80000000) :: rfc8439CtVerifyWords.tail) = false :=
  ⟨rfl, rfl⟩

/-- Negative Control 2 (`lms_ct_root_eq_exec`): flipping bit 31 (`0x80000000`) of emitted
    prologue word 0 (`0xd10203ff` -> `0x510203ff`) is refuted fail-closed. -/
theorem neg_lms_ct_root_eq_1bit_flip_refuted :
    decodeA64Ext (0xd10203ff ^^^ 0x80000000) = none ∧
    allWordsDecodeExt ((0xd10203ff ^^^ 0x80000000) :: lmsCtRootEqWords.tail) = false :=
  ⟨rfl, rfl⟩

/-- Negative Control 3 (`mlkem1024_ct_select_exec`): flipping bit 31 (`0x80000000`) of emitted
    prologue word 0 (`0xd102c3ff` -> `0x5102c3ff`) is refuted fail-closed. -/
theorem neg_mlkem1024_ct_select_1bit_flip_refuted :
    decodeA64Ext (0xd102c3ff ^^^ 0x80000000) = none ∧
    allWordsDecodeExt ((0xd102c3ff ^^^ 0x80000000) :: mlkemCtSelectWords.tail) = false :=
  ⟨rfl, rfl⟩

/-- Negative Control 4 (`rising_tide_promotion_gate`): flipping bit 31 (`0x80000000`) of emitted
    prologue word 0 (`0xd10103ff` -> `0x510103ff`) is refuted fail-closed. -/
theorem neg_rising_tide_gate_1bit_flip_refuted :
    decodeA64Ext (0xd10103ff ^^^ 0x80000000) = none ∧
    allWordsDecodeExt ((0xd10103ff ^^^ 0x80000000) :: risingTideGateWords.tail) = false :=
  ⟨rfl, rfl⟩

/-- Negative Control 5 (epilogue `ret x30`): flipping bit 24 (`0x01000000`) of the emitted
    `ret` instruction (`0xd65f03c0` -> `0xd75f03c0`) is refuted fail-closed, so `stepOneA64ExtLogged`
    aborts with `none` instead of returning. -/
theorem neg_ret_1bit_flip_refuted :
    decodeA64Ext (0xd65f03c0 ^^^ 0x01000000) = none := rfl

end NobleAarch64FleetByteProof

#print axioms NobleAarch64FleetByteProof.rfc8439_ct_verify_a64_refines_spec
#print axioms NobleAarch64FleetByteProof.lms_ct_root_eq_a64_refines_spec
#print axioms NobleAarch64FleetByteProof.mlkem1024_ct_select_a64_refines_spec
#print axioms NobleAarch64FleetByteProof.rising_tide_promotion_gate_a64_refines_spec
#print axioms NobleAarch64FleetByteProof.neg_rfc8439_1bit_flip_refuted
#print axioms NobleAarch64FleetByteProof.neg_lms_ct_root_eq_1bit_flip_refuted
#print axioms NobleAarch64FleetByteProof.neg_mlkem1024_ct_select_1bit_flip_refuted
#print axioms NobleAarch64FleetByteProof.neg_rising_tide_gate_1bit_flip_refuted
#print axioms NobleAarch64FleetByteProof.neg_ret_1bit_flip_refuted
