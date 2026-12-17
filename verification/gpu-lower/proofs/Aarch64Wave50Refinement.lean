import Aarch64LowerRefinement

/-!
# Formal Pure Lean 4.35 Machine-Word Refinement & CT Traces for Wave-50 ARM64 Kernels

Pure Lean 4.35 formalization (`0 sorry`, `0 admit`, `0 native_decide`, `0 bv_decide`;
`#print axioms` strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`) proving
machine-code refinement, guard-page-safe `execA64AbiAuth`, AAPCS64 callee-saved preservation,
and instruction-derived constant-time (CT) trace independence directly on the exact 121 32-bit
ARMv8-A machine words emitted by `crates/noble-lower/src/aarch64_lower.rs` (all 121 words
independently verified against `llvm-mc 21.1.8 --triple=aarch64 --disassemble`):

1. **`a64_blake3_g`** (37 words = 148 B, exact 37 steps, 0 B stack, 0 memory accesses):
   - Exact BLAKE3 §2.1 `G` quarter-round mixing function modulo `2^32` over `(x0..x5) -> (x0..x3)`.
   - Zero branches -> 100% input-independent constant CT trace (`a64LinearTrace 37`).
2. **`a64_poly1305_step`** (22 words = 88 B, exact 22 steps, 0 B stack, 0 memory accesses):
   - Exact RFC 8439 §2.5 radix-`2^26` 5-limb accumulate + carry-propagation folding `2^130 ≡ 5`
     modulo `2^130 - 5`, plus algebraic congruence theorem `poly1305StepLimbsSpec_mod_prime`.
   - Zero branches -> 100% input-independent constant CT trace (`a64LinearTrace 22`).
3. **`a64_utf8_ascii_fast`** (9 words = 36 B, exact 9 steps, 0 B stack, 0 memory accesses):
   - Branchless SWAR 8-byte UTF-8 ASCII validator (`(w & 0x8080_8080_8080_8080) == 0 ? 1 : 0`).
   - Zero branches -> 100% input-independent constant CT trace (`a64LinearTrace 9`).
4. **`a64_http_method_gate`** (31 words = 124 B, bounded `≤ 23` steps, 0 B stack, 0 mem):
   - RFC 9112 4-byte HTTP/1.1 request-line method gate (`"GET "`->1, `"POST"`->2, `"HEAD"`->3,
     `"PUT "`->4, else `-5`).
   - Instruction-derived CT trace depends strictly on the public low 32 bits of `x0`.
5. **`a64_dns_hdr_gate`** (22 words = 88 B, bounded `≤ 14` steps, 0 B stack, 0 mem):
   - RFC 1035 12-byte DNS query-header gate (`0 / -1 / -2 / -3 / -4`).
   - Instruction-derived CT trace depends strictly on the 4 public header registers `(x0..x3)`.
-/

set_option maxRecDepth 8192

namespace Aarch64Wave50Refinement

open Aarch64PureSem
open Aarch64LowerRefinement

/-! ## 1. Instruction-Derived ARM64 CT Leakage Trace & Guard-Page Auth Semantics -/

/-- Microarchitectural leakage event derived strictly from decoded ARM64 machine instructions
    (module-local name for `lean-core-uniqueness`). -/
inductive A64CtEvent where
  | fetchPc  (pc : BitVec 64)
  | memLoad  (addr : BitVec 64) (width : Nat)
  | memStore (addr : BitVec 64) (width : Nat)
  deriving DecidableEq, Repr

/-- Instruction-derived leakage events for a single decoded ARM64 instruction at `st.pc`. -/
def a64InstLeakEvents (st : A64State) (instr : A64Instr) : List A64CtEvent :=
  match instr with
  | .ldrbU8 _ rn uimm12 =>
      let addr := readRegSp st.regs st.sp rn + BitVec.zeroExtend 64 uimm12
      [.fetchPc st.pc, .memLoad addr 1]
  | .ldrU64 _ rn uimm12 =>
      let addr := readRegSp st.regs st.sp rn + (BitVec.zeroExtend 64 uimm12 <<< 3)
      [.fetchPc st.pc, .memLoad addr 8]
  | .strU64 _ rn uimm12 =>
      let addr := readRegSp st.regs st.sp rn + (BitVec.zeroExtend 64 uimm12 <<< 3)
      [.fetchPc st.pc, .memStore addr 8]
  | _ => [.fetchPc st.pc]

/-- Permission-checked single ARM64 step returning post-state and instruction-derived CT events. -/
def stepOneA64AuthCtLogged (auth : MemAuth) (bytes : List UInt8) (st : A64State) :
    Option (A64State × List A64CtEvent) :=
  if st.halted then some (st, [])
  else
    match fetchDecodeA64 bytes st.pc.toNat with
    | some instr =>
        match stepInstrA64Auth auth st instr with
        | some st' => some (st', a64InstLeakEvents st instr)
        | none => none
    | none => none

/-- Bounded-fuel permission-checked ARM64 execution accumulating instruction-derived CT events. -/
def execA64AuthCtLogged (auth : MemAuth) (bytes : List UInt8) :
    Nat → A64State → Option (A64State × List A64CtEvent)
  | 0, st => if st.halted then some (st, []) else none
  | fuel + 1, st =>
      if st.halted then some (st, [])
      else
        match stepOneA64AuthCtLogged auth bytes st with
        | some (st', evs) =>
            match execA64AuthCtLogged auth bytes fuel st' with
            | some (stF, rest) => some (stF, evs ++ rest)
            | none => none
        | none => none

/-- AAPCS64 ABI execution with `MemAuth` permission checks and instruction-derived CT logging. -/
def execA64AbiAuthCtLogged (auth : MemAuth) (bytes : List UInt8) (fuel : Nat) (init : A64AbiInit) :
    Option (A64State × List A64CtEvent) :=
  execA64AuthCtLogged auth bytes fuel (initA64State init)

/-- Linear straight-line fetch trace `[.fetchPc 0, .fetchPc 4, ..., .fetchPc (4*(n-1))]`. -/
def a64LinearTraceAux (start : Nat) : Nat → List A64CtEvent
  | 0 => []
  | k + 1 => .fetchPc (BitVec.ofNat 64 start) :: a64LinearTraceAux (start + 4) k

def a64LinearTrace (n : Nat) : List A64CtEvent :=
  a64LinearTraceAux 0 n

/-- Predicate that a single decoded ARM64 instruction performs zero memory reads or writes. -/
private def w50InstrIsNoMem : A64Instr → Bool
  | .ldrbU8 _ _ _ => false
  | .ldrU64 _ _ _ => false
  | .strU64 _ _ _ => false
  | _ => true

private theorem w50StepInstrA64Auth_of_noMem (auth : MemAuth) (st : A64State) (instr : A64Instr)
    (h : w50InstrIsNoMem instr = true) :
    stepInstrA64Auth auth st instr = stepInstrA64 st instr := by
  cases instr <;> simp [w50InstrIsNoMem, stepInstrA64Auth] at h ⊢

private theorem w50LeakEvents_of_noMem (st : A64State) (instr : A64Instr)
    (h : w50InstrIsNoMem instr = true) :
    a64InstLeakEvents st instr = [.fetchPc st.pc] := by
  cases instr <;> simp [w50InstrIsNoMem, a64InstLeakEvents] at h ⊢

/-- Forgetting the logged CT trace agrees identically with `Aarch64PureSem.execA64Auth`. -/
theorem execA64AuthCtLogged_fst (auth : MemAuth) (bytes : List UInt8) :
    ∀ (fuel : Nat) (st : A64State),
      (execA64AuthCtLogged auth bytes fuel st).map Prod.fst = execA64Auth auth bytes fuel st
  | 0, st => by
      unfold execA64AuthCtLogged execA64Auth
      by_cases hh : st.halted = true <;> simp [hh]
  | fuel + 1, st => by
      unfold execA64AuthCtLogged execA64Auth
      cases hh : st.halted with
      | true => simp
      | false =>
        simp only [hh, Bool.false_eq_true, ↓reduceIte, stepOneA64AuthCtLogged, stepOneA64Auth]
        cases hdec : fetchDecodeA64 bytes st.pc.toNat with
        | none => rfl
        | some instr =>
            simp only
            cases hst : stepInstrA64Auth auth st instr with
            | none => rfl
            | some st' =>
                simp only
                have ih := execA64AuthCtLogged_fst auth bytes fuel st'
                cases hrec : execA64AuthCtLogged auth bytes fuel st' with
                | none => rw [hrec] at ih; exact ih
                | some pair => rw [hrec] at ih; simpa using ih

theorem execA64AbiAuthCtLogged_fst (auth : MemAuth) (bytes : List UInt8) (fuel : Nat)
    (init : A64AbiInit) :
    (execA64AbiAuthCtLogged auth bytes fuel init).map Prod.fst =
      execA64AbiAuth auth bytes fuel init :=
  execA64AuthCtLogged_fst auth bytes fuel (initA64State init)

/-! ## 2. Reusable 8 MiB `nanoda_bin`-Safe Register, Execution & BitVec Lemmas -/

private theorem rZ0  (regs : A64RegFile) : readRegZ regs ⟨0, by decide⟩  = regs regX0 := rfl
private theorem rZ1  (regs : A64RegFile) : readRegZ regs ⟨1, by decide⟩  = regs regX1 := rfl
private theorem rZ2  (regs : A64RegFile) : readRegZ regs ⟨2, by decide⟩  = regs regX2 := rfl
private theorem rZ3  (regs : A64RegFile) : readRegZ regs ⟨3, by decide⟩  = regs regX3 := rfl
private theorem rZ4  (regs : A64RegFile) : readRegZ regs ⟨4, by decide⟩  = regs regX4 := rfl
private theorem rZ5  (regs : A64RegFile) : readRegZ regs ⟨5, by decide⟩  = regs regX5 := rfl
private theorem rZ6  (regs : A64RegFile) : readRegZ regs ⟨6, by decide⟩  = regs regX6 := rfl
private theorem rZ7  (regs : A64RegFile) : readRegZ regs ⟨7, by decide⟩  = regs regX7 := rfl
private theorem rZ30 (regs : A64RegFile) : readRegZ regs ⟨30, by decide⟩ = regs regLr := rfl
private theorem rZ31 (regs : A64RegFile) : readRegZ regs ⟨31, by decide⟩ = 0#64 := rfl

private theorem rSp0 (regs : A64RegFile) (sp : BitVec 64) :
    readRegSp regs sp ⟨0, by decide⟩ = regs regX0 := rfl
private theorem rSp2 (regs : A64RegFile) (sp : BitVec 64) :
    readRegSp regs sp ⟨2, by decide⟩ = regs regX2 := rfl

private theorem wZ_eq {regs : A64RegFile} {n : Nat} (h : n < 31) (v : BitVec 64) :
    writeRegZ regs ⟨n, by omega⟩ v ⟨n, h⟩ = v := by
  simp [writeRegZ, h]

private theorem wZ_ne {regs : A64RegFile} {n : Nat} (hn : n < 31) (v : BitVec 64)
    (r' : A64Reg) (hne : r'.val ≠ n) :
    writeRegZ regs ⟨n, by omega⟩ v r' = regs r' := by
  simp only [writeRegZ, hn, ↓reduceDIte]
  have hne' : (r' == (⟨n, hn⟩ : A64Reg)) = false := by
    apply beq_false_of_ne
    intro heq
    exact hne (congrArg Fin.val heq)
  simp [hne']

private theorem wZ_31 (regs : A64RegFile) (v : BitVec 64) :
    writeRegZ regs ⟨31, by decide⟩ v = regs := rfl

private theorem wSp_lt {regs : A64RegFile} {sp : BitVec 64} {n : Nat} (h : n < 31) (v : BitVec 64) :
    writeRegSp regs sp ⟨n, by omega⟩ v = (writeRegZ regs ⟨n, by omega⟩ v, sp) := by
  simp [writeRegSp, writeRegZ, h]

private theorem w50_cs_writeZ {init : A64AbiInit} {regs : A64RegFile}
    (hpres : ∀ s ∈ a64CalleeSavedRegs, regs s = init.regs s)
    (n : Nat) (hn : n < 18) (v : BitVec 64) :
    ∀ s ∈ a64CalleeSavedRegs, writeRegZ regs ⟨n, by omega⟩ v s = init.regs s := by
  intro s hs
  have hge : 19 ≤ s.val := by
    simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  rw [wZ_ne (by omega) v s (by omega)]
  exact hpres s hs

private theorem execCt_step {auth : MemAuth} {bytes : List UInt8} {fuel : Nat}
    {st st' : A64State} {evs : List A64CtEvent}
    (hnh : st.halted = false)
    (hstep : stepOneA64AuthCtLogged auth bytes st = some (st', evs))
    {stF : A64State} {rest : List A64CtEvent}
    (hcont : execA64AuthCtLogged auth bytes fuel st' = some (stF, rest)) :
    execA64AuthCtLogged auth bytes (fuel + 1) st = some (stF, evs ++ rest) := by
  simp [execA64AuthCtLogged, hnh, hstep, hcont]

private theorem execCt_halted {auth : MemAuth} {bytes : List UInt8} {fuel : Nat} {st : A64State}
    (hh : st.halted = true) :
    execA64AuthCtLogged auth bytes fuel st = some (st, []) := by
  cases fuel <;> simp [execA64AuthCtLogged, hh]

private theorem stepCt_of_noMem {auth : MemAuth} {bytes : List UInt8} {st st' : A64State}
    {instr : A64Instr}
    (hnh : st.halted = false)
    (hdec : fetchDecodeA64 bytes st.pc.toNat = some instr)
    (hnm : w50InstrIsNoMem instr = true)
    (hstep : stepInstrA64 st instr = some st') :
    stepOneA64AuthCtLogged auth bytes st = some (st', [.fetchPc st.pc]) := by
  simp only [stepOneA64AuthCtLogged, hnh, Bool.false_eq_true, ↓reduceIte, hdec,
    w50StepInstrA64Auth_of_noMem auth st instr hnm, hstep,
    w50LeakEvents_of_noMem st instr hnm]

/-- Direct single-step chaining lemma: `st` and `instr` are known from the goal/decode lemma,
    so zero metavariables ever appear during `stepInstrA64` reduction. -/
private theorem execCt_noMem_step {auth : MemAuth} {bytes : List UInt8} {fuel : Nat}
    {st st' stF : A64State} {instr : A64Instr} {rest : List A64CtEvent}
    (hnh : st.halted = false)
    (hdec : fetchDecodeA64 bytes st.pc.toNat = some instr)
    (hnm : w50InstrIsNoMem instr = true)
    (hstep : stepInstrA64 st instr = some st')
    (hcont : execA64AuthCtLogged auth bytes fuel st' = some (stF, rest)) :
    execA64AuthCtLogged auth bytes (fuel + 1) st = some (stF, .fetchPc st.pc :: rest) :=
  execCt_step hnh (stepCt_of_noMem hnh hdec hnm hstep) hcont

private theorem w50_mask32_getLsbD (i : Nat) :
    (0xffffffff#64 : BitVec 64).getLsbD i = decide (i < 32) := by
  have h : (0xffffffff#64 : BitVec 64) = BitVec.setWidth 64 (BitVec.allOnes 32) := rfl
  rw [h, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  by_cases h32 : i < 32
  · simp [h32, show i < 64 by omega]
  · simp [h32]

private theorem w50_and_mask32 (x : BitVec 64) :
    x &&& 0xffffffff#64 = BitVec.zeroExtend 64 (BitVec.truncate 32 x) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, w50_mask32_getLsbD]
  by_cases h32 : i < 32
  · simp [h32, show i < 64 by omega]
  · simp [h32]

private theorem w50_add2_mask32 (a b : BitVec 32) :
    (BitVec.zeroExtend 64 a + BitVec.zeroExtend 64 b) &&& 0xffffffff#64 =
      BitVec.zeroExtend 64 (a + b) := by
  rw [w50_and_mask32]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.toNat + b.toNat < 2 ^ 64)]

private theorem w50_add3_mask32 (a b m : BitVec 32) :
    ((BitVec.zeroExtend 64 a + BitVec.zeroExtend 64 b) + BitVec.zeroExtend 64 m) &&& 0xffffffff#64 =
      BitVec.zeroExtend 64 (a + b + m) := by
  rw [w50_and_mask32]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
  have ha : a.toNat < 2 ^ 32 := a.isLt
  have hb : b.toNat < 2 ^ 32 := b.isLt
  have hm : m.toNat < 2 ^ 32 := m.isLt
  rw [Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : m.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.toNat + b.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : a.toNat + b.toNat + m.toNat < 2 ^ 64),
      Nat.add_mod (a.toNat + b.toNat), Nat.mod_eq_of_lt hm]

private theorem w50_xor_zext32 (a b : BitVec 32) :
    BitVec.zeroExtend 64 a ^^^ BitVec.zeroExtend 64 b = BitVec.zeroExtend 64 (a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth]
  by_cases h64 : i < 64 <;> simp [h64]

private theorem w50_rotr32 (z : BitVec 32) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ 31) :
    (((BitVec.zeroExtend 64 z) >>> r) ||| ((BitVec.zeroExtend 64 z) <<< (32 - r))) &&& 0xffffffff#64 =
      BitVec.zeroExtend 64 (BitVec.rotateRight z r) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, w50_mask32_getLsbD]
  have hrm : r % 32 = r := Nat.mod_eq_of_lt (by omega)
  by_cases h32 : i < 32
  · have h64 : i < 64 := by omega
    rw [show decide (i < 32) = true by simp [h32], Bool.and_true,
        show decide (i < 64) = true by simp [h64], Bool.true_and,
        BitVec.getLsbD_rotateRight, show decide (i < 32) = true by simp [h32], Bool.true_and, hrm]
    by_cases hlt : i < 32 - r
    · have h2 : decide (i + r < 64) = true := by simp [show i + r < 64 by omega]
      rw [show r + i = i + r by omega]
      simp [h2, hlt]
    · have hge32 : 32 ≤ r + i := by omega
      have h2 : z.getLsbD (r + i) = false := BitVec.getLsbD_of_ge z (r + i) hge32
      have heq : i - (32 - r) = r + i - 32 := by omega
      have hlt64 : r + i - 32 < 64 := by omega
      simp [h2, heq, hlt, hlt64]
  · simp only [show decide (i < 32) = false by simp [h32], Bool.and_false, BitVec.getLsbD_rotateRight,
      Bool.false_and, hrm]
    have hnot : ¬(i < 32 - r) := by omega
    by_cases h64 : i < 64 <;> simp [h64, hnot]

/-! ## 3. Kernel 6: `a64_blake3_g` (37 words = 148 B, Branch-Free CT) -/

/-- Portable BLAKE3 §2.1 `G` quarter-round specification over 32-bit state words `(a,b,c,d,mx,my)`. -/
def blake3GSpec (a b c d mx my : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b + mx
  let d1 := BitVec.rotateRight (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := BitVec.rotateRight (b ^^^ c1) 12
  let a2 := a1 + b1 + my
  let d2 := BitVec.rotateRight (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := BitVec.rotateRight (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

/-- Exact 37 ARM64 machine words emitted by `emit_a64_blake3_g` (verified with `llvm-mc 21.1.8`). -/
def a64_blake3_g_words : List UInt32 :=
  [ 0x92407c00, 0x92407c21, 0x92407c42, 0x92407c63, 0x92407c84, 0x92407ca5,
    0x8b010000, 0x8b040000, 0x92407c00, 0xca000063, 0xd350fc66, 0xd370bc67, 0xaa0700c3, 0x92407c63,
    0x8b030042, 0x92407c42, 0xca020021, 0xd34cfc26, 0xd36cac27, 0xaa0700c1, 0x92407c21,
    0x8b010000, 0x8b050000, 0x92407c00, 0xca000063, 0xd348fc66, 0xd3689c67, 0xaa0700c3, 0x92407c63,
    0x8b030042, 0x92407c42, 0xca020021, 0xd347fc26, 0xd3679827, 0xaa0700c1, 0x92407c21,
    0xd65f03c0 ]

def a64_blake3_g_bytes : List UInt8 := wordsToLeBytes a64_blake3_g_words

theorem a64_blake3_g_validates :
    validateA64Words a64_blake3_g_words = true ∧ checkBytesNoMemB a64_blake3_g_bytes = true :=
  ⟨rfl, rfl⟩

private theorem b3_dec_0   : fetchDecodeA64 a64_blake3_g_bytes 0   = some (.andImm ⟨0, by decide⟩ ⟨0, by decide⟩ 0xffffffff#64) := rfl
private theorem b3_dec_4   : fetchDecodeA64 a64_blake3_g_bytes 4   = some (.andImm ⟨1, by decide⟩ ⟨1, by decide⟩ 0xffffffff#64) := rfl
private theorem b3_dec_8   : fetchDecodeA64 a64_blake3_g_bytes 8   = some (.andImm ⟨2, by decide⟩ ⟨2, by decide⟩ 0xffffffff#64) := rfl
private theorem b3_dec_12  : fetchDecodeA64 a64_blake3_g_bytes 12  = some (.andImm ⟨3, by decide⟩ ⟨3, by decide⟩ 0xffffffff#64) := rfl
private theorem b3_dec_16  : fetchDecodeA64 a64_blake3_g_bytes 16  = some (.andImm ⟨4, by decide⟩ ⟨4, by decide⟩ 0xffffffff#64) := rfl
private theorem b3_dec_20  : fetchDecodeA64 a64_blake3_g_bytes 20  = some (.andImm ⟨5, by decide⟩ ⟨5, by decide⟩ 0xffffffff#64) := rfl
private theorem b3_dec_24  : fetchDecodeA64 a64_blake3_g_bytes 24  = some (.addReg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem b3_dec_28  : fetchDecodeA64 a64_blake3_g_bytes 28  = some (.addReg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨4, by decide⟩) := rfl
private theorem b3_dec_32  : fetchDecodeA64 a64_blake3_g_bytes 32  = some (.andImm ⟨0, by decide⟩ ⟨0, by decide⟩ 0xffffffff#64) := rfl
private theorem b3_dec_36  : fetchDecodeA64 a64_blake3_g_bytes 36  = some (.eorReg ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩) := rfl
private theorem b3_dec_40  : fetchDecodeA64 a64_blake3_g_bytes 40  = some (.lsrImm ⟨6, by decide⟩ ⟨3, by decide⟩ 16) := rfl
private theorem b3_dec_44  : fetchDecodeA64 a64_blake3_g_bytes 44  = some (.lslImm ⟨7, by decide⟩ ⟨3, by decide⟩ 16) := rfl
private theorem b3_dec_48  : fetchDecodeA64 a64_blake3_g_bytes 48  = some (.orrReg ⟨3, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩) := rfl
private theorem b3_dec_52  : fetchDecodeA64 a64_blake3_g_bytes 52  = some (.andImm ⟨3, by decide⟩ ⟨3, by decide⟩ 0xffffffff#64) := rfl
private theorem b3_dec_56  : fetchDecodeA64 a64_blake3_g_bytes 56  = some (.addReg ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩) := rfl
private theorem b3_dec_60  : fetchDecodeA64 a64_blake3_g_bytes 60  = some (.andImm ⟨2, by decide⟩ ⟨2, by decide⟩ 0xffffffff#64) := rfl
private theorem b3_dec_64  : fetchDecodeA64 a64_blake3_g_bytes 64  = some (.eorReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) := rfl
private theorem b3_dec_68  : fetchDecodeA64 a64_blake3_g_bytes 68  = some (.lsrImm ⟨6, by decide⟩ ⟨1, by decide⟩ 12) := rfl
private theorem b3_dec_72  : fetchDecodeA64 a64_blake3_g_bytes 72  = some (.lslImm ⟨7, by decide⟩ ⟨1, by decide⟩ 20) := rfl
private theorem b3_dec_76  : fetchDecodeA64 a64_blake3_g_bytes 76  = some (.orrReg ⟨1, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩) := rfl
private theorem b3_dec_80  : fetchDecodeA64 a64_blake3_g_bytes 80  = some (.andImm ⟨1, by decide⟩ ⟨1, by decide⟩ 0xffffffff#64) := rfl
private theorem b3_dec_84  : fetchDecodeA64 a64_blake3_g_bytes 84  = some (.addReg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem b3_dec_88  : fetchDecodeA64 a64_blake3_g_bytes 88  = some (.addReg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨5, by decide⟩) := rfl
private theorem b3_dec_92  : fetchDecodeA64 a64_blake3_g_bytes 92  = some (.andImm ⟨0, by decide⟩ ⟨0, by decide⟩ 0xffffffff#64) := rfl
private theorem b3_dec_96  : fetchDecodeA64 a64_blake3_g_bytes 96  = some (.eorReg ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩) := rfl
private theorem b3_dec_100 : fetchDecodeA64 a64_blake3_g_bytes 100 = some (.lsrImm ⟨6, by decide⟩ ⟨3, by decide⟩ 8) := rfl
private theorem b3_dec_104 : fetchDecodeA64 a64_blake3_g_bytes 104 = some (.lslImm ⟨7, by decide⟩ ⟨3, by decide⟩ 24) := rfl
private theorem b3_dec_108 : fetchDecodeA64 a64_blake3_g_bytes 108 = some (.orrReg ⟨3, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩) := rfl
private theorem b3_dec_112 : fetchDecodeA64 a64_blake3_g_bytes 112 = some (.andImm ⟨3, by decide⟩ ⟨3, by decide⟩ 0xffffffff#64) := rfl
private theorem b3_dec_116 : fetchDecodeA64 a64_blake3_g_bytes 116 = some (.addReg ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩) := rfl
private theorem b3_dec_120 : fetchDecodeA64 a64_blake3_g_bytes 120 = some (.andImm ⟨2, by decide⟩ ⟨2, by decide⟩ 0xffffffff#64) := rfl
private theorem b3_dec_124 : fetchDecodeA64 a64_blake3_g_bytes 124 = some (.eorReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) := rfl
private theorem b3_dec_128 : fetchDecodeA64 a64_blake3_g_bytes 128 = some (.lsrImm ⟨6, by decide⟩ ⟨1, by decide⟩ 7) := rfl
private theorem b3_dec_132 : fetchDecodeA64 a64_blake3_g_bytes 132 = some (.lslImm ⟨7, by decide⟩ ⟨1, by decide⟩ 25) := rfl
private theorem b3_dec_136 : fetchDecodeA64 a64_blake3_g_bytes 136 = some (.orrReg ⟨1, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩) := rfl
private theorem b3_dec_140 : fetchDecodeA64 a64_blake3_g_bytes 140 = some (.andImm ⟨1, by decide⟩ ⟨1, by decide⟩ 0xffffffff#64) := rfl
private theorem b3_dec_144 : fetchDecodeA64 a64_blake3_g_bytes 144 = some (.ret ⟨30, by decide⟩) := rfl

private theorem b3_phase0 (auth : MemAuth) (init : A64AbiInit) :
    ∃ r6 : A64RegFile,
      (∀ k stF tr,
        execA64AuthCtLogged auth a64_blake3_g_bytes k
          { regs := r6, sp := init.sp, pc := 24#64, flags := A64Flags.zero,
            mem := init.mem, retAddr := init.retAddr, steps := 6, halted := false } = some (stF, tr) →
        execA64AuthCtLogged auth a64_blake3_g_bytes (k + 6) (initA64State init) =
          some (stF, a64LinearTraceAux 0 6 ++ tr)) ∧
      r6 regX0 = BitVec.zeroExtend 64 (BitVec.truncate 32 (init.regs regX0)) ∧
      r6 regX1 = BitVec.zeroExtend 64 (BitVec.truncate 32 (init.regs regX1)) ∧
      r6 regX2 = BitVec.zeroExtend 64 (BitVec.truncate 32 (init.regs regX2)) ∧
      r6 regX3 = BitVec.zeroExtend 64 (BitVec.truncate 32 (init.regs regX3)) ∧
      r6 regX4 = BitVec.zeroExtend 64 (BitVec.truncate 32 (init.regs regX4)) ∧
      r6 regX5 = BitVec.zeroExtend 64 (BitVec.truncate 32 (init.regs regX5)) ∧
      (∀ s ∈ a64CalleeSavedRegs, r6 s = init.regs s) := by
  let r1 := writeRegZ init.regs ⟨0, by decide⟩ (init.regs regX0 &&& 0xffffffff#64)
  let r2 := writeRegZ r1 ⟨1, by decide⟩ (r1 regX1 &&& 0xffffffff#64)
  let r3 := writeRegZ r2 ⟨2, by decide⟩ (r2 regX2 &&& 0xffffffff#64)
  let r4 := writeRegZ r3 ⟨3, by decide⟩ (r3 regX3 &&& 0xffffffff#64)
  let r5 := writeRegZ r4 ⟨4, by decide⟩ (r4 regX4 &&& 0xffffffff#64)
  let r6 := writeRegZ r5 ⟨5, by decide⟩ (r5 regX5 &&& 0xffffffff#64)
  refine ⟨r6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k stF tr hcont
    dsimp only [a64LinearTraceAux, List.cons_append, List.nil_append]
    apply execCt_noMem_step (st' := { regs := r1, sp := init.sp, pc := 4#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false })
      rfl b3_dec_0 rfl (by simp only [stepInstrA64, initA64State, rZ0, wSp_lt (by decide : 0 < 31)]; rfl)
    apply execCt_noMem_step (st' := { regs := r2, sp := init.sp, pc := 8#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false })
      rfl b3_dec_4 rfl (by simp only [stepInstrA64, rZ1, wSp_lt (by decide : 1 < 31)]; rfl)
    apply execCt_noMem_step (st' := { regs := r3, sp := init.sp, pc := 12#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false })
      rfl b3_dec_8 rfl (by simp only [stepInstrA64, rZ2, wSp_lt (by decide : 2 < 31)]; rfl)
    apply execCt_noMem_step (st' := { regs := r4, sp := init.sp, pc := 16#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 4, halted := false })
      rfl b3_dec_12 rfl (by simp only [stepInstrA64, rZ3, wSp_lt (by decide : 3 < 31)]; rfl)
    apply execCt_noMem_step (st' := { regs := r5, sp := init.sp, pc := 20#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 5, halted := false })
      rfl b3_dec_16 rfl (by simp only [stepInstrA64, rZ4, wSp_lt (by decide : 4 < 31)]; rfl)
    apply execCt_noMem_step (st' := { regs := r6, sp := init.sp, pc := 24#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 6, halted := false })
      rfl b3_dec_20 rfl (by simp only [stepInstrA64, rZ5, wSp_lt (by decide : 5 < 31)]; rfl)
    exact hcont
  · simp [r6, r5, r4, r3, r2, r1, writeRegZ, regX0, w50_and_mask32]
  · simp [r6, r5, r4, r3, r2, r1, writeRegZ, regX1, w50_and_mask32]
  · simp [r6, r5, r4, r3, r2, r1, writeRegZ, regX2, w50_and_mask32]
  · simp [r6, r5, r4, r3, r2, r1, writeRegZ, regX3, w50_and_mask32]
  · simp [r6, r5, r4, r3, r2, r1, writeRegZ, regX4, w50_and_mask32]
  · simp [r6, r5, r4, r3, r2, r1, writeRegZ, regX5, w50_and_mask32]
  · exact w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ
      (w50_cs_writeZ (fun _ _ => rfl) 0 (by decide) _) 1 (by decide) _)
      2 (by decide) _) 3 (by decide) _) 4 (by decide) _) 5 (by decide) _

/-- Generic 8-instruction BLAKE3 `G` `(a,d)` micro-step with message register `mIdx ∈ {4,5}`. -/
private theorem b3_ad_step (auth : MemAuth) (init : A64AbiInit)
    (regs : A64RegFile) (pc0 : BitVec 64) (steps0 : Nat)
    (a b c d m : BitVec 32) (mIdx rotr : Nat)
    (hmIdx : mIdx = 4 ∨ mIdx = 5) (hrotr1 : 1 ≤ rotr) (hrotr2 : rotr ≤ 31)
    (h0 : regs regX0 = BitVec.zeroExtend 64 a)
    (h1 : regs regX1 = BitVec.zeroExtend 64 b)
    (h2 : regs regX2 = BitVec.zeroExtend 64 c)
    (h3 : regs regX3 = BitVec.zeroExtend 64 d)
    (hm : regs ⟨mIdx, by omega⟩ = BitVec.zeroExtend 64 m)
    (hcs : ∀ s ∈ a64CalleeSavedRegs, regs s = init.regs s)
    (hd0 : fetchDecodeA64 a64_blake3_g_bytes pc0.toNat = some (.addReg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩))
    (hd1 : fetchDecodeA64 a64_blake3_g_bytes (pc0 + 4#64).toNat = some (.addReg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨mIdx, by omega⟩))
    (hd2 : fetchDecodeA64 a64_blake3_g_bytes (pc0 + 8#64).toNat = some (.andImm ⟨0, by decide⟩ ⟨0, by decide⟩ 0xffffffff#64))
    (hd3 : fetchDecodeA64 a64_blake3_g_bytes (pc0 + 12#64).toNat = some (.eorReg ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩))
    (hd4 : fetchDecodeA64 a64_blake3_g_bytes (pc0 + 16#64).toNat = some (.lsrImm ⟨6, by decide⟩ ⟨3, by decide⟩ rotr))
    (hd5 : fetchDecodeA64 a64_blake3_g_bytes (pc0 + 20#64).toNat = some (.lslImm ⟨7, by decide⟩ ⟨3, by decide⟩ (32 - rotr)))
    (hd6 : fetchDecodeA64 a64_blake3_g_bytes (pc0 + 24#64).toNat = some (.orrReg ⟨3, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩))
    (hd7 : fetchDecodeA64 a64_blake3_g_bytes (pc0 + 28#64).toNat = some (.andImm ⟨3, by decide⟩ ⟨3, by decide⟩ 0xffffffff#64)) :
    let a' := a + b + m
    let d' := BitVec.rotateRight (d ^^^ a') rotr
    ∃ regs' : A64RegFile,
      (∀ k stF tr,
        execA64AuthCtLogged auth a64_blake3_g_bytes k
          { regs := regs', sp := init.sp, pc := pc0 + 32#64, flags := A64Flags.zero,
            mem := init.mem, retAddr := init.retAddr, steps := steps0 + 8, halted := false } = some (stF, tr) →
        execA64AuthCtLogged auth a64_blake3_g_bytes (k + 8)
          { regs := regs, sp := init.sp, pc := pc0, flags := A64Flags.zero,
            mem := init.mem, retAddr := init.retAddr, steps := steps0, halted := false } =
          some (stF, [.fetchPc pc0, .fetchPc (pc0 + 4#64), .fetchPc (pc0 + 8#64),
                      .fetchPc (pc0 + 12#64), .fetchPc (pc0 + 16#64), .fetchPc (pc0 + 20#64),
                      .fetchPc (pc0 + 24#64), .fetchPc (pc0 + 28#64)] ++ tr)) ∧
      regs' regX0 = BitVec.zeroExtend 64 a' ∧
      regs' regX1 = BitVec.zeroExtend 64 b ∧
      regs' regX2 = BitVec.zeroExtend 64 c ∧
      regs' regX3 = BitVec.zeroExtend 64 d' ∧
      regs' regX5 = regs regX5 ∧
      (∀ s ∈ a64CalleeSavedRegs, regs' s = init.regs s) := by
  dsimp only
  let v0 := regs regX0 + regs regX1
  let r1 := writeRegZ regs ⟨0, by decide⟩ v0
  let v1 := v0 + readRegZ r1 ⟨mIdx, by omega⟩
  let r2 := writeRegZ r1 ⟨0, by decide⟩ v1
  let v2 := v1 &&& 0xffffffff#64
  let r3 := writeRegZ r2 ⟨0, by decide⟩ v2
  let v3 := regs regX3 ^^^ v2
  let r4 := writeRegZ r3 ⟨3, by decide⟩ v3
  let v4 := v3 >>> (rotr % 64)
  let r5 := writeRegZ r4 ⟨6, by decide⟩ v4
  let v5 := v3 <<< ((32 - rotr) % 64)
  let r6 := writeRegZ r5 ⟨7, by decide⟩ v5
  let v6 := v4 ||| v5
  let r7 := writeRegZ r6 ⟨3, by decide⟩ v6
  let v7 := v6 &&& 0xffffffff#64
  let r8 := writeRegZ r7 ⟨3, by decide⟩ v7
  have hmNe0 : mIdx ≠ 0 := by omega
  have hr1m : readRegZ r1 ⟨mIdx, by omega⟩ = BitVec.zeroExtend 64 m := by
    simp only [readRegZ, show mIdx < 31 by omega, ↓reduceDIte, r1]
    rw [wZ_ne (by decide) v0 ⟨mIdx, by omega⟩ hmNe0, hm]
  have hv2 : v2 = BitVec.zeroExtend 64 (a + b + m) := by
    dsimp only [v2, v1, v0]
    rw [h0, h1, hr1m]
    exact w50_add3_mask32 a b m
  have hv3 : v3 = BitVec.zeroExtend 64 (d ^^^ (a + b + m)) := by
    dsimp only [v3]; rw [h3, hv2]; exact w50_xor_zext32 d (a + b + m)
  have hv7 : v7 = BitVec.zeroExtend 64 (BitVec.rotateRight (d ^^^ (a + b + m)) rotr) := by
    dsimp only [v7, v6, v4, v5]
    rw [hv3, Nat.mod_eq_of_lt (by omega : rotr < 64), Nat.mod_eq_of_lt (by omega : 32 - rotr < 64)]
    exact w50_rotr32 (d ^^^ (a + b + m)) rotr hrotr1 hrotr2
  have hpc4  : pc0 + 4#64 + 4#64 = pc0 + 8#64 := by bv_omega
  have hpc8  : pc0 + 8#64 + 4#64 = pc0 + 12#64 := by bv_omega
  have hpc12 : pc0 + 12#64 + 4#64 = pc0 + 16#64 := by bv_omega
  have hpc16 : pc0 + 16#64 + 4#64 = pc0 + 20#64 := by bv_omega
  have hpc20 : pc0 + 20#64 + 4#64 = pc0 + 24#64 := by bv_omega
  have hpc24 : pc0 + 24#64 + 4#64 = pc0 + 28#64 := by bv_omega
  have hpc28 : pc0 + 28#64 + 4#64 = pc0 + 32#64 := by bv_omega
  refine ⟨r8, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k stF tr hcont
    dsimp only [List.cons_append, List.nil_append]
    have h1_0 : r1 regX0 = v0 := wZ_eq (by decide) _
    have h2_0 : r2 regX0 = v1 := wZ_eq (by decide) _
    have h3_3 : r3 regX3 = regs regX3 := by simp [r3, r2, r1, writeRegZ, regX3]
    have h3_0 : r3 regX0 = v2 := wZ_eq (by decide) _
    have h4_3 : r4 regX3 = v3 := wZ_eq (by decide) _
    have h5_3 : r5 regX3 = v3 := by simp [r5, r4, writeRegZ, regX3]
    have h6_6 : r6 regX6 = v4 := by simp [r6, r5, writeRegZ, regX6]
    have h6_7 : r6 regX7 = v5 := wZ_eq (by decide) _
    have h7_3 : r7 regX3 = v6 := wZ_eq (by decide) _
    refine execCt_noMem_step (st' := { regs := r1, sp := init.sp, pc := pc0 + 4#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 1, halted := false })
      rfl hd0 rfl (by simp only [stepInstrA64, rZ0, rZ1]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r2, sp := init.sp, pc := pc0 + 8#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 2, halted := false })
      rfl hd1 rfl (by simp only [stepInstrA64, rZ0, h1_0, hpc4]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r3, sp := init.sp, pc := pc0 + 12#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 3, halted := false })
      rfl hd2 rfl (by simp only [stepInstrA64, rZ0, h2_0, wSp_lt (by decide : 0 < 31), hpc8]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r4, sp := init.sp, pc := pc0 + 16#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 4, halted := false })
      rfl hd3 rfl (by simp only [stepInstrA64, rZ3, rZ0, h3_3, h3_0, hpc12]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r5, sp := init.sp, pc := pc0 + 20#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 5, halted := false })
      rfl hd4 rfl (by simp only [stepInstrA64, rZ3, h4_3, hpc16]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r6, sp := init.sp, pc := pc0 + 24#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 6, halted := false })
      rfl hd5 rfl (by simp only [stepInstrA64, rZ3, h5_3, hpc20]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r7, sp := init.sp, pc := pc0 + 28#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 7, halted := false })
      rfl hd6 rfl (by simp only [stepInstrA64, rZ6, rZ7, h6_6, h6_7, hpc24]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r8, sp := init.sp, pc := pc0 + 32#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 8, halted := false })
      rfl hd7 rfl (by simp only [stepInstrA64, rZ3, h7_3, wSp_lt (by decide : 3 < 31), hpc28]; rfl) hcont
  · simp [r8, r7, r6, r5, r4, r3, writeRegZ, regX0, hv2]
  · rw [← h1]; simp [r8, r7, r6, r5, r4, r3, r2, r1, writeRegZ, regX1]
  · rw [← h2]; simp [r8, r7, r6, r5, r4, r3, r2, r1, writeRegZ, regX2]
  · simp [r8, writeRegZ, regX3, hv7]
  · simp [r8, r7, r6, r5, r4, r3, r2, r1, writeRegZ, regX5]
  · exact w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ
      (w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ hcs 0 (by decide) _)
      0 (by decide) _) 0 (by decide) _) 3 (by decide) _)
      6 (by decide) _) 7 (by decide) _) 3 (by decide) _) 3 (by decide) _

/-- Generic 7-instruction BLAKE3 `G` `(c,b)` micro-step. -/
private theorem b3_cb_step (auth : MemAuth) (init : A64AbiInit)
    (regs : A64RegFile) (pc0 : BitVec 64) (steps0 : Nat)
    (a b c d : BitVec 32) (rotr : Nat) (hrotr1 : 1 ≤ rotr) (hrotr2 : rotr ≤ 31)
    (h0 : regs regX0 = BitVec.zeroExtend 64 a)
    (h1 : regs regX1 = BitVec.zeroExtend 64 b)
    (h2 : regs regX2 = BitVec.zeroExtend 64 c)
    (h3 : regs regX3 = BitVec.zeroExtend 64 d)
    (hcs : ∀ s ∈ a64CalleeSavedRegs, regs s = init.regs s)
    (hd0 : fetchDecodeA64 a64_blake3_g_bytes pc0.toNat = some (.addReg ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩))
    (hd1 : fetchDecodeA64 a64_blake3_g_bytes (pc0 + 4#64).toNat = some (.andImm ⟨2, by decide⟩ ⟨2, by decide⟩ 0xffffffff#64))
    (hd2 : fetchDecodeA64 a64_blake3_g_bytes (pc0 + 8#64).toNat = some (.eorReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩))
    (hd3 : fetchDecodeA64 a64_blake3_g_bytes (pc0 + 12#64).toNat = some (.lsrImm ⟨6, by decide⟩ ⟨1, by decide⟩ rotr))
    (hd4 : fetchDecodeA64 a64_blake3_g_bytes (pc0 + 16#64).toNat = some (.lslImm ⟨7, by decide⟩ ⟨1, by decide⟩ (32 - rotr)))
    (hd5 : fetchDecodeA64 a64_blake3_g_bytes (pc0 + 20#64).toNat = some (.orrReg ⟨1, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩))
    (hd6 : fetchDecodeA64 a64_blake3_g_bytes (pc0 + 24#64).toNat = some (.andImm ⟨1, by decide⟩ ⟨1, by decide⟩ 0xffffffff#64)) :
    let c' := c + d
    let b' := BitVec.rotateRight (b ^^^ c') rotr
    ∃ regs' : A64RegFile,
      (∀ k stF tr,
        execA64AuthCtLogged auth a64_blake3_g_bytes k
          { regs := regs', sp := init.sp, pc := pc0 + 28#64, flags := A64Flags.zero,
            mem := init.mem, retAddr := init.retAddr, steps := steps0 + 7, halted := false } = some (stF, tr) →
        execA64AuthCtLogged auth a64_blake3_g_bytes (k + 7)
          { regs := regs, sp := init.sp, pc := pc0, flags := A64Flags.zero,
            mem := init.mem, retAddr := init.retAddr, steps := steps0, halted := false } =
          some (stF, [.fetchPc pc0, .fetchPc (pc0 + 4#64), .fetchPc (pc0 + 8#64),
                      .fetchPc (pc0 + 12#64), .fetchPc (pc0 + 16#64), .fetchPc (pc0 + 20#64),
                      .fetchPc (pc0 + 24#64)] ++ tr)) ∧
      regs' regX0 = BitVec.zeroExtend 64 a ∧
      regs' regX1 = BitVec.zeroExtend 64 b' ∧
      regs' regX2 = BitVec.zeroExtend 64 c' ∧
      regs' regX3 = BitVec.zeroExtend 64 d ∧
      regs' regX5 = regs regX5 ∧
      (∀ s ∈ a64CalleeSavedRegs, regs' s = init.regs s) := by
  dsimp only
  let v0 := regs regX2 + regs regX3
  let r1 := writeRegZ regs ⟨2, by decide⟩ v0
  let v1 := v0 &&& 0xffffffff#64
  let r2 := writeRegZ r1 ⟨2, by decide⟩ v1
  let v2 := regs regX1 ^^^ v1
  let r3 := writeRegZ r2 ⟨1, by decide⟩ v2
  let v3 := v2 >>> (rotr % 64)
  let r4 := writeRegZ r3 ⟨6, by decide⟩ v3
  let v4 := v2 <<< ((32 - rotr) % 64)
  let r5 := writeRegZ r4 ⟨7, by decide⟩ v4
  let v5 := v3 ||| v4
  let r6 := writeRegZ r5 ⟨1, by decide⟩ v5
  let v6 := v5 &&& 0xffffffff#64
  let r7 := writeRegZ r6 ⟨1, by decide⟩ v6
  have hv1 : v1 = BitVec.zeroExtend 64 (c + d) := by
    dsimp only [v1, v0]; rw [h2, h3]; exact w50_add2_mask32 c d
  have hv2 : v2 = BitVec.zeroExtend 64 (b ^^^ (c + d)) := by
    dsimp only [v2]; rw [h1, hv1]; exact w50_xor_zext32 b (c + d)
  have hv6 : v6 = BitVec.zeroExtend 64 (BitVec.rotateRight (b ^^^ (c + d)) rotr) := by
    dsimp only [v6, v5, v3, v4]
    rw [hv2, Nat.mod_eq_of_lt (by omega : rotr < 64), Nat.mod_eq_of_lt (by omega : 32 - rotr < 64)]
    exact w50_rotr32 (b ^^^ (c + d)) rotr hrotr1 hrotr2
  have hpc4  : pc0 + 4#64 + 4#64 = pc0 + 8#64 := by bv_omega
  have hpc8  : pc0 + 8#64 + 4#64 = pc0 + 12#64 := by bv_omega
  have hpc12 : pc0 + 12#64 + 4#64 = pc0 + 16#64 := by bv_omega
  have hpc16 : pc0 + 16#64 + 4#64 = pc0 + 20#64 := by bv_omega
  have hpc20 : pc0 + 20#64 + 4#64 = pc0 + 24#64 := by bv_omega
  have hpc24 : pc0 + 24#64 + 4#64 = pc0 + 28#64 := by bv_omega
  refine ⟨r7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k stF tr hcont
    dsimp only [List.cons_append, List.nil_append]
    have h1_2 : r1 regX2 = v0 := wZ_eq (by decide) _
    have h2_1 : r2 regX1 = regs regX1 := by simp [r2, r1, writeRegZ, regX1]
    have h2_2 : r2 regX2 = v1 := wZ_eq (by decide) _
    have h3_1 : r3 regX1 = v2 := wZ_eq (by decide) _
    have h4_1 : r4 regX1 = v2 := by simp [r4, r3, writeRegZ, regX1]
    have h5_6 : r5 regX6 = v3 := by simp [r5, r4, writeRegZ, regX6]
    have h5_7 : r5 regX7 = v4 := wZ_eq (by decide) _
    have h6_1 : r6 regX1 = v5 := wZ_eq (by decide) _
    refine execCt_noMem_step (st' := { regs := r1, sp := init.sp, pc := pc0 + 4#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 1, halted := false })
      rfl hd0 rfl (by simp only [stepInstrA64, rZ2, rZ3]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r2, sp := init.sp, pc := pc0 + 8#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 2, halted := false })
      rfl hd1 rfl (by simp only [stepInstrA64, rZ2, h1_2, wSp_lt (by decide : 2 < 31), hpc4]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r3, sp := init.sp, pc := pc0 + 12#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 3, halted := false })
      rfl hd2 rfl (by simp only [stepInstrA64, rZ1, rZ2, h2_1, h2_2, hpc8]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r4, sp := init.sp, pc := pc0 + 16#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 4, halted := false })
      rfl hd3 rfl (by simp only [stepInstrA64, rZ1, h3_1, hpc12]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r5, sp := init.sp, pc := pc0 + 20#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 5, halted := false })
      rfl hd4 rfl (by simp only [stepInstrA64, rZ1, h4_1, hpc16]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r6, sp := init.sp, pc := pc0 + 24#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 6, halted := false })
      rfl hd5 rfl (by simp only [stepInstrA64, rZ6, rZ7, h5_6, h5_7, hpc20]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r7, sp := init.sp, pc := pc0 + 28#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 7, halted := false })
      rfl hd6 rfl (by simp only [stepInstrA64, rZ1, h6_1, wSp_lt (by decide : 1 < 31), hpc24]; rfl) hcont
  · rw [← h0]; simp [r7, r6, r5, r4, r3, r2, r1, writeRegZ, regX0]
  · simp [r7, writeRegZ, regX1, hv6]
  · simp [r7, r6, r5, r4, r3, r2, writeRegZ, regX2, hv1]
  · rw [← h3]; simp [r7, r6, r5, r4, r3, r2, r1, writeRegZ, regX3]
  · simp [r7, r6, r5, r4, r3, r2, r1, writeRegZ, regX5]
  · exact w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ
      (w50_cs_writeZ (w50_cs_writeZ hcs 2 (by decide) _)
      2 (by decide) _) 1 (by decide) _) 6 (by decide) _)
      7 (by decide) _) 1 (by decide) _) 1 (by decide) _

/-- **Kernel 6 (`a64_blake3_g`) Guard-Page-Safe & Constant-Time Refinement**. -/
theorem a64_blake3_g_sound_auth_ct (auth : MemAuth) (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 37 ≤ fuel) :
    let a0 := BitVec.truncate 32 (init.regs regX0)
    let b0 := BitVec.truncate 32 (init.regs regX1)
    let c0 := BitVec.truncate 32 (init.regs regX2)
    let d0 := BitVec.truncate 32 (init.regs regX3)
    let mx := BitVec.truncate 32 (init.regs regX4)
    let my := BitVec.truncate 32 (init.regs regX5)
    let (a', b', c', d') := blake3GSpec a0 b0 c0 d0 mx my
    ∃ post tr,
      execA64AbiAuthCtLogged auth a64_blake3_g_bytes fuel init = some (post, tr) ∧
      execA64AbiAuth auth a64_blake3_g_bytes fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = BitVec.zeroExtend 64 a' ∧
      post.regs regX1 = BitVec.zeroExtend 64 b' ∧
      post.regs regX2 = BitVec.zeroExtend 64 c' ∧
      post.regs regX3 = BitVec.zeroExtend 64 d' ∧
      post.steps = 37 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post ∧
      tr = a64LinearTrace 37 := by
  dsimp only [blake3GSpec]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfuel
  rw [Nat.add_comm]
  obtain ⟨r6, hrun0, hx0, hx1, hx2, hx3, hx4, hx5, hcs0⟩ := b3_phase0 auth init
  obtain ⟨r14, hrun1, h1x0, h1x1, h1x2, h1x3, h1x5, hcs1⟩ :=
    b3_ad_step auth init r6 24#64 6 _ _ _ _ _ 4 16 (Or.inl rfl) (by decide) (by decide)
      hx0 hx1 hx2 hx3 hx4 hcs0
      b3_dec_24 b3_dec_28 b3_dec_32 b3_dec_36 b3_dec_40 b3_dec_44 b3_dec_48 b3_dec_52
  obtain ⟨r21, hrun2, h2x0, h2x1, h2x2, h2x3, h2x5, hcs2⟩ :=
    b3_cb_step auth init r14 56#64 14 _ _ _ _ 12 (by decide) (by decide)
      h1x0 h1x1 h1x2 h1x3 hcs1
      b3_dec_56 b3_dec_60 b3_dec_64 b3_dec_68 b3_dec_72 b3_dec_76 b3_dec_80
  have h2x5' : r21 regX5 = BitVec.zeroExtend 64 (BitVec.truncate 32 (init.regs regX5)) :=
    h2x5.trans (h1x5.trans hx5)
  obtain ⟨r29, hrun3, h3x0, h3x1, h3x2, h3x3, _, hcs3⟩ :=
    b3_ad_step auth init r21 84#64 21 _ _ _ _ _ 5 8 (Or.inr rfl) (by decide) (by decide)
      h2x0 h2x1 h2x2 h2x3 h2x5' hcs2
      b3_dec_84 b3_dec_88 b3_dec_92 b3_dec_96 b3_dec_100 b3_dec_104 b3_dec_108 b3_dec_112
  obtain ⟨r36, hrun4, h4x0, h4x1, h4x2, h4x3, _, hcs4⟩ :=
    b3_cb_step auth init r29 116#64 29 _ _ _ _ 7 (by decide) (by decide)
      h3x0 h3x1 h3x2 h3x3 hcs3
      b3_dec_116 b3_dec_120 b3_dec_124 b3_dec_128 b3_dec_132 b3_dec_136 b3_dec_140
  let stF : A64State :=
    { regs := r36, sp := init.sp, pc := init.retAddr, flags := A64Flags.zero,
      mem := init.mem, retAddr := init.retAddr, steps := 37, halted := true }
  have hlr : r36 regLr = init.retAddr :=
    (hcs4 regLr (by simp [a64CalleeSavedRegs, regLr])).trans hpre
  have hRetExec : execA64AuthCtLogged auth a64_blake3_g_bytes (k + 1)
      { regs := r36, sp := init.sp, pc := 144#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 36, halted := false } =
      some (stF, [.fetchPc 144#64]) := by
    apply execCt_noMem_step rfl b3_dec_144 rfl (by simp only [stepInstrA64, rZ30, hlr, decide_true]; rfl)
    exact execCt_halted rfl
  have hAll := hrun0 (k + 31) stF _ (hrun1 (k + 23) stF _ (hrun2 (k + 16) stF _
    (hrun3 (k + 8) stF _ (hrun4 (k + 1) stF _ hRetExec))))
  have hFst : execA64AbiAuth auth a64_blake3_g_bytes (k + 37) init = some stF := by
    rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
  refine ⟨stF, _, hAll, hFst, rfl, h4x0, h4x1, h4x2, h4x3, rfl, rfl, ⟨hcs4, rfl⟩, rfl⟩

/-- **Strict Constant-Time Trace Independence for `a64_blake3_g`**. -/
theorem a64_blake3_g_ct_independent (auth1 auth2 : MemAuth) (init1 init2 : A64AbiInit)
    (fuel1 fuel2 : Nat)
    (hpre1 : a64AbiPrecond init1) (hpre2 : a64AbiPrecond init2)
    (hf1 : 37 ≤ fuel1) (hf2 : 37 ≤ fuel2) :
    (execA64AbiAuthCtLogged auth1 a64_blake3_g_bytes fuel1 init1).map Prod.snd =
    (execA64AbiAuthCtLogged auth2 a64_blake3_g_bytes fuel2 init2).map Prod.snd := by
  obtain ⟨_, tr1, he1, _, _, _, _, _, _, _, _, ht1⟩ := a64_blake3_g_sound_auth_ct auth1 init1 fuel1 hpre1 hf1
  obtain ⟨_, tr2, he2, _, _, _, _, _, _, _, _, ht2⟩ := a64_blake3_g_sound_auth_ct auth2 init2 fuel2 hpre2 hf2
  rw [he1, he2]; simp [ht1, ht2]

/-- BLAKE3 §2.1 `G` KAT (`rfl`). -/
theorem a64_blake3_g_kat :
    blake3GSpec 0x6a09e667#32 0xbb67ae85#32 0x3c6ef372#32 0xa54ff53a#32 0x00010203#32 0x04050607#32 =
      (0xfc194f33#32, 0x86f88be4#32, 0xaee4407e#32, 0x0e9fcccf#32) := rfl

/-! ## 4. Kernel 7: `a64_poly1305_step` (22 words = 88 B, Branch-Free CT) -/

/-- Portable RFC 8439 §2.5 radix-`2^26` 5-limb accumulate + carry-fold spec (`2^130 ≡ 5`). -/
def poly1305StepLimbsSpec (h0 h1 h2 h3 h4 m0 : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let mask : BitVec 64 := 0x03ffffff#64
  let t0 := h0 + m0
  let c0 := t0 >>> 26
  let a0 := t0 &&& mask
  let t1 := h1 + c0
  let c1 := t1 >>> 26
  let a1 := t1 &&& mask
  let t2 := h2 + c1
  let c2 := t2 >>> 26
  let a2 := t2 &&& mask
  let t3 := h3 + c2
  let c3 := t3 >>> 26
  let a3 := t3 &&& mask
  let t4 := h4 + c3
  let c4 := t4 >>> 26
  let a4 := t4 &&& mask
  let f  := c4 + (c4 <<< 2)
  let u0 := a0 + f
  let cf := u0 >>> 26
  let b0 := u0 &&& mask
  let b1 := a1 + cf
  (b0, b1, a2, a3, a4)

/-- Integer value of a 5-limb radix-`2^26` Poly1305 accumulator. -/
def evalPolyLimbs26 (l0 l1 l2 l3 l4 : BitVec 64) : Nat :=
  l0.toNat + l1.toNat * 2 ^ 26 + l2.toNat * 2 ^ 52 + l3.toNat * 2 ^ 78 + l4.toNat * 2 ^ 104

/-- Poly1305 prime `2^130 - 5`. -/
def a64PolyPrime : Nat := 2 ^ 130 - 5

private theorem limb26_split (x : BitVec 64) :
    (x &&& 0x03ffffff#64).toNat + (x >>> 26).toNat * 2 ^ 26 = x.toNat := by
  have hmask : (0x03ffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 26 - 1) := rfl
  have hand : (x &&& 0x03ffffff#64).toNat = x.toNat % 2 ^ 26 := by
    rw [BitVec.toNat_and, hmask, BitVec.toNat_ofNat]
    have hlt : 2 ^ 26 - 1 < 2 ^ 64 := by decide
    rw [Nat.mod_eq_of_lt hlt, Nat.and_two_pow_sub_one_eq_mod]
  have hshr : (x >>> 26).toNat = x.toNat / 2 ^ 26 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hand, hshr]
  have := Nat.mod_add_div x.toNat (2 ^ 26)
  omega

/-- **Algebraic Congruence Theorem (`poly1305StepLimbsSpec_mod_prime`)**:
    When input limbs are `< 2^60` (no 64-bit wrap), `poly1305StepLimbsSpec` preserves exact
    value modulo `2^130 - 5` (`eval' ≡ eval + m0 [MOD P]`). -/
theorem poly1305StepLimbsSpec_mod_prime (h0 h1 h2 h3 h4 m0 : BitVec 64)
    (hh0 : h0.toNat < 2 ^ 60) (hh1 : h1.toNat < 2 ^ 60) (hh2 : h2.toNat < 2 ^ 60)
    (hh3 : h3.toNat < 2 ^ 60) (hh4 : h4.toNat < 2 ^ 60) (hm0 : m0.toNat < 2 ^ 60) :
    let (b0, b1, a2, a3, a4) := poly1305StepLimbsSpec h0 h1 h2 h3 h4 m0
    evalPolyLimbs26 b0 b1 a2 a3 a4 % a64PolyPrime =
      (evalPolyLimbs26 h0 h1 h2 h3 h4 + m0.toNat) % a64PolyPrime := by
  dsimp only [poly1305StepLimbsSpec, evalPolyLimbs26]
  have add_toNat : ∀ (x y : BitVec 64), x.toNat + y.toNat < 2 ^ 64 →
      (x + y).toNat = x.toNat + y.toNat := fun x y hxy => by rw [BitVec.toNat_add, Nat.mod_eq_of_lt hxy]
  have shr_toNat : ∀ (x : BitVec 64), (x >>> 26).toNat = x.toNat / 2 ^ 26 := fun x => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have and_lt : ∀ (x : BitVec 64), (x &&& 0x03ffffff#64).toNat < 2 ^ 26 := fun x => by
    have h := limb26_split x; have hs := shr_toNat x; omega
  generalize ht0_def : h0 + m0 = t0
  have ht0 : t0.toNat = h0.toNat + m0.toNat := by rw [← ht0_def]; exact add_toNat h0 m0 (by omega)
  have hs0 := limb26_split t0
  generalize hc0_def : t0 >>> 26 = c0
  generalize ha0_def : t0 &&& 0x03ffffff#64 = a0
  rw [hc0_def, ha0_def] at hs0
  have hc0_lt : c0.toNat < 2 ^ 35 := by rw [← hc0_def, shr_toNat, ht0]; omega
  have ha0_lt : a0.toNat < 2 ^ 26 := by rw [← ha0_def]; exact and_lt t0
  generalize ht1_def : h1 + c0 = t1
  have ht1 : t1.toNat = h1.toNat + c0.toNat := by rw [← ht1_def]; exact add_toNat h1 c0 (by omega)
  have hs1 := limb26_split t1
  generalize hc1_def : t1 >>> 26 = c1
  generalize ha1_def : t1 &&& 0x03ffffff#64 = a1
  rw [hc1_def, ha1_def] at hs1
  have hc1_lt : c1.toNat < 2 ^ 35 := by rw [← hc1_def, shr_toNat, ht1]; omega
  have ha1_lt : a1.toNat < 2 ^ 26 := by rw [← ha1_def]; exact and_lt t1
  generalize ht2_def : h2 + c1 = t2
  have ht2 : t2.toNat = h2.toNat + c1.toNat := by rw [← ht2_def]; exact add_toNat h2 c1 (by omega)
  have hs2 := limb26_split t2
  generalize hc2_def : t2 >>> 26 = c2
  generalize ha2_def : t2 &&& 0x03ffffff#64 = a2
  rw [hc2_def, ha2_def] at hs2
  have hc2_lt : c2.toNat < 2 ^ 35 := by rw [← hc2_def, shr_toNat, ht2]; omega
  generalize ht3_def : h3 + c2 = t3
  have ht3 : t3.toNat = h3.toNat + c2.toNat := by rw [← ht3_def]; exact add_toNat h3 c2 (by omega)
  have hs3 := limb26_split t3
  generalize hc3_def : t3 >>> 26 = c3
  generalize ha3_def : t3 &&& 0x03ffffff#64 = a3
  rw [hc3_def, ha3_def] at hs3
  have hc3_lt : c3.toNat < 2 ^ 35 := by rw [← hc3_def, shr_toNat, ht3]; omega
  generalize ht4_def : h4 + c3 = t4
  have ht4 : t4.toNat = h4.toNat + c3.toNat := by rw [← ht4_def]; exact add_toNat h4 c3 (by omega)
  have hs4 := limb26_split t4
  generalize hc4_def : t4 >>> 26 = c4
  generalize ha4_def : t4 &&& 0x03ffffff#64 = a4
  rw [hc4_def, ha4_def] at hs4
  have hc4_lt : c4.toNat < 2 ^ 35 := by rw [← hc4_def, shr_toNat, ht4]; omega
  have hshl2 : (c4 <<< 2).toNat = c4.toNat * 4 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  generalize hf_def : c4 + (c4 <<< 2) = f
  have hf : f.toNat = 5 * c4.toNat := by
    rw [← hf_def, add_toNat c4 (c4 <<< 2) (by rw [hshl2]; omega), hshl2]; omega
  generalize hu0_def : a0 + f = u0
  have hu0 : u0.toNat = a0.toNat + 5 * c4.toNat := by
    rw [← hu0_def, add_toNat a0 f (by omega), hf]
  have hsu := limb26_split u0
  generalize hcf_def : u0 >>> 26 = cf
  generalize hb0_def : u0 &&& 0x03ffffff#64 = b0
  rw [hcf_def, hb0_def] at hsu
  have hcf_lt : cf.toNat < 2 ^ 35 := by rw [← hcf_def, shr_toNat, hu0]; omega
  generalize hb1_def : a1 + cf = b1
  have hb1 : b1.toNat = a1.toNat + cf.toNat := by rw [← hb1_def]; exact add_toNat a1 cf (by omega)
  have hEq :
      h0.toNat + h1.toNat * 2 ^ 26 + h2.toNat * 2 ^ 52 + h3.toNat * 2 ^ 78 + h4.toNat * 2 ^ 104 + m0.toNat =
      b0.toNat + b1.toNat * 2 ^ 26 + a2.toNat * 2 ^ 52 + a3.toNat * 2 ^ 78 + a4.toNat * 2 ^ 104 +
        a64PolyPrime * c4.toNat := by
    unfold a64PolyPrime; omega
  rw [hEq, Nat.add_mul_mod_self_left]

/-- Exact 22 ARM64 machine words emitted by `emit_a64_poly1305_step` (verified with `llvm-mc 21.1.8`). -/
def a64_poly1305_step_words : List UInt32 :=
  [ 0x8b050000, 0xd35afc06, 0x92406400,
    0x8b060021, 0xd35afc26, 0x92406421,
    0x8b060042, 0xd35afc46, 0x92406442,
    0x8b060063, 0xd35afc66, 0x92406463,
    0x8b060084, 0xd35afc86, 0x92406484,
    0xd37ef4c7, 0x8b0700c6, 0x8b060000,
    0xd35afc06, 0x92406400, 0x8b060021,
    0xd65f03c0 ]

def a64_poly1305_step_bytes : List UInt8 := wordsToLeBytes a64_poly1305_step_words

theorem a64_poly1305_step_validates :
    validateA64Words a64_poly1305_step_words = true ∧ checkBytesNoMemB a64_poly1305_step_bytes = true :=
  ⟨rfl, rfl⟩

private theorem p1305_dec_0  : fetchDecodeA64 a64_poly1305_step_bytes 0  = some (.addReg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨5, by decide⟩) := rfl
private theorem p1305_dec_4  : fetchDecodeA64 a64_poly1305_step_bytes 4  = some (.lsrImm ⟨6, by decide⟩ ⟨0, by decide⟩ 26) := rfl
private theorem p1305_dec_8  : fetchDecodeA64 a64_poly1305_step_bytes 8  = some (.andImm ⟨0, by decide⟩ ⟨0, by decide⟩ 0x03ffffff#64) := rfl
private theorem p1305_dec_12 : fetchDecodeA64 a64_poly1305_step_bytes 12 = some (.addReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩) := rfl
private theorem p1305_dec_16 : fetchDecodeA64 a64_poly1305_step_bytes 16 = some (.lsrImm ⟨6, by decide⟩ ⟨1, by decide⟩ 26) := rfl
private theorem p1305_dec_20 : fetchDecodeA64 a64_poly1305_step_bytes 20 = some (.andImm ⟨1, by decide⟩ ⟨1, by decide⟩ 0x03ffffff#64) := rfl
private theorem p1305_dec_24 : fetchDecodeA64 a64_poly1305_step_bytes 24 = some (.addReg ⟨2, by decide⟩ ⟨2, by decide⟩ ⟨6, by decide⟩) := rfl
private theorem p1305_dec_28 : fetchDecodeA64 a64_poly1305_step_bytes 28 = some (.lsrImm ⟨6, by decide⟩ ⟨2, by decide⟩ 26) := rfl
private theorem p1305_dec_32 : fetchDecodeA64 a64_poly1305_step_bytes 32 = some (.andImm ⟨2, by decide⟩ ⟨2, by decide⟩ 0x03ffffff#64) := rfl
private theorem p1305_dec_36 : fetchDecodeA64 a64_poly1305_step_bytes 36 = some (.addReg ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩) := rfl
private theorem p1305_dec_40 : fetchDecodeA64 a64_poly1305_step_bytes 40 = some (.lsrImm ⟨6, by decide⟩ ⟨3, by decide⟩ 26) := rfl
private theorem p1305_dec_44 : fetchDecodeA64 a64_poly1305_step_bytes 44 = some (.andImm ⟨3, by decide⟩ ⟨3, by decide⟩ 0x03ffffff#64) := rfl
private theorem p1305_dec_48 : fetchDecodeA64 a64_poly1305_step_bytes 48 = some (.addReg ⟨4, by decide⟩ ⟨4, by decide⟩ ⟨6, by decide⟩) := rfl
private theorem p1305_dec_52 : fetchDecodeA64 a64_poly1305_step_bytes 52 = some (.lsrImm ⟨6, by decide⟩ ⟨4, by decide⟩ 26) := rfl
private theorem p1305_dec_56 : fetchDecodeA64 a64_poly1305_step_bytes 56 = some (.andImm ⟨4, by decide⟩ ⟨4, by decide⟩ 0x03ffffff#64) := rfl
private theorem p1305_dec_60 : fetchDecodeA64 a64_poly1305_step_bytes 60 = some (.lslImm ⟨7, by decide⟩ ⟨6, by decide⟩ 2) := rfl
private theorem p1305_dec_64 : fetchDecodeA64 a64_poly1305_step_bytes 64 = some (.addReg ⟨6, by decide⟩ ⟨6, by decide⟩ ⟨7, by decide⟩) := rfl
private theorem p1305_dec_68 : fetchDecodeA64 a64_poly1305_step_bytes 68 = some (.addReg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨6, by decide⟩) := rfl
private theorem p1305_dec_72 : fetchDecodeA64 a64_poly1305_step_bytes 72 = some (.lsrImm ⟨6, by decide⟩ ⟨0, by decide⟩ 26) := rfl
private theorem p1305_dec_76 : fetchDecodeA64 a64_poly1305_step_bytes 76 = some (.andImm ⟨0, by decide⟩ ⟨0, by decide⟩ 0x03ffffff#64) := rfl
private theorem p1305_dec_80 : fetchDecodeA64 a64_poly1305_step_bytes 80 = some (.addReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩) := rfl
private theorem p1305_dec_84 : fetchDecodeA64 a64_poly1305_step_bytes 84 = some (.ret ⟨30, by decide⟩) := rfl

private theorem p1305_carry3 (auth : MemAuth) (init : A64AbiInit)
    (regs : A64RegFile) (pc0 : BitVec 64) (steps0 : Nat) (dst src : Nat)
    (hdst : dst < 5) (hsrc : src = 5 ∨ src = 6)
    (hcs : ∀ s ∈ a64CalleeSavedRegs, regs s = init.regs s)
    (hd0 : fetchDecodeA64 a64_poly1305_step_bytes pc0.toNat =
      some (.addReg ⟨dst, by omega⟩ ⟨dst, by omega⟩ ⟨src, by omega⟩))
    (hd1 : fetchDecodeA64 a64_poly1305_step_bytes (pc0 + 4#64).toNat =
      some (.lsrImm ⟨6, by decide⟩ ⟨dst, by omega⟩ 26))
    (hd2 : fetchDecodeA64 a64_poly1305_step_bytes (pc0 + 8#64).toNat =
      some (.andImm ⟨dst, by omega⟩ ⟨dst, by omega⟩ 0x03ffffff#64)) :
    let t := regs ⟨dst, by omega⟩ + regs ⟨src, by omega⟩
    ∃ regs' : A64RegFile,
      (∀ k stF tr,
        execA64AuthCtLogged auth a64_poly1305_step_bytes k
          { regs := regs', sp := init.sp, pc := pc0 + 12#64, flags := A64Flags.zero,
            mem := init.mem, retAddr := init.retAddr, steps := steps0 + 3, halted := false } = some (stF, tr) →
        execA64AuthCtLogged auth a64_poly1305_step_bytes (k + 3)
          { regs := regs, sp := init.sp, pc := pc0, flags := A64Flags.zero,
            mem := init.mem, retAddr := init.retAddr, steps := steps0, halted := false } =
          some (stF, [.fetchPc pc0, .fetchPc (pc0 + 4#64), .fetchPc (pc0 + 8#64)] ++ tr)) ∧
      regs' ⟨dst, by omega⟩ = (t &&& 0x03ffffff#64) ∧
      regs' regX6 = (t >>> 26) ∧
      (∀ r : A64Reg, r.val ≠ dst → r.val ≠ 6 → regs' r = regs r) ∧
      (∀ s ∈ a64CalleeSavedRegs, regs' s = init.regs s) := by
  dsimp only
  let t := regs ⟨dst, by omega⟩ + regs ⟨src, by omega⟩
  let r1 := writeRegZ regs ⟨dst, by omega⟩ t
  let r2 := writeRegZ r1 ⟨6, by decide⟩ (t >>> 26)
  let r3 := writeRegZ r2 ⟨dst, by omega⟩ (t &&& 0x03ffffff#64)
  have hpc4 : pc0 + 4#64 + 4#64 = pc0 + 8#64 := by bv_omega
  have hpc8 : pc0 + 8#64 + 4#64 = pc0 + 12#64 := by bv_omega
  have hread1 : readRegZ r1 ⟨dst, by omega⟩ = t := by
    simp [readRegZ, show dst < 31 by omega, r1, wZ_eq]
  have hread2 : readRegZ r2 ⟨dst, by omega⟩ = t := by
    simp only [readRegZ, show dst < 31 by omega, ↓reduceDIte, r2, r1]
    rw [wZ_ne (by decide) _ ⟨dst, by omega⟩ (by show dst ≠ 6; omega), wZ_eq]
  refine ⟨r3, ?_, ?_, ?_, ?_, ?_⟩
  · intro k stF tr hcont
    dsimp only [List.cons_append, List.nil_append]
    refine execCt_noMem_step (st' := { regs := r1, sp := init.sp, pc := pc0 + 4#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 1, halted := false })
      rfl hd0 rfl (by simp only [stepInstrA64, readRegZ, show dst < 31 by omega, show src < 31 by omega, ↓reduceDIte]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r2, sp := init.sp, pc := pc0 + 8#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 2, halted := false })
      rfl hd1 rfl (by simp only [stepInstrA64, hread1, hpc4]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r3, sp := init.sp, pc := pc0 + 12#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 3, halted := false })
      rfl hd2 rfl (by simp only [stepInstrA64, hread2, wSp_lt (by omega : dst < 31), hpc8]; rfl) hcont
  · exact wZ_eq (by omega) _
  · dsimp only [r3, r2]
    rw [wZ_ne (by omega : dst < 31) _ regX6 (by show 6 ≠ dst; omega)]
    exact wZ_eq (by decide) _
  · intro r hrd hr6
    dsimp only [r3, r2, r1]
    rw [wZ_ne (by omega : dst < 31) _ r hrd, wZ_ne (by decide) _ r hr6, wZ_ne (by omega : dst < 31) _ r hrd]
  · exact w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ hcs dst (by omega) _) 6 (by decide) _) dst (by omega) _

/-- **Kernel 7 (`a64_poly1305_step`) Guard-Page-Safe & Constant-Time Refinement**. -/
theorem a64_poly1305_step_sound_auth_ct (auth : MemAuth) (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 22 ≤ fuel) :
    let (b0, b1, a2, a3, a4) :=
      poly1305StepLimbsSpec (init.regs regX0) (init.regs regX1) (init.regs regX2)
        (init.regs regX3) (init.regs regX4) (init.regs regX5)
    ∃ post tr,
      execA64AbiAuthCtLogged auth a64_poly1305_step_bytes fuel init = some (post, tr) ∧
      execA64AbiAuth auth a64_poly1305_step_bytes fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = b0 ∧
      post.regs regX1 = b1 ∧
      post.regs regX2 = a2 ∧
      post.regs regX3 = a3 ∧
      post.regs regX4 = a4 ∧
      post.steps = 22 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post ∧
      tr = a64LinearTrace 22 := by
  dsimp only [poly1305StepLimbsSpec]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfuel
  rw [Nat.add_comm]
  obtain ⟨r3, hr0, ha0, hc0, ho0, hcs0⟩ :=
    p1305_carry3 auth init init.regs 0#64 0 0 5 (by decide) (Or.inl rfl) (fun _ _ => rfl)
      p1305_dec_0 p1305_dec_4 p1305_dec_8
  obtain ⟨r6, hr1, ha1, hc1, ho1, hcs1⟩ :=
    p1305_carry3 auth init r3 12#64 3 1 6 (by decide) (Or.inr rfl) hcs0
      p1305_dec_12 p1305_dec_16 p1305_dec_20
  obtain ⟨r9, hr2, ha2, hc2, ho2, hcs2⟩ :=
    p1305_carry3 auth init r6 24#64 6 2 6 (by decide) (Or.inr rfl) hcs1
      p1305_dec_24 p1305_dec_28 p1305_dec_32
  obtain ⟨r12, hr3, ha3, hc3, ho3, hcs3⟩ :=
    p1305_carry3 auth init r9 36#64 9 3 6 (by decide) (Or.inr rfl) hcs2
      p1305_dec_36 p1305_dec_40 p1305_dec_44
  obtain ⟨r15, hr4, ha4, hc4, ho4, hcs4⟩ :=
    p1305_carry3 auth init r12 48#64 12 4 6 (by decide) (Or.inr rfl) hcs3
      p1305_dec_48 p1305_dec_52 p1305_dec_56
  let c4v := r15 regX6
  let r16 := writeRegZ r15 ⟨7, by decide⟩ (c4v <<< 2)
  let r17 := writeRegZ r16 ⟨6, by decide⟩ (c4v + (c4v <<< 2))
  have h17_0 : r17 regX0 = r15 regX0 := by simp [r17, r16, writeRegZ, regX0]
  have h17_1 : r17 regX1 = r15 regX1 := by simp [r17, r16, writeRegZ, regX1]
  have h17_2 : r17 regX2 = r15 regX2 := by simp [r17, r16, writeRegZ, regX2]
  have h17_3 : r17 regX3 = r15 regX3 := by simp [r17, r16, writeRegZ, regX3]
  have h17_4 : r17 regX4 = r15 regX4 := by simp [r17, r16, writeRegZ, regX4]
  have h17_6 : r17 regX6 = c4v + (c4v <<< 2) := by simp [r17, writeRegZ, regX6]
  have hcs17 : ∀ s ∈ a64CalleeSavedRegs, r17 s = init.regs s :=
    w50_cs_writeZ (w50_cs_writeZ hcs4 7 (by decide) _) 6 (by decide) _
  obtain ⟨r20, hr5, hb0, hcf, ho5, hcs5⟩ :=
    p1305_carry3 auth init r17 68#64 17 0 6 (by decide) (Or.inr rfl) hcs17
      p1305_dec_68 p1305_dec_72 p1305_dec_76
  let r21 := writeRegZ r20 ⟨1, by decide⟩ (r20 regX1 + r20 regX6)
  have hcs21 : ∀ s ∈ a64CalleeSavedRegs, r21 s = init.regs s :=
    w50_cs_writeZ hcs5 1 (by decide) _
  let stF : A64State :=
    { regs := r21, sp := init.sp, pc := init.retAddr, flags := A64Flags.zero,
      mem := init.mem, retAddr := init.retAddr, steps := 22, halted := true }
  have hlr : r21 regLr = init.retAddr :=
    (hcs21 regLr (by simp [a64CalleeSavedRegs, regLr])).trans hpre
  have hTail : execA64AuthCtLogged auth a64_poly1305_step_bytes (k + 2)
      { regs := r20, sp := init.sp, pc := 80#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 20, halted := false } =
      some (stF, [.fetchPc 80#64, .fetchPc 84#64]) := by
    refine execCt_noMem_step (st' := { regs := r21, sp := init.sp, pc := 84#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 21, halted := false })
      rfl p1305_dec_80 rfl (by simp only [stepInstrA64, rZ1, rZ6]; rfl) ?_
    refine execCt_noMem_step (st' := stF)
      rfl p1305_dec_84 rfl (by simp only [stepInstrA64, rZ30, hlr, decide_true]; rfl) (execCt_halted rfl)
  have hMid : execA64AuthCtLogged auth a64_poly1305_step_bytes (k + 7)
      { regs := r15, sp := init.sp, pc := 60#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 15, halted := false } =
      some (stF, [.fetchPc 60#64, .fetchPc 64#64, .fetchPc 68#64, .fetchPc 72#64,
                  .fetchPc 76#64, .fetchPc 80#64, .fetchPc 84#64]) := by
    have h6e : r16 regX6 = c4v := by simp [r16, writeRegZ, regX6, c4v]
    have h7e : r16 regX7 = c4v <<< 2 := by simp [r16, writeRegZ, regX7]
    apply execCt_noMem_step (st' := { regs := r16, sp := init.sp, pc := 64#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 16, halted := false })
      rfl p1305_dec_60 rfl (by simp only [stepInstrA64, rZ6]; rfl)
    apply execCt_noMem_step (st' := { regs := r17, sp := init.sp, pc := 68#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 17, halted := false })
      rfl p1305_dec_64 rfl (by simp only [stepInstrA64, rZ6, rZ7, h6e, h7e]; rfl)
    exact hr5 (k + 2) stF _ hTail
  have hAll : execA64AuthCtLogged auth a64_poly1305_step_bytes (k + 22) (initA64State init) =
      some (stF, a64LinearTrace 22) :=
    hr0 (k + 19) stF _ (hr1 (k + 16) stF _ (hr2 (k + 13) stF _
      (hr3 (k + 10) stF _ (hr4 (k + 7) stF _ hMid))))
  have hFst : execA64AbiAuth auth a64_poly1305_step_bytes (k + 22) init = some stF := by
    rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
  have ha0' : r3 regX0 = (init.regs regX0 + init.regs regX5) &&& 0x03ffffff#64 := ha0
  have ha1' : r6 regX1 = (r3 regX1 + r3 regX6) &&& 0x03ffffff#64 := ha1
  have ha2' : r9 regX2 = (r6 regX2 + r6 regX6) &&& 0x03ffffff#64 := ha2
  have ha3' : r12 regX3 = (r9 regX3 + r9 regX6) &&& 0x03ffffff#64 := ha3
  have ha4' : r15 regX4 = (r12 regX4 + r12 regX6) &&& 0x03ffffff#64 := ha4
  have hb0' : r20 regX0 = (r17 regX0 + r17 regX6) &&& 0x03ffffff#64 := hb0
  have hc0' : r3 regX6 = (init.regs regX0 + init.regs regX5) >>> 26 := hc0
  have hc1' : r6 regX6 = (r3 regX1 + r3 regX6) >>> 26 := hc1
  have hc2' : r9 regX6 = (r6 regX2 + r6 regX6) >>> 26 := hc2
  have hc3' : r12 regX6 = (r9 regX3 + r9 regX6) >>> 26 := hc3
  have hc4' : r15 regX6 = (r12 regX4 + r12 regX6) >>> 26 := hc4
  have hcf' : r20 regX6 = (r17 regX0 + r17 regX6) >>> 26 := hcf
  have hr3_1 : r3 regX1 = init.regs regX1 := ho0 regX1 (by decide) (by decide)
  have hr6_2 : r6 regX2 = init.regs regX2 := (ho1 regX2 (by decide) (by decide)).trans (ho0 regX2 (by decide) (by decide))
  have hr9_3 : r9 regX3 = init.regs regX3 := (ho2 regX3 (by decide) (by decide)).trans
    ((ho1 regX3 (by decide) (by decide)).trans (ho0 regX3 (by decide) (by decide)))
  have hr12_4 : r12 regX4 = init.regs regX4 := (ho3 regX4 (by decide) (by decide)).trans
    ((ho2 regX4 (by decide) (by decide)).trans
      ((ho1 regX4 (by decide) (by decide)).trans (ho0 regX4 (by decide) (by decide))))
  have hr15_0 : r15 regX0 = r3 regX0 := (ho4 regX0 (by decide) (by decide)).trans
    ((ho3 regX0 (by decide) (by decide)).trans
      ((ho2 regX0 (by decide) (by decide)).trans (ho1 regX0 (by decide) (by decide))))
  have hr15_1 : r15 regX1 = r6 regX1 := (ho4 regX1 (by decide) (by decide)).trans
    ((ho3 regX1 (by decide) (by decide)).trans (ho2 regX1 (by decide) (by decide)))
  have hr15_2 : r15 regX2 = r9 regX2 := (ho4 regX2 (by decide) (by decide)).trans
    (ho3 regX2 (by decide) (by decide))
  have hr15_3 : r15 regX3 = r12 regX3 := ho4 regX3 (by decide) (by decide)
  have h0eq : r21 regX0 = (((init.regs regX0 + init.regs regX5) &&& 0x03ffffff#64) +
      ((init.regs regX4 + ((init.regs regX3 + ((init.regs regX2 + ((init.regs regX1 +
        ((init.regs regX0 + init.regs regX5) >>> 26)) >>> 26)) >>> 26)) >>> 26)) >>> 26 +
      (((init.regs regX4 + ((init.regs regX3 + ((init.regs regX2 + ((init.regs regX1 +
        ((init.regs regX0 + init.regs regX5) >>> 26)) >>> 26)) >>> 26)) >>> 26)) >>> 26) <<< 2))) &&& 0x03ffffff#64 := by
    rw [show r21 regX0 = r20 regX0 from wZ_ne (by decide) _ regX0 (by decide), hb0', h17_0, h17_6,
        hr15_0, ha0']; dsimp only [c4v]; rw [hc4', hr12_4, hc3', hr9_3, hc2', hr6_2, hc1', hr3_1, hc0']
  have h1eq : r21 regX1 = ((init.regs regX1 + ((init.regs regX0 + init.regs regX5) >>> 26)) &&& 0x03ffffff#64) +
      ((((init.regs regX0 + init.regs regX5) &&& 0x03ffffff#64) +
      ((init.regs regX4 + ((init.regs regX3 + ((init.regs regX2 + ((init.regs regX1 +
        ((init.regs regX0 + init.regs regX5) >>> 26)) >>> 26)) >>> 26)) >>> 26)) >>> 26 +
      (((init.regs regX4 + ((init.regs regX3 + ((init.regs regX2 + ((init.regs regX1 +
        ((init.regs regX0 + init.regs regX5) >>> 26)) >>> 26)) >>> 26)) >>> 26)) >>> 26) <<< 2))) >>> 26) := by
    rw [show r21 regX1 = r20 regX1 + r20 regX6 from wZ_eq (by decide) _,
        ho5 regX1 (by decide) (by decide), h17_1, hr15_1, ha1', hcf', h17_0, h17_6, hr15_0, ha0']
    dsimp only [c4v]; rw [hc4', hr12_4, hc3', hr9_3, hc2', hr6_2, hc1', hr3_1, hc0']
  have h2eq : r21 regX2 = (init.regs regX2 + ((init.regs regX1 + ((init.regs regX0 + init.regs regX5) >>> 26)) >>> 26)) &&& 0x03ffffff#64 := by
    rw [show r21 regX2 = r20 regX2 from wZ_ne (by decide) _ regX2 (by decide),
        ho5 regX2 (by decide) (by decide), h17_2, hr15_2, ha2', hr6_2, hc1', hr3_1, hc0']
  have h3eq : r21 regX3 = (init.regs regX3 + ((init.regs regX2 + ((init.regs regX1 + ((init.regs regX0 + init.regs regX5) >>> 26)) >>> 26)) >>> 26)) &&& 0x03ffffff#64 := by
    rw [show r21 regX3 = r20 regX3 from wZ_ne (by decide) _ regX3 (by decide),
        ho5 regX3 (by decide) (by decide), h17_3, hr15_3, ha3', hr9_3, hc2', hr6_2, hc1', hr3_1, hc0']
  have h4eq : r21 regX4 = (init.regs regX4 + ((init.regs regX3 + ((init.regs regX2 + ((init.regs regX1 + ((init.regs regX0 + init.regs regX5) >>> 26)) >>> 26)) >>> 26)) >>> 26)) &&& 0x03ffffff#64 := by
    rw [show r21 regX4 = r20 regX4 from wZ_ne (by decide) _ regX4 (by decide),
        ho5 regX4 (by decide) (by decide), h17_4, ha4', hr12_4, hc3', hr9_3, hc2', hr6_2, hc1', hr3_1, hc0']
  refine ⟨stF, _, hAll, hFst, rfl, h0eq, h1eq, h2eq, h3eq, h4eq, rfl, rfl, ⟨hcs21, rfl⟩, rfl⟩

theorem a64_poly1305_step_ct_independent (auth1 auth2 : MemAuth) (init1 init2 : A64AbiInit)
    (fuel1 fuel2 : Nat)
    (hpre1 : a64AbiPrecond init1) (hpre2 : a64AbiPrecond init2)
    (hf1 : 22 ≤ fuel1) (hf2 : 22 ≤ fuel2) :
    (execA64AbiAuthCtLogged auth1 a64_poly1305_step_bytes fuel1 init1).map Prod.snd =
    (execA64AbiAuthCtLogged auth2 a64_poly1305_step_bytes fuel2 init2).map Prod.snd := by
  obtain ⟨_, tr1, he1, _, _, _, _, _, _, _, _, _, _, ht1⟩ := a64_poly1305_step_sound_auth_ct auth1 init1 fuel1 hpre1 hf1
  obtain ⟨_, tr2, he2, _, _, _, _, _, _, _, _, _, _, ht2⟩ := a64_poly1305_step_sound_auth_ct auth2 init2 fuel2 hpre2 hf2
  rw [he1, he2]; simp [ht1, ht2]

/-- Poly1305 `2^130 ≡ 5 mod (2^130 - 5)` carry-fold KAT (`rfl`). -/
theorem a64_poly1305_step_kat_fold :
    poly1305StepLimbsSpec 0x03ffffff#64 0x03ffffff#64 0x03ffffff#64 0x03ffffff#64 0x03ffffff#64 1#64 =
      (5#64, 0#64, 0#64, 0#64, 0#64) := rfl

/-! ## 5. Kernel 8: `a64_utf8_ascii_fast` (9 words = 36 B, Branch-Free CT) -/

/-- Portable branchless SWAR 8-byte UTF-8 ASCII fast-path validator spec. -/
def utf8AsciiFastSpec (word8 : BitVec 64) : BitVec 64 :=
  if (word8 &&& 0x8080808080808080#64) == 0#64 then 1#64 else 0#64

/-- Exact 9 ARM64 machine words emitted by `emit_a64_utf8_ascii_fast` (verified with `llvm-mc 21.1.8`). -/
def a64_utf8_ascii_fast_words : List UInt32 :=
  [ 0xd2901001, 0xd370bc22, 0xaa020021, 0xd3607c22, 0xaa020021,
    0x8a010002, 0xf100005f, 0x9a9f17e0, 0xd65f03c0 ]

def a64_utf8_ascii_fast_bytes : List UInt8 := wordsToLeBytes a64_utf8_ascii_fast_words

theorem a64_utf8_ascii_fast_validates :
    validateA64Words a64_utf8_ascii_fast_words = true ∧ checkBytesNoMemB a64_utf8_ascii_fast_bytes = true :=
  ⟨rfl, rfl⟩

private theorem u8_dec_0  : fetchDecodeA64 a64_utf8_ascii_fast_bytes 0  = some (.movz ⟨1, by decide⟩ 0x8080#16 0) := rfl
private theorem u8_dec_4  : fetchDecodeA64 a64_utf8_ascii_fast_bytes 4  = some (.lslImm ⟨2, by decide⟩ ⟨1, by decide⟩ 16) := rfl
private theorem u8_dec_8  : fetchDecodeA64 a64_utf8_ascii_fast_bytes 8  = some (.orrReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) := rfl
private theorem u8_dec_12 : fetchDecodeA64 a64_utf8_ascii_fast_bytes 12 = some (.lslImm ⟨2, by decide⟩ ⟨1, by decide⟩ 32) := rfl
private theorem u8_dec_16 : fetchDecodeA64 a64_utf8_ascii_fast_bytes 16 = some (.orrReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) := rfl
private theorem u8_dec_20 : fetchDecodeA64 a64_utf8_ascii_fast_bytes 20 = some (.andReg ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem u8_dec_24 : fetchDecodeA64 a64_utf8_ascii_fast_bytes 24 = some (.subsImm ⟨31, by decide⟩ ⟨2, by decide⟩ 0#12) := rfl
private theorem u8_dec_28 : fetchDecodeA64 a64_utf8_ascii_fast_bytes 28 = some (.csinc ⟨0, by decide⟩ ⟨31, by decide⟩ ⟨31, by decide⟩ .ne) := rfl
private theorem u8_dec_32 : fetchDecodeA64 a64_utf8_ascii_fast_bytes 32 = some (.ret ⟨30, by decide⟩) := rfl

private theorem u8_mask_const :
    (((BitVec.zeroExtend 64 0x8080#16 <<< 0) ||| ((BitVec.zeroExtend 64 0x8080#16 <<< 0) <<< 16)) |||
     (((BitVec.zeroExtend 64 0x8080#16 <<< 0) ||| ((BitVec.zeroExtend 64 0x8080#16 <<< 0) <<< 16)) <<< 32)) =
    0x8080808080808080#64 := rfl

/-- **Kernel 8 (`a64_utf8_ascii_fast`) Guard-Page-Safe & Constant-Time Refinement**. -/
theorem a64_utf8_ascii_fast_sound_auth_ct (auth : MemAuth) (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 9 ≤ fuel) :
    ∃ post tr,
      execA64AbiAuthCtLogged auth a64_utf8_ascii_fast_bytes fuel init = some (post, tr) ∧
      execA64AbiAuth auth a64_utf8_ascii_fast_bytes fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = utf8AsciiFastSpec (init.regs regX0) ∧
      post.steps = 9 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post ∧
      tr = a64LinearTrace 9 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfuel
  rw [Nat.add_comm]
  let r1 := writeRegZ init.regs ⟨1, by decide⟩ (BitVec.zeroExtend 64 0x8080#16 <<< 0)
  let r2 := writeRegZ r1 ⟨2, by decide⟩ ((BitVec.zeroExtend 64 0x8080#16 <<< 0) <<< 16)
  let m32 := (BitVec.zeroExtend 64 0x8080#16 <<< 0) ||| ((BitVec.zeroExtend 64 0x8080#16 <<< 0) <<< 16)
  let r3 := writeRegZ r2 ⟨1, by decide⟩ m32
  let r4 := writeRegZ r3 ⟨2, by decide⟩ (m32 <<< 32)
  let r5 := writeRegZ r4 ⟨1, by decide⟩ 0x8080808080808080#64
  let masked := init.regs regX0 &&& 0x8080808080808080#64
  let r6 := writeRegZ r5 ⟨2, by decide⟩ masked
  let fl := subFlags64 masked 0#64
  let res := utf8AsciiFastSpec (init.regs regX0)
  let r8 := writeRegZ r6 ⟨0, by decide⟩ res
  have hcs8 : ∀ s ∈ a64CalleeSavedRegs, r8 s = init.regs s :=
    w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ
      (w50_cs_writeZ (w50_cs_writeZ (fun _ _ => rfl) 1 (by decide) _)
      2 (by decide) _) 1 (by decide) _) 2 (by decide) _)
      1 (by decide) _) 2 (by decide) _) 0 (by decide) _
  have hlr : r8 regLr = init.retAddr := (hcs8 regLr (by simp [a64CalleeSavedRegs, regLr])).trans hpre
  have hcond : (if evalCond fl .ne then (0#64 : BitVec 64) else 0#64 + 1#64) = res := by
    simp only [fl, evalCond, subFlags64, BitVec.sub_zero, res, utf8AsciiFastSpec, masked]
    cases (init.regs regX0 &&& 0x8080808080808080#64 == 0#64) <;> rfl
  let stF : A64State :=
    { regs := r8, sp := init.sp, pc := init.retAddr, flags := fl,
      mem := init.mem, retAddr := init.retAddr, steps := 9, halted := true }
  have hAll : execA64AuthCtLogged auth a64_utf8_ascii_fast_bytes (k + 9) (initA64State init) =
      some (stF, a64LinearTrace 9) := by
    dsimp only [a64LinearTrace, a64LinearTraceAux]
    have h1_1 : r1 regX1 = BitVec.zeroExtend 64 0x8080#16 <<< 0 := by simp [r1, writeRegZ, regX1]
    have h2_1 : r2 regX1 = BitVec.zeroExtend 64 0x8080#16 <<< 0 := by simp [r2, r1, writeRegZ, regX1]
    have h2_2 : r2 regX2 = (BitVec.zeroExtend 64 0x8080#16 <<< 0) <<< 16 := by simp [r2, writeRegZ, regX2]
    have h3_1 : r3 regX1 = m32 := by simp [r3, writeRegZ, regX1]
    have h4_1 : r4 regX1 = m32 := by simp [r4, r3, writeRegZ, regX1]
    have h4_2 : r4 regX2 = m32 <<< 32 := by simp [r4, writeRegZ, regX2]
    have h5_0 : r5 regX0 = init.regs regX0 := by simp [r5, r4, r3, r2, r1, writeRegZ, regX0]
    have h5_1 : r5 regX1 = 0x8080808080808080#64 := by simp [r5, writeRegZ, regX1]
    have h6_2 : r6 regX2 = masked := by simp [r6, writeRegZ, regX2]
    apply execCt_noMem_step (st' := { regs := r1, sp := init.sp, pc := 4#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false })
      rfl u8_dec_0 rfl (by simp only [stepInstrA64, initA64State]; rfl)
    apply execCt_noMem_step (st' := { regs := r2, sp := init.sp, pc := 8#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false })
      rfl u8_dec_4 rfl (by simp only [stepInstrA64, rZ1, h1_1]; rfl)
    apply execCt_noMem_step (st' := { regs := r3, sp := init.sp, pc := 12#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false })
      rfl u8_dec_8 rfl (by simp only [stepInstrA64, rZ1, rZ2, h2_1, h2_2]; rfl)
    apply execCt_noMem_step (st' := { regs := r4, sp := init.sp, pc := 16#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 4, halted := false })
      rfl u8_dec_12 rfl (by simp only [stepInstrA64, rZ1, h3_1]; rfl)
    apply execCt_noMem_step (st' := { regs := r5, sp := init.sp, pc := 20#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 5, halted := false })
      rfl u8_dec_16 rfl (by simp only [stepInstrA64, rZ1, rZ2, h4_1, h4_2, m32]; rw [u8_mask_const]; rfl)
    apply execCt_noMem_step (st' := { regs := r6, sp := init.sp, pc := 24#64, flags := A64Flags.zero, mem := init.mem, retAddr := init.retAddr, steps := 6, halted := false })
      rfl u8_dec_20 rfl (by simp only [stepInstrA64, rZ0, rZ1, h5_0, h5_1]; rfl)
    apply execCt_noMem_step (st' := { regs := r6, sp := init.sp, pc := 28#64, flags := fl, mem := init.mem, retAddr := init.retAddr, steps := 7, halted := false })
      rfl u8_dec_24 rfl (by simp only [stepInstrA64, rSp2, h6_2, wZ_31]; rfl)
    apply execCt_noMem_step (st' := { regs := r8, sp := init.sp, pc := 32#64, flags := fl, mem := init.mem, retAddr := init.retAddr, steps := 8, halted := false })
      rfl u8_dec_28 rfl (by simp only [stepInstrA64, rZ31, hcond]; rfl)
    apply execCt_noMem_step (st' := stF)
      rfl u8_dec_32 rfl (by simp only [stepInstrA64, rZ30, hlr, decide_true]; rfl)
    exact execCt_halted rfl
  have hFst : execA64AbiAuth auth a64_utf8_ascii_fast_bytes (k + 9) init = some stF := by
    rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
  refine ⟨stF, _, hAll, hFst, rfl, ?_, rfl, rfl, ⟨hcs8, rfl⟩, rfl⟩
  simp [stF, r8, writeRegZ, regX0, res]

theorem a64_utf8_ascii_fast_ct_independent (auth1 auth2 : MemAuth) (init1 init2 : A64AbiInit)
    (fuel1 fuel2 : Nat)
    (hpre1 : a64AbiPrecond init1) (hpre2 : a64AbiPrecond init2)
    (hf1 : 9 ≤ fuel1) (hf2 : 9 ≤ fuel2) :
    (execA64AbiAuthCtLogged auth1 a64_utf8_ascii_fast_bytes fuel1 init1).map Prod.snd =
    (execA64AbiAuthCtLogged auth2 a64_utf8_ascii_fast_bytes fuel2 init2).map Prod.snd := by
  obtain ⟨_, tr1, he1, _, _, _, _, _, _, ht1⟩ := a64_utf8_ascii_fast_sound_auth_ct auth1 init1 fuel1 hpre1 hf1
  obtain ⟨_, tr2, he2, _, _, _, _, _, _, ht2⟩ := a64_utf8_ascii_fast_sound_auth_ct auth2 init2 fuel2 hpre2 hf2
  rw [he1, he2]; simp [ht1, ht2]

theorem a64_utf8_ascii_fast_kat :
    utf8AsciiFastSpec 0x312e312f50545448#64 = 1#64 ∧
    utf8AsciiFastSpec 0x0000000000000080#64 = 0#64 := ⟨rfl, rfl⟩

/-! ## 6. Kernel 9: `a64_http_method_gate` (31 words = 124 B, Bounded `≤ 23` Steps) -/

/-- Portable RFC 9112 4-byte HTTP/1.1 request-line method gate spec. -/
def httpMethodGateSpec (first4 : BitVec 64) : BitVec 64 :=
  let m := first4 &&& 0xffffffff#64
  if m == 0x20544547#64 then 1#64
  else if m == 0x54534f50#64 then 2#64
  else if m == 0x44414548#64 then 3#64
  else if m == 0x20545550#64 then 4#64
  else ~~~4#64

/-- Instruction-derived CT trace for `a64_http_method_gate` (depends strictly on `first4 & 0xffffffff`). -/
def httpMethodGateTrace (first4 : BitVec 64) : List A64CtEvent :=
  let m := first4 &&& 0xffffffff#64
  let p0 := [.fetchPc 0#64]
  let c1 := [.fetchPc 4#64, .fetchPc 8#64, .fetchPc 12#64, .fetchPc 16#64, .fetchPc 20#64]
  let c2 := [.fetchPc 32#64, .fetchPc 36#64, .fetchPc 40#64, .fetchPc 44#64, .fetchPc 48#64]
  let c3 := [.fetchPc 60#64, .fetchPc 64#64, .fetchPc 68#64, .fetchPc 72#64, .fetchPc 76#64]
  let c4 := [.fetchPc 88#64, .fetchPc 92#64, .fetchPc 96#64, .fetchPc 100#64, .fetchPc 104#64]
  if m == 0x20544547#64 then p0 ++ c1 ++ [.fetchPc 24#64, .fetchPc 28#64]
  else if m == 0x54534f50#64 then p0 ++ c1 ++ c2 ++ [.fetchPc 52#64, .fetchPc 56#64]
  else if m == 0x44414548#64 then p0 ++ c1 ++ c2 ++ c3 ++ [.fetchPc 80#64, .fetchPc 84#64]
  else if m == 0x20545550#64 then p0 ++ c1 ++ c2 ++ c3 ++ c4 ++ [.fetchPc 108#64, .fetchPc 112#64]
  else p0 ++ c1 ++ c2 ++ c3 ++ c4 ++ [.fetchPc 116#64, .fetchPc 120#64]

/-- Exact 31 ARM64 machine words emitted by `emit_a64_http_method_gate` (verified with `llvm-mc 21.1.8`). -/
def a64_http_method_gate_words : List UInt32 :=
  [ 0x92407c00,
    0xd288a8e1, 0xd2a40a82, 0xaa020021, 0xeb01001f, 0x54000061, 0xd2800020, 0xd65f03c0,
    0xd289ea01, 0xd2aa8a62, 0xaa020021, 0xeb01001f, 0x54000061, 0xd2800040, 0xd65f03c0,
    0xd288a901, 0xd2a88822, 0xaa020021, 0xeb01001f, 0x54000061, 0xd2800060, 0xd65f03c0,
    0xd28aaa01, 0xd2a40a82, 0xaa020021, 0xeb01001f, 0x54000061, 0xd2800080, 0xd65f03c0,
    0x92800080, 0xd65f03c0 ]

def a64_http_method_gate_bytes : List UInt8 := wordsToLeBytes a64_http_method_gate_words

theorem a64_http_method_gate_validates :
    validateA64Words a64_http_method_gate_words = true ∧ checkBytesNoMemB a64_http_method_gate_bytes = true :=
  ⟨rfl, rfl⟩

private theorem hm_dec_0   : fetchDecodeA64 a64_http_method_gate_bytes 0   = some (.andImm ⟨0, by decide⟩ ⟨0, by decide⟩ 0xffffffff#64) := rfl
private theorem hm_dec_4   : fetchDecodeA64 a64_http_method_gate_bytes 4   = some (.movz ⟨1, by decide⟩ 0x4547#16 0) := rfl
private theorem hm_dec_8   : fetchDecodeA64 a64_http_method_gate_bytes 8   = some (.movz ⟨2, by decide⟩ 0x2054#16 1) := rfl
private theorem hm_dec_12  : fetchDecodeA64 a64_http_method_gate_bytes 12  = some (.orrReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) := rfl
private theorem hm_dec_16  : fetchDecodeA64 a64_http_method_gate_bytes 16  = some (.subsReg ⟨31, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem hm_dec_20  : fetchDecodeA64 a64_http_method_gate_bytes 20  = some (.bCond .ne 3#19) := rfl
private theorem hm_dec_24  : fetchDecodeA64 a64_http_method_gate_bytes 24  = some (.movz ⟨0, by decide⟩ 1#16 0) := rfl
private theorem hm_dec_28  : fetchDecodeA64 a64_http_method_gate_bytes 28  = some (.ret ⟨30, by decide⟩) := rfl
private theorem hm_dec_32  : fetchDecodeA64 a64_http_method_gate_bytes 32  = some (.movz ⟨1, by decide⟩ 0x4f50#16 0) := rfl
private theorem hm_dec_36  : fetchDecodeA64 a64_http_method_gate_bytes 36  = some (.movz ⟨2, by decide⟩ 0x5453#16 1) := rfl
private theorem hm_dec_40  : fetchDecodeA64 a64_http_method_gate_bytes 40  = some (.orrReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) := rfl
private theorem hm_dec_44  : fetchDecodeA64 a64_http_method_gate_bytes 44  = some (.subsReg ⟨31, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem hm_dec_48  : fetchDecodeA64 a64_http_method_gate_bytes 48  = some (.bCond .ne 3#19) := rfl
private theorem hm_dec_52  : fetchDecodeA64 a64_http_method_gate_bytes 52  = some (.movz ⟨0, by decide⟩ 2#16 0) := rfl
private theorem hm_dec_56  : fetchDecodeA64 a64_http_method_gate_bytes 56  = some (.ret ⟨30, by decide⟩) := rfl
private theorem hm_dec_60  : fetchDecodeA64 a64_http_method_gate_bytes 60  = some (.movz ⟨1, by decide⟩ 0x4548#16 0) := rfl
private theorem hm_dec_64  : fetchDecodeA64 a64_http_method_gate_bytes 64  = some (.movz ⟨2, by decide⟩ 0x4441#16 1) := rfl
private theorem hm_dec_68  : fetchDecodeA64 a64_http_method_gate_bytes 68  = some (.orrReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) := rfl
private theorem hm_dec_72  : fetchDecodeA64 a64_http_method_gate_bytes 72  = some (.subsReg ⟨31, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem hm_dec_76  : fetchDecodeA64 a64_http_method_gate_bytes 76  = some (.bCond .ne 3#19) := rfl
private theorem hm_dec_80  : fetchDecodeA64 a64_http_method_gate_bytes 80  = some (.movz ⟨0, by decide⟩ 3#16 0) := rfl
private theorem hm_dec_84  : fetchDecodeA64 a64_http_method_gate_bytes 84  = some (.ret ⟨30, by decide⟩) := rfl
private theorem hm_dec_88  : fetchDecodeA64 a64_http_method_gate_bytes 88  = some (.movz ⟨1, by decide⟩ 0x5550#16 0) := rfl
private theorem hm_dec_92  : fetchDecodeA64 a64_http_method_gate_bytes 92  = some (.movz ⟨2, by decide⟩ 0x2054#16 1) := rfl
private theorem hm_dec_96  : fetchDecodeA64 a64_http_method_gate_bytes 96  = some (.orrReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩) := rfl
private theorem hm_dec_100 : fetchDecodeA64 a64_http_method_gate_bytes 100 = some (.subsReg ⟨31, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem hm_dec_104 : fetchDecodeA64 a64_http_method_gate_bytes 104 = some (.bCond .ne 3#19) := rfl
private theorem hm_dec_108 : fetchDecodeA64 a64_http_method_gate_bytes 108 = some (.movz ⟨0, by decide⟩ 4#16 0) := rfl
private theorem hm_dec_112 : fetchDecodeA64 a64_http_method_gate_bytes 112 = some (.ret ⟨30, by decide⟩) := rfl
private theorem hm_dec_116 : fetchDecodeA64 a64_http_method_gate_bytes 116 = some (.movn ⟨0, by decide⟩ 4#16 0) := rfl
private theorem hm_dec_120 : fetchDecodeA64 a64_http_method_gate_bytes 120 = some (.ret ⟨30, by decide⟩) := rfl

private theorem sub_eq_zero_iff (a b : BitVec 64) : (a - b == 0#64) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a - b ≠ 0#64 := by
      intro hz; apply h
      have := congrArg (· + b) hz
      simpa [BitVec.sub_add_cancel] using this
    simp [beq_false_of_ne h, beq_false_of_ne hne]

/-- Generic 7-word HTTP method check block. -/
private theorem hm_check_block (auth : MemAuth) (init : A64AbiInit)
    (regs : A64RegFile) (fl0 : A64Flags) (pc0 : BitVec 64) (steps0 : Nat)
    (lo hi retImm : BitVec 16) (tag : BitVec 64)
    (htag : (BitVec.zeroExtend 64 lo <<< 0) ||| (BitVec.zeroExtend 64 hi <<< 16) = tag)
    (hpre : a64AbiPrecond init)
    (hcs : ∀ s ∈ a64CalleeSavedRegs, regs s = init.regs s)
    (hd0 : fetchDecodeA64 a64_http_method_gate_bytes pc0.toNat = some (.movz ⟨1, by decide⟩ lo 0))
    (hd1 : fetchDecodeA64 a64_http_method_gate_bytes (pc0 + 4#64).toNat = some (.movz ⟨2, by decide⟩ hi 1))
    (hd2 : fetchDecodeA64 a64_http_method_gate_bytes (pc0 + 8#64).toNat = some (.orrReg ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩))
    (hd3 : fetchDecodeA64 a64_http_method_gate_bytes (pc0 + 12#64).toNat = some (.subsReg ⟨31, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩))
    (hd4 : fetchDecodeA64 a64_http_method_gate_bytes (pc0 + 16#64).toNat = some (.bCond .ne 3#19))
    (hd5 : fetchDecodeA64 a64_http_method_gate_bytes (pc0 + 20#64).toNat = some (.movz ⟨0, by decide⟩ retImm 0))
    (hd6 : fetchDecodeA64 a64_http_method_gate_bytes (pc0 + 24#64).toNat = some (.ret ⟨30, by decide⟩)) :
    let m := regs regX0
    let chkEvs := [.fetchPc pc0, .fetchPc (pc0 + 4#64), .fetchPc (pc0 + 8#64),
                   .fetchPc (pc0 + 12#64), .fetchPc (pc0 + 16#64)]
    ((m == tag) = true → ∀ fuel, 7 ≤ fuel →
      ∃ post,
        execA64AuthCtLogged auth a64_http_method_gate_bytes fuel
          { regs := regs, sp := init.sp, pc := pc0, flags := fl0,
            mem := init.mem, retAddr := init.retAddr, steps := steps0, halted := false } =
          some (post, chkEvs ++ [.fetchPc (pc0 + 20#64), .fetchPc (pc0 + 24#64)]) ∧
        post.halted = true ∧
        post.regs regX0 = BitVec.zeroExtend 64 retImm ∧
        post.steps = steps0 + 7 ∧
        post.mem = init.mem ∧
        a64CalleeSavedPreserved init post) ∧
    ((m == tag) = false →
      ∃ regs' fl',
        (∀ k stF tr,
          execA64AuthCtLogged auth a64_http_method_gate_bytes k
            { regs := regs', sp := init.sp, pc := pc0 + 28#64, flags := fl',
              mem := init.mem, retAddr := init.retAddr, steps := steps0 + 5, halted := false } = some (stF, tr) →
          execA64AuthCtLogged auth a64_http_method_gate_bytes (k + 5)
            { regs := regs, sp := init.sp, pc := pc0, flags := fl0,
              mem := init.mem, retAddr := init.retAddr, steps := steps0, halted := false } =
            some (stF, chkEvs ++ tr)) ∧
        regs' regX0 = m ∧
        (∀ s ∈ a64CalleeSavedRegs, regs' s = init.regs s)) := by
  dsimp only
  let r1 := writeRegZ regs ⟨1, by decide⟩ (BitVec.zeroExtend 64 lo <<< 0)
  let r2 := writeRegZ r1 ⟨2, by decide⟩ (BitVec.zeroExtend 64 hi <<< 16)
  let r3 := writeRegZ r2 ⟨1, by decide⟩ tag
  let fl := subFlags64 (regs regX0) tag
  have hcs3 : ∀ s ∈ a64CalleeSavedRegs, r3 s = init.regs s :=
    w50_cs_writeZ (w50_cs_writeZ (w50_cs_writeZ hcs 1 (by decide) _) 2 (by decide) _) 1 (by decide) _
  have hr2_1 : r2 regX1 = BitVec.zeroExtend 64 lo <<< 0 := by simp [r2, r1, writeRegZ, regX1]
  have hr2_2 : r2 regX2 = BitVec.zeroExtend 64 hi <<< 16 := by simp [r2, writeRegZ, regX2]
  have hr3_0 : r3 regX0 = regs regX0 := by simp [r3, r2, r1, writeRegZ, regX0]
  have hr3_1 : r3 regX1 = tag := by simp [r3, writeRegZ, regX1]
  have hpc4  : pc0 + 4#64 + 4#64 = pc0 + 8#64 := by bv_omega
  have hpc8  : pc0 + 8#64 + 4#64 = pc0 + 12#64 := by bv_omega
  have hpc12 : pc0 + 12#64 + 4#64 = pc0 + 16#64 := by bv_omega
  have hpc16 : pc0 + 16#64 + 4#64 = pc0 + 20#64 := by bv_omega
  have hpc20 : pc0 + 20#64 + 4#64 = pc0 + 24#64 := by bv_omega
  have hbr12 : pc0 + 16#64 + branchOffset19 3#19 = pc0 + 28#64 := by
    have : branchOffset19 3#19 = 12#64 := rfl
    rw [this]; bv_omega
  constructor
  · intro heq fuel hfuel
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfuel
    rw [Nat.add_comm]
    have hcond : evalCond fl .ne = false := by
      simp [fl, evalCond, subFlags64, sub_eq_zero_iff, heq]
    let r5 := writeRegZ r3 ⟨0, by decide⟩ (BitVec.zeroExtend 64 retImm <<< 0)
    have hcs5 : ∀ s ∈ a64CalleeSavedRegs, r5 s = init.regs s := w50_cs_writeZ hcs3 0 (by decide) _
    have hlr : r5 regLr = init.retAddr := (hcs5 regLr (by simp [a64CalleeSavedRegs, regLr])).trans hpre
    let stF : A64State :=
      { regs := r5, sp := init.sp, pc := init.retAddr, flags := fl,
        mem := init.mem, retAddr := init.retAddr, steps := steps0 + 7, halted := true }
    refine ⟨stF, ?_, rfl, ?_, rfl, rfl, ⟨hcs5, rfl⟩⟩
    · dsimp only [List.cons_append, List.nil_append]
      refine execCt_noMem_step (st' := { regs := r1, sp := init.sp, pc := pc0 + 4#64, flags := fl0, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 1, halted := false })
        rfl hd0 rfl (by simp only [stepInstrA64]; rfl) ?_
      refine execCt_noMem_step (st' := { regs := r2, sp := init.sp, pc := pc0 + 8#64, flags := fl0, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 2, halted := false })
        rfl hd1 rfl (by simp only [stepInstrA64, hpc4]; rfl) ?_
      refine execCt_noMem_step (st' := { regs := r3, sp := init.sp, pc := pc0 + 12#64, flags := fl0, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 3, halted := false })
        rfl hd2 rfl (by simp only [stepInstrA64, rZ1, rZ2, hr2_1, hr2_2, htag, hpc8]; rfl) ?_
      refine execCt_noMem_step (st' := { regs := r3, sp := init.sp, pc := pc0 + 16#64, flags := fl, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 4, halted := false })
        rfl hd3 rfl (by simp only [stepInstrA64, rZ0, rZ1, hr3_0, hr3_1, wZ_31, hpc12]; rfl) ?_
      refine execCt_noMem_step (st' := { regs := r3, sp := init.sp, pc := pc0 + 20#64, flags := fl, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 5, halted := false })
        rfl hd4 rfl (by simp only [stepInstrA64, hcond, Bool.false_eq_true, ↓reduceIte, hpc16]) ?_
      refine execCt_noMem_step (st' := { regs := r5, sp := init.sp, pc := pc0 + 24#64, flags := fl, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 6, halted := false })
        rfl hd5 rfl (by simp only [stepInstrA64, hpc20]; rfl) ?_
      refine execCt_noMem_step (st' := stF)
        rfl hd6 rfl (by simp only [stepInstrA64, rZ30, hlr, decide_true]; rfl) (execCt_halted rfl)
    · simp [stF, r5, writeRegZ, regX0]
  · intro hne
    have hcond : evalCond fl .ne = true := by
      simp [fl, evalCond, subFlags64, sub_eq_zero_iff, hne]
    refine ⟨r3, fl, ?_, hr3_0, hcs3⟩
    intro k stF tr hcont
    dsimp only [List.cons_append, List.nil_append]
    refine execCt_noMem_step (st' := { regs := r1, sp := init.sp, pc := pc0 + 4#64, flags := fl0, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 1, halted := false })
      rfl hd0 rfl (by simp only [stepInstrA64]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r2, sp := init.sp, pc := pc0 + 8#64, flags := fl0, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 2, halted := false })
      rfl hd1 rfl (by simp only [stepInstrA64, hpc4]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r3, sp := init.sp, pc := pc0 + 12#64, flags := fl0, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 3, halted := false })
      rfl hd2 rfl (by simp only [stepInstrA64, rZ1, rZ2, hr2_1, hr2_2, htag, hpc8]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r3, sp := init.sp, pc := pc0 + 16#64, flags := fl, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 4, halted := false })
      rfl hd3 rfl (by simp only [stepInstrA64, rZ0, rZ1, hr3_0, hr3_1, wZ_31, hpc12]; rfl) ?_
    refine execCt_noMem_step (st' := { regs := r3, sp := init.sp, pc := pc0 + 28#64, flags := fl, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 5, halted := false })
      rfl hd4 rfl (by simp only [stepInstrA64, hcond, ↓reduceIte, hbr12]) hcont

/-- **Kernel 9 (`a64_http_method_gate`) Guard-Page-Safe & Public-Input CT Refinement**. -/
theorem a64_http_method_gate_sound_auth_ct (auth : MemAuth) (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 23 ≤ fuel) :
    ∃ post tr,
      execA64AbiAuthCtLogged auth a64_http_method_gate_bytes fuel init = some (post, tr) ∧
      execA64AbiAuth auth a64_http_method_gate_bytes fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = httpMethodGateSpec (init.regs regX0) ∧
      post.steps ≤ 23 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post ∧
      tr = httpMethodGateTrace (init.regs regX0) := by
  let m := init.regs regX0 &&& 0xffffffff#64
  let r1 := writeRegZ init.regs ⟨0, by decide⟩ m
  have hr1_0 : r1 regX0 = m := wZ_eq (by decide) _
  have hcs1 : ∀ s ∈ a64CalleeSavedRegs, r1 s = init.regs s :=
    w50_cs_writeZ (fun _ _ => rfl) 0 (by decide) _
  have hStep0 : ∀ k stF tr,
      execA64AuthCtLogged auth a64_http_method_gate_bytes k
        { regs := r1, sp := init.sp, pc := 4#64, flags := A64Flags.zero,
          mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } = some (stF, tr) →
      execA64AuthCtLogged auth a64_http_method_gate_bytes (k + 1) (initA64State init) =
        some (stF, .fetchPc 0#64 :: tr) := fun k stF tr hcont =>
    execCt_noMem_step rfl hm_dec_0 rfl
      (by simp only [stepInstrA64, initA64State, rZ0, wSp_lt (by decide : 0 < 31)]; rfl) hcont
  have ⟨hGetHit, hGetMiss⟩ := hm_check_block auth init r1 A64Flags.zero 4#64 1
    0x4547#16 0x2054#16 1#16 0x20544547#64 rfl hpre hcs1
    hm_dec_4 hm_dec_8 hm_dec_12 hm_dec_16 hm_dec_20 hm_dec_24 hm_dec_28
  cases hg : (m == 0x20544547#64)
  · obtain ⟨r2, fl2, hrun1, hr2_0, hcs2⟩ := hGetMiss (by rw [hr1_0]; exact hg)
    rw [hr1_0] at hr2_0
    have ⟨hPostHit, hPostMiss⟩ := hm_check_block auth init r2 fl2 32#64 6
      0x4f50#16 0x5453#16 2#16 0x54534f50#64 rfl hpre hcs2
      hm_dec_32 hm_dec_36 hm_dec_40 hm_dec_44 hm_dec_48 hm_dec_52 hm_dec_56
    cases hp : (m == 0x54534f50#64)
    · obtain ⟨r3, fl3, hrun2, hr3_0, hcs3⟩ := hPostMiss (by rw [hr2_0]; exact hp)
      rw [hr2_0] at hr3_0
      have ⟨hHeadHit, hHeadMiss⟩ := hm_check_block auth init r3 fl3 60#64 11
        0x4548#16 0x4441#16 3#16 0x44414548#64 rfl hpre hcs3
        hm_dec_60 hm_dec_64 hm_dec_68 hm_dec_72 hm_dec_76 hm_dec_80 hm_dec_84
      cases hh : (m == 0x44414548#64)
      · obtain ⟨r4, fl4, hrun3, hr4_0, hcs4⟩ := hHeadMiss (by rw [hr3_0]; exact hh)
        rw [hr3_0] at hr4_0
        have ⟨hPutHit, hPutMiss⟩ := hm_check_block auth init r4 fl4 88#64 16
          0x5550#16 0x2054#16 4#16 0x20545550#64 rfl hpre hcs4
          hm_dec_88 hm_dec_92 hm_dec_96 hm_dec_100 hm_dec_104 hm_dec_108 hm_dec_112
        cases hpu : (m == 0x20545550#64)
        · obtain ⟨r5, fl5, hrun4, _, hcs5⟩ := hPutMiss (by rw [hr4_0]; exact hpu)
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfuel
          rw [Nat.add_comm]
          let r6 := writeRegZ r5 ⟨0, by decide⟩ (~~~(BitVec.zeroExtend 64 4#16 <<< 0))
          have hcs6 : ∀ s ∈ a64CalleeSavedRegs, r6 s = init.regs s := w50_cs_writeZ hcs5 0 (by decide) _
          have hlr : r6 regLr = init.retAddr := (hcs6 regLr (by simp [a64CalleeSavedRegs, regLr])).trans hpre
          let stF : A64State :=
            { regs := r6, sp := init.sp, pc := init.retAddr, flags := fl5,
              mem := init.mem, retAddr := init.retAddr, steps := 23, halted := true }
          have hTail : execA64AuthCtLogged auth a64_http_method_gate_bytes (k + 2)
              { regs := r5, sp := init.sp, pc := 116#64, flags := fl5,
                mem := init.mem, retAddr := init.retAddr, steps := 21, halted := false } =
              some (stF, [.fetchPc 116#64, .fetchPc 120#64]) := by
            refine execCt_noMem_step (st' := { regs := r6, sp := init.sp, pc := 120#64, flags := fl5, mem := init.mem, retAddr := init.retAddr, steps := 22, halted := false })
              rfl hm_dec_116 rfl (by simp only [stepInstrA64]; rfl) ?_
            refine execCt_noMem_step (st' := stF)
              rfl hm_dec_120 rfl (by simp only [stepInstrA64, rZ30, hlr, decide_true]; rfl) (execCt_halted rfl)
          have hAll := hStep0 (k + 22) stF _ (hrun1 (k + 17) stF _ (hrun2 (k + 12) stF _
            (hrun3 (k + 7) stF _ (hrun4 (k + 2) stF _ hTail))))
          have hFst : execA64AbiAuth auth a64_http_method_gate_bytes (k + 23) init = some stF := by
            rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
          refine ⟨stF, _, hAll, hFst, rfl, ?_, Nat.le_refl 23, rfl, ⟨hcs6, rfl⟩, ?_⟩
          · have hr6x0 : stF.regs regX0 = ~~~4#64 := by simp [stF, r6, writeRegZ, regX0]
            rw [hr6x0]; simp [httpMethodGateSpec, m, hg, hp, hh, hpu]
          · simp [httpMethodGateTrace, m, hg, hp, hh, hpu]
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfuel
          rw [Nat.add_comm]
          obtain ⟨post, hex, hhalt, hx0, hst, hmem, hcs⟩ := hPutHit (by rw [hr4_0]; exact hpu) (k + 7) (by omega)
          have hAll := hStep0 (k + 22) post _ (hrun1 (k + 17) post _ (hrun2 (k + 12) post _ (hrun3 (k + 7) post _ hex)))
          have hFst : execA64AbiAuth auth a64_http_method_gate_bytes (k + 23) init = some post := by
            rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
          refine ⟨post, _, hAll, hFst, hhalt, ?_, by omega, hmem, hcs, ?_⟩
          · simp [hx0, httpMethodGateSpec, m, hg, hp, hh, hpu]
          · simp [httpMethodGateTrace, m, hg, hp, hh, hpu]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfuel
        rw [Nat.add_comm]
        obtain ⟨post, hex, hhalt, hx0, hst, hmem, hcs⟩ := hHeadHit (by rw [hr3_0]; exact hh) (k + 12) (by omega)
        have hAll := hStep0 (k + 22) post _ (hrun1 (k + 17) post _ (hrun2 (k + 12) post _ hex))
        have hFst : execA64AbiAuth auth a64_http_method_gate_bytes (k + 23) init = some post := by
          rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
        refine ⟨post, _, hAll, hFst, hhalt, ?_, by omega, hmem, hcs, ?_⟩
        · simp [hx0, httpMethodGateSpec, m, hg, hp, hh]
        · simp [httpMethodGateTrace, m, hg, hp, hh]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfuel
      rw [Nat.add_comm]
      obtain ⟨post, hex, hhalt, hx0, hst, hmem, hcs⟩ := hPostHit (by rw [hr2_0]; exact hp) (k + 17) (by omega)
      have hAll := hStep0 (k + 22) post _ (hrun1 (k + 17) post _ hex)
      have hFst : execA64AbiAuth auth a64_http_method_gate_bytes (k + 23) init = some post := by
        rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
      refine ⟨post, _, hAll, hFst, hhalt, ?_, by omega, hmem, hcs, ?_⟩
      · simp [hx0, httpMethodGateSpec, m, hg, hp]
      · simp [httpMethodGateTrace, m, hg, hp]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfuel
    rw [Nat.add_comm]
    obtain ⟨post, hex, hhalt, hx0, hst, hmem, hcs⟩ := hGetHit (by rw [hr1_0]; exact hg) (k + 22) (by omega)
    have hAll := hStep0 (k + 22) post _ hex
    have hFst : execA64AbiAuth auth a64_http_method_gate_bytes (k + 23) init = some post := by
      rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
    refine ⟨post, _, hAll, hFst, hhalt, ?_, by omega, hmem, hcs, ?_⟩
    · simp [hx0, httpMethodGateSpec, m, hg]
    · simp [httpMethodGateTrace, m, hg]

theorem a64_http_method_gate_ct_public_independent (auth1 auth2 : MemAuth)
    (init1 init2 : A64AbiInit) (fuel1 fuel2 : Nat)
    (hpre1 : a64AbiPrecond init1) (hpre2 : a64AbiPrecond init2)
    (hf1 : 23 ≤ fuel1) (hf2 : 23 ≤ fuel2)
    (hpub : (init1.regs regX0 &&& 0xffffffff#64) = (init2.regs regX0 &&& 0xffffffff#64)) :
    (execA64AbiAuthCtLogged auth1 a64_http_method_gate_bytes fuel1 init1).map Prod.snd =
    (execA64AbiAuthCtLogged auth2 a64_http_method_gate_bytes fuel2 init2).map Prod.snd := by
  obtain ⟨_, tr1, he1, _, _, _, _, _, _, ht1⟩ := a64_http_method_gate_sound_auth_ct auth1 init1 fuel1 hpre1 hf1
  obtain ⟨_, tr2, he2, _, _, _, _, _, _, ht2⟩ := a64_http_method_gate_sound_auth_ct auth2 init2 fuel2 hpre2 hf2
  rw [he1, he2]; simp only [Option.map_some, ht1, ht2, httpMethodGateTrace, hpub]

theorem a64_http_method_gate_kats :
    httpMethodGateSpec 0x20544547#64 = 1#64 ∧
    httpMethodGateSpec 0x54534f50#64 = 2#64 ∧
    httpMethodGateSpec 0x44414548#64 = 3#64 ∧
    httpMethodGateSpec 0x20545550#64 = 4#64 ∧
    httpMethodGateSpec 0x4c495645#64 = ~~~4#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## 7. Kernel 10: `a64_dns_hdr_gate` (22 words = 88 B, Bounded `≤ 14` Steps) -/

/-- Portable RFC 1035 12-byte DNS query-header gate spec (`0 / -1 / -2 / -3 / -4`). -/
def dnsHdrGateSpec (len flags qdcount ancount : BitVec 64) : BitVec 64 :=
  if len.toNat < 12 then ~~~0#64
  else if 512 < len.toNat then ~~~0#64
  else if (flags &&& 0x8000#64) != 0#64 then ~~~1#64
  else if (flags &&& 0x7800#64) != 0#64 then ~~~2#64
  else if qdcount == 0#64 then ~~~3#64
  else if 4 < qdcount.toNat then ~~~3#64
  else if ancount != 0#64 then ~~~3#64
  else 0#64

/-- Instruction-derived CT trace for `a64_dns_hdr_gate` (depends strictly on `(len, flags, qdcount, ancount)`). -/
def dnsHdrGateTrace (len flags qdcount ancount : BitVec 64) : List A64CtEvent :=
  if len.toNat < 12 then
    [.fetchPc 0#64, .fetchPc 4#64, .fetchPc 56#64, .fetchPc 60#64]
  else if 512 < len.toNat then
    [.fetchPc 0#64, .fetchPc 4#64, .fetchPc 8#64, .fetchPc 12#64, .fetchPc 56#64, .fetchPc 60#64]
  else if (flags &&& 0x8000#64) != 0#64 then
    [.fetchPc 0#64, .fetchPc 4#64, .fetchPc 8#64, .fetchPc 12#64, .fetchPc 16#64, .fetchPc 20#64,
     .fetchPc 64#64, .fetchPc 68#64]
  else if (flags &&& 0x7800#64) != 0#64 then
    [.fetchPc 0#64, .fetchPc 4#64, .fetchPc 8#64, .fetchPc 12#64, .fetchPc 16#64, .fetchPc 20#64,
     .fetchPc 24#64, .fetchPc 28#64, .fetchPc 72#64, .fetchPc 76#64]
  else if qdcount == 0#64 then
    [.fetchPc 0#64, .fetchPc 4#64, .fetchPc 8#64, .fetchPc 12#64, .fetchPc 16#64, .fetchPc 20#64,
     .fetchPc 24#64, .fetchPc 28#64, .fetchPc 32#64, .fetchPc 80#64, .fetchPc 84#64]
  else if 4 < qdcount.toNat then
    [.fetchPc 0#64, .fetchPc 4#64, .fetchPc 8#64, .fetchPc 12#64, .fetchPc 16#64, .fetchPc 20#64,
     .fetchPc 24#64, .fetchPc 28#64, .fetchPc 32#64, .fetchPc 36#64, .fetchPc 40#64,
     .fetchPc 80#64, .fetchPc 84#64]
  else if ancount != 0#64 then
    [.fetchPc 0#64, .fetchPc 4#64, .fetchPc 8#64, .fetchPc 12#64, .fetchPc 16#64, .fetchPc 20#64,
     .fetchPc 24#64, .fetchPc 28#64, .fetchPc 32#64, .fetchPc 36#64, .fetchPc 40#64, .fetchPc 44#64,
     .fetchPc 80#64, .fetchPc 84#64]
  else
    a64LinearTrace 14

/-- Exact 22 ARM64 machine words emitted by `emit_a64_dns_hdr_gate` (verified with `llvm-mc 21.1.8`). -/
def a64_dns_hdr_gate_words : List UInt32 :=
  [ 0xf100301f, 0x540001a3, 0xf108001f, 0x54000168,
    0x92710024, 0xb5000164, 0x92750c24, 0xb5000164,
    0xb4000182, 0xf100105f, 0x54000148, 0xb5000123,
    0xd2800000, 0xd65f03c0,
    0x92800000, 0xd65f03c0,
    0x92800020, 0xd65f03c0,
    0x92800040, 0xd65f03c0,
    0x92800060, 0xd65f03c0 ]

def a64_dns_hdr_gate_bytes : List UInt8 := wordsToLeBytes a64_dns_hdr_gate_words

theorem a64_dns_hdr_gate_validates :
    validateA64Words a64_dns_hdr_gate_words = true ∧ checkBytesNoMemB a64_dns_hdr_gate_bytes = true :=
  ⟨rfl, rfl⟩

private theorem dh_dec_0  : fetchDecodeA64 a64_dns_hdr_gate_bytes 0  = some (.subsImm ⟨31, by decide⟩ ⟨0, by decide⟩ 12#12) := rfl
private theorem dh_dec_4  : fetchDecodeA64 a64_dns_hdr_gate_bytes 4  = some (.bCond .lo 13#19) := rfl
private theorem dh_dec_8  : fetchDecodeA64 a64_dns_hdr_gate_bytes 8  = some (.subsImm ⟨31, by decide⟩ ⟨0, by decide⟩ 512#12) := rfl
private theorem dh_dec_12 : fetchDecodeA64 a64_dns_hdr_gate_bytes 12 = some (.bCond .hi 11#19) := rfl
private theorem dh_dec_16 : fetchDecodeA64 a64_dns_hdr_gate_bytes 16 = some (.andImm ⟨4, by decide⟩ ⟨1, by decide⟩ 0x8000#64) := rfl
private theorem dh_dec_20 : fetchDecodeA64 a64_dns_hdr_gate_bytes 20 = some (.cbnz ⟨4, by decide⟩ 11#19) := rfl
private theorem dh_dec_24 : fetchDecodeA64 a64_dns_hdr_gate_bytes 24 = some (.andImm ⟨4, by decide⟩ ⟨1, by decide⟩ 0x7800#64) := rfl
private theorem dh_dec_28 : fetchDecodeA64 a64_dns_hdr_gate_bytes 28 = some (.cbnz ⟨4, by decide⟩ 11#19) := rfl
private theorem dh_dec_32 : fetchDecodeA64 a64_dns_hdr_gate_bytes 32 = some (.cbz ⟨2, by decide⟩ 12#19) := rfl
private theorem dh_dec_36 : fetchDecodeA64 a64_dns_hdr_gate_bytes 36 = some (.subsImm ⟨31, by decide⟩ ⟨2, by decide⟩ 4#12) := rfl
private theorem dh_dec_40 : fetchDecodeA64 a64_dns_hdr_gate_bytes 40 = some (.bCond .hi 10#19) := rfl
private theorem dh_dec_44 : fetchDecodeA64 a64_dns_hdr_gate_bytes 44 = some (.cbnz ⟨3, by decide⟩ 9#19) := rfl
private theorem dh_dec_48 : fetchDecodeA64 a64_dns_hdr_gate_bytes 48 = some (.movz ⟨0, by decide⟩ 0#16 0) := rfl
private theorem dh_dec_52 : fetchDecodeA64 a64_dns_hdr_gate_bytes 52 = some (.ret ⟨30, by decide⟩) := rfl
private theorem dh_dec_56 : fetchDecodeA64 a64_dns_hdr_gate_bytes 56 = some (.movn ⟨0, by decide⟩ 0#16 0) := rfl
private theorem dh_dec_60 : fetchDecodeA64 a64_dns_hdr_gate_bytes 60 = some (.ret ⟨30, by decide⟩) := rfl
private theorem dh_dec_64 : fetchDecodeA64 a64_dns_hdr_gate_bytes 64 = some (.movn ⟨0, by decide⟩ 1#16 0) := rfl
private theorem dh_dec_68 : fetchDecodeA64 a64_dns_hdr_gate_bytes 68 = some (.ret ⟨30, by decide⟩) := rfl
private theorem dh_dec_72 : fetchDecodeA64 a64_dns_hdr_gate_bytes 72 = some (.movn ⟨0, by decide⟩ 2#16 0) := rfl
private theorem dh_dec_76 : fetchDecodeA64 a64_dns_hdr_gate_bytes 76 = some (.ret ⟨30, by decide⟩) := rfl
private theorem dh_dec_80 : fetchDecodeA64 a64_dns_hdr_gate_bytes 80 = some (.movn ⟨0, by decide⟩ 3#16 0) := rfl
private theorem dh_dec_84 : fetchDecodeA64 a64_dns_hdr_gate_bytes 84 = some (.ret ⟨30, by decide⟩) := rfl

private theorem evalCond_lo_sub (a b : BitVec 64) :
    evalCond (subFlags64 a b) .lo = decide (a.toNat < b.toNat) := by
  simp only [evalCond, subFlags64]
  by_cases h : a.toNat < b.toNat
  · simp [h, show ¬(a.toNat ≥ b.toNat) by omega]
  · simp [h, show a.toNat ≥ b.toNat by omega]

private theorem evalCond_hi_sub (a b : BitVec 64) :
    evalCond (subFlags64 a b) .hi = decide (b.toNat < a.toNat) := by
  simp only [evalCond, subFlags64, sub_eq_zero_iff]
  by_cases h : b.toNat < a.toNat
  · have hne : a ≠ b := fun heq => by subst heq; omega
    simp [h, show a.toNat ≥ b.toNat by omega, beq_false_of_ne hne]
  · by_cases heq : a = b
    · subst heq; simp
    · have hlt : a.toNat < b.toNat := by
        have hne : a.toNat ≠ b.toNat := fun hn => heq (BitVec.eq_of_toNat_eq hn)
        omega
      simp [h, show ¬(a.toNat ≥ b.toNat) by omega]

private theorem dh_epilogue_movn (auth : MemAuth) (init : A64AbiInit)
    (regs : A64RegFile) (fl : A64Flags) (pc0 : BitVec 64) (steps0 : Nat) (imm : BitVec 16)
    (hpre : a64AbiPrecond init)
    (hcs : ∀ s ∈ a64CalleeSavedRegs, regs s = init.regs s)
    (hd0 : fetchDecodeA64 a64_dns_hdr_gate_bytes pc0.toNat = some (.movn ⟨0, by decide⟩ imm 0))
    (hd1 : fetchDecodeA64 a64_dns_hdr_gate_bytes (pc0 + 4#64).toNat = some (.ret ⟨30, by decide⟩))
    (fuel : Nat) (hf : 2 ≤ fuel) :
    ∃ post,
      execA64AuthCtLogged auth a64_dns_hdr_gate_bytes fuel
        { regs := regs, sp := init.sp, pc := pc0, flags := fl,
          mem := init.mem, retAddr := init.retAddr, steps := steps0, halted := false } =
        some (post, [.fetchPc pc0, .fetchPc (pc0 + 4#64)]) ∧
      post.halted = true ∧
      post.regs regX0 = ~~~(BitVec.zeroExtend 64 imm) ∧
      post.steps = steps0 + 2 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hf
  rw [Nat.add_comm]
  let r' := writeRegZ regs ⟨0, by decide⟩ (~~~(BitVec.zeroExtend 64 imm <<< 0))
  have hcs' : ∀ s ∈ a64CalleeSavedRegs, r' s = init.regs s := w50_cs_writeZ hcs 0 (by decide) _
  have hlr : r' regLr = init.retAddr := (hcs' regLr (by simp [a64CalleeSavedRegs, regLr])).trans hpre
  let stF : A64State :=
    { regs := r', sp := init.sp, pc := init.retAddr, flags := fl,
      mem := init.mem, retAddr := init.retAddr, steps := steps0 + 2, halted := true }
  refine ⟨stF, ?_, rfl, ?_, rfl, rfl, ⟨hcs', rfl⟩⟩
  · refine execCt_noMem_step (st' := { regs := r', sp := init.sp, pc := pc0 + 4#64, flags := fl, mem := init.mem, retAddr := init.retAddr, steps := steps0 + 1, halted := false })
      rfl hd0 rfl (by simp only [stepInstrA64]; rfl) ?_
    refine execCt_noMem_step (st' := stF)
      rfl hd1 rfl (by simp only [stepInstrA64, rZ30, hlr, decide_true]; rfl) (execCt_halted rfl)
  · simp [stF, r', writeRegZ, regX0]

/-- **Kernel 10 (`a64_dns_hdr_gate`) Guard-Page-Safe & Public-Input CT Refinement**. -/
theorem a64_dns_hdr_gate_sound_auth_ct (auth : MemAuth) (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 14 ≤ fuel) :
    ∃ post tr,
      execA64AbiAuthCtLogged auth a64_dns_hdr_gate_bytes fuel init = some (post, tr) ∧
      execA64AbiAuth auth a64_dns_hdr_gate_bytes fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = dnsHdrGateSpec (init.regs regX0) (init.regs regX1)
        (init.regs regX2) (init.regs regX3) ∧
      post.steps ≤ 14 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post ∧
      tr = dnsHdrGateTrace (init.regs regX0) (init.regs regX1)
        (init.regs regX2) (init.regs regX3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hfuel
  rw [Nat.add_comm]
  let len := init.regs regX0
  let flags := init.regs regX1
  let qd := init.regs regX2
  let an := init.regs regX3
  let fl0 := subFlags64 len 12#64
  have hcs0 : ∀ s ∈ a64CalleeSavedRegs, init.regs s = init.regs s := fun _ _ => rfl
  have hS0 : ∀ m stF tr,
      execA64AuthCtLogged auth a64_dns_hdr_gate_bytes m
        { regs := init.regs, sp := init.sp, pc := 4#64, flags := fl0,
          mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } = some (stF, tr) →
      execA64AuthCtLogged auth a64_dns_hdr_gate_bytes (m + 1) (initA64State init) =
        some (stF, .fetchPc 0#64 :: tr) := fun _ _ _ hcont =>
    execCt_noMem_step rfl dh_dec_0 rfl (by simp only [stepInstrA64, initA64State, rSp0, wZ_31]; rfl) hcont
  by_cases hlt12 : len.toNat < 12
  · have hc0 : evalCond fl0 .lo = true := by rw [evalCond_lo_sub]; simp [hlt12]
    obtain ⟨post, hex, hh, hx0, hst, hmem, hcs⟩ :=
      dh_epilogue_movn auth init init.regs fl0 56#64 2 0#16 hpre hcs0 dh_dec_56 dh_dec_60 (k + 12) (by omega)
    have hAll : execA64AuthCtLogged auth a64_dns_hdr_gate_bytes (k + 14) (initA64State init) =
        some (post, [.fetchPc 0#64, .fetchPc 4#64, .fetchPc 56#64, .fetchPc 60#64]) := by
      apply hS0 (k + 13)
      apply execCt_noMem_step rfl dh_dec_4 rfl (by simp only [stepInstrA64, hc0, ↓reduceIte]; rfl)
      exact hex
    have hFst : execA64AbiAuth auth a64_dns_hdr_gate_bytes (k + 14) init = some post := by
      rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
    refine ⟨post, _, hAll, hFst, hh, ?_, by omega, hmem, hcs, ?_⟩
    · simp [hx0, dnsHdrGateSpec, len, hlt12]
    · simp [dnsHdrGateTrace, len, hlt12]
  · have hc0 : evalCond fl0 .lo = false := by rw [evalCond_lo_sub]; simp [hlt12]
    let fl1 := subFlags64 len 512#64
    have hS012 : ∀ m stF tr,
        execA64AuthCtLogged auth a64_dns_hdr_gate_bytes m
          { regs := init.regs, sp := init.sp, pc := 12#64, flags := fl1,
            mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false } = some (stF, tr) →
        execA64AuthCtLogged auth a64_dns_hdr_gate_bytes (m + 3) (initA64State init) =
          some (stF, .fetchPc 0#64 :: .fetchPc 4#64 :: .fetchPc 8#64 :: tr) := fun m _ _ hcont => by
      apply hS0 (m + 2)
      apply execCt_noMem_step rfl dh_dec_4 rfl (by simp only [stepInstrA64, hc0, Bool.false_eq_true, ↓reduceIte]; rfl)
      apply execCt_noMem_step rfl dh_dec_8 rfl (by simp only [stepInstrA64, rSp0, wZ_31]; rfl)
      exact hcont
    by_cases hgt512 : 512 < len.toNat
    · have hc1 : evalCond fl1 .hi = true := by rw [evalCond_hi_sub]; simp [hgt512]
      obtain ⟨post, hex, hh, hx0, hst, hmem, hcs⟩ :=
        dh_epilogue_movn auth init init.regs fl1 56#64 4 0#16 hpre hcs0 dh_dec_56 dh_dec_60 (k + 10) (by omega)
      have hAll : execA64AuthCtLogged auth a64_dns_hdr_gate_bytes (k + 14) (initA64State init) =
          some (post, [.fetchPc 0#64, .fetchPc 4#64, .fetchPc 8#64, .fetchPc 12#64,
                       .fetchPc 56#64, .fetchPc 60#64]) := by
        apply hS012 (k + 11)
        apply execCt_noMem_step rfl dh_dec_12 rfl (by simp only [stepInstrA64, hc1, ↓reduceIte]; rfl)
        exact hex
      have hFst : execA64AbiAuth auth a64_dns_hdr_gate_bytes (k + 14) init = some post := by
        rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
      refine ⟨post, _, hAll, hFst, hh, ?_, by omega, hmem, hcs, ?_⟩
      · simp [hx0, dnsHdrGateSpec, len, hlt12, hgt512]
      · simp [dnsHdrGateTrace, len, hlt12, hgt512]
    · have hc1 : evalCond fl1 .hi = false := by rw [evalCond_hi_sub]; simp [hgt512]
      let r1 := writeRegZ init.regs ⟨4, by decide⟩ (flags &&& 0x8000#64)
      have hcs1 : ∀ s ∈ a64CalleeSavedRegs, r1 s = init.regs s := w50_cs_writeZ hcs0 4 (by decide) _
      have hr1_4 : r1 regX4 = flags &&& 0x8000#64 := by simp [r1, writeRegZ, regX4]
      have hr1_1 : r1 regX1 = flags := by simp [r1, writeRegZ, regX1, flags]
      have hS01234 : ∀ m stF tr,
          execA64AuthCtLogged auth a64_dns_hdr_gate_bytes m
            { regs := r1, sp := init.sp, pc := 20#64, flags := fl1,
              mem := init.mem, retAddr := init.retAddr, steps := 5, halted := false } = some (stF, tr) →
          execA64AuthCtLogged auth a64_dns_hdr_gate_bytes (m + 5) (initA64State init) =
            some (stF, .fetchPc 0#64 :: .fetchPc 4#64 :: .fetchPc 8#64 :: .fetchPc 12#64 :: .fetchPc 16#64 :: tr) :=
        fun m _ _ hcont => by
          apply hS012 (m + 2)
          apply execCt_noMem_step rfl dh_dec_12 rfl (by simp only [stepInstrA64, hc1, Bool.false_eq_true, ↓reduceIte]; rfl)
          apply execCt_noMem_step rfl dh_dec_16 rfl (by simp only [stepInstrA64, rZ1, wSp_lt (by decide : 4 < 31)]; rfl)
          exact hcont
      cases hqr : ((flags &&& 0x8000#64) != 0#64)
      · let r2 := writeRegZ r1 ⟨4, by decide⟩ (flags &&& 0x7800#64)
        have hcs2 : ∀ s ∈ a64CalleeSavedRegs, r2 s = init.regs s := w50_cs_writeZ hcs1 4 (by decide) _
        have hr2_4 : r2 regX4 = flags &&& 0x7800#64 := by simp [r2, writeRegZ, regX4]
        have hr2_2 : r2 regX2 = qd := by simp [r2, r1, writeRegZ, regX2, qd]
        have hr2_3 : r2 regX3 = an := by simp [r2, r1, writeRegZ, regX3, an]
        have hS06 : ∀ m stF tr,
            execA64AuthCtLogged auth a64_dns_hdr_gate_bytes m
              { regs := r2, sp := init.sp, pc := 28#64, flags := fl1,
                mem := init.mem, retAddr := init.retAddr, steps := 7, halted := false } = some (stF, tr) →
            execA64AuthCtLogged auth a64_dns_hdr_gate_bytes (m + 7) (initA64State init) =
              some (stF, .fetchPc 0#64 :: .fetchPc 4#64 :: .fetchPc 8#64 :: .fetchPc 12#64 ::
                         .fetchPc 16#64 :: .fetchPc 20#64 :: .fetchPc 24#64 :: tr) :=
          fun m _ _ hcont => by
            apply hS01234 (m + 2)
            apply execCt_noMem_step rfl dh_dec_20 rfl (by
              simp only [stepInstrA64, rZ4, hr1_4, hqr, Bool.false_eq_true, ↓reduceIte]; rfl)
            apply execCt_noMem_step rfl dh_dec_24 rfl (by
              simp only [stepInstrA64, rZ1, hr1_1, wSp_lt (by decide : 4 < 31)]; rfl)
            exact hcont
        cases hop : ((flags &&& 0x7800#64) != 0#64)
        · cases hqd0 : (qd == 0#64)
          · let fl2 := subFlags64 qd 4#64
            have hS09 : ∀ m stF tr,
                execA64AuthCtLogged auth a64_dns_hdr_gate_bytes m
                  { regs := r2, sp := init.sp, pc := 40#64, flags := fl2,
                    mem := init.mem, retAddr := init.retAddr, steps := 10, halted := false } = some (stF, tr) →
                execA64AuthCtLogged auth a64_dns_hdr_gate_bytes (m + 10) (initA64State init) =
                  some (stF, .fetchPc 0#64 :: .fetchPc 4#64 :: .fetchPc 8#64 :: .fetchPc 12#64 ::
                             .fetchPc 16#64 :: .fetchPc 20#64 :: .fetchPc 24#64 :: .fetchPc 28#64 ::
                             .fetchPc 32#64 :: .fetchPc 36#64 :: tr) :=
              fun m _ _ hcont => by
                apply hS06 (m + 3)
                apply execCt_noMem_step rfl dh_dec_28 rfl (by
                  simp only [stepInstrA64, rZ4, hr2_4, hop, Bool.false_eq_true, ↓reduceIte]; rfl)
                apply execCt_noMem_step rfl dh_dec_32 rfl (by
                  simp only [stepInstrA64, rZ2, hr2_2, hqd0, Bool.false_eq_true, ↓reduceIte]; rfl)
                apply execCt_noMem_step rfl dh_dec_36 rfl (by
                  simp only [stepInstrA64, rSp2, hr2_2, wZ_31]; rfl)
                exact hcont
            by_cases hqd4 : 4 < qd.toNat
            · have hc2 : evalCond fl2 .hi = true := by rw [evalCond_hi_sub]; simp [hqd4]
              obtain ⟨post, hex, hh, hx0, hst, hmem, hcs⟩ :=
                dh_epilogue_movn auth init r2 fl2 80#64 11 3#16 hpre hcs2 dh_dec_80 dh_dec_84 (k + 3) (by omega)
              have hAll : execA64AuthCtLogged auth a64_dns_hdr_gate_bytes (k + 14) (initA64State init) =
                  some (post, [.fetchPc 0#64, .fetchPc 4#64, .fetchPc 8#64, .fetchPc 12#64,
                               .fetchPc 16#64, .fetchPc 20#64, .fetchPc 24#64, .fetchPc 28#64,
                               .fetchPc 32#64, .fetchPc 36#64, .fetchPc 40#64,
                               .fetchPc 80#64, .fetchPc 84#64]) := by
                apply hS09 (k + 4)
                apply execCt_noMem_step rfl dh_dec_40 rfl (by simp only [stepInstrA64, hc2, ↓reduceIte]; rfl)
                exact hex
              have hFst : execA64AbiAuth auth a64_dns_hdr_gate_bytes (k + 14) init = some post := by
                rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
              refine ⟨post, _, hAll, hFst, hh, ?_, by omega, hmem, hcs, ?_⟩
              · simp [hx0, dnsHdrGateSpec, len, flags, qd, hlt12, hgt512, hqr, hop, hqd0, hqd4]
              · simp [dnsHdrGateTrace, len, flags, qd, hlt12, hgt512, hqr, hop, hqd0, hqd4]
            · have hc2 : evalCond fl2 .hi = false := by rw [evalCond_hi_sub]; simp [hqd4]
              cases han : (an != 0#64)
              · let r3 := writeRegZ r2 ⟨0, by decide⟩ (BitVec.zeroExtend 64 0#16 <<< 0)
                have hcs3 : ∀ s ∈ a64CalleeSavedRegs, r3 s = init.regs s := w50_cs_writeZ hcs2 0 (by decide) _
                have hlr : r3 regLr = init.retAddr := (hcs3 regLr (by simp [a64CalleeSavedRegs, regLr])).trans hpre
                let stF : A64State :=
                  { regs := r3, sp := init.sp, pc := init.retAddr, flags := fl2,
                    mem := init.mem, retAddr := init.retAddr, steps := 14, halted := true }
                have hAll : execA64AuthCtLogged auth a64_dns_hdr_gate_bytes (k + 14) (initA64State init) =
                    some (stF, a64LinearTrace 14) := by
                  dsimp only [a64LinearTrace, a64LinearTraceAux]
                  apply hS09 (k + 4)
                  refine execCt_noMem_step (st' := { regs := r2, sp := init.sp, pc := 44#64, flags := fl2, mem := init.mem, retAddr := init.retAddr, steps := 11, halted := false })
                    rfl dh_dec_40 rfl (by simp only [stepInstrA64, hc2, Bool.false_eq_true, ↓reduceIte]; rfl) ?_
                  refine execCt_noMem_step (st' := { regs := r2, sp := init.sp, pc := 48#64, flags := fl2, mem := init.mem, retAddr := init.retAddr, steps := 12, halted := false })
                    rfl dh_dec_44 rfl (by simp only [stepInstrA64, rZ3, hr2_3, han, Bool.false_eq_true, ↓reduceIte]; rfl) ?_
                  refine execCt_noMem_step (st' := { regs := r3, sp := init.sp, pc := 52#64, flags := fl2, mem := init.mem, retAddr := init.retAddr, steps := 13, halted := false })
                    rfl dh_dec_48 rfl (by simp only [stepInstrA64]; rfl) ?_
                  refine execCt_noMem_step (st' := stF)
                    rfl dh_dec_52 rfl (by simp only [stepInstrA64, rZ30, hlr, decide_true]; rfl) (execCt_halted rfl)
                have hFst : execA64AbiAuth auth a64_dns_hdr_gate_bytes (k + 14) init = some stF := by
                  rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
                refine ⟨stF, _, hAll, hFst, rfl, ?_, Nat.le_refl 14, rfl, ⟨hcs3, rfl⟩, ?_⟩
                · have hr3x0 : stF.regs regX0 = 0#64 := by simp [stF, r3, writeRegZ, regX0]
                  rw [hr3x0]; simp [dnsHdrGateSpec, len, flags, qd, an, hlt12, hgt512, hqr, hop, hqd0, hqd4, han]
                · simp [dnsHdrGateTrace, len, flags, qd, an, hlt12, hgt512, hqr, hop, hqd0, hqd4, han]
              · obtain ⟨post, hex, hh, hx0, hst, hmem, hcs⟩ :=
                  dh_epilogue_movn auth init r2 fl2 80#64 12 3#16 hpre hcs2 dh_dec_80 dh_dec_84 (k + 2) (by omega)
                have hAll : execA64AuthCtLogged auth a64_dns_hdr_gate_bytes (k + 14) (initA64State init) =
                    some (post, [.fetchPc 0#64, .fetchPc 4#64, .fetchPc 8#64, .fetchPc 12#64,
                                 .fetchPc 16#64, .fetchPc 20#64, .fetchPc 24#64, .fetchPc 28#64,
                                 .fetchPc 32#64, .fetchPc 36#64, .fetchPc 40#64, .fetchPc 44#64,
                                 .fetchPc 80#64, .fetchPc 84#64]) := by
                  apply hS09 (k + 4)
                  apply execCt_noMem_step rfl dh_dec_40 rfl (by simp only [stepInstrA64, hc2, Bool.false_eq_true, ↓reduceIte]; rfl)
                  apply execCt_noMem_step rfl dh_dec_44 rfl (by simp only [stepInstrA64, rZ3, hr2_3, han, ↓reduceIte]; rfl)
                  exact hex
                have hFst : execA64AbiAuth auth a64_dns_hdr_gate_bytes (k + 14) init = some post := by
                  rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
                refine ⟨post, _, hAll, hFst, hh, ?_, by omega, hmem, hcs, ?_⟩
                · simp [hx0, dnsHdrGateSpec, len, flags, qd, an, hlt12, hgt512, hqr, hop, hqd0, hqd4, han]
                · simp [dnsHdrGateTrace, len, flags, qd, an, hlt12, hgt512, hqr, hop, hqd0, hqd4, han]
          · obtain ⟨post, hex, hh, hx0, hst, hmem, hcs⟩ :=
              dh_epilogue_movn auth init r2 fl1 80#64 9 3#16 hpre hcs2 dh_dec_80 dh_dec_84 (k + 5) (by omega)
            have hAll : execA64AuthCtLogged auth a64_dns_hdr_gate_bytes (k + 14) (initA64State init) =
                some (post, [.fetchPc 0#64, .fetchPc 4#64, .fetchPc 8#64, .fetchPc 12#64,
                             .fetchPc 16#64, .fetchPc 20#64, .fetchPc 24#64, .fetchPc 28#64,
                             .fetchPc 32#64, .fetchPc 80#64, .fetchPc 84#64]) := by
              apply hS06 (k + 7)
              apply execCt_noMem_step rfl dh_dec_28 rfl (by
                simp only [stepInstrA64, rZ4, hr2_4, hop, Bool.false_eq_true, ↓reduceIte]; rfl)
              apply execCt_noMem_step rfl dh_dec_32 rfl (by
                simp only [stepInstrA64, rZ2, hr2_2, hqd0, ↓reduceIte]; rfl)
              exact hex
            have hFst : execA64AbiAuth auth a64_dns_hdr_gate_bytes (k + 14) init = some post := by
              rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
            refine ⟨post, _, hAll, hFst, hh, ?_, by omega, hmem, hcs, ?_⟩
            · simp [hx0, dnsHdrGateSpec, len, flags, qd, hlt12, hgt512, hqr, hop, hqd0]
            · simp [dnsHdrGateTrace, len, flags, qd, hlt12, hgt512, hqr, hop, hqd0]
        · obtain ⟨post, hex, hh, hx0, hst, hmem, hcs⟩ :=
            dh_epilogue_movn auth init r2 fl1 72#64 8 2#16 hpre hcs2 dh_dec_72 dh_dec_76 (k + 6) (by omega)
          have hAll : execA64AuthCtLogged auth a64_dns_hdr_gate_bytes (k + 14) (initA64State init) =
              some (post, [.fetchPc 0#64, .fetchPc 4#64, .fetchPc 8#64, .fetchPc 12#64,
                           .fetchPc 16#64, .fetchPc 20#64, .fetchPc 24#64, .fetchPc 28#64,
                           .fetchPc 72#64, .fetchPc 76#64]) := by
            apply hS06 (k + 7)
            apply execCt_noMem_step rfl dh_dec_28 rfl (by
              simp only [stepInstrA64, rZ4, hr2_4, hop, ↓reduceIte]; rfl)
            exact hex
          have hFst : execA64AbiAuth auth a64_dns_hdr_gate_bytes (k + 14) init = some post := by
            rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
          refine ⟨post, _, hAll, hFst, hh, ?_, by omega, hmem, hcs, ?_⟩
          · simp [hx0, dnsHdrGateSpec, len, flags, hlt12, hgt512, hqr, hop]
          · simp [dnsHdrGateTrace, len, flags, hlt12, hgt512, hqr, hop]
      · obtain ⟨post, hex, hh, hx0, hst, hmem, hcs⟩ :=
          dh_epilogue_movn auth init r1 fl1 64#64 6 1#16 hpre hcs1 dh_dec_64 dh_dec_68 (k + 8) (by omega)
        have hAll : execA64AuthCtLogged auth a64_dns_hdr_gate_bytes (k + 14) (initA64State init) =
            some (post, [.fetchPc 0#64, .fetchPc 4#64, .fetchPc 8#64, .fetchPc 12#64,
                         .fetchPc 16#64, .fetchPc 20#64, .fetchPc 64#64, .fetchPc 68#64]) := by
          apply hS01234 (k + 9)
          apply execCt_noMem_step rfl dh_dec_20 rfl (by
            simp only [stepInstrA64, rZ4, hr1_4, hqr, ↓reduceIte]; rfl)
          exact hex
        have hFst : execA64AbiAuth auth a64_dns_hdr_gate_bytes (k + 14) init = some post := by
          rw [← execA64AbiAuthCtLogged_fst, execA64AbiAuthCtLogged, hAll]; rfl
        refine ⟨post, _, hAll, hFst, hh, ?_, by omega, hmem, hcs, ?_⟩
        · simp [hx0, dnsHdrGateSpec, len, flags, hlt12, hgt512, hqr]
        · simp [dnsHdrGateTrace, len, flags, hlt12, hgt512, hqr]

theorem a64_dns_hdr_gate_ct_public_independent (auth1 auth2 : MemAuth)
    (init1 init2 : A64AbiInit) (fuel1 fuel2 : Nat)
    (hpre1 : a64AbiPrecond init1) (hpre2 : a64AbiPrecond init2)
    (hf1 : 14 ≤ fuel1) (hf2 : 14 ≤ fuel2)
    (h0 : init1.regs regX0 = init2.regs regX0)
    (h1 : init1.regs regX1 = init2.regs regX1)
    (h2 : init1.regs regX2 = init2.regs regX2)
    (h3 : init1.regs regX3 = init2.regs regX3) :
    (execA64AbiAuthCtLogged auth1 a64_dns_hdr_gate_bytes fuel1 init1).map Prod.snd =
    (execA64AbiAuthCtLogged auth2 a64_dns_hdr_gate_bytes fuel2 init2).map Prod.snd := by
  obtain ⟨_, tr1, he1, _, _, _, _, _, _, ht1⟩ := a64_dns_hdr_gate_sound_auth_ct auth1 init1 fuel1 hpre1 hf1
  obtain ⟨_, tr2, he2, _, _, _, _, _, _, ht2⟩ := a64_dns_hdr_gate_sound_auth_ct auth2 init2 fuel2 hpre2 hf2
  rw [he1, he2]; simp only [Option.map_some, ht1, ht2, h0, h1, h2, h3]

theorem a64_dns_hdr_gate_kats :
    dnsHdrGateSpec 29#64 0x0100#64 1#64 0#64 = 0#64 ∧
    dnsHdrGateSpec 11#64 0x0100#64 1#64 0#64 = ~~~0#64 ∧
    dnsHdrGateSpec 513#64 0x0100#64 1#64 0#64 = ~~~0#64 ∧
    dnsHdrGateSpec 29#64 0x8100#64 1#64 0#64 = ~~~1#64 ∧
    dnsHdrGateSpec 29#64 0x0800#64 1#64 0#64 = ~~~2#64 ∧
    dnsHdrGateSpec 29#64 0x0100#64 0#64 0#64 = ~~~3#64 ∧
    dnsHdrGateSpec 29#64 0x0100#64 5#64 0#64 = ~~~3#64 ∧
    dnsHdrGateSpec 29#64 0x0100#64 1#64 1#64 = ~~~3#64 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 8. Unified Wave-50 5-Kernel Theorem & Fail-Closed Negative Controls -/

/-- **Unified Wave-50 ARM64 Theorem (`a64_wave50_all_5_kernels_verified`)**. -/
theorem a64_wave50_all_5_kernels_verified (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 37 ≤ fuel) :
    validateA64Words a64_blake3_g_words = true ∧
    validateA64Words a64_poly1305_step_words = true ∧
    validateA64Words a64_utf8_ascii_fast_words = true ∧
    validateA64Words a64_http_method_gate_words = true ∧
    validateA64Words a64_dns_hdr_gate_words = true ∧
    (∃ p t, execA64AbiAuthCtLogged a64MemAuthDenyAll a64_blake3_g_bytes fuel init = some (p, t) ∧
      p.halted = true ∧ p.steps = 37 ∧ p.mem = init.mem ∧ a64CalleeSavedPreserved init p ∧
      t = a64LinearTrace 37) ∧
    (∃ p t, execA64AbiAuthCtLogged a64MemAuthDenyAll a64_poly1305_step_bytes fuel init = some (p, t) ∧
      p.halted = true ∧ p.steps = 22 ∧ p.mem = init.mem ∧ a64CalleeSavedPreserved init p ∧
      t = a64LinearTrace 22) ∧
    (∃ p t, execA64AbiAuthCtLogged a64MemAuthDenyAll a64_utf8_ascii_fast_bytes fuel init = some (p, t) ∧
      p.halted = true ∧ p.regs regX0 = utf8AsciiFastSpec (init.regs regX0) ∧ p.steps = 9 ∧
      p.mem = init.mem ∧ a64CalleeSavedPreserved init p ∧ t = a64LinearTrace 9) ∧
    (∃ p t, execA64AbiAuthCtLogged a64MemAuthDenyAll a64_http_method_gate_bytes fuel init = some (p, t) ∧
      p.halted = true ∧ p.regs regX0 = httpMethodGateSpec (init.regs regX0) ∧ p.steps ≤ 23 ∧
      p.mem = init.mem ∧ a64CalleeSavedPreserved init p ∧ t = httpMethodGateTrace (init.regs regX0)) ∧
    (∃ p t, execA64AbiAuthCtLogged a64MemAuthDenyAll a64_dns_hdr_gate_bytes fuel init = some (p, t) ∧
      p.halted = true ∧ p.regs regX0 = dnsHdrGateSpec (init.regs regX0) (init.regs regX1)
        (init.regs regX2) (init.regs regX3) ∧ p.steps ≤ 14 ∧ p.mem = init.mem ∧
      a64CalleeSavedPreserved init p ∧ t = dnsHdrGateTrace (init.regs regX0) (init.regs regX1)
        (init.regs regX2) (init.regs regX3)) := by
  obtain ⟨p1, t1, he1, _, hh1, _, _, _, _, hs1, hm1, hc1, ht1⟩ :=
    a64_blake3_g_sound_auth_ct a64MemAuthDenyAll init fuel hpre hfuel
  obtain ⟨p2, t2, he2, _, hh2, _, _, _, _, _, hs2, hm2, hc2, ht2⟩ :=
    a64_poly1305_step_sound_auth_ct a64MemAuthDenyAll init fuel hpre (by omega)
  obtain ⟨p3, t3, he3, _, hh3, hr3, hs3, hm3, hc3, ht3⟩ :=
    a64_utf8_ascii_fast_sound_auth_ct a64MemAuthDenyAll init fuel hpre (by omega)
  obtain ⟨p4, t4, he4, _, hh4, hr4, hs4, hm4, hc4, ht4⟩ :=
    a64_http_method_gate_sound_auth_ct a64MemAuthDenyAll init fuel hpre (by omega)
  obtain ⟨p5, t5, he5, _, hh5, hr5, hs5, hm5, hc5, ht5⟩ :=
    a64_dns_hdr_gate_sound_auth_ct a64MemAuthDenyAll init fuel hpre (by omega)
  exact ⟨rfl, rfl, rfl, rfl, rfl,
    ⟨p1, t1, he1, hh1, hs1, hm1, hc1, ht1⟩,
    ⟨p2, t2, he2, hh2, hs2, hm2, hc2, ht2⟩,
    ⟨p3, t3, he3, hh3, hr3, hs3, hm3, hc3, ht3⟩,
    ⟨p4, t4, he4, hh4, hr4, hs4, hm4, hc4, ht4⟩,
    ⟨p5, t5, he5, hh5, hr5, hs5, hm5, hc5, ht5⟩⟩

/-- Negative Control 1: 1-bit opcode tamper on `a64_blake3_g` is rejected fail-closed. -/
theorem neg_a64_blake3_g_tamper_rejected :
    validateA64Words ((0x92407c00 ^^^ 0x10000000) :: a64_blake3_g_words.drop 1) = false := rfl

/-- Negative Control 2: 1-bit opcode tamper on `a64_poly1305_step` is rejected fail-closed. -/
theorem neg_a64_poly1305_step_tamper_rejected :
    validateA64Words ((0x8b050000 ^^^ 0x10000000) :: a64_poly1305_step_words.drop 1) = false := rfl

/-- Negative Control 3: Callee-saved `x19` clobber (`movz x19, #0`) is rejected fail-closed. -/
theorem neg_a64_wave50_x19_clobber_rejected :
    validateA64Words (0xd2800013 :: a64_utf8_ascii_fast_words) = false := rfl

/-- Negative Control 4: Non-triviality of `A64CtEvent` trace logging — distinct HTTP methods
    (`"GET "` vs `"POST"`) genuinely produce distinct instruction-derived PC traces. -/
theorem neg_http_method_gate_distinct_methods_distinct_trace :
    httpMethodGateTrace 0x20544547#64 ≠ httpMethodGateTrace 0x54534f50#64 := by
  decide

end Aarch64Wave50Refinement

#print axioms Aarch64Wave50Refinement.execA64AbiAuthCtLogged_fst
#print axioms Aarch64Wave50Refinement.a64_blake3_g_validates
#print axioms Aarch64Wave50Refinement.a64_blake3_g_sound_auth_ct
#print axioms Aarch64Wave50Refinement.a64_blake3_g_ct_independent
#print axioms Aarch64Wave50Refinement.a64_blake3_g_kat
#print axioms Aarch64Wave50Refinement.poly1305StepLimbsSpec_mod_prime
#print axioms Aarch64Wave50Refinement.a64_poly1305_step_validates
#print axioms Aarch64Wave50Refinement.a64_poly1305_step_sound_auth_ct
#print axioms Aarch64Wave50Refinement.a64_poly1305_step_ct_independent
#print axioms Aarch64Wave50Refinement.a64_poly1305_step_kat_fold
#print axioms Aarch64Wave50Refinement.a64_utf8_ascii_fast_validates
#print axioms Aarch64Wave50Refinement.a64_utf8_ascii_fast_sound_auth_ct
#print axioms Aarch64Wave50Refinement.a64_utf8_ascii_fast_ct_independent
#print axioms Aarch64Wave50Refinement.a64_utf8_ascii_fast_kat
#print axioms Aarch64Wave50Refinement.a64_http_method_gate_validates
#print axioms Aarch64Wave50Refinement.a64_http_method_gate_sound_auth_ct
#print axioms Aarch64Wave50Refinement.a64_http_method_gate_ct_public_independent
#print axioms Aarch64Wave50Refinement.a64_http_method_gate_kats
#print axioms Aarch64Wave50Refinement.a64_dns_hdr_gate_validates
#print axioms Aarch64Wave50Refinement.a64_dns_hdr_gate_sound_auth_ct
#print axioms Aarch64Wave50Refinement.a64_dns_hdr_gate_ct_public_independent
#print axioms Aarch64Wave50Refinement.a64_dns_hdr_gate_kats
#print axioms Aarch64Wave50Refinement.a64_wave50_all_5_kernels_verified
#print axioms Aarch64Wave50Refinement.neg_a64_blake3_g_tamper_rejected
#print axioms Aarch64Wave50Refinement.neg_a64_poly1305_step_tamper_rejected
#print axioms Aarch64Wave50Refinement.neg_a64_wave50_x19_clobber_rejected
#print axioms Aarch64Wave50Refinement.neg_http_method_gate_distinct_methods_distinct_trace
