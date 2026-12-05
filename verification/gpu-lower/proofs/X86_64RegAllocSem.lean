/-!
# Reusable Pure Lean 4.35 Register-Allocation Translation Validator for `StoreWorld` x86-64

Standalone pure Lean 4.35 formalization (`0 sorryAx`, `0` native `bv_decide` axioms —
strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`) providing a reusable,
byte-level x86-64 register-allocation translation validator matching the `3.0x`-smaller
register pool (`r8..r11, rbx, r12..r15`), selective callee-saved prologue/epilogue,
compact `disp8` `[rbp - disp8]` spill slots, immediate-folded ALU/CMP encodings, and
structured control-flow lowering of `crates/noble-lower/src/store_world_regalloc.rs`.

## Architecture
1. **x86-64 Register-Allocated Machine State (`RegAllocState`)**:
   - 16 GPRs (`rax..r15`), `X86Flags` (`zf, cf, sf, of_`), `pc : Nat`, byte-addressed `Mem`.
   - Real x86-64 instruction encoder (`encodeInst`) and independent prefix-free raw-byte
     decoder (`decodePrefix` / `decodeAt`) with proved roundtrip `decodeAt_encodeInst`.
   - Exact little-endian 64-bit memory read/write (`readMem64Le` / `writeMem64Le`) with
     proved read-after-write and disjointness theorems.
2. **Register Allocation Map & Simulation Relation (`SlotLoc`, `RegAllocPlan`, `RegMapRel`)**:
   - `SlotLoc := .reg r | .spill disp8` (`r ∈ {r8..r11, rbx, r12..r15}`, `8 ≤ disp8 ≤ frameBytes`).
   - `wfAllocPlan`: enforces injectivity (no register-color or spill-slot aliasing),
     allocatable-pool membership, and mandatory save/restore of every allocated callee-saved
     register (`rbx, r12..r15`) plus `rbp` whenever `frameBytes > 0`.
   - `RegMapRel`: relates source slot environment `env` and heap memory `heapMem` to
     `RegAllocState`, tracking registers, `[rbp - disp8]` spills, private stack-frame
     isolation, untouched callee-saved registers, and saved prologue stack slots.
3. **Reusable Reflective Validator (`validateRegAllocProg`) & General Soundness (`validateRegAllocProg_sound`)**:
   - Single reusable validator checking raw x86-64 `bytes : List UInt8` for arbitrary
     `RegAllocPlan` and `RegAllocProg` (covering `mov imm64/imm32/xor0`, `mov r, r`,
     `add/sub/and/or/xor/imul/shl/shr`, `cmp + setcc + movzx`, `[rbp - disp8]` spills,
     `[base + idx]` 64-bit loads/stores, `ifNz` via `test + jcc + jmp`, `forLoop` via
     `cmp + jae + inc + jmp`, and System V AMD64 `push`/`pop`/`ret`).
   - `validateRegAllocProg_sound`: proves exact return value `rax`, exact post-memory `Mem`
     (total equality when `totalStack = 0`, exact heap equality outside stack frame in general),
     and preservation of ALL System V AMD64 callee-saved registers (`rbx, rbp, r12..r15, rsp`).
4. **Concrete Validated Register-Allocated OS Kernels & Fail-Closed Negative Controls**:
   - `regalloc_cap_attenuate_sound`: zero-spill 23-byte x86-64 capability attenuation
     (`rights & (mask & 0x1F)`) + monotone non-escalation + System V ABI preservation.
   - `regalloc_sip_subsumption_sound`: compact register-allocated x86-64 `c_new ⊑ c_old`
     (`0` / `-19`) using callee-saved `rbx, r12` + System V ABI preservation.
   - `regalloc_mesh_delegate_sound`: compact register-allocated x86-64 hop-bounded
     attenuated delegation (`hops < 8`, `CAP_DELEGATE = 0x10`) + System V ABI preservation.
   - `regalloc_spill_loop_mem_sound`: `[rbp - disp8]` spill + `forLoop` + `[base + idx]`
     memory load/store kernel demonstrating full validator coverage.
   - 4 Fail-Closed Negative Controls (`= false := rfl`): 1-bit opcode tamper, register-color
     collision, missing callee-saved `r12` save/restore, and wrong destination register.
-/

namespace X86_64RegAllocSem

/-! ## 1. Hardware x86-64 Registers, Flags, Memory & `RegAllocState` -/

/-- All 16 x86-64 64-bit general-purpose registers (System V AMD64 hardware encodings `0..15`). -/
inductive Gpr where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi
  | r8  | r9  | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq, Repr

/-- Hardware 4-bit register encoding (`0..15`). -/
def Gpr.enc : Gpr → UInt8
  | .rax => 0  | .rcx => 1  | .rdx => 2  | .rbx => 3
  | .rsp => 4  | .rbp => 5  | .rsi => 6  | .rdi => 7
  | .r8  => 8  | .r9  => 9  | .r10 => 10 | .r11 => 11
  | .r12 => 12 | .r13 => 13 | .r14 => 14 | .r15 => 15

/-- Decode a 4-bit hardware register encoding (`0..15`). -/
def Gpr.ofEnc? : UInt8 → Option Gpr
  | 0  => some .rax | 1  => some .rcx | 2  => some .rdx | 3  => some .rbx
  | 4  => some .rsp | 5  => some .rbp | 6  => some .rsi | 7  => some .rdi
  | 8  => some .r8  | 9  => some .r9  | 10 => some .r10 | 11 => some .r11
  | 12 => some .r12 | 13 => some .r13 | 14 => some .r14 | 15 => some .r15
  | _  => none

/-- Low 3 bits of register encoding (`0..7`). -/
def Gpr.low3 (r : Gpr) : UInt8 := r.enc &&& 7

/-- Whether register requires REX extension bit (`r8..r15`). -/
def Gpr.isExt (r : Gpr) : Bool := decide (r.enc.toNat ≥ 8)

/-- Decode register from REX extension bit + low 3 bits. -/
def Gpr.ofExtLow3 (ext : Bool) (low3 : UInt8) : Option Gpr :=
  Gpr.ofEnc? ((if ext then 8 else 0) + (low3 &&& 7))

theorem Gpr.ofEnc?_enc (r : Gpr) : Gpr.ofEnc? r.enc = some r := by
  cases r <;> rfl

theorem Gpr.ofExtLow3_eq (r : Gpr) : Gpr.ofExtLow3 r.isExt r.low3 = some r := by
  cases r <;> rfl

/-- System V AMD64 callee-saved GPRs (`rbx, rbp, r12..r15`). -/
def Gpr.isCalleeSaved : Gpr → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- All registers that System V AMD64 requires preserved across a call (`rbx, rbp, r12..r15, rsp`). -/
def Gpr.isSysVPreserved : Gpr → Bool
  | .rbx | .rbp | .r12 | .r13 | .r14 | .r15 | .rsp => true
  | _ => false

/-- Exact 9-register allocatable pool from `store_world_regalloc.rs`:
    caller-saved `r8..r11` first, then callee-saved `rbx, r12..r15`. -/
def Gpr.isAllocatable : Gpr → Bool
  | .r8 | .r9 | .r10 | .r11 | .rbx | .r12 | .r13 | .r14 | .r15 => true
  | _ => false

/-- Scratch registers reserved for lowering (`rax, rcx, rdx`), disjoint from `isAllocatable` and `isSysVPreserved`. -/
def Gpr.isScratch : Gpr → Bool
  | .rax | .rcx | .rdx => true
  | _ => false

private theorem Gpr.allocatable_not_scratch {r : Gpr} (h : r.isAllocatable = true) :
    r.isScratch = false := by
  cases r <;> simp_all [Gpr.isAllocatable, Gpr.isScratch]

private theorem Gpr.allocatable_ne_rsp {r : Gpr} (h : r.isAllocatable = true) : r ≠ .rsp := by
  cases r <;> simp_all [Gpr.isAllocatable]

private theorem Gpr.allocatable_ne_rbp {r : Gpr} (h : r.isAllocatable = true) : r ≠ .rbp := by
  cases r <;> simp_all [Gpr.isAllocatable]

private theorem Gpr.scratch_not_sysv {r : Gpr} (h : r.isScratch = true) :
    r.isSysVPreserved = false := by
  cases r <;> simp_all [Gpr.isScratch, Gpr.isSysVPreserved]

private theorem Gpr.scratch_ne_allocatable {s a : Gpr}
    (hs : s.isScratch = true) (ha : a.isAllocatable = true) : s ≠ a := by
  intro heq; subst heq
  have := Gpr.allocatable_not_scratch ha
  rw [hs] at this; exact Bool.noConfusion this

/-- Total 64-bit register file. -/
abbrev RegFile := Gpr → BitVec 64

/-- Update a single register in `RegFile`. -/
def updateReg (regs : RegFile) (r : Gpr) (v : BitVec 64) : RegFile :=
  fun r' => if r' == r then v else regs r'

@[simp] theorem updateReg_eq (regs : RegFile) (r : Gpr) (v : BitVec 64) :
    updateReg regs r v r = v := by
  simp [updateReg]

theorem updateReg_ne (regs : RegFile) {r r' : Gpr} (v : BitVec 64) (h : r' ≠ r) :
    updateReg regs r v r' = regs r' := by
  simp [updateReg, beq_false_of_ne h]

/-- Byte-addressed 64-bit flat memory. -/
abbrev Mem := BitVec 64 → UInt8

/-- Read an 8-byte little-endian 64-bit word from `mem`. -/
def readMem64Le (mem : Mem) (addr : BitVec 64) : BitVec 64 :=
  let b (k : Nat) : BitVec 64 := BitVec.zeroExtend 64 (mem (addr + BitVec.ofNat 64 k)).toBitVec
  (b 0) |||
  ((b 1) <<< 8) |||
  ((b 2) <<< 16) |||
  ((b 3) <<< 24) |||
  ((b 4) <<< 32) |||
  ((b 5) <<< 40) |||
  ((b 6) <<< 48) |||
  ((b 7) <<< 56)

/-- Write an 8-byte little-endian 64-bit word into `mem`. -/
def writeMem64Le (mem : Mem) (addr : BitVec 64) (val : BitVec 64) : Mem :=
  fun a =>
    if a == addr then UInt8.ofBitVec (val.extractLsb' 0 8)
    else if a == addr + 1#64 then UInt8.ofBitVec (val.extractLsb' 8 8)
    else if a == addr + 2#64 then UInt8.ofBitVec (val.extractLsb' 16 8)
    else if a == addr + 3#64 then UInt8.ofBitVec (val.extractLsb' 24 8)
    else if a == addr + 4#64 then UInt8.ofBitVec (val.extractLsb' 32 8)
    else if a == addr + 5#64 then UInt8.ofBitVec (val.extractLsb' 40 8)
    else if a == addr + 6#64 then UInt8.ofBitVec (val.extractLsb' 48 8)
    else if a == addr + 7#64 then UInt8.ofBitVec (val.extractLsb' 56 8)
    else mem a

private theorem byte_reassemble_64 (v : BitVec 64) :
    (BitVec.zeroExtend 64 (v.extractLsb' 0 8)) |||
    ((BitVec.zeroExtend 64 (v.extractLsb' 8 8)) <<< 8) |||
    ((BitVec.zeroExtend 64 (v.extractLsb' 16 8)) <<< 16) |||
    ((BitVec.zeroExtend 64 (v.extractLsb' 24 8)) <<< 24) |||
    ((BitVec.zeroExtend 64 (v.extractLsb' 32 8)) <<< 32) |||
    ((BitVec.zeroExtend 64 (v.extractLsb' 40 8)) <<< 40) |||
    ((BitVec.zeroExtend 64 (v.extractLsb' 48 8)) <<< 48) |||
    ((BitVec.zeroExtend 64 (v.extractLsb' 56 8)) <<< 56) = v := by
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_extractLsb']
  have hsplit : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
                (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by
    omega
  rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega,
          show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
          BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
          h2, show i < 24 by omega, show i < 32 by omega,
          show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
          BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega,
          show ¬ i < 16 by omega, show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega,
          h2, show i < 32 by omega, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
          BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
          show ¬ i < 16 by omega, show ¬ i < 24 by omega, show i - 24 < 8 by omega,
          show 24 + (i - 24) = i by omega, h2, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega,
          BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
          show ¬ i - 24 < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega,
          show ¬ i < 32 by omega, show i - 32 < 8 by omega, show 32 + (i - 32) = i by omega,
          h2, show i < 48 by omega, show i < 56 by omega,
          BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
          show ¬ i - 24 < 8 by omega, show ¬ i - 32 < 8 by omega, show ¬ i < 16 by omega,
          show ¬ i < 24 by omega, show ¬ i < 32 by omega, show ¬ i < 40 by omega,
          show i - 40 < 8 by omega, show 40 + (i - 40) = i by omega, h2, show i < 56 by omega,
          BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
          show ¬ i - 24 < 8 by omega, show ¬ i - 32 < 8 by omega, show ¬ i - 40 < 8 by omega,
          show ¬ i < 16 by omega, show ¬ i < 24 by omega, show ¬ i < 32 by omega,
          show ¬ i < 40 by omega, show ¬ i < 48 by omega, show i - 48 < 8 by omega,
          show 48 + (i - 48) = i by omega, h2,
          BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
          show ¬ i - 24 < 8 by omega, show ¬ i - 32 < 8 by omega, show ¬ i - 40 < 8 by omega,
          show ¬ i - 48 < 8 by omega, show ¬ i < 16 by omega, show ¬ i < 24 by omega,
          show ¬ i < 32 by omega, show ¬ i < 40 by omega, show ¬ i < 48 by omega,
          show ¬ i < 56 by omega, show i - 56 < 8 by omega, show 56 + (i - 56) = i by omega,
          BitVec.getLsbD_eq_getElem hi]

private theorem byte_reassemble_32 (v : BitVec 32) :
    (BitVec.zeroExtend 32 (v.extractLsb' 0 8)) |||
    ((BitVec.zeroExtend 32 (v.extractLsb' 8 8)) <<< 8) |||
    ((BitVec.zeroExtend 32 (v.extractLsb' 16 8)) <<< 16) |||
    ((BitVec.zeroExtend 32 (v.extractLsb' 24 8)) <<< 24) = v := by
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
    BitVec.getLsbD_extractLsb']
  have hsplit : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hsplit with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h, show i < 16 by omega, show i < 24 by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega,
          h2, show i < 24 by omega, BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i < 16 by omega,
          show i - 16 < 8 by omega, show 16 + (i - 16) = i by omega, h2,
          BitVec.getLsbD_eq_getElem hi]
  · simp [show ¬ i < 8 by omega, show ¬ i - 8 < 8 by omega, show ¬ i - 16 < 8 by omega,
          show ¬ i < 16 by omega, show ¬ i < 24 by omega, show i - 24 < 8 by omega,
          show 24 + (i - 24) = i by omega, h2]

/-- Reading back an 8-byte little-endian word immediately after writing it returns the exact value. -/
theorem readMem64Le_writeMem64Le_eq (mem : Mem) (addr val : BitVec 64) :
    readMem64Le (writeMem64Le mem addr val) addr = val := by
  have hne : ∀ (a b : Nat), a < 8 → b < 8 → a ≠ b →
      addr + BitVec.ofNat 64 a ≠ addr + BitVec.ofNat 64 b := by
    intro a b ha hb hab heq
    have h1 := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    have ha' : a % 2 ^ 64 = a := Nat.mod_eq_of_lt (by omega)
    have hb' : b % 2 ^ 64 = b := Nat.mod_eq_of_lt (by omega)
    rw [ha', hb'] at h1
    have haddr : addr.toNat < 2 ^ 64 := addr.isLt
    omega
  have hne0 : ∀ (a : Nat), 0 < a → a < 8 → addr + BitVec.ofNat 64 a ≠ addr := by
    intro a ha1 ha2 heq
    exact hne a 0 ha2 (by omega) (by omega) (by rw [BitVec.add_zero]; exact heq)
  have h10 : (addr + 1#64 == addr) = false := beq_false_of_ne (hne0 1 (by omega) (by omega))
  have h20 : (addr + 2#64 == addr) = false := beq_false_of_ne (hne0 2 (by omega) (by omega))
  have h21 : (addr + 2#64 == addr + 1#64) = false := beq_false_of_ne (hne 2 1 (by omega) (by omega) (by omega))
  have h30 : (addr + 3#64 == addr) = false := beq_false_of_ne (hne0 3 (by omega) (by omega))
  have h31 : (addr + 3#64 == addr + 1#64) = false := beq_false_of_ne (hne 3 1 (by omega) (by omega) (by omega))
  have h32 : (addr + 3#64 == addr + 2#64) = false := beq_false_of_ne (hne 3 2 (by omega) (by omega) (by omega))
  have h40 : (addr + 4#64 == addr) = false := beq_false_of_ne (hne0 4 (by omega) (by omega))
  have h41 : (addr + 4#64 == addr + 1#64) = false := beq_false_of_ne (hne 4 1 (by omega) (by omega) (by omega))
  have h42 : (addr + 4#64 == addr + 2#64) = false := beq_false_of_ne (hne 4 2 (by omega) (by omega) (by omega))
  have h43 : (addr + 4#64 == addr + 3#64) = false := beq_false_of_ne (hne 4 3 (by omega) (by omega) (by omega))
  have h50 : (addr + 5#64 == addr) = false := beq_false_of_ne (hne0 5 (by omega) (by omega))
  have h51 : (addr + 5#64 == addr + 1#64) = false := beq_false_of_ne (hne 5 1 (by omega) (by omega) (by omega))
  have h52 : (addr + 5#64 == addr + 2#64) = false := beq_false_of_ne (hne 5 2 (by omega) (by omega) (by omega))
  have h53 : (addr + 5#64 == addr + 3#64) = false := beq_false_of_ne (hne 5 3 (by omega) (by omega) (by omega))
  have h54 : (addr + 5#64 == addr + 4#64) = false := beq_false_of_ne (hne 5 4 (by omega) (by omega) (by omega))
  have h60 : (addr + 6#64 == addr) = false := beq_false_of_ne (hne0 6 (by omega) (by omega))
  have h61 : (addr + 6#64 == addr + 1#64) = false := beq_false_of_ne (hne 6 1 (by omega) (by omega) (by omega))
  have h62 : (addr + 6#64 == addr + 2#64) = false := beq_false_of_ne (hne 6 2 (by omega) (by omega) (by omega))
  have h63 : (addr + 6#64 == addr + 3#64) = false := beq_false_of_ne (hne 6 3 (by omega) (by omega) (by omega))
  have h64 : (addr + 6#64 == addr + 4#64) = false := beq_false_of_ne (hne 6 4 (by omega) (by omega) (by omega))
  have h65 : (addr + 6#64 == addr + 5#64) = false := beq_false_of_ne (hne 6 5 (by omega) (by omega) (by omega))
  have h70 : (addr + 7#64 == addr) = false := beq_false_of_ne (hne0 7 (by omega) (by omega))
  have h71 : (addr + 7#64 == addr + 1#64) = false := beq_false_of_ne (hne 7 1 (by omega) (by omega) (by omega))
  have h72 : (addr + 7#64 == addr + 2#64) = false := beq_false_of_ne (hne 7 2 (by omega) (by omega) (by omega))
  have h73 : (addr + 7#64 == addr + 3#64) = false := beq_false_of_ne (hne 7 3 (by omega) (by omega) (by omega))
  have h74 : (addr + 7#64 == addr + 4#64) = false := beq_false_of_ne (hne 7 4 (by omega) (by omega) (by omega))
  have h75 : (addr + 7#64 == addr + 5#64) = false := beq_false_of_ne (hne 7 5 (by omega) (by omega) (by omega))
  have h76 : (addr + 7#64 == addr + 6#64) = false := beq_false_of_ne (hne 7 6 (by omega) (by omega) (by omega))
  unfold readMem64Le writeMem64Le
  simp only [BitVec.add_zero, beq_self_eq_true, ↓reduceIte,
    h10, h20, h21, h30, h31, h32, h40, h41, h42, h43,
    h50, h51, h52, h53, h54, h60, h61, h62, h63, h64, h65,
    h70, h71, h72, h73, h74, h75, h76, Bool.false_eq_true]
  exact byte_reassemble_64 val

/-- Writing an 8-byte word at `addr` leaves every byte outside `[addr, addr + 8)` unchanged. -/
theorem writeMem64Le_outside (mem : Mem) (addr val a : BitVec 64)
    (h : ∀ k : Nat, k < 8 → a ≠ addr + BitVec.ofNat 64 k) :
    writeMem64Le mem addr val a = mem a := by
  have h0 : a ≠ addr := by have := h 0 (by omega); simpa using this
  have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega)
  have h7 := h 7 (by omega)
  unfold writeMem64Le
  simp only [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
    beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6, beq_false_of_ne h7,
    Bool.false_eq_true, ↓reduceIte]

/-- Pairwise disjointness of two byte ranges `[a, a+la)` and `[b, b+lb)`. -/
def rangesDisjoint (a : BitVec 64) (la : Nat) (b : BitVec 64) (lb : Nat) : Prop :=
  ∀ ka kb : Nat, ka < la → kb < lb → a + BitVec.ofNat 64 ka ≠ b + BitVec.ofNat 64 kb

/-- Reading an 8-byte word at `a` is unaffected by writing an 8-byte word at a disjoint address `b`. -/
theorem readMem64Le_writeMem64Le_disjoint (mem : Mem) (a b val : BitVec 64)
    (h : rangesDisjoint a 8 b 8) :
    readMem64Le (writeMem64Le mem b val) a = readMem64Le mem a := by
  unfold readMem64Le; dsimp only
  have hk : ∀ k : Nat, k < 8 →
      writeMem64Le mem b val (a + BitVec.ofNat 64 k) = mem (a + BitVec.ofNat 64 k) :=
    fun k hk => writeMem64Le_outside mem b val (a + BitVec.ofNat 64 k) (fun kb hkb => h k kb hk hkb)
  rw [hk 0 (by omega), hk 1 (by omega), hk 2 (by omega), hk 3 (by omega),
      hk 4 (by omega), hk 5 (by omega), hk 6 (by omega), hk 7 (by omega)]

/-- Agreement of two memories on `[addr, addr+8)` implies equal `readMem64Le`. -/
theorem readMem64Le_congr {m1 m2 : Mem} {addr : BitVec 64}
    (h : ∀ k : Nat, k < 8 → m1 (addr + BitVec.ofNat 64 k) = m2 (addr + BitVec.ofNat 64 k)) :
    readMem64Le m1 addr = readMem64Le m2 addr := by
  unfold readMem64Le; dsimp only
  rw [h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega),
      h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega)]

/-- x86-64 architectural condition flags (`ZF, CF, SF, OF`). -/
structure X86Flags where
  zf  : Bool
  cf  : Bool
  sf  : Bool
  of_ : Bool
  deriving DecidableEq, Repr

def X86Flags.zero : X86Flags := { zf := false, cf := false, sf := false, of_ := false }

/-- x86-64 flags computed by `cmp a, b` (`a - b`). -/
def flagsOfSub (a b : BitVec 64) : X86Flags :=
  { zf  := (a == b)
    cf  := decide (a.toNat < b.toNat)
    sf  := (a - b).msb
    of_ := (a.msb != b.msb) && ((a - b).msb != a.msb) }

/-- x86-64 flags computed by `test a, a`. -/
def flagsOfTest (a : BitVec 64) : X86Flags :=
  { zf := (a == 0#64), cf := false, sf := a.msb, of_ := false }

/-- x86-64 condition codes for `setcc` and `jcc`. -/
inductive CondCode where
  | eq | ne | ult | uge | ule | ugt | slt | sge | sle | sgt
  deriving DecidableEq, Repr

/-- Hardware condition evaluation on `X86Flags`. -/
def evalCond (cc : CondCode) (f : X86Flags) : Bool :=
  match cc with
  | .eq  => f.zf
  | .ne  => !f.zf
  | .ult => f.cf
  | .uge => !f.cf
  | .ule => f.cf || f.zf
  | .ugt => !f.cf && !f.zf
  | .slt => f.sf != f.of_
  | .sge => f.sf == f.of_
  | .sle => f.zf || (f.sf != f.of_)
  | .sgt => !f.zf && (f.sf == f.of_)

private theorem bv64_msb_iff (x : BitVec 64) : x.msb = decide (2 ^ 63 ≤ x.toNat) :=
  BitVec.msb_eq_decide x

private theorem evalCond_slt_flagsOfSub (a b : BitVec 64) :
    evalCond .slt (flagsOfSub a b) = BitVec.slt a b := by
  unfold evalCond flagsOfSub BitVec.slt
  simp only [BitVec.toInt_eq_toNat_cond, bv64_msb_iff]
  have ha := a.isLt; have hb := b.isLt
  have hsub : (a - b).toNat = (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]; omega
  by_cases h1 : 2 ^ 63 ≤ a.toNat <;> by_cases h2 : 2 ^ 63 ≤ b.toNat
  · have hltA : ¬ (2 * a.toNat < 2 ^ 64) := by omega
    have hltB : ¬ (2 * b.toNat < 2 ^ 64) := by omega
    simp only [h1, h2, decide_true, bne_self_eq_false, Bool.false_and, Bool.bne_false,
      hsub, hltA, hltB, ↓reduceIte]
    by_cases hlt : a.toNat < b.toNat
    · have hm : (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 = 2 ^ 64 + a.toNat - b.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have hge : 2 ^ 63 ≤ 2 ^ 64 + a.toNat - b.toNat := by omega
      simp [hge, hlt]
    · have hm : (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 = a.toNat - b.toNat := by
        have : 2 ^ 64 + a.toNat - b.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm]
      have hge : ¬ (2 ^ 63 ≤ a.toNat - b.toNat) := by omega
      simp [hge]; omega
  · have hltA : ¬ (2 * a.toNat < 2 ^ 64) := by omega
    have hltB : 2 * b.toNat < 2 ^ 64 := by omega
    have hint : decide ((a.toNat : Int) - ((2 ^ 64 : Nat) : Int) < (b.toNat : Int)) = true :=
      decide_eq_true (by omega)
    simp only [h1, h2, decide_true, decide_false, hltA, hltB, ↓reduceIte, hint]
    cases decide (2 ^ 63 ≤ (a - b).toNat) <;> rfl
  · have hltA : 2 * a.toNat < 2 ^ 64 := by omega
    have hltB : ¬ (2 * b.toNat < 2 ^ 64) := by omega
    have hint : decide ((a.toNat : Int) < (b.toNat : Int) - ((2 ^ 64 : Nat) : Int)) = false :=
      decide_eq_false (by omega)
    simp only [h1, h2, decide_true, decide_false, hltA, hltB, ↓reduceIte, hint]
    cases decide (2 ^ 63 ≤ (a - b).toNat) <;> rfl
  · have hltA : 2 * a.toNat < 2 ^ 64 := by omega
    have hltB : 2 * b.toNat < 2 ^ 64 := by omega
    simp only [h1, h2, decide_false, bne_self_eq_false, Bool.false_and, Bool.bne_false,
      hsub, hltA, hltB, ↓reduceIte]
    by_cases hlt : a.toNat < b.toNat
    · have hm : (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 = 2 ^ 64 + a.toNat - b.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have hge : 2 ^ 63 ≤ 2 ^ 64 + a.toNat - b.toNat := by omega
      simp [hge, hlt]
    · have hm : (2 ^ 64 + a.toNat - b.toNat) % 2 ^ 64 = a.toNat - b.toNat := by
        have : 2 ^ 64 + a.toNat - b.toNat = (a.toNat - b.toNat) + 2 ^ 64 := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm]
      have hge : ¬ (2 ^ 63 ≤ a.toNat - b.toNat) := by omega
      simp [hge]; omega

private theorem evalCond_sle_flagsOfSub (a b : BitVec 64) :
    evalCond .sle (flagsOfSub a b) = BitVec.sle a b := by
  have hslt := evalCond_slt_flagsOfSub a b
  simp only [evalCond, flagsOfSub] at hslt ⊢
  rw [hslt]
  unfold BitVec.slt BitVec.sle
  by_cases heq : a = b
  · subst heq; simp
  · have hneq : a.toInt ≠ b.toInt := fun h => heq (BitVec.eq_of_toInt_eq h)
    simp only [beq_false_of_ne heq, Bool.false_or]
    by_cases hlt : a.toInt < b.toInt
    · simp [hlt, show a.toInt ≤ b.toInt by omega]
    · simp [hlt, show ¬ (a.toInt ≤ b.toInt) by omega]

private theorem evalCond_ule_flagsOfSub (a b : BitVec 64) :
    evalCond .ule (flagsOfSub a b) = decide (a.toNat ≤ b.toNat) := by
  unfold evalCond flagsOfSub
  by_cases hlt : a.toNat < b.toNat
  · simp [hlt, show a.toNat ≤ b.toNat by omega]
  · by_cases heq : a = b
    · subst heq; simp
    · have hne : a.toNat ≠ b.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      simp [hlt, beq_false_of_ne heq, show ¬ (a.toNat ≤ b.toNat) by omega]

/-- Architectural state of the x86-64 register-allocated machine. -/
structure RegAllocState where
  regs   : RegFile
  flags  : X86Flags
  pc     : Nat
  mem    : Mem
  halted : Bool
  steps  : Nat

/-! ## 2. Real x86-64 Instruction Subset, Encoder, Byte-Level Decoder & Execution Semantics -/

inductive AluOp where
  | add | sub | band | bor | bxor
  deriving DecidableEq, Repr

inductive ShiftOp where
  | shl | shr
  deriving DecidableEq, Repr

/-- Real x86-64 instructions emitted by the register-allocating backend. -/
inductive X86Inst where
  | pushReg     (r : Gpr)
  | popReg      (r : Gpr)
  | movRR       (dst src : Gpr)
  | movImm64    (dst : Gpr) (imm : BitVec 64)
  | movImm32Z   (dst : Gpr) (imm : BitVec 32)
  | movImm32S   (dst : Gpr) (imm : BitVec 32)
  | xorSelf32   (dst : Gpr)
  | aluRR       (op : AluOp) (dst src : Gpr)
  | aluRI8      (op : AluOp) (dst : Gpr) (imm8 : BitVec 8)
  | aluRI32     (op : AluOp) (dst : Gpr) (imm32 : BitVec 32)
  | imulRR      (dst src : Gpr)
  | shiftCl     (op : ShiftOp) (dst : Gpr)
  | shiftImm8   (op : ShiftOp) (dst : Gpr) (shamt : UInt8)
  | cmpRR       (lhs rhs : Gpr)
  | cmpRI8      (lhs : Gpr) (imm8 : BitVec 8)
  | cmpRI32     (lhs : Gpr) (imm32 : BitVec 32)
  | testSelf    (r : Gpr)
  | incReg      (r : Gpr)
  | setccAl     (cc : CondCode)
  | movzxAl     (dst : Gpr)
  | loadSpill   (dst : Gpr) (disp8 : UInt8)
  | storeSpill  (disp8 : UInt8) (src : Gpr)
  | loadMemIdx  (dst base idx : Gpr)
  | storeMemIdx (base idx src : Gpr)
  | jccRel32    (cc : CondCode) (rel32 : BitVec 32)
  | jmpRel32    (rel32 : BitVec 32)
  | ret
  deriving DecidableEq, Repr

def evalAluOp : AluOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add,  a, b => a + b
  | .sub,  a, b => a - b
  | .band, a, b => a &&& b
  | .bor,  a, b => a ||| b
  | .bxor, a, b => a ^^^ b

def evalShiftOp : ShiftOp → BitVec 64 → Nat → BitVec 64
  | .shl, a, sh => a <<< (sh % 64)
  | .shr, a, sh => a >>> (sh % 64)

/-- Build REX prefix byte `0x40 | (W<<3) | (R<<2) | (X<<1) | B`. -/
def rexByte (w r x b : Bool) : UInt8 :=
  0x40 |||
  (if w then 8 else 0) |||
  (if r then 4 else 0) |||
  (if x then 2 else 0) |||
  (if b then 1 else 0)

def u32ToLeBytes (v : BitVec 32) : List UInt8 :=
  [ UInt8.ofBitVec (v.extractLsb' 0 8),
    UInt8.ofBitVec (v.extractLsb' 8 8),
    UInt8.ofBitVec (v.extractLsb' 16 8),
    UInt8.ofBitVec (v.extractLsb' 24 8) ]

def u64ToLeBytes (v : BitVec 64) : List UInt8 :=
  [ UInt8.ofBitVec (v.extractLsb' 0 8),
    UInt8.ofBitVec (v.extractLsb' 8 8),
    UInt8.ofBitVec (v.extractLsb' 16 8),
    UInt8.ofBitVec (v.extractLsb' 24 8),
    UInt8.ofBitVec (v.extractLsb' 32 8),
    UInt8.ofBitVec (v.extractLsb' 40 8),
    UInt8.ofBitVec (v.extractLsb' 48 8),
    UInt8.ofBitVec (v.extractLsb' 56 8) ]

def leBytesToU32 (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  (BitVec.zeroExtend 32 b0.toBitVec) |||
  ((BitVec.zeroExtend 32 b1.toBitVec) <<< 8) |||
  ((BitVec.zeroExtend 32 b2.toBitVec) <<< 16) |||
  ((BitVec.zeroExtend 32 b3.toBitVec) <<< 24)

def leBytesToU64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  (BitVec.zeroExtend 64 b0.toBitVec) |||
  ((BitVec.zeroExtend 64 b1.toBitVec) <<< 8) |||
  ((BitVec.zeroExtend 64 b2.toBitVec) <<< 16) |||
  ((BitVec.zeroExtend 64 b3.toBitVec) <<< 24) |||
  ((BitVec.zeroExtend 64 b4.toBitVec) <<< 32) |||
  ((BitVec.zeroExtend 64 b5.toBitVec) <<< 40) |||
  ((BitVec.zeroExtend 64 b6.toBitVec) <<< 48) |||
  ((BitVec.zeroExtend 64 b7.toBitVec) <<< 56)

def aluRrOpcode : AluOp → UInt8
  | .add  => 0x01
  | .bor  => 0x09
  | .band => 0x21
  | .sub  => 0x29
  | .bxor => 0x31

def aluRrOfOpcode? : UInt8 → Option AluOp
  | 0x01 => some .add
  | 0x09 => some .bor
  | 0x21 => some .band
  | 0x29 => some .sub
  | 0x31 => some .bxor
  | _    => none

def aluRiSubop : AluOp → UInt8
  | .add  => 0
  | .bor  => 1
  | .band => 4
  | .sub  => 5
  | .bxor => 6

def aluRiOfSubop? : UInt8 → Option AluOp
  | 0 => some .add
  | 1 => some .bor
  | 4 => some .band
  | 5 => some .sub
  | 6 => some .bxor
  | _ => none

def ccJccOp2 : CondCode → UInt8
  | .ult => 0x82 | .uge => 0x83 | .eq  => 0x84 | .ne  => 0x85
  | .ule => 0x86 | .ugt => 0x87 | .slt => 0x8c | .sge => 0x8d
  | .sle => 0x8e | .sgt => 0x8f

def ccOfJccOp2? : UInt8 → Option CondCode
  | 0x82 => some .ult | 0x83 => some .uge | 0x84 => some .eq  | 0x85 => some .ne
  | 0x86 => some .ule | 0x87 => some .ugt | 0x8c => some .slt | 0x8d => some .sge
  | 0x8e => some .sle | 0x8f => some .sgt
  | _    => none

def ccSetccOp2 : CondCode → UInt8
  | .ult => 0x92 | .uge => 0x93 | .eq  => 0x94 | .ne  => 0x95
  | .ule => 0x96 | .ugt => 0x97 | .slt => 0x9c | .sge => 0x9d
  | .sle => 0x9e | .sgt => 0x9f

def ccOfSetccOp2? : UInt8 → Option CondCode
  | 0x92 => some .ult | 0x93 => some .uge | 0x94 => some .eq  | 0x95 => some .ne
  | 0x96 => some .ule | 0x97 => some .ugt | 0x9c => some .slt | 0x9d => some .sge
  | 0x9e => some .sle | 0x9f => some .sgt
  | _    => none

/-- Real x86-64 System V AMD64 machine-code encoder matching `store_world_regalloc.rs`. -/
def encodeInst : X86Inst → List UInt8
  | .pushReg r =>
    if r.isExt then [0x41, (0x50 : UInt8) ||| r.low3] else [(0x50 : UInt8) ||| r.low3]
  | .popReg r =>
    if r.isExt then [0x41, (0x58 : UInt8) ||| r.low3] else [(0x58 : UInt8) ||| r.low3]
  | .movRR dst src =>
    [rexByte true src.isExt false dst.isExt, 0x89, (0xc0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3]
  | .movImm64 dst imm =>
    [rexByte true false false dst.isExt, (0xb8 : UInt8) ||| dst.low3] ++ u64ToLeBytes imm
  | .movImm32Z dst imm =>
    (if dst.isExt then [0x41, (0xb8 : UInt8) ||| dst.low3] else [(0xb8 : UInt8) ||| dst.low3]) ++ u32ToLeBytes imm
  | .movImm32S dst imm =>
    [rexByte true false false dst.isExt, 0xc7, (0xc0 : UInt8) ||| dst.low3] ++ u32ToLeBytes imm
  | .xorSelf32 dst =>
    let modrm : UInt8 := (0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| dst.low3
    if dst.isExt then [0x45, 0x31, modrm] else [0x31, modrm]
  | .aluRR op dst src =>
    [rexByte true src.isExt false dst.isExt, aluRrOpcode op,
     (0xc0 : UInt8) ||| (src.low3 <<< 3) ||| dst.low3]
  | .aluRI8 op dst imm8 =>
    [rexByte true false false dst.isExt, 0x83,
     (0xc0 : UInt8) ||| (aluRiSubop op <<< 3) ||| dst.low3, UInt8.ofBitVec imm8]
  | .aluRI32 op dst imm32 =>
    [rexByte true false false dst.isExt, 0x81,
     (0xc0 : UInt8) ||| (aluRiSubop op <<< 3) ||| dst.low3] ++ u32ToLeBytes imm32
  | .imulRR dst src =>
    [rexByte true dst.isExt false src.isExt, 0x0f, 0xaf,
     (0xc0 : UInt8) ||| (dst.low3 <<< 3) ||| src.low3]
  | .shiftCl op dst =>
    let modrm : UInt8 := (match op with | .shl => (0xe0 : UInt8) | .shr => (0xe8 : UInt8)) ||| dst.low3
    [rexByte true false false dst.isExt, 0xd3, modrm]
  | .shiftImm8 op dst shamt =>
    let modrm : UInt8 := (match op with | .shl => (0xe0 : UInt8) | .shr => (0xe8 : UInt8)) ||| dst.low3
    [rexByte true false false dst.isExt, 0xc1, modrm, shamt]
  | .cmpRR lhs rhs =>
    [rexByte true rhs.isExt false lhs.isExt, 0x39,
     (0xc0 : UInt8) ||| (rhs.low3 <<< 3) ||| lhs.low3]
  | .cmpRI8 lhs imm8 =>
    [rexByte true false false lhs.isExt, 0x83, (0xf8 : UInt8) ||| lhs.low3, UInt8.ofBitVec imm8]
  | .cmpRI32 lhs imm32 =>
    [rexByte true false false lhs.isExt, 0x81, (0xf8 : UInt8) ||| lhs.low3] ++ u32ToLeBytes imm32
  | .testSelf r =>
    [rexByte true r.isExt false r.isExt, 0x85, (0xc0 : UInt8) ||| (r.low3 <<< 3) ||| r.low3]
  | .incReg r =>
    [rexByte true false false r.isExt, 0xff, (0xc0 : UInt8) ||| r.low3]
  | .setccAl cc =>
    [0x0f, ccSetccOp2 cc, 0xc0]
  | .movzxAl dst =>
    let modrm : UInt8 := (0xc0 : UInt8) ||| (dst.low3 <<< 3)
    if dst.isExt then [0x44, 0x0f, 0xb6, modrm] else [0x0f, 0xb6, modrm]
  | .loadSpill dst disp8 =>
    [rexByte true dst.isExt false false, 0x8b, (0x45 : UInt8) ||| (dst.low3 <<< 3), (0 : UInt8) - disp8]
  | .storeSpill disp8 src =>
    [rexByte true src.isExt false false, 0x89, (0x45 : UInt8) ||| (src.low3 <<< 3), (0 : UInt8) - disp8]
  | .loadMemIdx dst base idx =>
    let rex := rexByte true dst.isExt idx.isExt base.isExt
    let sib : UInt8 := (idx.low3 <<< 3) ||| base.low3
    if base.low3 == 5 then
      [rex, 0x8b, (0x44 : UInt8) ||| (dst.low3 <<< 3), sib, 0x00]
    else
      [rex, 0x8b, (0x04 : UInt8) ||| (dst.low3 <<< 3), sib]
  | .storeMemIdx base idx src =>
    let rex := rexByte true src.isExt idx.isExt base.isExt
    let sib : UInt8 := (idx.low3 <<< 3) ||| base.low3
    if base.low3 == 5 then
      [rex, 0x89, (0x44 : UInt8) ||| (src.low3 <<< 3), sib, 0x00]
    else
      [rex, 0x89, (0x04 : UInt8) ||| (src.low3 <<< 3), sib]
  | .jccRel32 cc rel32 =>
    [0x0f, ccJccOp2 cc] ++ u32ToLeBytes rel32
  | .jmpRel32 rel32 =>
    [0xe9] ++ u32ToLeBytes rel32
  | .ret =>
    [0xc3]

/-- Decode a REX.W=1 (`0x48..0x4f`) x86-64 instruction via clean first-opcode match dispatch. -/
def decodeRexW (rex : UInt8) (rest : List UInt8) : Option (X86Inst × Nat) :=
  let rBit := (rex &&& 4) != 0
  let xBit := (rex &&& 2) != 0
  let bBit := (rex &&& 1) != 0
  match rest with
  | [] => none
  | op :: tail =>
    match op with
    | 0x89 =>
      match tail with
      | modrm :: tail2 =>
        let mod_ := modrm >>> 6
        let regF := (modrm >>> 3) &&& 7
        let rmF  := modrm &&& 7
        if mod_ == 3 && !xBit then
          match Gpr.ofExtLow3 rBit regF, Gpr.ofExtLow3 bBit rmF with
          | some src, some dst => some (.movRR dst src, 3)
          | _, _ => none
        else if mod_ == 1 && rmF == 5 && !xBit && !bBit then
          match tail2 with
          | dispByte :: _ =>
            if dispByte.toNat ≥ 129 then
              match Gpr.ofExtLow3 rBit regF with
              | some src => some (.storeSpill ((0 : UInt8) - dispByte) src, 4)
              | none => none
            else none
          | [] => none
        else if mod_ == 0 && rmF == 4 then
          match tail2 with
          | sib :: _ =>
            let idxF  := (sib >>> 3) &&& 7
            let baseF := sib &&& 7
            if baseF != 5 then
              match Gpr.ofExtLow3 rBit regF, Gpr.ofExtLow3 bBit baseF, Gpr.ofExtLow3 xBit idxF with
              | some src, some base, some idx =>
                if idx != .rsp then some (.storeMemIdx base idx src, 4) else none
              | _, _, _ => none
            else none
          | [] => none
        else if mod_ == 1 && rmF == 4 then
          match tail2 with
          | sib :: 0x00 :: _ =>
            let idxF  := (sib >>> 3) &&& 7
            let baseF := sib &&& 7
            if baseF == 5 then
              match Gpr.ofExtLow3 rBit regF, Gpr.ofExtLow3 bBit baseF, Gpr.ofExtLow3 xBit idxF with
              | some src, some base, some idx =>
                if idx != .rsp then some (.storeMemIdx base idx src, 5) else none
              | _, _, _ => none
            else none
          | _ => none
        else none
      | [] => none
    | 0x8b =>
      match tail with
      | modrm :: tail2 =>
        let mod_ := modrm >>> 6
        let regF := (modrm >>> 3) &&& 7
        let rmF  := modrm &&& 7
        if mod_ == 1 && rmF == 5 && !xBit && !bBit then
          match tail2 with
          | dispByte :: _ =>
            if dispByte.toNat ≥ 129 then
              match Gpr.ofExtLow3 rBit regF with
              | some dst => some (.loadSpill dst ((0 : UInt8) - dispByte), 4)
              | none => none
            else none
          | [] => none
        else if mod_ == 0 && rmF == 4 then
          match tail2 with
          | sib :: _ =>
            let idxF  := (sib >>> 3) &&& 7
            let baseF := sib &&& 7
            if baseF != 5 then
              match Gpr.ofExtLow3 rBit regF, Gpr.ofExtLow3 bBit baseF, Gpr.ofExtLow3 xBit idxF with
              | some dst, some base, some idx =>
                if idx != .rsp then some (.loadMemIdx dst base idx, 4) else none
              | _, _, _ => none
            else none
          | [] => none
        else if mod_ == 1 && rmF == 4 then
          match tail2 with
          | sib :: 0x00 :: _ =>
            let idxF  := (sib >>> 3) &&& 7
            let baseF := sib &&& 7
            if baseF == 5 then
              match Gpr.ofExtLow3 rBit regF, Gpr.ofExtLow3 bBit baseF, Gpr.ofExtLow3 xBit idxF with
              | some dst, some base, some idx =>
                if idx != .rsp then some (.loadMemIdx dst base idx, 5) else none
              | _, _, _ => none
            else none
          | _ => none
        else none
      | [] => none
    | 0xc7 =>
      match tail with
      | modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
        if !rBit && !xBit && (modrm &&& 0xf8) == 0xc0 then
          match Gpr.ofExtLow3 bBit (modrm &&& 7) with
          | some dst => some (.movImm32S dst (leBytesToU32 b0 b1 b2 b3), 7)
          | none => none
        else none
      | _ => none
    | 0x83 =>
      match tail with
      | modrm :: immByte :: _ =>
        if !rBit && !xBit && (modrm >>> 6) == 3 then
          let subop := (modrm >>> 3) &&& 7
          match Gpr.ofExtLow3 bBit (modrm &&& 7) with
          | some dst =>
            if subop == 7 then some (.cmpRI8 dst immByte.toBitVec, 4)
            else match aluRiOfSubop? subop with
              | some aop => some (.aluRI8 aop dst immByte.toBitVec, 4)
              | none => none
          | none => none
        else none
      | _ => none
    | 0x81 =>
      match tail with
      | modrm :: b0 :: b1 :: b2 :: b3 :: _ =>
        if !rBit && !xBit && (modrm >>> 6) == 3 then
          let subop := (modrm >>> 3) &&& 7
          match Gpr.ofExtLow3 bBit (modrm &&& 7) with
          | some dst =>
            if subop == 7 then some (.cmpRI32 dst (leBytesToU32 b0 b1 b2 b3), 7)
            else match aluRiOfSubop? subop with
              | some aop => some (.aluRI32 aop dst (leBytesToU32 b0 b1 b2 b3), 7)
              | none => none
          | none => none
        else none
      | _ => none
    | 0x39 =>
      match tail with
      | modrm :: _ =>
        if !xBit && (modrm >>> 6) == 3 then
          match Gpr.ofExtLow3 bBit (modrm &&& 7), Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7) with
          | some lhs, some rhs => some (.cmpRR lhs rhs, 3)
          | _, _ => none
        else none
      | [] => none
    | 0x0f =>
      match tail with
      | 0xaf :: modrm :: _ =>
        if !xBit && (modrm >>> 6) == 3 then
          match Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7), Gpr.ofExtLow3 bBit (modrm &&& 7) with
          | some dst, some src => some (.imulRR dst src, 4)
          | _, _ => none
        else none
      | _ => none
    | 0xd3 =>
      match tail with
      | modrm :: _ =>
        if !rBit && !xBit then
          let hi := modrm &&& 0xf8
          match Gpr.ofExtLow3 bBit (modrm &&& 7) with
          | some dst =>
            if hi == 0xe0 then some (.shiftCl .shl dst, 3)
            else if hi == 0xe8 then some (.shiftCl .shr dst, 3)
            else none
          | none => none
        else none
      | [] => none
    | 0xc1 =>
      match tail with
      | modrm :: sh :: _ =>
        if !rBit && !xBit then
          let hi := modrm &&& 0xf8
          match Gpr.ofExtLow3 bBit (modrm &&& 7) with
          | some dst =>
            if hi == 0xe0 then some (.shiftImm8 .shl dst sh, 4)
            else if hi == 0xe8 then some (.shiftImm8 .shr dst sh, 4)
            else none
          | none => none
        else none
      | _ => none
    | 0x85 =>
      match tail with
      | modrm :: _ =>
        if !xBit && rBit == bBit && (modrm >>> 6) == 3 && ((modrm >>> 3) &&& 7) == (modrm &&& 7) then
          match Gpr.ofExtLow3 bBit (modrm &&& 7) with
          | some r => some (.testSelf r, 3)
          | none => none
        else none
      | [] => none
    | 0xff =>
      match tail with
      | modrm :: _ =>
        if !rBit && !xBit && (modrm &&& 0xf8) == 0xc0 then
          match Gpr.ofExtLow3 bBit (modrm &&& 7) with
          | some r => some (.incReg r, 3)
          | none => none
        else none
      | [] => none
    | op =>
      if (op &&& 0xf8) == 0xb8 then
        match tail with
        | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
          if !rBit && !xBit then
            match Gpr.ofExtLow3 bBit (op &&& 7) with
            | some dst => some (.movImm64 dst (leBytesToU64 b0 b1 b2 b3 b4 b5 b6 b7), 10)
            | none => none
          else none
        | _ => none
      else
        match aluRrOfOpcode? op, tail with
        | some aop, modrm :: _ =>
          if !xBit && (modrm >>> 6) == 3 then
            match Gpr.ofExtLow3 bBit (modrm &&& 7), Gpr.ofExtLow3 rBit ((modrm >>> 3) &&& 7) with
            | some dst, some src => some (.aluRR aop dst src, 3)
            | _, _ => none
          else none
        | _, _ => none

/-- Independent raw-byte prefix decoder for x86-64 machine code (first-byte dispatch). -/
def decodePrefix (bs : List UInt8) : Option (X86Inst × Nat) :=
  match bs with
  | [] => none
  | b :: rest =>
    if b == 0xc3 then some (.ret, 1)
    else if b == 0xe9 then
      match rest with
      | b0 :: b1 :: b2 :: b3 :: _ => some (.jmpRel32 (leBytesToU32 b0 b1 b2 b3), 5)
      | _ => none
    else if b == 0x0f then
      match rest with
      | [] => none
      | op2 :: tail =>
        if op2 == 0xb6 then
          match tail with
          | modrm :: _ =>
            if (modrm >>> 6) == 3 && (modrm &&& 7) == 0 then
              match Gpr.ofExtLow3 false ((modrm >>> 3) &&& 7) with
              | some dst => some (.movzxAl dst, 3)
              | none => none
            else none
          | [] => none
        else match ccOfJccOp2? op2 with
        | some cc =>
          match tail with
          | b0 :: b1 :: b2 :: b3 :: _ => some (.jccRel32 cc (leBytesToU32 b0 b1 b2 b3), 6)
          | _ => none
        | none =>
          match ccOfSetccOp2? op2, tail with
          | some cc, 0xc0 :: _ => some (.setccAl cc, 3)
          | _, _ => none
    else if b == 0x31 then
      match rest with
      | modrm :: _ =>
        if (modrm >>> 6) == 3 && ((modrm >>> 3) &&& 7) == (modrm &&& 7) then
          match Gpr.ofExtLow3 false (modrm &&& 7) with
          | some dst => some (.xorSelf32 dst, 2)
          | none => none
        else none
      | [] => none
    else if b == 0x41 then
      match rest with
      | op :: tail =>
        if (op &&& 0xf8) == 0x50 then
          match Gpr.ofExtLow3 true (op &&& 7) with
          | some r => some (.pushReg r, 2)
          | none => none
        else if (op &&& 0xf8) == 0x58 then
          match Gpr.ofExtLow3 true (op &&& 7) with
          | some r => some (.popReg r, 2)
          | none => none
        else if (op &&& 0xf8) == 0xb8 then
          match tail with
          | b0 :: b1 :: b2 :: b3 :: _ =>
            match Gpr.ofExtLow3 true (op &&& 7) with
            | some dst => some (.movImm32Z dst (leBytesToU32 b0 b1 b2 b3), 6)
            | none => none
          | _ => none
        else none
      | [] => none
    else if b == 0x44 then
      match rest with
      | 0x0f :: 0xb6 :: modrm :: _ =>
        if (modrm >>> 6) == 3 && (modrm &&& 7) == 0 then
          match Gpr.ofExtLow3 true ((modrm >>> 3) &&& 7) with
          | some dst => some (.movzxAl dst, 4)
          | none => none
        else none
      | _ => none
    else if b == 0x45 then
      match rest with
      | 0x31 :: modrm :: _ =>
        if (modrm >>> 6) == 3 && ((modrm >>> 3) &&& 7) == (modrm &&& 7) then
          match Gpr.ofExtLow3 true (modrm &&& 7) with
          | some dst => some (.xorSelf32 dst, 3)
          | none => none
        else none
      | _ => none
    else if b.toNat ≥ 0x48 && b.toNat ≤ 0x4f then
      decodeRexW b rest
    else if (b &&& 0xf8) == 0x50 then
      match Gpr.ofExtLow3 false (b &&& 7) with
      | some r => some (.pushReg r, 1)
      | none => none
    else if (b &&& 0xf8) == 0x58 then
      match Gpr.ofExtLow3 false (b &&& 7) with
      | some r => some (.popReg r, 1)
      | none => none
    else if (b &&& 0xf8) == 0xb8 then
      match rest with
      | b0 :: b1 :: b2 :: b3 :: _ =>
        match Gpr.ofExtLow3 false (b &&& 7) with
        | some dst => some (.movImm32Z dst (leBytesToU32 b0 b1 b2 b3), 5)
        | none => none
      | _ => none
    else none

/-- Decode the x86-64 instruction at byte offset `pc` in `code`, returning `(inst, nextPc)`. -/
def decodeAt (code : List UInt8) (pc : Nat) : Option (X86Inst × Nat) :=
  match decodePrefix (code.drop pc) with
  | some (inst, len) => some (inst, pc + len)
  | none => none

/-- Well-formedness predicate for encodable instructions (excludes invalid SIB `idx = rsp`
    and out-of-range spill `disp8` outside `1..127`). -/
def wfInst : X86Inst → Prop
  | .loadSpill _ disp8 => 1 ≤ disp8.toNat ∧ disp8.toNat ≤ 127
  | .storeSpill disp8 _ => 1 ≤ disp8.toNat ∧ disp8.toNat ≤ 127
  | .loadMemIdx _ _ idx => idx ≠ .rsp
  | .storeMemIdx _ idx _ => idx ≠ .rsp
  | _ => True

/-! ### Factored Per-Instruction Decoder Roundtrip Lemmas (8 MiB `nanoda_bin` Safe) -/

private theorem leBytesToU32_u32ToLeBytes (v : BitVec 32) :
    leBytesToU32
      (UInt8.ofBitVec (v.extractLsb' 0 8))
      (UInt8.ofBitVec (v.extractLsb' 8 8))
      (UInt8.ofBitVec (v.extractLsb' 16 8))
      (UInt8.ofBitVec (v.extractLsb' 24 8)) = v :=
  byte_reassemble_32 v

private theorem leBytesToU64_u64ToLeBytes (v : BitVec 64) :
    leBytesToU64
      (UInt8.ofBitVec (v.extractLsb' 0 8))
      (UInt8.ofBitVec (v.extractLsb' 8 8))
      (UInt8.ofBitVec (v.extractLsb' 16 8))
      (UInt8.ofBitVec (v.extractLsb' 24 8))
      (UInt8.ofBitVec (v.extractLsb' 32 8))
      (UInt8.ofBitVec (v.extractLsb' 40 8))
      (UInt8.ofBitVec (v.extractLsb' 48 8))
      (UInt8.ofBitVec (v.extractLsb' 56 8)) = v :=
  byte_reassemble_64 v

private theorem u8_lt8_cases (x : UInt8) (hx : x.toNat < 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  have h : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨
           x.toNat = 4 ∨ x.toNat = 5 ∨ x.toNat = 6 ∨ x.toNat = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h
  · left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; right; left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; right; right; left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; right; right; right; left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; right; right; right; right; left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; right; right; right; right; right; left; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
  · right; right; right; right; right; right; right; exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem modrm_rr_extract_u8 (a b : UInt8) (ha : a.toNat < 8) (hb : b.toNat < 8) :
    (((0xc0 : UInt8) ||| (a <<< 3) ||| b) >>> 6) = 3 ∧
    ((((0xc0 : UInt8) ||| (a <<< 3) ||| b) >>> 3) &&& 7) = a ∧
    (((0xc0 : UInt8) ||| (a <<< 3) ||| b) &&& 7) = b := by
  rcases u8_lt8_cases a ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases u8_lt8_cases b hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  decide

private theorem sib_extract_u8 (a b : UInt8) (ha : a.toNat < 8) (hb : b.toNat < 8) :
    (((a <<< 3) ||| b) >>> 3 &&& 7) = a ∧
    (((a <<< 3) ||| b) &&& 7) = b := by
  rcases u8_lt8_cases a ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases u8_lt8_cases b hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  decide

private theorem gpr_low3_lt8 (r : Gpr) : r.low3.toNat < 8 := by cases r <;> decide

private theorem decodePrefix_rexW_eq (r x b : Bool) (rest : List UInt8) :
    decodePrefix (rexByte true r x b :: rest) = decodeRexW (rexByte true r x b) rest := by
  cases r <;> cases x <;> cases b <;> rfl

private theorem rexByte_extract (r x b : Bool) :
    ((rexByte true r x b &&& 4) != 0) = r ∧
    ((rexByte true r x b &&& 2) != 0) = x ∧
    ((rexByte true r x b &&& 1) != 0) = b := by
  cases r <;> cases x <;> cases b <;> decide

private theorem decodePrefix_pushReg (r : Gpr) (rest : List UInt8) :
    decodePrefix (encodeInst (.pushReg r) ++ rest) = some (.pushReg r, (encodeInst (.pushReg r)).length) := by
  cases r <;> rfl

private theorem decodePrefix_popReg (r : Gpr) (rest : List UInt8) :
    decodePrefix (encodeInst (.popReg r) ++ rest) = some (.popReg r, (encodeInst (.popReg r)).length) := by
  cases r <;> rfl

private theorem decodePrefix_movRR (dst src : Gpr) (rest : List UInt8) :
    decodePrefix (encodeInst (.movRR dst src) ++ rest) = some (.movRR dst src, 3) := by
  obtain ⟨hr, hx, hb⟩ := rexByte_extract src.isExt false dst.isExt
  obtain ⟨hm, hreg, hrm⟩ := modrm_rr_extract_u8 src.low3 dst.low3 (gpr_low3_lt8 src) (gpr_low3_lt8 dst)
  unfold encodeInst; simp only [List.cons_append, List.nil_append]
  rw [decodePrefix_rexW_eq]; unfold decodeRexW
  simp [hr, hx, hb, hm, hreg, hrm, Gpr.ofExtLow3_eq]

private theorem decodePrefix_movImm64 (dst : Gpr) (imm : BitVec 64) (rest : List UInt8) :
    decodePrefix (encodeInst (.movImm64 dst imm) ++ rest) = some (.movImm64 dst imm, 10) := by
  have h1 : ∀ (r : Gpr) (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8),
      decodePrefix ([rexByte true false false r.isExt, (0xb8 : UInt8) ||| r.low3,
        b0, b1, b2, b3, b4, b5, b6, b7] ++ rest) =
      some (.movImm64 r (leBytesToU64 b0 b1 b2 b3 b4 b5 b6 b7), 10) := by
    intro r b0 b1 b2 b3 b4 b5 b6 b7; cases r <;> rfl
  unfold encodeInst u64ToLeBytes; simp only [List.cons_append, List.nil_append]
  have h := h1 dst
    (UInt8.ofBitVec (imm.extractLsb' 0 8)) (UInt8.ofBitVec (imm.extractLsb' 8 8))
    (UInt8.ofBitVec (imm.extractLsb' 16 8)) (UInt8.ofBitVec (imm.extractLsb' 24 8))
    (UInt8.ofBitVec (imm.extractLsb' 32 8)) (UInt8.ofBitVec (imm.extractLsb' 40 8))
    (UInt8.ofBitVec (imm.extractLsb' 48 8)) (UInt8.ofBitVec (imm.extractLsb' 56 8))
  rw [leBytesToU64_u64ToLeBytes] at h
  simpa using h

private theorem decodePrefix_movImm32Z (dst : Gpr) (imm : BitVec 32) (rest : List UInt8) :
    decodePrefix (encodeInst (.movImm32Z dst imm) ++ rest) =
    some (.movImm32Z dst imm, (encodeInst (.movImm32Z dst imm)).length) := by
  have h1 : ∀ (r : Gpr) (b0 b1 b2 b3 : UInt8),
      decodePrefix ((if r.isExt then [0x41, (0xb8 : UInt8) ||| r.low3] else [(0xb8 : UInt8) ||| r.low3]) ++
        [b0, b1, b2, b3] ++ rest) =
      some (.movImm32Z r (leBytesToU32 b0 b1 b2 b3), if r.isExt then 6 else 5) := by
    intro r b0 b1 b2 b3; cases r <;> rfl
  unfold encodeInst u32ToLeBytes
  have h := h1 dst (UInt8.ofBitVec (imm.extractLsb' 0 8)) (UInt8.ofBitVec (imm.extractLsb' 8 8))
    (UInt8.ofBitVec (imm.extractLsb' 16 8)) (UInt8.ofBitVec (imm.extractLsb' 24 8))
  rw [leBytesToU32_u32ToLeBytes] at h
  have hlen : ((if dst.isExt then [0x41, (0xb8 : UInt8) ||| dst.low3] else [(0xb8 : UInt8) ||| dst.low3]) ++
      [UInt8.ofBitVec (imm.extractLsb' 0 8), UInt8.ofBitVec (imm.extractLsb' 8 8),
       UInt8.ofBitVec (imm.extractLsb' 16 8), UInt8.ofBitVec (imm.extractLsb' 24 8)]).length =
      if dst.isExt then 6 else 5 := by
    cases dst.isExt <;> rfl
  rw [hlen]; exact h

private theorem decodePrefix_movImm32S (dst : Gpr) (imm : BitVec 32) (rest : List UInt8) :
    decodePrefix (encodeInst (.movImm32S dst imm) ++ rest) = some (.movImm32S dst imm, 7) := by
  obtain ⟨hr, hx, hb⟩ := rexByte_extract false false dst.isExt
  have hm : ((((0xc0 : UInt8) ||| dst.low3) &&& 0xf8) == 0xc0) = true ∧ (((0xc0 : UInt8) ||| dst.low3) &&& 7) = dst.low3 := by
    cases dst <;> decide
  unfold encodeInst u32ToLeBytes; simp only [List.cons_append, List.nil_append]
  rw [decodePrefix_rexW_eq]; unfold decodeRexW
  simp [hr, hx, hb, hm, Gpr.ofExtLow3_eq, leBytesToU32_u32ToLeBytes]

private theorem decodePrefix_xorSelf32 (dst : Gpr) (rest : List UInt8) :
    decodePrefix (encodeInst (.xorSelf32 dst) ++ rest) =
    some (.xorSelf32 dst, (encodeInst (.xorSelf32 dst)).length) := by
  cases dst <;> rfl

private theorem aluRiSubop_lt8 (op : AluOp) : (aluRiSubop op).toNat < 8 := by
  cases op <;> decide

private theorem decodePrefix_aluRR_tail (op : AluOp) (dst src : Gpr) (rest : List UInt8) :
    decodePrefix (encodeInst (.aluRR op dst src) ++ rest) = some (.aluRR op dst src, 3) := by
  obtain ⟨hr, hx, hb⟩ := rexByte_extract src.isExt false dst.isExt
  obtain ⟨hm, hreg, hrm⟩ := modrm_rr_extract_u8 src.low3 dst.low3 (gpr_low3_lt8 src) (gpr_low3_lt8 dst)
  cases op <;>
    (unfold encodeInst; simp only [List.cons_append, List.nil_append, aluRrOpcode];
     rw [decodePrefix_rexW_eq]; unfold decodeRexW;
     simp [aluRrOfOpcode?, hr, hx, hb, hm, hreg, hrm, Gpr.ofExtLow3_eq];
     try (intro h; cases h))

private theorem decodePrefix_aluRI8 (op : AluOp) (dst : Gpr) (imm8 : BitVec 8) (rest : List UInt8) :
    decodePrefix (encodeInst (.aluRI8 op dst imm8) ++ rest) = some (.aluRI8 op dst imm8, 4) := by
  obtain ⟨hr, hx, hb⟩ := rexByte_extract false false dst.isExt
  obtain ⟨hm, hreg, hrm⟩ := modrm_rr_extract_u8 (aluRiSubop op) dst.low3 (aluRiSubop_lt8 op) (gpr_low3_lt8 dst)
  unfold encodeInst; simp only [List.cons_append, List.nil_append]
  rw [decodePrefix_rexW_eq]; unfold decodeRexW
  simp only [hr, hx, hb, hm, hreg, hrm, Gpr.ofExtLow3_eq]
  cases op <;> simp [aluRiSubop, aluRiOfSubop?]

private theorem decodePrefix_aluRI32 (op : AluOp) (dst : Gpr) (imm32 : BitVec 32) (rest : List UInt8) :
    decodePrefix (encodeInst (.aluRI32 op dst imm32) ++ rest) = some (.aluRI32 op dst imm32, 7) := by
  obtain ⟨hr, hx, hb⟩ := rexByte_extract false false dst.isExt
  obtain ⟨hm, hreg, hrm⟩ := modrm_rr_extract_u8 (aluRiSubop op) dst.low3 (aluRiSubop_lt8 op) (gpr_low3_lt8 dst)
  unfold encodeInst u32ToLeBytes; simp only [List.cons_append, List.nil_append]
  rw [decodePrefix_rexW_eq]; unfold decodeRexW
  simp only [hr, hx, hb, hm, hreg, hrm, Gpr.ofExtLow3_eq, leBytesToU32_u32ToLeBytes]
  cases op <;> simp [aluRiSubop, aluRiOfSubop?]

private theorem decodePrefix_imulRR (dst src : Gpr) (rest : List UInt8) :
    decodePrefix (encodeInst (.imulRR dst src) ++ rest) = some (.imulRR dst src, 4) := by
  obtain ⟨hr, hx, hb⟩ := rexByte_extract dst.isExt false src.isExt
  obtain ⟨hm, hreg, hrm⟩ := modrm_rr_extract_u8 dst.low3 src.low3 (gpr_low3_lt8 dst) (gpr_low3_lt8 src)
  unfold encodeInst; simp only [List.cons_append, List.nil_append]
  rw [decodePrefix_rexW_eq]; unfold decodeRexW
  simp [hr, hx, hb, hm, hreg, hrm, Gpr.ofExtLow3_eq]

private theorem decodePrefix_shiftCl (op : ShiftOp) (dst : Gpr) (rest : List UInt8) :
    decodePrefix (encodeInst (.shiftCl op dst) ++ rest) = some (.shiftCl op dst, 3) := by
  cases op <;> cases dst <;> rfl

private theorem decodePrefix_shiftImm8 (op : ShiftOp) (dst : Gpr) (sh : UInt8) (rest : List UInt8) :
    decodePrefix (encodeInst (.shiftImm8 op dst sh) ++ rest) = some (.shiftImm8 op dst sh, 4) := by
  cases op <;> cases dst <;> rfl

private theorem decodePrefix_cmpRR (lhs rhs : Gpr) (rest : List UInt8) :
    decodePrefix (encodeInst (.cmpRR lhs rhs) ++ rest) = some (.cmpRR lhs rhs, 3) := by
  obtain ⟨hr, hx, hb⟩ := rexByte_extract rhs.isExt false lhs.isExt
  obtain ⟨hm, hreg, hrm⟩ := modrm_rr_extract_u8 rhs.low3 lhs.low3 (gpr_low3_lt8 rhs) (gpr_low3_lt8 lhs)
  unfold encodeInst; simp only [List.cons_append, List.nil_append]
  rw [decodePrefix_rexW_eq]; unfold decodeRexW
  simp [hr, hx, hb, hm, hreg, hrm, Gpr.ofExtLow3_eq]

private theorem decodePrefix_cmpRI8 (lhs : Gpr) (imm8 : BitVec 8) (rest : List UInt8) :
    decodePrefix (encodeInst (.cmpRI8 lhs imm8) ++ rest) = some (.cmpRI8 lhs imm8, 4) := by
  cases lhs <;> rfl

private theorem decodePrefix_cmpRI32 (lhs : Gpr) (imm32 : BitVec 32) (rest : List UInt8) :
    decodePrefix (encodeInst (.cmpRI32 lhs imm32) ++ rest) = some (.cmpRI32 lhs imm32, 7) := by
  obtain ⟨hr, hx, hb⟩ := rexByte_extract false false lhs.isExt
  have hm : (((0xf8 : UInt8) ||| lhs.low3) >>> 6) = 3 ∧ ((((0xf8 : UInt8) ||| lhs.low3) >>> 3) &&& 7) = 7 ∧
      (((0xf8 : UInt8) ||| lhs.low3) &&& 7) = lhs.low3 := by
    cases lhs <;> decide
  unfold encodeInst u32ToLeBytes; simp only [List.cons_append, List.nil_append]
  rw [decodePrefix_rexW_eq]; unfold decodeRexW
  simp [hr, hx, hb, hm, Gpr.ofExtLow3_eq, leBytesToU32_u32ToLeBytes]

private theorem decodePrefix_testSelf (r : Gpr) (rest : List UInt8) :
    decodePrefix (encodeInst (.testSelf r) ++ rest) = some (.testSelf r, 3) := by
  obtain ⟨hr, hx, hb⟩ := rexByte_extract r.isExt false r.isExt
  obtain ⟨hm, hreg, hrm⟩ := modrm_rr_extract_u8 r.low3 r.low3 (gpr_low3_lt8 r) (gpr_low3_lt8 r)
  unfold encodeInst; simp only [List.cons_append, List.nil_append]
  rw [decodePrefix_rexW_eq]; unfold decodeRexW
  simp [hr, hx, hb, hm, hreg, hrm, Gpr.ofExtLow3_eq]

private theorem decodePrefix_incReg (r : Gpr) (rest : List UInt8) :
    decodePrefix (encodeInst (.incReg r) ++ rest) = some (.incReg r, 3) := by
  cases r <;> rfl

private theorem decodePrefix_setccAl (cc : CondCode) (rest : List UInt8) :
    decodePrefix (encodeInst (.setccAl cc) ++ rest) = some (.setccAl cc, 3) := by
  cases cc <;> rfl

private theorem decodePrefix_movzxAl (dst : Gpr) (rest : List UInt8) :
    decodePrefix (encodeInst (.movzxAl dst) ++ rest) =
    some (.movzxAl dst, (encodeInst (.movzxAl dst)).length) := by
  cases dst <;> rfl

private theorem neg_neg_u8 (x : UInt8) : (0 : UInt8) - ((0 : UInt8) - x) = x := by
  have h1 : ((0 : UInt8) - ((0 : UInt8) - x)).toNat = x.toNat := by
    simp only [UInt8.toNat_sub, UInt8.toNat_zero]
    have hx := x.toNat_lt
    omega
  exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)

private theorem neg_u8_ge_129 {d : UInt8} (h1 : 1 ≤ d.toNat) (h2 : d.toNat ≤ 127) :
    ((0 : UInt8) - d).toNat ≥ 129 := by
  simp only [UInt8.toNat_sub, UInt8.toNat_zero]
  omega

private theorem decodePrefix_loadSpill (dst : Gpr) (disp8 : UInt8)
    (h1 : 1 ≤ disp8.toNat) (h2 : disp8.toNat ≤ 127) (rest : List UInt8) :
    decodePrefix (encodeInst (.loadSpill dst disp8) ++ rest) = some (.loadSpill dst disp8, 4) := by
  have hge := neg_u8_ge_129 h1 h2
  have hnn := neg_neg_u8 disp8
  obtain ⟨hr, hx, hb⟩ := rexByte_extract dst.isExt false false
  have hm : (((0x45 : UInt8) ||| (dst.low3 <<< 3)) >>> 6) = 1 ∧
      ((((0x45 : UInt8) ||| (dst.low3 <<< 3)) >>> 3) &&& 7) = dst.low3 ∧
      (((0x45 : UInt8) ||| (dst.low3 <<< 3)) &&& 7) = 5 := by
    cases dst <;> decide
  unfold encodeInst; simp only [List.cons_append, List.nil_append]
  rw [decodePrefix_rexW_eq]; unfold decodeRexW
  simp only [hr, hx, hb, hm.1, hm.2.1, hm.2.2, hge, hnn, Gpr.ofExtLow3_eq,
    Bool.not_false, Bool.and_self, beq_self_eq_true, ↓reduceIte]

private theorem decodePrefix_storeSpill (disp8 : UInt8) (src : Gpr)
    (h1 : 1 ≤ disp8.toNat) (h2 : disp8.toNat ≤ 127) (rest : List UInt8) :
    decodePrefix (encodeInst (.storeSpill disp8 src) ++ rest) = some (.storeSpill disp8 src, 4) := by
  have hge := neg_u8_ge_129 h1 h2
  have hnn := neg_neg_u8 disp8
  obtain ⟨hr, hx, hb⟩ := rexByte_extract src.isExt false false
  have hm : (((0x45 : UInt8) ||| (src.low3 <<< 3)) >>> 6) = 1 ∧
      ((((0x45 : UInt8) ||| (src.low3 <<< 3)) >>> 3) &&& 7) = src.low3 ∧
      (((0x45 : UInt8) ||| (src.low3 <<< 3)) &&& 7) = 5 := by
    cases src <;> decide
  unfold encodeInst; simp only [List.cons_append, List.nil_append]
  rw [decodePrefix_rexW_eq]; unfold decodeRexW
  simp only [hr, hx, hb, hm.1, hm.2.1, hm.2.2, hge, hnn, Gpr.ofExtLow3_eq,
    Bool.not_false, Bool.and_self, beq_self_eq_true, ↓reduceIte]
  rfl

private theorem modrm_sib_extract (r b i : Gpr) :
    (((0x04 : UInt8) ||| (r.low3 <<< 3)) >>> 6) = 0 ∧
    ((((0x04 : UInt8) ||| (r.low3 <<< 3)) >>> 3) &&& 7) = r.low3 ∧
    (((0x04 : UInt8) ||| (r.low3 <<< 3)) &&& 7) = 4 ∧
    (((0x44 : UInt8) ||| (r.low3 <<< 3)) >>> 6) = 1 ∧
    ((((0x44 : UInt8) ||| (r.low3 <<< 3)) >>> 3) &&& 7) = r.low3 ∧
    (((0x44 : UInt8) ||| (r.low3 <<< 3)) &&& 7) = 4 ∧
    ((((i.low3 <<< 3) ||| b.low3) >>> 3) &&& 7) = i.low3 ∧
    (((i.low3 <<< 3) ||| b.low3) &&& 7) = b.low3 := by
  obtain ⟨hs1, hs2⟩ := sib_extract_u8 i.low3 b.low3 (gpr_low3_lt8 i) (gpr_low3_lt8 b)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hs1, hs2⟩
  · cases r <;> decide
  · cases r <;> decide
  · cases r <;> decide
  · cases r <;> decide
  · cases r <;> decide
  · cases r <;> decide

private theorem decodePrefix_loadMemIdx (dst base idx : Gpr) (hidx : idx ≠ .rsp) (rest : List UInt8) :
    decodePrefix (encodeInst (.loadMemIdx dst base idx) ++ rest) =
    some (.loadMemIdx dst base idx, (encodeInst (.loadMemIdx dst base idx)).length) := by
  obtain ⟨hr, hx, hb⟩ := rexByte_extract dst.isExt idx.isExt base.isExt
  obtain ⟨hm0, hreg0, hrm0, hm1, hreg1, hrm1, hsibi, hsibb⟩ := modrm_sib_extract dst base idx
  unfold encodeInst
  by_cases h5 : base.low3 == 5
  · simp only [h5, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    rw [decodePrefix_rexW_eq]
    unfold decodeRexW
    simp only [hr, hx, hb, hm1, hreg1, hrm1, hsibi, hsibb, h5,
      Gpr.ofExtLow3_eq, bne_iff_ne, ne_eq, hidx, not_false_eq_true, ↓reduceIte]
    rfl
  · simp only [h5, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.length_cons, List.length_nil]
    rw [decodePrefix_rexW_eq]
    unfold decodeRexW
    have h01 : ((0 : UInt8) == 1) = false := rfl
    have h45 : ((4 : UInt8) == 5) = false := rfl
    simp only [hr, hx, hb, hm0, hreg0, hrm0, hsibi, hsibb, h01, h45,
      Bool.false_and, Bool.false_eq_true, beq_self_eq_true, Bool.and_self,
      Gpr.ofExtLow3_eq, bne_iff_ne, ne_eq, hidx, not_false_eq_true, ↓reduceIte]
    have h5ne : base.low3 ≠ 5 := fun heq => h5 (beq_iff_eq.mpr heq)
    simp [h5ne]

private theorem decodePrefix_storeMemIdx (base idx src : Gpr) (hidx : idx ≠ .rsp) (rest : List UInt8) :
    decodePrefix (encodeInst (.storeMemIdx base idx src) ++ rest) =
    some (.storeMemIdx base idx src, (encodeInst (.storeMemIdx base idx src)).length) := by
  obtain ⟨hr, hx, hb⟩ := rexByte_extract src.isExt idx.isExt base.isExt
  obtain ⟨hm0, hreg0, hrm0, hm1, hreg1, hrm1, hsibi, hsibb⟩ := modrm_sib_extract src base idx
  unfold encodeInst
  by_cases h5 : base.low3 == 5
  · simp only [h5, ↓reduceIte, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
    rw [decodePrefix_rexW_eq]
    unfold decodeRexW
    simp only [hr, hx, hb, hm1, hreg1, hrm1, hsibi, hsibb, h5,
      Gpr.ofExtLow3_eq, bne_iff_ne, ne_eq, hidx, not_false_eq_true, ↓reduceIte]
    rfl
  · simp only [h5, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append,
      List.length_cons, List.length_nil]
    rw [decodePrefix_rexW_eq]
    unfold decodeRexW
    have h03 : ((0 : UInt8) == 3) = false := rfl
    have h01 : ((0 : UInt8) == 1) = false := rfl
    have h45 : ((4 : UInt8) == 5) = false := rfl
    simp only [hr, hx, hb, hm0, hreg0, hrm0, hsibi, hsibb, h03, h01, h45,
      Bool.false_and, Bool.false_eq_true, beq_self_eq_true, Bool.and_self,
      Gpr.ofExtLow3_eq, bne_iff_ne, ne_eq, hidx, not_false_eq_true, ↓reduceIte]
    have h5ne : base.low3 ≠ 5 := fun heq => h5 (beq_iff_eq.mpr heq)
    simp [h5ne]

private theorem decodePrefix_jccRel32 (cc : CondCode) (rel32 : BitVec 32) (rest : List UInt8) :
    decodePrefix (encodeInst (.jccRel32 cc rel32) ++ rest) = some (.jccRel32 cc rel32, 6) := by
  cases cc <;> simp [encodeInst, u32ToLeBytes, decodePrefix, ccJccOp2, ccOfJccOp2?,
    leBytesToU32_u32ToLeBytes]

private theorem decodePrefix_jmpRel32 (rel32 : BitVec 32) (rest : List UInt8) :
    decodePrefix (encodeInst (.jmpRel32 rel32) ++ rest) = some (.jmpRel32 rel32, 5) := by
  simp [encodeInst, u32ToLeBytes, decodePrefix, leBytesToU32_u32ToLeBytes]

/-- Master byte-level x86-64 decoder roundtrip theorem: for ANY well-formed instruction `inst`,
    decoding the bytes produced by `encodeInst inst` followed by arbitrary trailing bytes `rest`
    recovers `inst` and its exact byte length. -/
theorem decodePrefix_encodeInst (inst : X86Inst) (hwf : wfInst inst) (rest : List UInt8) :
    decodePrefix (encodeInst inst ++ rest) = some (inst, (encodeInst inst).length) := by
  cases inst with
  | pushReg r => exact decodePrefix_pushReg r rest
  | popReg r => exact decodePrefix_popReg r rest
  | movRR dst src => exact decodePrefix_movRR dst src rest
  | movImm64 dst imm => exact decodePrefix_movImm64 dst imm rest
  | movImm32Z dst imm => exact decodePrefix_movImm32Z dst imm rest
  | movImm32S dst imm => exact decodePrefix_movImm32S dst imm rest
  | xorSelf32 dst => exact decodePrefix_xorSelf32 dst rest
  | aluRR op dst src => exact decodePrefix_aluRR_tail op dst src rest
  | aluRI8 op dst imm8 => exact decodePrefix_aluRI8 op dst imm8 rest
  | aluRI32 op dst imm32 => exact decodePrefix_aluRI32 op dst imm32 rest
  | imulRR dst src => exact decodePrefix_imulRR dst src rest
  | shiftCl op dst => exact decodePrefix_shiftCl op dst rest
  | shiftImm8 op dst sh => exact decodePrefix_shiftImm8 op dst sh rest
  | cmpRR lhs rhs => exact decodePrefix_cmpRR lhs rhs rest
  | cmpRI8 lhs imm8 => exact decodePrefix_cmpRI8 lhs imm8 rest
  | cmpRI32 lhs imm32 => exact decodePrefix_cmpRI32 lhs imm32 rest
  | testSelf r => exact decodePrefix_testSelf r rest
  | incReg r => exact decodePrefix_incReg r rest
  | setccAl cc => exact decodePrefix_setccAl cc rest
  | movzxAl dst => exact decodePrefix_movzxAl dst rest
  | loadSpill dst disp8 => exact decodePrefix_loadSpill dst disp8 hwf.1 hwf.2 rest
  | storeSpill disp8 src => exact decodePrefix_storeSpill disp8 src hwf.1 hwf.2 rest
  | loadMemIdx dst base idx => exact decodePrefix_loadMemIdx dst base idx hwf rest
  | storeMemIdx base idx src => exact decodePrefix_storeMemIdx base idx src hwf rest
  | jccRel32 cc rel32 => exact decodePrefix_jccRel32 cc rel32 rest
  | jmpRel32 rel32 => exact decodePrefix_jmpRel32 rel32 rest
  | ret => rfl

/-- Check whether byte pattern `pat` matches `bs` as a prefix. -/
def listPrefixEq : List UInt8 → List UInt8 → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && listPrefixEq as bs

theorem listPrefixEq_true_iff (pat bs : List UInt8) :
    listPrefixEq pat bs = true ↔ ∃ rest, bs = pat ++ rest := by
  induction pat generalizing bs with
  | nil => exact ⟨fun _ => ⟨bs, rfl⟩, fun _ => rfl⟩
  | cons a as ih =>
    cases bs with
    | nil => simp [listPrefixEq]
    | cons b bs =>
      simp only [listPrefixEq, Bool.and_eq_true, beq_iff_eq, ih, List.cons_append]
      constructor
      · rintro ⟨rfl, rest, rfl⟩; exact ⟨rest, rfl⟩
      · rintro ⟨rest, h⟩; injection h with h1 h2; exact ⟨h1.symm, rest, h2⟩

/-- Check whether `code` contains exact byte sequence `pat` starting at byte offset `pc`. -/
def bytesAt (code : List UInt8) (pc : Nat) (pat : List UInt8) : Bool :=
  listPrefixEq pat (code.drop pc)

theorem decodeAt_encodeInst (code : List UInt8) (pc : Nat) (inst : X86Inst)
    (hwf : wfInst inst) (hmatch : bytesAt code pc (encodeInst inst) = true) :
    decodeAt code pc = some (inst, pc + (encodeInst inst).length) := by
  obtain ⟨rest, hdrop⟩ := (listPrefixEq_true_iff _ _).mp hmatch
  unfold decodeAt
  rw [hdrop, decodePrefix_encodeInst inst hwf rest]

/-- Apply a signed 32-bit PC-relative displacement `rel32` to `nextPc`. -/
def applyRel32 (nextPc : Nat) (rel32 : BitVec 32) : Option Nat :=
  let target : Int := (nextPc : Int) + rel32.toInt
  if target < 0 then none else some target.toNat

private theorem applyRel32_fwd (nextPc targetPc : Nat)
    (hle : nextPc ≤ targetPc) (hbound : targetPc - nextPc < 2 ^ 31) :
    applyRel32 nextPc (BitVec.ofNat 32 (targetPc - nextPc)) = some targetPc := by
  unfold applyRel32
  have htoInt : (BitVec.ofNat 32 (targetPc - nextPc)).toInt = ((targetPc - nextPc : Nat) : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
    have hm : (targetPc - nextPc) % 2 ^ 32 = targetPc - nextPc := Nat.mod_eq_of_lt (by omega)
    rw [hm]; simp [show 2 * (targetPc - nextPc) < 2 ^ 32 by omega]
  rw [htoInt]
  have heq : (nextPc : Int) + ((targetPc - nextPc : Nat) : Int) = (targetPc : Int) := by omega
  rw [heq]; simp

private theorem applyRel32_bwd (nextPc targetPc : Nat)
    (hle : targetPc ≤ nextPc) (hbound : nextPc - targetPc ≤ 2 ^ 31) :
    applyRel32 nextPc (BitVec.ofInt 32 ((targetPc : Int) - (nextPc : Int))) = some targetPc := by
  unfold applyRel32
  have htoInt : (BitVec.ofInt 32 ((targetPc : Int) - (nextPc : Int))).toInt =
      (targetPc : Int) - (nextPc : Int) := by
    rw [BitVec.toInt_ofInt]
    have hlo : -(2 ^ 31 : Int) ≤ (targetPc : Int) - (nextPc : Int) := by omega
    have hhi : (targetPc : Int) - (nextPc : Int) < (2 ^ 31 : Int) := by omega
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [htoInt]
  have heq : (nextPc : Int) + ((targetPc : Int) - (nextPc : Int)) = (targetPc : Int) := by omega
  rw [heq]; simp

/-- Single-instruction architectural step semantics on `RegAllocState`. -/
def stepInst (inst : X86Inst) (nextPc : Nat) (st : RegAllocState) : Option RegAllocState :=
  match inst with
  | .pushReg r =>
    let newRsp := st.regs .rsp - 8#64
    let newMem := writeMem64Le st.mem newRsp (st.regs r)
    some { st with regs := updateReg st.regs .rsp newRsp, mem := newMem, pc := nextPc, steps := st.steps + 1 }
  | .popReg r =>
    let oldRsp := st.regs .rsp
    let v := readMem64Le st.mem oldRsp
    let regs1 := updateReg st.regs .rsp (oldRsp + 8#64)
    let regs2 := updateReg regs1 r v
    some { st with regs := regs2, pc := nextPc, steps := st.steps + 1 }
  | .movRR dst src =>
    some { st with regs := updateReg st.regs dst (st.regs src), pc := nextPc, steps := st.steps + 1 }
  | .movImm64 dst imm =>
    some { st with regs := updateReg st.regs dst imm, pc := nextPc, steps := st.steps + 1 }
  | .movImm32Z dst imm =>
    some { st with regs := updateReg st.regs dst (BitVec.zeroExtend 64 imm), pc := nextPc, steps := st.steps + 1 }
  | .movImm32S dst imm =>
    some { st with regs := updateReg st.regs dst (BitVec.signExtend 64 imm), pc := nextPc, steps := st.steps + 1 }
  | .xorSelf32 dst =>
    some { st with regs := updateReg st.regs dst 0#64, flags := flagsOfTest 0#64, pc := nextPc, steps := st.steps + 1 }
  | .aluRR op dst src =>
    let res := evalAluOp op (st.regs dst) (st.regs src)
    some { st with regs := updateReg st.regs dst res, pc := nextPc, steps := st.steps + 1 }
  | .aluRI8 op dst imm8 =>
    let res := evalAluOp op (st.regs dst) (BitVec.signExtend 64 imm8)
    some { st with regs := updateReg st.regs dst res, pc := nextPc, steps := st.steps + 1 }
  | .aluRI32 op dst imm32 =>
    let res := evalAluOp op (st.regs dst) (BitVec.signExtend 64 imm32)
    some { st with regs := updateReg st.regs dst res, pc := nextPc, steps := st.steps + 1 }
  | .imulRR dst src =>
    let res := st.regs dst * st.regs src
    some { st with regs := updateReg st.regs dst res, pc := nextPc, steps := st.steps + 1 }
  | .shiftCl op dst =>
    let res := evalShiftOp op (st.regs dst) (st.regs .rcx).toNat
    some { st with regs := updateReg st.regs dst res, pc := nextPc, steps := st.steps + 1 }
  | .shiftImm8 op dst shamt =>
    let res := evalShiftOp op (st.regs dst) shamt.toNat
    some { st with regs := updateReg st.regs dst res, pc := nextPc, steps := st.steps + 1 }
  | .cmpRR lhs rhs =>
    some { st with flags := flagsOfSub (st.regs lhs) (st.regs rhs), pc := nextPc, steps := st.steps + 1 }
  | .cmpRI8 lhs imm8 =>
    some { st with flags := flagsOfSub (st.regs lhs) (BitVec.signExtend 64 imm8), pc := nextPc, steps := st.steps + 1 }
  | .cmpRI32 lhs imm32 =>
    some { st with flags := flagsOfSub (st.regs lhs) (BitVec.signExtend 64 imm32), pc := nextPc, steps := st.steps + 1 }
  | .testSelf r =>
    some { st with flags := flagsOfTest (st.regs r), pc := nextPc, steps := st.steps + 1 }
  | .incReg r =>
    some { st with regs := updateReg st.regs r (st.regs r + 1#64), pc := nextPc, steps := st.steps + 1 }
  | .setccAl cc =>
    let v : BitVec 64 := if evalCond cc st.flags then 1#64 else 0#64
    let newRax := ((st.regs .rax >>> 8) <<< 8) ||| v
    some { st with regs := updateReg st.regs .rax newRax, pc := nextPc, steps := st.steps + 1 }
  | .movzxAl dst =>
    let lo8 := BitVec.zeroExtend 64 ((st.regs .rax).extractLsb' 0 8)
    some { st with regs := updateReg st.regs dst lo8, pc := nextPc, steps := st.steps + 1 }
  | .loadSpill dst disp8 =>
    let addr := st.regs .rbp - BitVec.ofNat 64 disp8.toNat
    let v := readMem64Le st.mem addr
    some { st with regs := updateReg st.regs dst v, pc := nextPc, steps := st.steps + 1 }
  | .storeSpill disp8 src =>
    let addr := st.regs .rbp - BitVec.ofNat 64 disp8.toNat
    let newMem := writeMem64Le st.mem addr (st.regs src)
    some { st with mem := newMem, pc := nextPc, steps := st.steps + 1 }
  | .loadMemIdx dst base idx =>
    let addr := st.regs base + st.regs idx
    let v := readMem64Le st.mem addr
    some { st with regs := updateReg st.regs dst v, pc := nextPc, steps := st.steps + 1 }
  | .storeMemIdx base idx src =>
    let addr := st.regs base + st.regs idx
    let newMem := writeMem64Le st.mem addr (st.regs src)
    some { st with mem := newMem, pc := nextPc, steps := st.steps + 1 }
  | .jccRel32 cc rel32 =>
    if evalCond cc st.flags then
      match applyRel32 nextPc rel32 with
      | some tgt => some { st with pc := tgt, steps := st.steps + 1 }
      | none => none
    else
      some { st with pc := nextPc, steps := st.steps + 1 }
  | .jmpRel32 rel32 =>
    match applyRel32 nextPc rel32 with
    | some tgt => some { st with pc := tgt, steps := st.steps + 1 }
    | none => none
  | .ret =>
    some { st with halted := true, pc := nextPc, steps := st.steps + 1 }

/-- Bounded-fuel byte-level x86-64 execution directly on raw machine-code `code : List UInt8`. -/
def execX86 (code : List UInt8) : Nat → RegAllocState → Option RegAllocState
  | 0, st => some st
  | fuel + 1, st =>
    if st.halted then some st
    else
      match decodeAt code st.pc with
      | some (inst, nextPc) =>
        match stepInst inst nextPc st with
        | some st' => execX86 code fuel st'
        | none => none
      | none => none

private theorem execX86_compose (code : List UInt8) (f1 f2 : Nat) (st0 st1 st2 : RegAllocState)
    (h1 : execX86 code f1 st0 = some st1)
    (h2 : execX86 code f2 st1 = some st2) :
    execX86 code (f1 + f2) st0 = some st2 := by
  induction f1 generalizing st0 with
  | zero =>
    simp only [execX86, Option.some.injEq] at h1
    subst h1; simpa using h2
  | succ k ih =>
    rw [Nat.succ_add]
    dsimp only [execX86] at h1 ⊢
    by_cases hh : st0.halted = true
    · simp only [hh, ↓reduceIte, Option.some.injEq] at h1 ⊢
      subst h1
      cases f2 with
      | zero => simpa [execX86] using h2
      | succ m => simpa [execX86, hh] using h2
    · simp only [hh, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      cases hd : decodeAt code st0.pc with
      | none => rw [hd] at h1; cases h1
      | some p =>
        rw [hd] at h1; dsimp only at h1 ⊢
        cases hs : stepInst p.1 p.2 st0 with
        | none => rw [hs] at h1; cases h1
        | some st' =>
          rw [hs] at h1; dsimp only at h1 ⊢
          exact ih st' h1

private theorem execX86_step1 (code : List UInt8) (st st' : RegAllocState)
    (inst : X86Inst) (hwf : wfInst inst)
    (hnh : st.halted = false)
    (hbytes : bytesAt code st.pc (encodeInst inst) = true)
    (hstep : stepInst inst (st.pc + (encodeInst inst).length) st = some st') :
    execX86 code 1 st = some st' := by
  dsimp only [execX86]
  simp only [hnh, Bool.false_eq_true, ↓reduceIte,
    decodeAt_encodeInst code st.pc inst hwf hbytes, hstep]

private theorem setcc_movzx_lo8 (rax0 : BitVec 64) (b : Bool) :
    let v : BitVec 64 := if b then 1#64 else 0#64
    let newRax := ((rax0 >>> 8) <<< 8) ||| v
    BitVec.zeroExtend 64 (newRax.extractLsb' 0 8) = v := by
  cases b <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, Nat.zero_add]
    by_cases h8 : i < 8
    · simp [hi, h8]
    · simp [hi, h8]; try omega

/-! ## 3. Source Language (`RegAllocStmt`, `RegAllocProg`), Allocation Map & `RegMapRel` -/

/-- Binary operations matching leaf `StoreWorld` SSA (`ScalarBinOp`). -/
inductive BinOp where
  | add | sub | mul | band | bor | bxor | shl | shr
  | eq  | ne  | ult | ule  | slt | sle
  deriving DecidableEq, Repr

/-- Pure executable semantics of `BinOp`. -/
def evalBinOp : BinOp → BitVec 64 → BitVec 64 → BitVec 64
  | .add,  a, b => a + b
  | .sub,  a, b => a - b
  | .mul,  a, b => a * b
  | .band, a, b => a &&& b
  | .bor,  a, b => a ||| b
  | .bxor, a, b => a ^^^ b
  | .shl,  a, b => a <<< (b.toNat % 64)
  | .shr,  a, b => a >>> (b.toNat % 64)
  | .eq,   a, b => if a == b then 1#64 else 0#64
  | .ne,   a, b => if a != b then 1#64 else 0#64
  | .ult,  a, b => if decide (a.toNat < b.toNat) then 1#64 else 0#64
  | .ule,  a, b => if decide (a.toNat ≤ b.toNat) then 1#64 else 0#64
  | .slt,  a, b => if BitVec.slt a b then 1#64 else 0#64
  | .sle,  a, b => if BitVec.sle a b then 1#64 else 0#64

/-- Leaf `StoreWorld` SSA statement AST for register-allocation translation validation. -/
inductive RegAllocStmt where
  | nop
  | setConst (dst : Nat) (imm : BitVec 64)
  | copy     (dst src : Nat)
  | binOp    (op : BinOp) (dst lhs rhs : Nat)
  | binOpImm (op : BinOp) (dst lhs : Nat) (imm : BitVec 64)
  | load64   (dst base idx : Nat)
  | store64  (base idx val : Nat)
  | ifNz     (cond : Nat) (thenBody elseBody : RegAllocStmt)
  | forLoop  (countSlot iterSlot : Nat) (body : RegAllocStmt)
  | seq      (s1 s2 : RegAllocStmt)
  deriving DecidableEq, Repr

/-- Leaf `StoreWorld` program with 4-arg System V AMD64 entry ABI (`slots 0..3`). -/
structure RegAllocProg where
  numSlots : Nat
  body     : RegAllocStmt
  retSlot  : Nat
  deriving DecidableEq, Repr

/-- Build a sequential statement from a list. -/
def seqStmts : List RegAllocStmt → RegAllocStmt
  | [] => .nop
  | [s] => s
  | s :: ss => .seq s (seqStmts ss)

/-- Abstract slot environment mapping slot indices to 64-bit values. -/
abbrev SlotEnv := Nat → BitVec 64

def updateSlot (env : SlotEnv) (s : Nat) (v : BitVec 64) : SlotEnv :=
  fun s' => if s' == s then v else env s'

def initSlotEnv (a0 a1 a2 a3 : BitVec 64) : SlotEnv
  | 0 => a0
  | 1 => a1
  | 2 => a2
  | 3 => a3
  | _ => 0#64

/-- Bounded `forLoop` evaluator matching `X86_64StoreWorldSem.evalSWForIter`. -/
def evalForIter (step : BitVec 64 → SlotEnv → Mem → SlotEnv × Mem)
    (base : Nat) : Nat → SlotEnv → Mem → SlotEnv × Mem
  | 0, env, mem => (env, mem)
  | k + 1, env, mem =>
    let (env1, mem1) := step (BitVec.ofNat 64 base) env mem
    evalForIter step (base + 1) k env1 mem1

/-- Pure executable source semantics of `RegAllocStmt`. -/
def evalRegAllocStmt : RegAllocStmt → SlotEnv → Mem → SlotEnv × Mem
  | .nop, env, mem => (env, mem)
  | .setConst dst imm, env, mem => (updateSlot env dst imm, mem)
  | .copy dst src, env, mem => (updateSlot env dst (env src), mem)
  | .binOp op dst lhs rhs, env, mem =>
    (updateSlot env dst (evalBinOp op (env lhs) (env rhs)), mem)
  | .binOpImm op dst lhs imm, env, mem =>
    (updateSlot env dst (evalBinOp op (env lhs) imm), mem)
  | .load64 dst base idx, env, mem =>
    (updateSlot env dst (readMem64Le mem (env base + env idx)), mem)
  | .store64 base idx val, env, mem =>
    (env, writeMem64Le mem (env base + env idx) (env val))
  | .ifNz cond thenBody elseBody, env, mem =>
    if env cond != 0#64 then evalRegAllocStmt thenBody env mem
    else evalRegAllocStmt elseBody env mem
  | .forLoop countSlot iterSlot body, env, mem =>
    let cnt := (env countSlot).toNat
    let env0 := updateSlot env iterSlot 0#64
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (m : Mem) =>
      let (e1, m1) := evalRegAllocStmt body e m
      (updateSlot e1 iterSlot (i + 1#64), m1)
    evalForIter stepFn 0 cnt env0 mem
  | .seq s1 s2, env, mem =>
    let (env1, mem1) := evalRegAllocStmt s1 env mem
    evalRegAllocStmt s2 env1 mem1

/-- Pure executable source semantics of `RegAllocProg`, returning `(retVal, postMem)`. -/
def evalRegAllocSource (prog : RegAllocProg) (a0 a1 a2 a3 : BitVec 64) (mem : Mem) :
    BitVec 64 × Mem :=
  let (env1, mem1) := evalRegAllocStmt prog.body (initSlotEnv a0 a1 a2 a3) mem
  (env1 prog.retSlot, mem1)

/-- Syntactic check that slot `s` is never written by `stmt`. -/
def stmtNotWritten (s : Nat) : RegAllocStmt → Bool
  | .nop => true
  | .setConst dst _ => dst != s
  | .copy dst _ => dst != s
  | .binOp _ dst _ _ => dst != s
  | .binOpImm _ dst _ _ => dst != s
  | .load64 dst _ _ => dst != s
  | .store64 _ _ _ => true
  | .ifNz _ t e => stmtNotWritten s t && stmtNotWritten s e
  | .forLoop _ iter body => (iter != s) && stmtNotWritten s body
  | .seq s1 s2 => stmtNotWritten s s1 && stmtNotWritten s s2

private theorem evalForIter_preserves {step : BitVec 64 → SlotEnv → Mem → SlotEnv × Mem} {s : Nat}
    (hstep : ∀ i e m, (step i e m).1 s = e s) :
    ∀ (base k : Nat) (e : SlotEnv) (m : Mem), (evalForIter step base k e m).1 s = e s := by
  intro base k
  induction k generalizing base with
  | zero => intro e m; rfl
  | succ k ih =>
    intro e m
    unfold evalForIter
    rw [ih (base + 1), hstep]

private theorem evalRegAllocStmt_preserves_unwritten (stmt : RegAllocStmt) (s : Nat)
    (h : stmtNotWritten s stmt = true) (env : SlotEnv) (mem : Mem) :
    (evalRegAllocStmt stmt env mem).1 s = env s := by
  induction stmt generalizing env mem with
  | nop => rfl
  | setConst dst imm =>
    simp only [stmtNotWritten, bne_iff_ne, ne_eq] at h
    simp [evalRegAllocStmt, updateSlot, beq_false_of_ne (Ne.symm h)]
  | copy dst src =>
    simp only [stmtNotWritten, bne_iff_ne, ne_eq] at h
    simp [evalRegAllocStmt, updateSlot, beq_false_of_ne (Ne.symm h)]
  | binOp op dst lhs rhs =>
    simp only [stmtNotWritten, bne_iff_ne, ne_eq] at h
    simp [evalRegAllocStmt, updateSlot, beq_false_of_ne (Ne.symm h)]
  | binOpImm op dst lhs imm =>
    simp only [stmtNotWritten, bne_iff_ne, ne_eq] at h
    simp [evalRegAllocStmt, updateSlot, beq_false_of_ne (Ne.symm h)]
  | load64 dst base idx =>
    simp only [stmtNotWritten, bne_iff_ne, ne_eq] at h
    simp [evalRegAllocStmt, updateSlot, beq_false_of_ne (Ne.symm h)]
  | store64 base idx val => rfl
  | ifNz cond t e iht ihe =>
    simp only [stmtNotWritten, Bool.and_eq_true] at h
    unfold evalRegAllocStmt
    split
    · exact iht h.1 env mem
    · exact ihe h.2 env mem
  | forLoop countSlot iterSlot body ihb =>
    simp only [stmtNotWritten, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    unfold evalRegAllocStmt
    have hstep : ∀ i e m,
        (let (e1, m1) := evalRegAllocStmt body e m; (updateSlot e1 iterSlot (i + 1#64), m1)).1 s = e s := by
      intro i e m
      dsimp only
      simp only [updateSlot, beq_false_of_ne (Ne.symm h.1), Bool.false_eq_true, ↓reduceIte]
      exact ihb h.2 e m
    rw [evalForIter_preserves hstep]
    simp [updateSlot, beq_false_of_ne (Ne.symm h.1)]
  | seq s1 s2 ih1 ih2 =>
    simp only [stmtNotWritten, Bool.and_eq_true] at h
    unfold evalRegAllocStmt
    rw [ih2 h.2, ih1 h.1]

/-- Storage location assigned to a source SSA slot: hardware register or `[rbp - disp8]` spill. -/
inductive SlotLoc where
  | reg   (r : Gpr)
  | spill (disp8 : Nat)
  deriving DecidableEq, Repr

/-- Register allocation map + ABI save/frame metadata supplied by the untrusted allocator. -/
structure RegAllocPlan where
  slotLocs        : List SlotLoc
  savedCalleeRegs : List Gpr
  frameBytes      : Nat
  deriving DecidableEq, Repr

/-- Total private stack bytes reserved by prologue (`8*saved + (frameBytes > 0 ? 8 + frameBytes : 0)`). -/
def planTotalStack (plan : RegAllocPlan) : Nat :=
  8 * plan.savedCalleeRegs.length + (if plan.frameBytes > 0 then 8 + plan.frameBytes else 0)

/-- Decidable duplicate-free check on lists (enforces zero register-color / spill-slot aliasing). -/
def listNoDup [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && listNoDup xs

private theorem listNoDup_spec [DecidableEq α] :
    ∀ {xs : List α}, listNoDup xs = true →
      ∀ {i j : Nat} {x y : α}, xs[i]? = some x → xs[j]? = some y → i ≠ j → x ≠ y := by
  intro xs
  induction xs with
  | nil => intro _ i _ _ _ hi; simp at hi
  | cons a as ih =>
    intro hnd i j x y hi hj hij heq
    simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    have hnotmem : a ∉ as := by
      intro hmem
      have : as.contains a = true := List.contains_iff_mem.mpr hmem
      rw [this] at hnd; exact Bool.noConfusion hnd.1
    cases i with
    | zero =>
      cases j with
      | zero => exact hij rfl
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        simp only [List.getElem?_cons_succ] at hj
        subst hi; subst heq
        exact hnotmem (List.mem_of_getElem? hj)
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_succ] at hi
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj; subst heq
        exact hnotmem (List.mem_of_getElem? hi)
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hi hj
        exact ih hnd.2 hi hj (fun h => hij (congrArg Nat.succ h)) heq

/-- Well-formedness check for `RegAllocPlan` (fail-closed on color collisions, non-allocatable regs,
    out-of-range spills, or allocated callee-saved registers missing from `savedCalleeRegs`). -/
def wfAllocPlan (numSlots : Nat) (plan : RegAllocPlan) : Bool :=
  (4 ≤ numSlots) &&
  (plan.slotLocs.length == numSlots) &&
  (plan.frameBytes ≤ 120) &&
  (plan.frameBytes % 8 == 0) &&
  listNoDup plan.slotLocs &&
  listNoDup plan.savedCalleeRegs &&
  plan.savedCalleeRegs.all (fun r => r.isAllocatable && r.isCalleeSaved) &&
  plan.slotLocs.all (fun loc =>
    match loc with
    | .reg r =>
      r.isAllocatable && (!r.isCalleeSaved || plan.savedCalleeRegs.contains r)
    | .spill disp8 =>
      (8 ≤ disp8) && (disp8 ≤ plan.frameBytes) && (disp8 % 8 == 0) && (disp8 < 128))

/-- Private stack frame address region `[rsp0 - totalStack, rsp0)`. -/
def inStackFrame (rsp0 : BitVec 64) (totalStack : Nat) (a : BitVec 64) : Prop :=
  ∃ off : Nat, off < totalStack ∧ a = (rsp0 - BitVec.ofNat 64 totalStack) + BitVec.ofNat 64 off

private theorem inStackFrame_zero (rsp0 a : BitVec 64) : ¬ inStackFrame rsp0 0 a := by
  rintro ⟨off, hlt, _⟩; omega

private theorem sub_eq_stackBase_add (rsp0 : BitVec 64) (totalStack d : Nat) (hd : d ≤ totalStack) :
    rsp0 - BitVec.ofNat 64 d =
    (rsp0 - BitVec.ofNat 64 totalStack) + BitVec.ofNat 64 (totalStack - d) := by
  have hsum : BitVec.ofNat 64 d + BitVec.ofNat 64 (totalStack - d) = BitVec.ofNat 64 totalStack := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [← Nat.add_mod, Nat.add_sub_of_le hd]
  calc rsp0 - BitVec.ofNat 64 d
      = (rsp0 - BitVec.ofNat 64 d) - BitVec.ofNat 64 (totalStack - d) + BitVec.ofNat 64 (totalStack - d) := by
        rw [BitVec.sub_add_cancel]
    _ = rsp0 - (BitVec.ofNat 64 d + BitVec.ofNat 64 (totalStack - d)) + BitVec.ofNat 64 (totalStack - d) := by
        rw [BitVec.sub_sub]
    _ = (rsp0 - BitVec.ofNat 64 totalStack) + BitVec.ofNat 64 (totalStack - d) := by
        rw [hsum]

private theorem rangesDisjoint_stack_offsets (base : BitVec 64) (o1 o2 : Nat)
    (ho1 : o1 + 8 ≤ 256) (ho2 : o2 + 8 ≤ 256) (hsep : o1 + 8 ≤ o2 ∨ o2 + 8 ≤ o1) :
    rangesDisjoint (base + BitVec.ofNat 64 o1) 8 (base + BitVec.ofNat 64 o2) 8 := by
  intro k1 k2 hk1 hk2 heq
  have h1 := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  have hb := base.isLt
  have hmo1 : o1 % 2 ^ 64 = o1 := Nat.mod_eq_of_lt (by omega)
  have hmo2 : o2 % 2 ^ 64 = o2 := Nat.mod_eq_of_lt (by omega)
  have hmk1 : k1 % 2 ^ 64 = k1 := Nat.mod_eq_of_lt (by omega)
  have hmk2 : k2 % 2 ^ 64 = k2 := Nat.mod_eq_of_lt (by omega)
  rw [hmo1, hmo2, hmk1, hmk2] at h1
  omega

private theorem stack_window_in_frame (rsp0 : BitVec 64) (totalStack off k : Nat)
    (hoff : off + 8 ≤ totalStack) (hk : k < 8) :
    inStackFrame rsp0 totalStack (((rsp0 - BitVec.ofNat 64 totalStack) + BitVec.ofNat 64 off) + BitVec.ofNat 64 k) := by
  refine ⟨off + k, by omega, ?_⟩
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

private theorem listNoDup_iff_nodup [DecidableEq α] :
    ∀ (xs : List α), listNoDup xs = true ↔ xs.Nodup := by
  intro xs
  induction xs with
  | nil => simp [listNoDup]
  | cons a as ih =>
    simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons, ih]
    constructor
    · rintro ⟨hc, hn⟩
      exact ⟨fun hm => by have := List.contains_iff_mem.mpr hm; rw [this] at hc; exact Bool.noConfusion hc, hn⟩
    · rintro ⟨hm, hn⟩
      refine ⟨?_, hn⟩
      cases h : as.contains a with
      | false => rfl
      | true => exact False.elim (hm (List.contains_iff_mem.mp h))

private theorem wfAllocPlan_saved_len_le_5 {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) :
    plan.savedCalleeRegs.length ≤ 5 := by
  simp only [wfAllocPlan, Bool.and_eq_true, List.all_eq_true] at hwf
  have hnd := hwf.1.1.2
  have hall := hwf.1.2
  have hsub : ∀ r ∈ plan.savedCalleeRegs, r ∈ [Gpr.rbx, .r12, .r13, .r14, .r15] := by
    intro r hr
    have h := hall r hr
    cases r <;> simp_all [Gpr.isAllocatable, Gpr.isCalleeSaved]
  have hnodup : plan.savedCalleeRegs.Nodup := (listNoDup_iff_nodup _).mp hnd
  have hlen : ∀ (xs ys : List Gpr), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
    intro xs
    induction xs with
    | nil => intro ys _ _; exact Nat.zero_le _
    | cons a as ih =>
      intro ys hnd' hmem
      obtain ⟨hana, hnda⟩ := List.nodup_cons.mp hnd'
      have hay : a ∈ ys := hmem a (by simp)
      have hsub' : ∀ x ∈ as, x ∈ ys.erase a := by
        intro x hx
        have hxa : x ≠ a := fun h => hana (h ▸ hx)
        exact (List.mem_erase_of_ne hxa).mpr (hmem x (by simp [hx]))
      have hrec := ih (ys.erase a) hnda hsub'
      have her : (ys.erase a).length + 1 = ys.length := by
        rw [List.length_erase_of_mem hay]
        have hpos : 0 < ys.length := List.length_pos_of_mem hay
        omega
      simp only [List.length_cons]; omega
  exact hlen plan.savedCalleeRegs [.rbx, .r12, .r13, .r14, .r15] hnodup hsub

private theorem wfAllocPlan_totalStack_le {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) :
    planTotalStack plan ≤ 168 := by
  have hk := wfAllocPlan_saved_len_le_5 hwf
  simp only [wfAllocPlan, Bool.and_eq_true, decide_eq_true_eq] at hwf
  have hf := hwf.1.1.1.1.1.2
  unfold planTotalStack
  split <;> omega

/-- Simulation relation `RegMapRel` between source slot environment `env`, heap memory `heapMem`,
    and hardware `RegAllocState` under allocation plan `plan`. -/
def RegMapRel (plan : RegAllocPlan) (rsp0 rbp0 : BitVec 64) (initRegs : RegFile)
    (env : SlotEnv) (heapMem : Mem) (st : RegAllocState) : Prop :=
  let totalStack := planTotalStack plan
  let k := plan.savedCalleeRegs.length
  let frameRbp := if plan.frameBytes > 0 then rsp0 - BitVec.ofNat 64 (8 * (k + 1)) else rbp0
  -- 1. Every allocated slot holds its exact value in its register or `[rbp - disp8]` spill slot:
  (∀ (s : Nat) (loc : SlotLoc), plan.slotLocs[s]? = some loc →
    match loc with
    | .reg r => st.regs r = env s
    | .spill disp8 => readMem64Le st.mem (st.regs .rbp - BitVec.ofNat 64 disp8) = env s) ∧
  -- 2. Heap memory agrees everywhere outside the private stack frame `[rsp0 - totalStack, rsp0)`:
  (∀ a, ¬ inStackFrame rsp0 totalStack a → st.mem a = heapMem a) ∧
  -- 3. Stack pointer and frame pointer hold their post-prologue values:
  st.regs .rsp = rsp0 - BitVec.ofNat 64 totalStack ∧
  st.regs .rbp = frameRbp ∧
  -- 4. Unallocated callee-saved registers remain untouched:
  (∀ r, r.isCalleeSaved = true → r ≠ .rbp → r ∉ plan.savedCalleeRegs →
    st.regs r = initRegs r) ∧
  -- 5. Saved callee-saved registers remain intact in their prologue save slots:
  (∀ (i : Nat) (r : Gpr), plan.savedCalleeRegs[i]? = some r →
    readMem64Le st.mem (rsp0 - BitVec.ofNat 64 (8 * (i + 1))) = initRegs r) ∧
  -- 6. Saved `rbp` remains intact when `frameBytes > 0`:
  (plan.frameBytes > 0 →
    readMem64Le st.mem (rsp0 - BitVec.ofNat 64 (8 * (k + 1))) = rbp0) ∧
  -- 7. Machine is not halted:
  st.halted = false

/-- Heap/stack disjointness precondition: every heap `load64`/`store64` executed by `stmt`
    accesses 8 bytes outside the callee's private stack frame `[rsp0 - totalStack, rsp0)`.
    Trivially `True` for all register-only / memory-free kernels! -/
def stmtHeapDisjoint (rsp0 : BitVec 64) (totalStack : Nat) :
    RegAllocStmt → SlotEnv → Mem → Prop
  | .nop, _, _ => True
  | .setConst _ _, _, _ => True
  | .copy _ _, _, _ => True
  | .binOp _ _ _ _, _, _ => True
  | .binOpImm _ _ _ _, _, _ => True
  | .load64 _ base idx, env, _ =>
    ∀ k : Nat, k < 8 → ¬ inStackFrame rsp0 totalStack ((env base + env idx) + BitVec.ofNat 64 k)
  | .store64 base idx _, env, _ =>
    ∀ k : Nat, k < 8 → ¬ inStackFrame rsp0 totalStack ((env base + env idx) + BitVec.ofNat 64 k)
  | .ifNz cond t e, env, mem =>
    if env cond != 0#64 then stmtHeapDisjoint rsp0 totalStack t env mem
    else stmtHeapDisjoint rsp0 totalStack e env mem
  | .forLoop countSlot iterSlot body, env, mem =>
    let cnt := (env countSlot).toNat
    let env0 := updateSlot env iterSlot 0#64
    let stepFn := fun (i : BitVec 64) (e : SlotEnv) (m : Mem) =>
      let (e1, m1) := evalRegAllocStmt body e m
      (updateSlot e1 iterSlot (i + 1#64), m1)
    ∀ j : Nat, j < cnt →
      let (ej, mj) := evalForIter stepFn 0 j env0 mem
      stmtHeapDisjoint rsp0 totalStack body ej mj
  | .seq s1 s2, env, mem =>
    stmtHeapDisjoint rsp0 totalStack s1 env mem ∧
    let (env1, mem1) := evalRegAllocStmt s1 env mem
    stmtHeapDisjoint rsp0 totalStack s2 env1 mem1

/-! ## 4. Reusable Reflective Register-Allocation Translation Validator -/

/-- Match a single well-formed instruction at `pc`, advancing `pc` by its encoded byte length. -/
def matchInst (bytes : List UInt8) (pc : Nat) (inst : X86Inst) : Option Nat :=
  let pat := encodeInst inst
  if bytesAt bytes pc pat then some (pc + pat.length) else none

/-- Match loading slot location `loc` into hardware register `dstReg` (0 bytes if already there). -/
def matchLoadSlot (bytes : List UInt8) (pc : Nat) (loc : SlotLoc) (dstReg : Gpr) : Option Nat :=
  match loc with
  | .reg r =>
    if r == dstReg then some pc else matchInst bytes pc (.movRR dstReg r)
  | .spill disp8 =>
    matchInst bytes pc (.loadSpill dstReg (UInt8.ofNat disp8))

/-- Match materializing slot location `loc` in either its own register (0 bytes) or `scratch`. -/
def matchMaterialize (bytes : List UInt8) (pc : Nat) (loc : SlotLoc) (scratch : Gpr) :
    Option (Gpr × Nat) :=
  match loc with
  | .reg r => some (r, pc)
  | .spill disp8 =>
    match matchInst bytes pc (.loadSpill scratch (UInt8.ofNat disp8)) with
    | some pc' => some (scratch, pc')
    | none => none

/-- Match storing hardware register `srcReg` into slot location `loc` (0 bytes if already there). -/
def matchStoreSlot (bytes : List UInt8) (pc : Nat) (loc : SlotLoc) (srcReg : Gpr) : Option Nat :=
  match loc with
  | .reg r =>
    if r == srcReg then some pc else matchInst bytes pc (.movRR r srcReg)
  | .spill disp8 =>
    matchInst bytes pc (.storeSpill (UInt8.ofNat disp8) srcReg)

/-- Match compact immediate materialization into `dst` (accepts `xor0`, `mov32z`, `mov32s`, or `mov64`). -/
def matchSetImm (bytes : List UInt8) (pc : Nat) (dst : Gpr) (imm : BitVec 64) : Option Nat :=
  if imm == 0#64 then
    match matchInst bytes pc (.xorSelf32 dst) with
    | some pc' => some pc'
    | none => matchInst bytes pc (.movImm64 dst imm)
  else
    let lo32 := imm.extractLsb' 0 32
    if BitVec.zeroExtend 64 lo32 == imm then
      match matchInst bytes pc (.movImm32Z dst lo32) with
      | some pc' => some pc'
      | none => matchInst bytes pc (.movImm64 dst imm)
    else if BitVec.signExtend 64 lo32 == imm then
      match matchInst bytes pc (.movImm32S dst lo32) with
      | some pc' => some pc'
      | none => matchInst bytes pc (.movImm64 dst imm)
    else
      matchInst bytes pc (.movImm64 dst imm)

def binOpToAlu? : BinOp → Option AluOp
  | .add  => some .add
  | .sub  => some .sub
  | .band => some .band
  | .bor  => some .bor
  | .bxor => some .bxor
  | _     => none

def binOpToShift? : BinOp → Option ShiftOp
  | .shl => some .shl
  | .shr => some .shr
  | _    => none

def binOpToCond? : BinOp → Option CondCode
  | .eq  => some .eq
  | .ne  => some .ne
  | .ult => some .ult
  | .ule => some .ule
  | .slt => some .slt
  | .sle => some .sle
  | _    => none

/-- Validate a register-allocated binary operation `dst = lhs <op> rhs`. -/
def validateBinOp (plan : RegAllocPlan) (bytes : List UInt8) (pc : Nat)
    (op : BinOp) (dst lhs rhs : Nat) : Option Nat :=
  match plan.slotLocs[dst]?, plan.slotLocs[lhs]?, plan.slotLocs[rhs]? with
  | some dstLoc, some lhsLoc, some rhsLoc =>
    match binOpToAlu? op with
    | some aop =>
      match dstLoc with
      | .reg dr =>
        if rhsLoc != .reg dr then
          match matchLoadSlot bytes pc lhsLoc dr with
          | some pc1 =>
            match matchMaterialize bytes pc1 rhsLoc .rcx with
            | some (rr, pc2) => matchInst bytes pc2 (.aluRR aop dr rr)
            | none => none
          | none => none
        else
          match matchLoadSlot bytes pc lhsLoc .rax with
          | some pc1 =>
            match matchMaterialize bytes pc1 rhsLoc .rcx with
            | some (rr, pc2) =>
              match matchInst bytes pc2 (.aluRR aop .rax rr) with
              | some pc3 => matchStoreSlot bytes pc3 dstLoc .rax
              | none => none
            | none => none
          | none => none
      | .spill _ =>
        match matchLoadSlot bytes pc lhsLoc .rax with
        | some pc1 =>
          match matchMaterialize bytes pc1 rhsLoc .rcx with
          | some (rr, pc2) =>
            match matchInst bytes pc2 (.aluRR aop .rax rr) with
            | some pc3 => matchStoreSlot bytes pc3 dstLoc .rax
            | none => none
          | none => none
        | none => none
    | none =>
      if op == .mul then
        let target := match dstLoc with | .reg dr => if rhsLoc != .reg dr then dr else .rax | .spill _ => .rax
        match matchLoadSlot bytes pc lhsLoc target with
        | some pc1 =>
          match matchMaterialize bytes pc1 rhsLoc .rcx with
          | some (rr, pc2) =>
            match matchInst bytes pc2 (.imulRR target rr) with
            | some pc3 => matchStoreSlot bytes pc3 dstLoc target
            | none => none
          | none => none
        | none => none
      else match binOpToShift? op with
      | some sop =>
        let target := match dstLoc with | .reg dr => dr | .spill _ => .rax
        match matchLoadSlot bytes pc rhsLoc .rcx with
        | some pc1 =>
          match matchLoadSlot bytes pc1 lhsLoc target with
          | some pc2 =>
            match matchInst bytes pc2 (.shiftCl sop target) with
            | some pc3 => matchStoreSlot bytes pc3 dstLoc target
            | none => none
          | none => none
        | none => none
      | none => match binOpToCond? op with
        | some cc =>
          let target := match dstLoc with | .reg dr => dr | .spill _ => .rax
          match matchMaterialize bytes pc lhsLoc .rax with
          | some (lr, pc1) =>
            match matchMaterialize bytes pc1 rhsLoc .rcx with
            | some (rr, pc2) =>
              match matchInst bytes pc2 (.cmpRR lr rr) with
              | some pc3 =>
                match matchInst bytes pc3 (.setccAl cc) with
                | some pc4 =>
                  match matchInst bytes pc4 (.movzxAl target) with
                  | some pc5 => matchStoreSlot bytes pc5 dstLoc target
                  | none => none
                | none => none
              | none => none
            | none => none
          | none => none
        | none => none
  | _, _, _ => none

/-- Validate an immediate-folded register-allocated binary operation `dst = lhs <op> imm`. -/
def validateBinOpImm (plan : RegAllocPlan) (bytes : List UInt8) (pc : Nat)
    (op : BinOp) (dst lhs : Nat) (imm : BitVec 64) : Option Nat :=
  match plan.slotLocs[dst]?, plan.slotLocs[lhs]? with
  | some dstLoc, some lhsLoc =>
    let target := match dstLoc with | .reg dr => dr | .spill _ => .rax
    match binOpToAlu? op with
    | some aop =>
      let lo8 := imm.extractLsb' 0 8
      let lo32 := imm.extractLsb' 0 32
      match matchLoadSlot bytes pc lhsLoc target with
      | some pc1 =>
        let pc2? :=
          if BitVec.signExtend 64 lo8 == imm then
            matchInst bytes pc1 (.aluRI8 aop target lo8)
          else if BitVec.signExtend 64 lo32 == imm then
            matchInst bytes pc1 (.aluRI32 aop target lo32)
          else
            match matchSetImm bytes pc1 .rcx imm with
            | some pcImm => matchInst bytes pcImm (.aluRR aop target .rcx)
            | none => none
        match pc2? with
        | some pc2 => matchStoreSlot bytes pc2 dstLoc target
        | none => none
      | none => none
    | none =>
      match binOpToShift? op with
      | some sop =>
        let sh := UInt8.ofNat (imm.toNat % 64)
        match matchLoadSlot bytes pc lhsLoc target with
        | some pc1 =>
          match matchInst bytes pc1 (.shiftImm8 sop target sh) with
          | some pc2 => matchStoreSlot bytes pc2 dstLoc target
          | none => none
        | none => none
      | none =>
        match binOpToCond? op with
        | some cc =>
          let lo8 := imm.extractLsb' 0 8
          let lo32 := imm.extractLsb' 0 32
          match matchMaterialize bytes pc lhsLoc .rax with
          | some (lr, pc1) =>
            let pcCmp? :=
              if BitVec.signExtend 64 lo8 == imm then
                matchInst bytes pc1 (.cmpRI8 lr lo8)
              else if BitVec.signExtend 64 lo32 == imm then
                matchInst bytes pc1 (.cmpRI32 lr lo32)
              else
                match matchSetImm bytes pc1 .rcx imm with
                | some pcImm => matchInst bytes pcImm (.cmpRR lr .rcx)
                | none => none
            match pcCmp? with
            | some pc2 =>
              match matchInst bytes pc2 (.setccAl cc) with
              | some pc3 =>
                match matchInst bytes pc3 (.movzxAl target) with
                | some pc4 => matchStoreSlot bytes pc4 dstLoc target
                | none => none
              | none => none
            | none => none
          | none => none
        | none =>
          -- `mul` with immediate via `rcx`
          match matchLoadSlot bytes pc lhsLoc target with
          | some pc1 =>
            match matchSetImm bytes pc1 .rcx imm with
            | some pc2 =>
              match matchInst bytes pc2 (.imulRR target .rcx) with
              | some pc3 => matchStoreSlot bytes pc3 dstLoc target
              | none => none
            | none => none
          | none => none
  | _, _ => none

/-- Reusable recursive reflective validator for `RegAllocStmt` over raw x86-64 `bytes`. -/
def validateStmt (plan : RegAllocPlan) (bytes : List UInt8) :
    RegAllocStmt → Nat → Option Nat
  | .nop, pc => some pc
  | .setConst dst imm, pc =>
    match plan.slotLocs[dst]? with
    | some (.reg dr) => matchSetImm bytes pc dr imm
    | some (.spill disp8) =>
      match matchSetImm bytes pc .rax imm with
      | some pc1 => matchInst bytes pc1 (.storeSpill (UInt8.ofNat disp8) .rax)
      | none => none
    | none => none
  | .copy dst src, pc =>
    if dst == src then
      if dst < plan.slotLocs.length then some pc else none
    else
      match plan.slotLocs[dst]?, plan.slotLocs[src]? with
      | some (.reg dr), some srcLoc => matchLoadSlot bytes pc srcLoc dr
      | some (.spill disp8), some (.reg sr) =>
        matchInst bytes pc (.storeSpill (UInt8.ofNat disp8) sr)
      | some (.spill dispD), some (.spill dispS) =>
        match matchInst bytes pc (.loadSpill .rax (UInt8.ofNat dispS)) with
        | some pc1 => matchInst bytes pc1 (.storeSpill (UInt8.ofNat dispD) .rax)
        | none => none
      | _, _ => none
  | .binOp op dst lhs rhs, pc => validateBinOp plan bytes pc op dst lhs rhs
  | .binOpImm op dst lhs imm, pc => validateBinOpImm plan bytes pc op dst lhs imm
  | .load64 dst base idx, pc =>
    match plan.slotLocs[dst]?, plan.slotLocs[base]?, plan.slotLocs[idx]? with
    | some dstLoc, some baseLoc, some idxLoc =>
      let target := match dstLoc with | .reg dr => dr | .spill _ => .rax
      match matchMaterialize bytes pc baseLoc .rax with
      | some (br, pc1) =>
        match matchMaterialize bytes pc1 idxLoc .rcx with
        | some (ir, pc2) =>
          match matchInst bytes pc2 (.loadMemIdx target br ir) with
          | some pc3 => matchStoreSlot bytes pc3 dstLoc target
          | none => none
        | none => none
      | none => none
    | _, _, _ => none
  | .store64 base idx val, pc =>
    match plan.slotLocs[base]?, plan.slotLocs[idx]?, plan.slotLocs[val]? with
    | some baseLoc, some idxLoc, some valLoc =>
      match matchMaterialize bytes pc baseLoc .rax with
      | some (br, pc1) =>
        match matchMaterialize bytes pc1 idxLoc .rcx with
        | some (ir, pc2) =>
          match matchMaterialize bytes pc2 valLoc .rdx with
          | some (vr, pc3) => matchInst bytes pc3 (.storeMemIdx br ir vr)
          | none => none
        | none => none
      | none => none
    | _, _, _ => none
  | .ifNz cond thenBody elseBody, pc =>
    match plan.slotLocs[cond]? with
    | some condLoc =>
      match matchMaterialize bytes pc condLoc .rax with
      | some (cr, pc1) =>
        match matchInst bytes pc1 (.testSelf cr) with
        | some pcJcc =>
          let pcThen := pcJcc + 6
          match validateStmt plan bytes thenBody pcThen with
          | some pcAfterThen =>
            if elseBody == .nop then
              if pcThen ≤ pcAfterThen && pcAfterThen - pcThen < 2 ^ 31 then
                let rel := BitVec.ofNat 32 (pcAfterThen - pcThen)
                match matchInst bytes pcJcc (.jccRel32 .eq rel) with
                | some _ => some pcAfterThen
                | none => none
              else none
            else
              let pcElse := pcAfterThen + 5
              match validateStmt plan bytes elseBody pcElse with
              | some pcEnd =>
                if pcThen ≤ pcElse && pcElse - pcThen < 2 ^ 31 &&
                   pcElse ≤ pcEnd && pcEnd - pcElse < 2 ^ 31 then
                  let relFalse := BitVec.ofNat 32 (pcElse - pcThen)
                  let relEnd   := BitVec.ofNat 32 (pcEnd - pcElse)
                  match matchInst bytes pcJcc (.jccRel32 .eq relFalse),
                        matchInst bytes pcAfterThen (.jmpRel32 relEnd) with
                  | some _, some _ => some pcEnd
                  | _, _ => none
                else none
              | none => none
          | none => none
        | none => none
      | none => none
    | none => none
  | .forLoop countSlot iterSlot body, pc =>
    if iterSlot == countSlot then none
    else if !(stmtNotWritten countSlot body && stmtNotWritten iterSlot body) then none
    else
      match plan.slotLocs[countSlot]?, plan.slotLocs[iterSlot]? with
      | some cntLoc, some iterLoc =>
        let pcLoopHead? :=
          match iterLoc with
          | .reg ir => matchInst bytes pc (.xorSelf32 ir)
          | .spill disp8 =>
            match matchInst bytes pc (.xorSelf32 .rax) with
            | some pc1 => matchInst bytes pc1 (.storeSpill (UInt8.ofNat disp8) .rax)
            | none => none
        match pcLoopHead? with
        | some pcLoopHead =>
          match matchMaterialize bytes pcLoopHead iterLoc .rax with
          | some (ir, pc1) =>
            match matchMaterialize bytes pc1 cntLoc .rcx with
            | some (cr, pc2) =>
              match matchInst bytes pc2 (.cmpRR ir cr) with
              | some pcJae =>
                let pcBody := pcJae + 6
                match validateStmt plan bytes body pcBody with
                | some pcInc =>
                  let pcJmp? :=
                    match iterLoc with
                    | .reg r => matchInst bytes pcInc (.incReg r)
                    | .spill disp8 =>
                      match matchInst bytes pcInc (.loadSpill .rax (UInt8.ofNat disp8)) with
                      | some pcI1 =>
                        match matchInst bytes pcI1 (.incReg .rax) with
                        | some pcI2 => matchInst bytes pcI2 (.storeSpill (UInt8.ofNat disp8) .rax)
                        | none => none
                      | none => none
                  match pcJmp? with
                  | some pcJmp =>
                    let pcExit := pcJmp + 5
                    if pcBody ≤ pcExit && pcExit - pcBody < 2 ^ 31 &&
                       pcLoopHead ≤ pcExit && pcExit - pcLoopHead ≤ 2 ^ 31 then
                      let relExit := BitVec.ofNat 32 (pcExit - pcBody)
                      let relBack := BitVec.ofInt 32 ((pcLoopHead : Int) - (pcExit : Int))
                      match matchInst bytes pcJae (.jccRel32 .uge relExit),
                            matchInst bytes pcJmp (.jmpRel32 relBack) with
                      | some _, some _ => some pcExit
                      | _, _ => none
                    else none
                  | none => none
                | none => none
              | none => none
            | none => none
          | none => none
        | none => none
      | _, _ => none
  | .seq s1 s2, pc =>
    match validateStmt plan bytes s1 pc with
    | some pc1 => validateStmt plan bytes s2 pc1
    | none => none

/-- Match pushing a list of callee-saved registers in prologue. -/
def matchPushList (bytes : List UInt8) : List Gpr → Nat → Option Nat
  | [], pc => some pc
  | r :: rs, pc =>
    match matchInst bytes pc (.pushReg r) with
    | some pc1 => matchPushList bytes rs pc1
    | none => none

/-- Match popping a list of callee-saved registers in epilogue. -/
def matchPopList (bytes : List UInt8) : List Gpr → Nat → Option Nat
  | [], pc => some pc
  | r :: rs, pc =>
    match matchInst bytes pc (.popReg r) with
    | some pc1 => matchPopList bytes rs pc1
    | none => none

/-- Validate the System V AMD64 prologue (callee-saved pushes, optional frame setup, 4 arg moves). -/
def validatePrologue (plan : RegAllocPlan) (bytes : List UInt8) : Option Nat :=
  match matchPushList bytes plan.savedCalleeRegs 0 with
  | some pc1 =>
    let pcFrame? :=
      if plan.frameBytes > 0 then
        match matchInst bytes pc1 (.pushReg .rbp) with
        | some pc2 =>
          match matchInst bytes pc2 (.movRR .rbp .rsp) with
          | some pc3 => matchInst bytes pc3 (.aluRI8 .sub .rsp (BitVec.ofNat 8 plan.frameBytes))
          | none => none
        | none => none
      else some pc1
    match pcFrame? with
    | some pcA0 =>
      match plan.slotLocs[0]?, plan.slotLocs[1]?, plan.slotLocs[2]?, plan.slotLocs[3]? with
      | some l0, some l1, some l2, some l3 =>
        match matchStoreSlot bytes pcA0 l0 .rdi with
        | some pcA1 =>
          match matchStoreSlot bytes pcA1 l1 .rsi with
          | some pcA2 =>
            match matchStoreSlot bytes pcA2 l2 .rdx with
            | some pcA3 => matchStoreSlot bytes pcA3 l3 .rcx
            | none => none
          | none => none
        | none => none
      | _, _, _, _ => none
    | none => none
  | none => none

/-- Validate the System V AMD64 epilogue (return value -> `rax`, frame release, callee-saved pops, `ret`). -/
def validateEpilogue (plan : RegAllocPlan) (retSlot : Nat) (bytes : List UInt8) (pc : Nat) :
    Option Nat :=
  match plan.slotLocs[retSlot]? with
  | some retLoc =>
    match matchLoadSlot bytes pc retLoc .rax with
    | some pc1 =>
      let pcFrame? :=
        if plan.frameBytes > 0 then
          match matchInst bytes pc1 (.aluRI8 .add .rsp (BitVec.ofNat 8 plan.frameBytes)) with
          | some pc2 => matchInst bytes pc2 (.popReg .rbp)
          | none => none
        else some pc1
      match pcFrame? with
      | some pcPops =>
        match matchPopList bytes plan.savedCalleeRegs.reverse pcPops with
        | some pcRet => matchInst bytes pcRet .ret
        | none => none
      | none => none
    | none => none
  | none => none

/-- Definite-initialization checker: ensures every slot read is guaranteed written on all paths
    from entry args `[0, 1, 2, 3]` (sound on arbitrary uninitialized hardware registers & stack!). -/
def checkDefInit (defSet : List Nat) : RegAllocStmt → Option (List Nat)
  | .nop => some defSet
  | .setConst dst _ => some (dst :: defSet)
  | .copy dst src =>
    if defSet.contains src then some (dst :: defSet) else none
  | .binOp _ dst lhs rhs =>
    if defSet.contains lhs && defSet.contains rhs then some (dst :: defSet) else none
  | .binOpImm _ dst lhs _ =>
    if defSet.contains lhs then some (dst :: defSet) else none
  | .load64 dst base idx =>
    if defSet.contains base && defSet.contains idx then some (dst :: defSet) else none
  | .store64 base idx val =>
    if defSet.contains base && defSet.contains idx && defSet.contains val then some defSet else none
  | .ifNz cond t e =>
    if defSet.contains cond then
      match checkDefInit defSet t, checkDefInit defSet e with
      | some dt, some de => some (dt.filter (fun s => de.contains s))
      | _, _ => none
    else none
  | .forLoop countSlot iterSlot body =>
    if defSet.contains countSlot then
      match checkDefInit (iterSlot :: defSet) body with
      | some _ => some (iterSlot :: defSet)
      | none => none
    else none
  | .seq s1 s2 =>
    match checkDefInit defSet s1 with
    | some d1 => checkDefInit d1 s2
    | none => none

/-- Top-level Reusable Reflective Register-Allocation Translation Validator.
    Returns `true` iff `plan` is well-formed (no register-color aliasing, callee-saved
    completeness), every slot read is definitely initialized from `[0, 1, 2, 3]`, and
    `bytes` is a valid register-allocated x86-64 implementation of `prog`. -/
def validateRegAllocProg (plan : RegAllocPlan) (prog : RegAllocProg) (bytes : List UInt8) : Bool :=
  if !wfAllocPlan prog.numSlots plan then false
  else if !(prog.retSlot < prog.numSlots) then false
  else
    match checkDefInit [0, 1, 2, 3] prog.body with
    | none => false
    | some defOut =>
      if !defOut.contains prog.retSlot then false
      else
        match validatePrologue plan bytes with
        | some pcBody =>
          match validateStmt plan bytes prog.body pcBody with
          | some pcEpi =>
            match validateEpilogue plan prog.retSlot bytes pcEpi with
            | some pcEnd => pcEnd == bytes.length
            | none => false
          | none => false
        | none => false

/-! ## 5. General Reusable Soundness Proof (`validateRegAllocProg_sound`) -/

private theorem wfAllocPlan_slot_props {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {s : Nat} {loc : SlotLoc}
    (hloc : plan.slotLocs[s]? = some loc) :
    match loc with
    | .reg r => r.isAllocatable = true ∧ (r.isCalleeSaved = true → r ∈ plan.savedCalleeRegs)
    | .spill disp8 => 8 ≤ disp8 ∧ disp8 ≤ plan.frameBytes ∧ disp8 % 8 = 0 ∧ disp8 < 128 := by
  simp only [wfAllocPlan, Bool.and_eq_true, List.all_eq_true] at hwf
  have hall := hwf.2 loc (List.mem_of_getElem? hloc)
  cases loc with
  | reg r =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hall
    refine ⟨hall.1, fun hcs => ?_⟩
    rcases hall.2 with hf | hmem
    · rw [hcs] at hf; exact Bool.noConfusion hf
    · exact hmem
  | spill d =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hall
    exact ⟨hall.1.1.1, hall.1.1.2, hall.1.2, hall.2⟩

private theorem wfAllocPlan_nodup {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) :
    ∀ {i j : Nat} {x y : SlotLoc},
      plan.slotLocs[i]? = some x → plan.slotLocs[j]? = some y → i ≠ j → x ≠ y := by
  simp only [wfAllocPlan, Bool.and_eq_true] at hwf
  exact listNoDup_spec hwf.1.1.1.2

private theorem wfAllocPlan_saved_nodup {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) :
    ∀ {i j : Nat} {x y : Gpr},
      plan.savedCalleeRegs[i]? = some x → plan.savedCalleeRegs[j]? = some y → i ≠ j → x ≠ y := by
  simp only [wfAllocPlan, Bool.and_eq_true] at hwf
  exact listNoDup_spec hwf.1.1.2

private theorem wfAllocPlan_saved_props {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {r : Gpr} (hr : r ∈ plan.savedCalleeRegs) :
    r.isAllocatable = true ∧ r.isCalleeSaved = true := by
  simp only [wfAllocPlan, Bool.and_eq_true, List.all_eq_true] at hwf
  exact hwf.1.2 r hr

/-- Modifying a scratch register (`rax, rcx, rdx`) or flags preserves `RegMapRel` completely. -/
private theorem regMapRel_update_scratch {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true)
    {rsp0 rbp0 : BitVec 64} {initRegs : RegFile} {env : SlotEnv} {heapMem : Mem}
    {st : RegAllocState} (hrel : RegMapRel plan rsp0 rbp0 initRegs env heapMem st)
    {scr : Gpr} (hscr : scr.isScratch = true) (v : BitVec 64)
    (newFlags : X86Flags) (newPc newSteps : Nat) :
    RegMapRel plan rsp0 rbp0 initRegs env heapMem
      { st with regs := updateReg st.regs scr v, flags := newFlags, pc := newPc, steps := newSteps } := by
  obtain ⟨hslots, hheap, hrsp, hrbp, hunalloc, hsaved, hsrbp, hnh⟩ := hrel
  have hnotSysV := Gpr.scratch_not_sysv hscr
  have hneRsp : Gpr.rsp ≠ scr := by intro h; subst h; simp [Gpr.isSysVPreserved] at hnotSysV
  have hneRbp : Gpr.rbp ≠ scr := by intro h; subst h; simp [Gpr.isSysVPreserved] at hnotSysV
  refine ⟨?_, hheap, ?_, ?_, ?_, hsaved, hsrbp, hnh⟩
  · intro s loc hloc
    have hsp := wfAllocPlan_slot_props hwf hloc
    cases loc with
    | reg r =>
      have hne : r ≠ scr := Ne.symm (Gpr.scratch_ne_allocatable hscr hsp.1)
      simpa [updateReg_ne st.regs v hne] using hslots s (.reg r) hloc
    | spill d =>
      simpa [updateReg_ne st.regs v hneRbp] using hslots s (.spill d) hloc
  · simp [updateReg_ne st.regs v hneRsp, hrsp]
  · simp [updateReg_ne st.regs v hneRbp, hrbp]
  · intro r hcs hne hnm
    have hneS : r ≠ scr := by
      intro h; subst h; cases r <;> simp_all [Gpr.isScratch, Gpr.isCalleeSaved]
    simpa [updateReg_ne st.regs v hneS] using hunalloc r hcs hne hnm

/-- Updating only `flags`, `pc`, `steps` preserves `RegMapRel`. -/
private theorem regMapRel_update_flags
    {plan : RegAllocPlan} {rsp0 rbp0 : BitVec 64} {initRegs : RegFile}
    {env : SlotEnv} {heapMem : Mem} {st : RegAllocState}
    (hrel : RegMapRel plan rsp0 rbp0 initRegs env heapMem st)
    (newFlags : X86Flags) (newPc newSteps : Nat) :
    RegMapRel plan rsp0 rbp0 initRegs env heapMem
      { st with flags := newFlags, pc := newPc, steps := newSteps } := by
  unfold RegMapRel at hrel ⊢
  exact hrel

/-- Updating allocated slot `dst` mapped to `.reg dr` in hardware updates `env` at `dst` in `RegMapRel`. -/
private theorem regMapRel_update_slot_reg {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true)
    {rsp0 rbp0 : BitVec 64} {initRegs : RegFile} {env : SlotEnv} {heapMem : Mem}
    {st : RegAllocState} (hrel : RegMapRel plan rsp0 rbp0 initRegs env heapMem st)
    {dst : Nat} {dr : Gpr} (hdst : plan.slotLocs[dst]? = some (.reg dr))
    (v : BitVec 64) (newFlags : X86Flags) (newPc newSteps : Nat) :
    RegMapRel plan rsp0 rbp0 initRegs (updateSlot env dst v) heapMem
      { st with regs := updateReg st.regs dr v, flags := newFlags, pc := newPc, steps := newSteps } := by
  obtain ⟨hslots, hheap, hrsp, hrbp, hunalloc, hsaved, hsrbp, hnh⟩ := hrel
  obtain ⟨halloc, hcsSaved⟩ := wfAllocPlan_slot_props hwf hdst
  have hneRsp : Gpr.rsp ≠ dr := Ne.symm (Gpr.allocatable_ne_rsp halloc)
  have hneRbp : Gpr.rbp ≠ dr := Ne.symm (Gpr.allocatable_ne_rbp halloc)
  refine ⟨?_, hheap, ?_, ?_, ?_, hsaved, hsrbp, hnh⟩
  · intro s loc hloc
    by_cases hsd : s = dst
    · subst hsd
      rw [hdst] at hloc; injection hloc with hloc; subst hloc
      simp [updateReg_eq, updateSlot]
    · have hneLoc : loc ≠ .reg dr := wfAllocPlan_nodup hwf hloc hdst hsd
      cases loc with
      | reg r =>
        have hneR : r ≠ dr := fun h => hneLoc (congrArg SlotLoc.reg h)
        simp only [updateReg_ne st.regs v hneR, updateSlot, beq_false_of_ne hsd,
          Bool.false_eq_true, ↓reduceIte]
        exact hslots s (.reg r) hloc
      | spill d =>
        simp only [updateReg_ne st.regs v hneRbp, updateSlot, beq_false_of_ne hsd,
          Bool.false_eq_true, ↓reduceIte]
        exact hslots s (.spill d) hloc
  · simp [updateReg_ne st.regs v hneRsp, hrsp]
  · simp [updateReg_ne st.regs v hneRbp, hrbp]
  · intro r hcs hne hnm
    have hneD : r ≠ dr := fun h => by subst h; exact hnm (hcsSaved hcs)
    simpa [updateReg_ne st.regs v hneD] using hunalloc r hcs hne hnm

/-- Updating allocated slot `dst` mapped to `.spill disp8` in hardware updates `env` at `dst` in `RegMapRel`. -/
private theorem regMapRel_update_slot_spill {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true)
    {rsp0 rbp0 : BitVec 64} {initRegs : RegFile} {env : SlotEnv} {heapMem : Mem}
    {st : RegAllocState} (hrel : RegMapRel plan rsp0 rbp0 initRegs env heapMem st)
    {dst disp8 : Nat} (hdst : plan.slotLocs[dst]? = some (.spill disp8))
    (v : BitVec 64) (newPc newSteps : Nat) :
    RegMapRel plan rsp0 rbp0 initRegs (updateSlot env dst v) heapMem
      { st with mem := writeMem64Le st.mem (st.regs .rbp - BitVec.ofNat 64 disp8) v,
                pc := newPc, steps := newSteps } := by
  obtain ⟨hslots, hheap, hrsp, hrbp, hunalloc, hsaved, hsrbp, hnh⟩ := hrel
  obtain ⟨hd8, hdLe, hdMod, hdLt⟩ := wfAllocPlan_slot_props hwf hdst
  have hfbPos : plan.frameBytes > 0 := by omega
  have htotLe := wfAllocPlan_totalStack_le hwf
  have htotEq : planTotalStack plan = 8 * plan.savedCalleeRegs.length + (8 + plan.frameBytes) := by
    simp [planTotalStack, hfbPos]
  have hrbpEq : st.regs .rbp = rsp0 - BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1)) := by
    simpa [hfbPos] using hrbp
  have haddrEq : st.regs .rbp - BitVec.ofNat 64 disp8 =
      (rsp0 - BitVec.ofNat 64 (planTotalStack plan)) + BitVec.ofNat 64 (plan.frameBytes - disp8) := by
    rw [hrbpEq, BitVec.sub_sub]
    have hadd : BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1)) + BitVec.ofNat 64 disp8 =
        BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1) + disp8) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
    rw [hadd]
    have hsub := sub_eq_stackBase_add rsp0 (planTotalStack plan)
      (8 * (plan.savedCalleeRegs.length + 1) + disp8) (by omega)
    rw [hsub]
    congr 2; omega
  refine ⟨?_, ?_, hrsp, hrbp, hunalloc, ?_, ?_, hnh⟩
  · intro s loc hloc
    by_cases hsd : s = dst
    · subst hsd
      rw [hdst] at hloc; injection hloc with hloc; subst hloc
      simp [readMem64Le_writeMem64Le_eq, updateSlot]
    · have hneLoc : loc ≠ .spill disp8 := wfAllocPlan_nodup hwf hloc hdst hsd
      cases loc with
      | reg r =>
        simp only [updateSlot, beq_false_of_ne hsd, Bool.false_eq_true, ↓reduceIte]
        exact hslots s (.reg r) hloc
      | spill d2 =>
        obtain ⟨hd2_8, hd2_Le, hd2_Mod, _⟩ := wfAllocPlan_slot_props hwf hloc
        have hneD : d2 ≠ disp8 := fun h => hneLoc (congrArg SlotLoc.spill h)
        have haddr2 : st.regs .rbp - BitVec.ofNat 64 d2 =
            (rsp0 - BitVec.ofNat 64 (planTotalStack plan)) + BitVec.ofNat 64 (plan.frameBytes - d2) := by
          rw [hrbpEq, BitVec.sub_sub]
          have hadd : BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1)) + BitVec.ofNat 64 d2 =
              BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1) + d2) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
          rw [hadd]
          rw [sub_eq_stackBase_add rsp0 (planTotalStack plan)
            (8 * (plan.savedCalleeRegs.length + 1) + d2) (by omega)]
          congr 2; omega
        have hsep : (plan.frameBytes - d2) + 8 ≤ (plan.frameBytes - disp8) ∨
                    (plan.frameBytes - disp8) + 8 ≤ (plan.frameBytes - d2) := by omega
        have hdisj : rangesDisjoint (st.regs .rbp - BitVec.ofNat 64 d2) 8
            (st.regs .rbp - BitVec.ofNat 64 disp8) 8 := by
          rw [haddr2, haddrEq]
          exact rangesDisjoint_stack_offsets _ _ _ (by omega) (by omega) hsep
        simp only [updateSlot, beq_false_of_ne hsd, Bool.false_eq_true, ↓reduceIte]
        rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdisj]
        exact hslots s (.spill d2) hloc
  · intro a hout
    dsimp only
    rw [writeMem64Le_outside]
    · exact hheap a hout
    · intro k hk heq
      rw [haddrEq] at heq
      subst heq
      exact hout (stack_window_in_frame rsp0 (planTotalStack plan) (plan.frameBytes - disp8) k (by omega) hk)
  · intro i r hir
    have hiLt : i < plan.savedCalleeRegs.length :=
      Classical.byContradiction fun hge => by
        have := List.getElem?_eq_none (Nat.le_of_not_lt hge) (l := plan.savedCalleeRegs)
        rw [this] at hir; cases hir
    have hsaveAddr := sub_eq_stackBase_add rsp0 (planTotalStack plan) (8 * (i + 1)) (by omega)
    have hdisj : rangesDisjoint (rsp0 - BitVec.ofNat 64 (8 * (i + 1))) 8
        (st.regs .rbp - BitVec.ofNat 64 disp8) 8 := by
      rw [hsaveAddr, haddrEq]
      exact rangesDisjoint_stack_offsets _ _ _ (by omega) (by omega) (Or.inr (by omega))
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdisj]
    exact hsaved i r hir
  · intro _
    have hrbpAddr := sub_eq_stackBase_add rsp0 (planTotalStack plan)
      (8 * (plan.savedCalleeRegs.length + 1)) (by omega)
    have hdisj : rangesDisjoint (rsp0 - BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1))) 8
        (st.regs .rbp - BitVec.ofNat 64 disp8) 8 := by
      rw [hrbpAddr, haddrEq]
      exact rangesDisjoint_stack_offsets _ _ _ (by omega) (by omega) (Or.inr (by omega))
    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdisj]
    exact hsrbp hfbPos

/-! ### Helper Soundness Lemmas for `matchLoadSlot`, `matchMaterialize`, `matchStoreSlot`, `matchSetImm` -/

private theorem u8_ofNat_toNat_of_lt {d : Nat} (h : d < 256) : (UInt8.ofNat d).toNat = d := by
  simp [Nat.mod_eq_of_lt h]

private theorem wfInst_loadSpill_of_bounds {r : Gpr} {d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 127) :
    wfInst (.loadSpill r (UInt8.ofNat d)) := by
  simp [wfInst, u8_ofNat_toNat_of_lt (by omega : d < 256)]; omega

private theorem wfInst_storeSpill_of_bounds {r : Gpr} {d : Nat} (h1 : 1 ≤ d) (h2 : d ≤ 127) :
    wfInst (.storeSpill (UInt8.ofNat d) r) := by
  simp [wfInst, u8_ofNat_toNat_of_lt (by omega : d < 256)]; omega

private theorem matchInst_spec {bytes : List UInt8} {pc pc' : Nat} {inst : X86Inst}
    (h : matchInst bytes pc inst = some pc') :
    bytesAt bytes pc (encodeInst inst) = true ∧ pc' = pc + (encodeInst inst).length := by
  dsimp only [matchInst] at h
  split at h
  · injection h with h; exact ⟨‹_›, h.symm⟩
  · cases h

private theorem matchLoadSlot_sound_scratch {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8}
    {rsp0 rbp0 : BitVec 64} {initRegs : RegFile} {env : SlotEnv} {heapMem : Mem}
    {st : RegAllocState} (hrel : RegMapRel plan rsp0 rbp0 initRegs env heapMem st)
    {s : Nat} {loc : SlotLoc} (hloc : plan.slotLocs[s]? = some loc)
    {dstReg : Gpr} (hscr : dstReg.isScratch = true) {pc' : Nat}
    (hm : matchLoadSlot bytes st.pc loc dstReg = some pc') :
    ∃ f st', execX86 bytes f st = some st' ∧
      st'.pc = pc' ∧ st'.regs dstReg = env s ∧
      RegMapRel plan rsp0 rbp0 initRegs env heapMem st' := by
  cases loc with
  | reg r =>
    have hsp := wfAllocPlan_slot_props hwf hloc
    have hne : r ≠ dstReg := Ne.symm (Gpr.scratch_ne_allocatable hscr hsp.1)
    dsimp only [matchLoadSlot] at hm
    simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hm
    obtain ⟨hb, hpc⟩ := matchInst_spec hm
    have hval := hrel.1 s (.reg r) hloc
    refine ⟨1, _, execX86_step1 bytes st _ (.movRR dstReg r) trivial hrel.2.2.2.2.2.2.2 hb rfl,
      hpc.symm, by simp [updateReg_eq, hval],
      regMapRel_update_scratch hwf hrel hscr (st.regs r) st.flags _ _⟩
  | spill disp8 =>
    obtain ⟨hd8, _, _, hdLt⟩ := wfAllocPlan_slot_props hwf hloc
    dsimp only [matchLoadSlot] at hm
    obtain ⟨hb, hpc⟩ := matchInst_spec hm
    have hwfi : wfInst (.loadSpill dstReg (UInt8.ofNat disp8)) :=
      wfInst_loadSpill_of_bounds (by omega) (by omega)
    have hval := hrel.1 s (.spill disp8) hloc
    have hmod : (UInt8.ofNat disp8).toNat = disp8 := u8_ofNat_toNat_of_lt (by omega)
    refine ⟨1, _, execX86_step1 bytes st _ (.loadSpill dstReg (UInt8.ofNat disp8)) hwfi hrel.2.2.2.2.2.2.2 hb rfl,
      hpc.symm, by simp [updateReg_eq, hmod, hval],
      regMapRel_update_scratch hwf hrel hscr _ st.flags _ _⟩

private theorem matchLoadSlot_sound_dst {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8}
    {rsp0 rbp0 : BitVec 64} {initRegs : RegFile} {env : SlotEnv} {heapMem : Mem}
    {st : RegAllocState} (hrel : RegMapRel plan rsp0 rbp0 initRegs env heapMem st)
    {s dst : Nat} {loc : SlotLoc} {dr : Gpr}
    (hloc : plan.slotLocs[s]? = some loc) (hdst : plan.slotLocs[dst]? = some (.reg dr))
    {pc' : Nat} (hm : matchLoadSlot bytes st.pc loc dr = some pc') :
    ∃ f st', execX86 bytes f st = some st' ∧
      st'.pc = pc' ∧ st'.regs dr = env s ∧
      RegMapRel plan rsp0 rbp0 initRegs (updateSlot env dst (env s)) heapMem st' := by
  cases loc with
  | reg r =>
    dsimp only [matchLoadSlot] at hm
    by_cases heq : r = dr
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hm
      have hsd : s = dst :=
        Classical.byContradiction fun hne => wfAllocPlan_nodup hwf hloc hdst hne rfl
      subst hsd
      have hup : updateSlot env s (env s) = env := by
        funext x; unfold updateSlot; split <;> simp_all
      refine ⟨0, st, rfl, hm, hrel.1 s (.reg r) hloc, hup.symm ▸ hrel⟩
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hm
      obtain ⟨hb, hpc⟩ := matchInst_spec hm
      have hval := hrel.1 s (.reg r) hloc
      refine ⟨1, _, execX86_step1 bytes st _ (.movRR dr r) trivial hrel.2.2.2.2.2.2.2 hb rfl,
        hpc.symm, by simp [updateReg_eq, hval], ?_⟩
      simpa [hval] using regMapRel_update_slot_reg hwf hrel hdst (st.regs r) st.flags
        (st.pc + (encodeInst (.movRR dr r)).length) (st.steps + 1)
  | spill disp8 =>
    obtain ⟨hd8, _, _, hdLt⟩ := wfAllocPlan_slot_props hwf hloc
    dsimp only [matchLoadSlot] at hm
    obtain ⟨hb, hpc⟩ := matchInst_spec hm
    have hwfi : wfInst (.loadSpill dr (UInt8.ofNat disp8)) :=
      wfInst_loadSpill_of_bounds (by omega) (by omega)
    have hval := hrel.1 s (.spill disp8) hloc
    have hmod : (UInt8.ofNat disp8).toNat = disp8 := u8_ofNat_toNat_of_lt (by omega)
    refine ⟨1, _, execX86_step1 bytes st _ (.loadSpill dr (UInt8.ofNat disp8)) hwfi hrel.2.2.2.2.2.2.2 hb rfl,
      hpc.symm, by simp [updateReg_eq, hmod, hval], ?_⟩
    simpa [hmod, hval] using regMapRel_update_slot_reg hwf hrel hdst
      (readMem64Le st.mem (st.regs .rbp - BitVec.ofNat 64 (UInt8.ofNat disp8).toNat)) st.flags
      (st.pc + (encodeInst (.loadSpill dr (UInt8.ofNat disp8))).length) (st.steps + 1)

private theorem matchMaterialize_sound {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8}
    {rsp0 rbp0 : BitVec 64} {initRegs : RegFile} {env : SlotEnv} {heapMem : Mem}
    {st : RegAllocState} (hrel : RegMapRel plan rsp0 rbp0 initRegs env heapMem st)
    {s : Nat} {loc : SlotLoc} (hloc : plan.slotLocs[s]? = some loc)
    {scr : Gpr} (hscr : scr.isScratch = true) {outReg : Gpr} {pc' : Nat}
    (hm : matchMaterialize bytes st.pc loc scr = some (outReg, pc')) :
    ∃ f st', execX86 bytes f st = some st' ∧
      st'.pc = pc' ∧ st'.regs outReg = env s ∧
      (outReg.isAllocatable = true ∨ outReg = scr) ∧
      (∀ r, r ≠ scr → st'.regs r = st.regs r) ∧
      RegMapRel plan rsp0 rbp0 initRegs env heapMem st' := by
  cases loc with
  | reg r =>
    have hsp := wfAllocPlan_slot_props hwf hloc
    dsimp only [matchMaterialize] at hm
    injection hm with hp; injection hp with hr hpc
    subst hr; subst hpc
    exact ⟨0, st, rfl, rfl, hrel.1 s (.reg r) hloc, Or.inl hsp.1, fun _ _ => rfl, hrel⟩
  | spill disp8 =>
    obtain ⟨hd8, _, _, hdLt⟩ := wfAllocPlan_slot_props hwf hloc
    dsimp only [matchMaterialize] at hm
    cases hi : matchInst bytes st.pc (.loadSpill scr (UInt8.ofNat disp8)) with
    | none => rw [hi] at hm; cases hm
    | some p1 =>
      rw [hi] at hm; dsimp only at hm
      injection hm with hp; injection hp with hr hpc
      subst hr; subst hpc
      obtain ⟨hb, hp1⟩ := matchInst_spec hi
      have hwfi : wfInst (.loadSpill scr (UInt8.ofNat disp8)) :=
        wfInst_loadSpill_of_bounds (by omega) (by omega)
      have hval := hrel.1 s (.spill disp8) hloc
      have hmod : (UInt8.ofNat disp8).toNat = disp8 := u8_ofNat_toNat_of_lt (by omega)
      refine ⟨1, _, execX86_step1 bytes st _ (.loadSpill scr (UInt8.ofNat disp8)) hwfi hrel.2.2.2.2.2.2.2 hb rfl,
        hp1.symm, by simp [updateReg_eq, hmod, hval], Or.inr rfl,
        fun r hne => updateReg_ne st.regs _ hne,
        regMapRel_update_scratch hwf hrel hscr _ st.flags _ _⟩

private theorem matchStoreSlot_sound {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8}
    {rsp0 rbp0 : BitVec 64} {initRegs : RegFile} {env : SlotEnv} {heapMem : Mem}
    {st : RegAllocState} (hrel : RegMapRel plan rsp0 rbp0 initRegs env heapMem st)
    {dst : Nat} {loc : SlotLoc} (hdst : plan.slotLocs[dst]? = some loc)
    {srcReg : Gpr} {pc' : Nat} (hm : matchStoreSlot bytes st.pc loc srcReg = some pc') :
    ∃ f st', execX86 bytes f st = some st' ∧
      st'.pc = pc' ∧
      RegMapRel plan rsp0 rbp0 initRegs (updateSlot env dst (st.regs srcReg)) heapMem st' := by
  cases loc with
  | reg dr =>
    dsimp only [matchStoreSlot] at hm
    by_cases heq : dr = srcReg
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hm
      have hval := hrel.1 dst (.reg dr) hdst
      have hup : updateSlot env dst (st.regs dr) = env := by
        funext x; unfold updateSlot; split
        · next hx => rw [beq_iff_eq.mp hx, hval]
        · rfl
      exact ⟨0, st, rfl, hm, hup.symm ▸ hrel⟩
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hm
      obtain ⟨hb, hpc⟩ := matchInst_spec hm
      refine ⟨1, _, execX86_step1 bytes st _ (.movRR dr srcReg) trivial hrel.2.2.2.2.2.2.2 hb rfl,
        hpc.symm, regMapRel_update_slot_reg hwf hrel hdst (st.regs srcReg) st.flags _ _⟩
  | spill disp8 =>
    obtain ⟨hd8, _, _, hdLt⟩ := wfAllocPlan_slot_props hwf hdst
    dsimp only [matchStoreSlot] at hm
    obtain ⟨hb, hpc⟩ := matchInst_spec hm
    have hwfi : wfInst (.storeSpill (UInt8.ofNat disp8) srcReg) :=
      wfInst_storeSpill_of_bounds (by omega) (by omega)
    have hmod : (UInt8.ofNat disp8).toNat = disp8 := u8_ofNat_toNat_of_lt (by omega)
    refine ⟨1, _, execX86_step1 bytes st _ (.storeSpill (UInt8.ofNat disp8) srcReg) hwfi hrel.2.2.2.2.2.2.2 hb rfl,
      hpc.symm, ?_⟩
    simpa [hmod] using regMapRel_update_slot_spill hwf hrel hdst (st.regs srcReg)
      (st.pc + (encodeInst (.storeSpill (UInt8.ofNat disp8) srcReg)).length) (st.steps + 1)

private theorem matchSetImm_sound_raw {bytes : List UInt8}
    {st : RegAllocState} (hnh : st.halted = false)
    {dst : Gpr} {imm : BitVec 64} {pc' : Nat}
    (hm : matchSetImm bytes st.pc dst imm = some pc') :
    ∃ (newFlags : X86Flags) (st' : RegAllocState),
      execX86 bytes 1 st = some st' ∧
      st' = { st with regs := updateReg st.regs dst imm, flags := newFlags, pc := pc', steps := st.steps + 1 } := by
  dsimp only [matchSetImm] at hm
  split at hm
  · next h0 =>
    have himm : imm = 0#64 := beq_iff_eq.mp h0
    cases hx : matchInst bytes st.pc (.xorSelf32 dst) with
    | some p =>
      rw [hx] at hm; injection hm with hm; subst hm
      obtain ⟨hb, hp⟩ := matchInst_spec hx
      refine ⟨flagsOfTest 0#64, _, execX86_step1 bytes st _ (.xorSelf32 dst) trivial hnh hb rfl, ?_⟩
      simp [himm, hp]
    | none =>
      rw [hx] at hm
      obtain ⟨hb, hp⟩ := matchInst_spec hm
      refine ⟨st.flags, _, execX86_step1 bytes st _ (.movImm64 dst imm) trivial hnh hb rfl, ?_⟩
      simp [hp]
  · split at hm
    · next hz =>
      have heq : BitVec.zeroExtend 64 (imm.extractLsb' 0 32) = imm := beq_iff_eq.mp hz
      cases hx : matchInst bytes st.pc (.movImm32Z dst (imm.extractLsb' 0 32)) with
      | some p =>
        rw [hx] at hm; injection hm with hm; subst hm
        obtain ⟨hb, hp⟩ := matchInst_spec hx
        refine ⟨st.flags, _, execX86_step1 bytes st _ (.movImm32Z dst (imm.extractLsb' 0 32)) trivial hnh hb rfl, ?_⟩
        simp [heq, hp]
      | none =>
        rw [hx] at hm
        obtain ⟨hb, hp⟩ := matchInst_spec hm
        refine ⟨st.flags, _, execX86_step1 bytes st _ (.movImm64 dst imm) trivial hnh hb rfl, ?_⟩
        simp [hp]
    · split at hm
      · next hs =>
        have heq : BitVec.signExtend 64 (imm.extractLsb' 0 32) = imm := beq_iff_eq.mp hs
        cases hx : matchInst bytes st.pc (.movImm32S dst (imm.extractLsb' 0 32)) with
        | some p =>
          rw [hx] at hm; injection hm with hm; subst hm
          obtain ⟨hb, hp⟩ := matchInst_spec hx
          refine ⟨st.flags, _, execX86_step1 bytes st _ (.movImm32S dst (imm.extractLsb' 0 32)) trivial hnh hb rfl, ?_⟩
          simp [heq, hp]
        | none =>
          rw [hx] at hm
          obtain ⟨hb, hp⟩ := matchInst_spec hm
          refine ⟨st.flags, _, execX86_step1 bytes st _ (.movImm64 dst imm) trivial hnh hb rfl, ?_⟩
          simp [hp]
      · obtain ⟨hb, hp⟩ := matchInst_spec hm
        refine ⟨st.flags, _, execX86_step1 bytes st _ (.movImm64 dst imm) trivial hnh hb rfl, ?_⟩
        simp [hp]

private theorem binOpToAlu?_eq {op : BinOp} {aop : AluOp} (h : binOpToAlu? op = some aop)
    (a b : BitVec 64) : evalAluOp aop a b = evalBinOp op a b := by
  cases op <;> simp only [binOpToAlu?] at h <;> cases h <;> rfl

private theorem binOpToShift?_eq {op : BinOp} {sop : ShiftOp} (h : binOpToShift? op = some sop)
    (a b : BitVec 64) : evalShiftOp sop a b.toNat = evalBinOp op a b := by
  cases op <;> simp only [binOpToShift?] at h <;> cases h <;> rfl

private theorem binOpToCond?_eq {op : BinOp} {cc : CondCode} (h : binOpToCond? op = some cc)
    (a b : BitVec 64) :
    (if evalCond cc (flagsOfSub a b) then 1#64 else 0#64) = evalBinOp op a b := by
  cases op <;> simp only [binOpToCond?] at h <;> cases h
  · simp [evalCond, flagsOfSub, evalBinOp]
  · simp [evalCond, flagsOfSub, evalBinOp]
  · simp [evalCond, flagsOfSub, evalBinOp]
  · simp [evalCond_ule_flagsOfSub, evalBinOp]
  · simp [evalCond_slt_flagsOfSub, evalBinOp]
  · simp [evalCond_sle_flagsOfSub, evalBinOp]

/-! ### Factored Soundness Lemmas for `validateBinOp`, `validateBinOpImm`, `validateStmt` -/

private theorem validateBinOp_sound {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8}
    {rsp0 rbp0 : BitVec 64} {initRegs : RegFile} {env : SlotEnv} {heapMem : Mem}
    {st : RegAllocState} (hrel : RegMapRel plan rsp0 rbp0 initRegs env heapMem st)
    {op : BinOp} {dst lhs rhs pc' : Nat}
    (hval : validateBinOp plan bytes st.pc op dst lhs rhs = some pc') :
    ∃ f st', execX86 bytes f st = some st' ∧
      st'.pc = pc' ∧
      RegMapRel plan rsp0 rbp0 initRegs (updateSlot env dst (evalBinOp op (env lhs) (env rhs))) heapMem st' := by
  dsimp only [validateBinOp] at hval
  cases hd : plan.slotLocs[dst]? with
  | none => rw [hd] at hval; dsimp only at hval; cases hval
  | some dstLoc =>
    cases hl : plan.slotLocs[lhs]? with
    | none => rw [hd, hl] at hval; dsimp only at hval; cases hval
    | some lhsLoc =>
      cases hr : plan.slotLocs[rhs]? with
      | none => rw [hd, hl, hr] at hval; dsimp only at hval; cases hval
      | some rhsLoc =>
        rw [hd, hl, hr] at hval; dsimp only at hval
        cases haop : binOpToAlu? op with
        | some aop =>
          rw [haop] at hval; dsimp only at hval
          have heqOp := binOpToAlu?_eq haop (env lhs) (env rhs)
          cases dstLoc with
          | reg dr =>
            by_cases hne : rhsLoc != .reg dr
            · simp only [hne, ↓reduceIte] at hval
              cases h1 : matchLoadSlot bytes st.pc lhsLoc dr with
              | none => rw [h1] at hval; dsimp only at hval; cases hval
              | some pc1 =>
                rw [h1] at hval; dsimp only at hval
                cases h2 : matchMaterialize bytes pc1 rhsLoc .rcx with
                | none => rw [h2] at hval; dsimp only at hval; cases hval
                | some p2 =>
                  rw [h2] at hval; dsimp only at hval
                  obtain ⟨f1, st1, he1, hpc1, hreg1, hrel1⟩ :=
                    matchLoadSlot_sound_dst hwf hrel hl hd h1
                  have hneSlot : rhs ≠ dst := fun heq => by
                    subst heq; rw [hr] at hd; injection hd with hd; subst hd
                    simp at hne
                  have hrEnv : updateSlot env dst (env lhs) rhs = env rhs := by
                    simp [updateSlot, beq_false_of_ne hneSlot]
                  obtain ⟨f2, st2, he2, hpc2, hreg2, hrrProp, hkeep2, hrel2⟩ :=
                    matchMaterialize_sound hwf hrel1 hr (by rfl : Gpr.rcx.isScratch = true) (hpc1 ▸ h2)
                  obtain ⟨hb3, hpc3⟩ := matchInst_spec hval
                  have hdrNeRcx : dr ≠ .rcx :=
                    Ne.symm (Gpr.scratch_ne_allocatable (by rfl) (wfAllocPlan_slot_props hwf hd).1)
                  have hdrVal : st2.regs dr = env lhs := by rw [hkeep2 dr hdrNeRcx, hreg1]
                  have he3 := execX86_step1 bytes st2 _ (.aluRR aop dr p2.1) trivial
                    hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hb3) rfl
                  have hrel3 := regMapRel_update_slot_reg hwf hrel2 hd
                    (evalAluOp aop (st2.regs dr) (st2.regs p2.1)) st2.flags
                    (st2.pc + (encodeInst (.aluRR aop dr p2.1)).length) (st2.steps + 1)
                  have hupEq : updateSlot (updateSlot env dst (env lhs)) dst
                      (evalAluOp aop (st2.regs dr) (st2.regs p2.1)) =
                      updateSlot env dst (evalBinOp op (env lhs) (env rhs)) := by
                    funext s; unfold updateSlot; split
                    · rw [hdrVal, hreg2, hrEnv, heqOp]
                    · rfl
                  exact ⟨f1 + f2 + 1, _, execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3,
                    by rw [hpc2, hpc3], hupEq ▸ hrel3⟩
            · simp only [hne] at hval
              cases h1 : matchLoadSlot bytes st.pc lhsLoc .rax with
              | none => rw [h1] at hval; dsimp only at hval; cases hval
              | some pc1 =>
                rw [h1] at hval; dsimp only at hval
                cases h2 : matchMaterialize bytes pc1 rhsLoc .rcx with
                | none => rw [h2] at hval; dsimp only at hval; cases hval
                | some p2 =>
                  rw [h2] at hval; dsimp only at hval
                  cases h3 : matchInst bytes p2.2 (.aluRR aop .rax p2.1) with
                  | none => rw [h3] at hval; dsimp only at hval; cases hval
                  | some pc3 =>
                    rw [h3] at hval; dsimp only at hval
                    obtain ⟨f1, st1, he1, hpc1, hreg1, hrel1⟩ :=
                      matchLoadSlot_sound_scratch hwf hrel hl (by rfl) h1
                    obtain ⟨f2, st2, he2, hpc2, hreg2, _, hkeep2, hrel2⟩ :=
                      matchMaterialize_sound hwf hrel1 hr (by rfl) (hpc1 ▸ h2)
                    obtain ⟨hb3, hpc3⟩ := matchInst_spec h3
                    have hraxVal : st2.regs .rax = env lhs := by
                      rw [hkeep2 .rax (by decide), hreg1]
                    have he3 := execX86_step1 bytes st2 _ (.aluRR aop .rax p2.1) trivial
                      hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hb3) rfl
                    have hrel3 := regMapRel_update_scratch hwf hrel2 (by rfl : Gpr.rax.isScratch = true)
                      (evalAluOp aop (st2.regs .rax) (st2.regs p2.1)) st2.flags
                      (st2.pc + (encodeInst (.aluRR aop .rax p2.1)).length) (st2.steps + 1)
                    obtain ⟨f4, st4, he4, hpc4, hrel4⟩ :=
                      matchStoreSlot_sound hwf hrel3 hd (by rw [hpc2, ← hpc3]; exact hval)
                    have hres : updateReg st2.regs .rax (evalAluOp aop (st2.regs .rax) (st2.regs p2.1)) .rax =
                        evalBinOp op (env lhs) (env rhs) := by
                      rw [updateReg_eq, hraxVal, hreg2, heqOp]
                    exact ⟨f1 + f2 + 1 + f4, st4,
                      execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) he4,
                      hpc4, hres ▸ hrel4⟩
          | spill disp8 =>
            cases h1 : matchLoadSlot bytes st.pc lhsLoc .rax with
            | none => rw [h1] at hval; dsimp only at hval; cases hval
            | some pc1 =>
              rw [h1] at hval; dsimp only at hval
              cases h2 : matchMaterialize bytes pc1 rhsLoc .rcx with
              | none => rw [h2] at hval; dsimp only at hval; cases hval
              | some p2 =>
                rw [h2] at hval; dsimp only at hval
                cases h3 : matchInst bytes p2.2 (.aluRR aop .rax p2.1) with
                | none => rw [h3] at hval; dsimp only at hval; cases hval
                | some pc3 =>
                  rw [h3] at hval; dsimp only at hval
                  obtain ⟨f1, st1, he1, hpc1, hreg1, hrel1⟩ :=
                    matchLoadSlot_sound_scratch hwf hrel hl (by rfl) h1
                  obtain ⟨f2, st2, he2, hpc2, hreg2, _, hkeep2, hrel2⟩ :=
                    matchMaterialize_sound hwf hrel1 hr (by rfl) (hpc1 ▸ h2)
                  obtain ⟨hb3, hpc3⟩ := matchInst_spec h3
                  have hraxVal : st2.regs .rax = env lhs := by
                    rw [hkeep2 .rax (by decide), hreg1]
                  have he3 := execX86_step1 bytes st2 _ (.aluRR aop .rax p2.1) trivial
                    hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hb3) rfl
                  have hrel3 := regMapRel_update_scratch hwf hrel2 (by rfl : Gpr.rax.isScratch = true)
                    (evalAluOp aop (st2.regs .rax) (st2.regs p2.1)) st2.flags
                    (st2.pc + (encodeInst (.aluRR aop .rax p2.1)).length) (st2.steps + 1)
                  obtain ⟨f4, st4, he4, hpc4, hrel4⟩ :=
                    matchStoreSlot_sound hwf hrel3 hd (by rw [hpc2, ← hpc3]; exact hval)
                  have hres : updateReg st2.regs .rax (evalAluOp aop (st2.regs .rax) (st2.regs p2.1)) .rax =
                      evalBinOp op (env lhs) (env rhs) := by
                    rw [updateReg_eq, hraxVal, hreg2, heqOp]
                  exact ⟨f1 + f2 + 1 + f4, st4,
                    execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) he4,
                    hpc4, hres ▸ hrel4⟩
        | none =>
          rw [haop] at hval; dsimp only at hval
          by_cases hmul : op = .mul
          · subst hmul
            simp only [beq_self_eq_true, ↓reduceIte] at hval
            -- Either target = dr (with rhsLoc ≠ .reg dr) or target = .rax
            cases dstLoc with
            | reg dr =>
              by_cases hne : rhsLoc != .reg dr
              · simp only [hne, ↓reduceIte] at hval
                cases h1 : matchLoadSlot bytes st.pc lhsLoc dr with
                | none => rw [h1] at hval; dsimp only at hval; cases hval
                | some pc1 =>
                  rw [h1] at hval; dsimp only at hval
                  cases h2 : matchMaterialize bytes pc1 rhsLoc .rcx with
                  | none => rw [h2] at hval; dsimp only at hval; cases hval
                  | some p2 =>
                    rw [h2] at hval; dsimp only at hval
                    cases h3 : matchInst bytes p2.2 (.imulRR dr p2.1) with
                    | none => rw [h3] at hval; dsimp only at hval; cases hval
                    | some pc3 =>
                      rw [h3] at hval; dsimp only at hval
                      obtain ⟨f1, st1, he1, hpc1, hreg1, hrel1⟩ :=
                        matchLoadSlot_sound_dst hwf hrel hl hd h1
                      have hneSlot : rhs ≠ dst := fun heq => by
                        subst heq; rw [hr] at hd; injection hd with hd; subst hd; simp at hne
                      have hrEnv : updateSlot env dst (env lhs) rhs = env rhs := by
                        simp [updateSlot, beq_false_of_ne hneSlot]
                      obtain ⟨f2, st2, he2, hpc2, hreg2, _, hkeep2, hrel2⟩ :=
                        matchMaterialize_sound hwf hrel1 hr (by rfl) (hpc1 ▸ h2)
                      obtain ⟨hb3, hpc3⟩ := matchInst_spec h3
                      have hdrNeRcx : dr ≠ .rcx :=
                        Ne.symm (Gpr.scratch_ne_allocatable (by rfl) (wfAllocPlan_slot_props hwf hd).1)
                      have hdrVal : st2.regs dr = env lhs := by rw [hkeep2 dr hdrNeRcx, hreg1]
                      have he3 := execX86_step1 bytes st2 _ (.imulRR dr p2.1) trivial
                        hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hb3) rfl
                      have hrel3 := regMapRel_update_slot_reg hwf hrel2 hd
                        (st2.regs dr * st2.regs p2.1) st2.flags
                        (st2.pc + (encodeInst (.imulRR dr p2.1)).length) (st2.steps + 1)
                      obtain ⟨f4, st4, he4, hpc4, hrel4⟩ :=
                        matchStoreSlot_sound hwf hrel3 hd (by rw [hpc2, ← hpc3]; exact hval)
                      have hupEq : updateSlot (updateSlot (updateSlot env dst (env lhs)) dst
                          (st2.regs dr * st2.regs p2.1)) dst
                          (updateReg st2.regs dr (st2.regs dr * st2.regs p2.1) dr) =
                          updateSlot env dst (evalBinOp .mul (env lhs) (env rhs)) := by
                        funext s; unfold updateSlot; split
                        · rw [updateReg_eq, hdrVal, hreg2, hrEnv]; rfl
                        · rfl
                      exact ⟨f1 + f2 + 1 + f4, st4,
                        execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) he4,
                        hpc4, hupEq ▸ hrel4⟩
              · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hval
                cases h1 : matchLoadSlot bytes st.pc lhsLoc .rax with
                | none => rw [h1] at hval; dsimp only at hval; cases hval
                | some pc1 =>
                  rw [h1] at hval; dsimp only at hval
                  cases h2 : matchMaterialize bytes pc1 rhsLoc .rcx with
                  | none => rw [h2] at hval; dsimp only at hval; cases hval
                  | some p2 =>
                    rw [h2] at hval; dsimp only at hval
                    cases h3 : matchInst bytes p2.2 (.imulRR .rax p2.1) with
                    | none => rw [h3] at hval; dsimp only at hval; cases hval
                    | some pc3 =>
                      rw [h3] at hval; dsimp only at hval
                      obtain ⟨f1, st1, he1, hpc1, hreg1, hrel1⟩ :=
                        matchLoadSlot_sound_scratch hwf hrel hl (by rfl) h1
                      obtain ⟨f2, st2, he2, hpc2, hreg2, _, hkeep2, hrel2⟩ :=
                        matchMaterialize_sound hwf hrel1 hr (by rfl) (hpc1 ▸ h2)
                      obtain ⟨hb3, hpc3⟩ := matchInst_spec h3
                      have hraxVal : st2.regs .rax = env lhs := by rw [hkeep2 .rax (by decide), hreg1]
                      have he3 := execX86_step1 bytes st2 _ (.imulRR .rax p2.1) trivial
                        hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hb3) rfl
                      have hrel3 := regMapRel_update_scratch hwf hrel2 (by rfl : Gpr.rax.isScratch = true)
                        (st2.regs .rax * st2.regs p2.1) st2.flags
                        (st2.pc + (encodeInst (.imulRR .rax p2.1)).length) (st2.steps + 1)
                      obtain ⟨f4, st4, he4, hpc4, hrel4⟩ :=
                        matchStoreSlot_sound hwf hrel3 hd (by rw [hpc2, ← hpc3]; exact hval)
                      have hres : updateReg st2.regs .rax (st2.regs .rax * st2.regs p2.1) .rax =
                          evalBinOp .mul (env lhs) (env rhs) := by
                        rw [updateReg_eq, hraxVal, hreg2]; rfl
                      exact ⟨f1 + f2 + 1 + f4, st4,
                        execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) he4,
                        hpc4, hres ▸ hrel4⟩
            | spill disp8 =>
              cases h1 : matchLoadSlot bytes st.pc lhsLoc .rax with
              | none => rw [h1] at hval; dsimp only at hval; cases hval
              | some pc1 =>
                rw [h1] at hval; dsimp only at hval
                cases h2 : matchMaterialize bytes pc1 rhsLoc .rcx with
                | none => rw [h2] at hval; dsimp only at hval; cases hval
                | some p2 =>
                  rw [h2] at hval; dsimp only at hval
                  cases h3 : matchInst bytes p2.2 (.imulRR .rax p2.1) with
                  | none => rw [h3] at hval; dsimp only at hval; cases hval
                  | some pc3 =>
                    rw [h3] at hval; dsimp only at hval
                    obtain ⟨f1, st1, he1, hpc1, hreg1, hrel1⟩ :=
                      matchLoadSlot_sound_scratch hwf hrel hl (by rfl) h1
                    obtain ⟨f2, st2, he2, hpc2, hreg2, _, hkeep2, hrel2⟩ :=
                      matchMaterialize_sound hwf hrel1 hr (by rfl) (hpc1 ▸ h2)
                    obtain ⟨hb3, hpc3⟩ := matchInst_spec h3
                    have hraxVal : st2.regs .rax = env lhs := by rw [hkeep2 .rax (by decide), hreg1]
                    have he3 := execX86_step1 bytes st2 _ (.imulRR .rax p2.1) trivial
                      hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hb3) rfl
                    have hrel3 := regMapRel_update_scratch hwf hrel2 (by rfl : Gpr.rax.isScratch = true)
                      (st2.regs .rax * st2.regs p2.1) st2.flags
                      (st2.pc + (encodeInst (.imulRR .rax p2.1)).length) (st2.steps + 1)
                    obtain ⟨f4, st4, he4, hpc4, hrel4⟩ :=
                      matchStoreSlot_sound hwf hrel3 hd (by rw [hpc2, ← hpc3]; exact hval)
                    have hres : updateReg st2.regs .rax (st2.regs .rax * st2.regs p2.1) .rax =
                        evalBinOp .mul (env lhs) (env rhs) := by
                      rw [updateReg_eq, hraxVal, hreg2]; rfl
                    exact ⟨f1 + f2 + 1 + f4, st4,
                      execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) he4,
                      hpc4, hres ▸ hrel4⟩
          · simp only [beq_false_of_ne hmul, Bool.false_eq_true, ↓reduceIte] at hval
            cases hsop : binOpToShift? op with
            | some sop =>
              rw [hsop] at hval; dsimp only at hval
              have heqSh := binOpToShift?_eq hsop (env lhs) (env rhs)
              cases dstLoc with
              | reg dr =>
                cases h1 : matchLoadSlot bytes st.pc rhsLoc .rcx with
                | none => rw [h1] at hval; dsimp only at hval; cases hval
                | some pc1 =>
                  rw [h1] at hval; dsimp only at hval
                  cases h2 : matchLoadSlot bytes pc1 lhsLoc dr with
                  | none => rw [h2] at hval; dsimp only at hval; cases hval
                  | some pc2 =>
                    rw [h2] at hval; dsimp only at hval
                    cases h3 : matchInst bytes pc2 (.shiftCl sop dr) with
                    | none => rw [h3] at hval; dsimp only at hval; cases hval
                    | some pc3 =>
                      rw [h3] at hval; dsimp only at hval
                      obtain ⟨f1, st1, he1, hpc1, hrcx1, hrel1⟩ :=
                        matchLoadSlot_sound_scratch hwf hrel hr (by rfl) h1
                      -- Loading lhs into dr preserves rcx since dr ≠ rcx
                      have hdrNeRcx : dr ≠ .rcx :=
                        Ne.symm (Gpr.scratch_ne_allocatable (by rfl) (wfAllocPlan_slot_props hwf hd).1)
                      obtain ⟨f2, st2, he2, hpc2, hdr2, hrcx2, hrel2⟩ :
                          ∃ f2 st2, execX86 bytes f2 st1 = some st2 ∧ st2.pc = pc2 ∧
                            st2.regs dr = env lhs ∧ st2.regs .rcx = env rhs ∧
                            RegMapRel plan rsp0 rbp0 initRegs (updateSlot env dst (env lhs)) heapMem st2 := by
                        cases lhsLoc with
                        | reg lr =>
                          dsimp only [matchLoadSlot] at h2
                          by_cases heql : lr = dr
                          · subst heql
                            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h2
                            have hsd : lhs = dst :=
                              Classical.byContradiction fun hn => wfAllocPlan_nodup hwf hl hd hn rfl
                            subst hsd
                            have hup : updateSlot env lhs (env lhs) = env := by
                              funext x; unfold updateSlot; split <;> simp_all
                            exact ⟨0, st1, rfl, hpc1.trans h2, hrel1.1 lhs (.reg lr) hl, hrcx1, hup.symm ▸ hrel1⟩
                          · simp only [beq_false_of_ne heql, Bool.false_eq_true, ↓reduceIte] at h2
                            obtain ⟨hb2, hp2⟩ := matchInst_spec h2
                            have hv := hrel1.1 lhs (.reg lr) hl
                            refine ⟨1, _, execX86_step1 bytes st1 _ (.movRR dr lr) trivial
                              hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hb2) rfl,
                              by rw [hpc1, ← hp2], by simp [updateReg_eq, hv],
                              by dsimp only; rw [updateReg_ne st1.regs _ (Ne.symm hdrNeRcx), hrcx1], ?_⟩
                            simpa [hv] using regMapRel_update_slot_reg hwf hrel1 hd (st1.regs lr) st1.flags _ _
                        | spill d =>
                          dsimp only [matchLoadSlot] at h2
                          obtain ⟨hb2, hp2⟩ := matchInst_spec h2
                          obtain ⟨hd8, _, _, hdLt⟩ := wfAllocPlan_slot_props hwf hl
                          have hwfi : wfInst (.loadSpill dr (UInt8.ofNat d)) :=
                            wfInst_loadSpill_of_bounds (by omega) (by omega)
                          have hmod : (UInt8.ofNat d).toNat = d := u8_ofNat_toNat_of_lt (by omega)
                          have hv := hrel1.1 lhs (.spill d) hl
                          refine ⟨1, _, execX86_step1 bytes st1 _ (.loadSpill dr (UInt8.ofNat d)) hwfi
                            hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hb2) rfl,
                            by rw [hpc1, ← hp2], by simp [updateReg_eq, hmod, hv],
                            by dsimp only; rw [updateReg_ne st1.regs _ (Ne.symm hdrNeRcx), hrcx1], ?_⟩
                          simpa [hmod, hv] using regMapRel_update_slot_reg hwf hrel1 hd _ st1.flags _ _
                      obtain ⟨hb3, hpc3⟩ := matchInst_spec h3
                      have he3 := execX86_step1 bytes st2 _ (.shiftCl sop dr) trivial
                        hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hb3) rfl
                      have hrel3 := regMapRel_update_slot_reg hwf hrel2 hd
                        (evalShiftOp sop (st2.regs dr) (st2.regs .rcx).toNat) st2.flags
                        (st2.pc + (encodeInst (.shiftCl sop dr)).length) (st2.steps + 1)
                      obtain ⟨f4, st4, he4, hpc4, hrel4⟩ :=
                        matchStoreSlot_sound hwf hrel3 hd (by rw [hpc2, ← hpc3]; exact hval)
                      have hupEq : updateSlot (updateSlot (updateSlot env dst (env lhs)) dst
                          (evalShiftOp sop (st2.regs dr) (st2.regs .rcx).toNat)) dst
                          (updateReg st2.regs dr (evalShiftOp sop (st2.regs dr) (st2.regs .rcx).toNat) dr) =
                          updateSlot env dst (evalBinOp op (env lhs) (env rhs)) := by
                        funext s; unfold updateSlot; split
                        · rw [updateReg_eq, hdr2, hrcx2, heqSh]
                        · rfl
                      exact ⟨f1 + f2 + 1 + f4, st4,
                        execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) he4,
                        hpc4, hupEq ▸ hrel4⟩
              | spill disp8 =>
                cases h1 : matchLoadSlot bytes st.pc rhsLoc .rcx with
                | none => rw [h1] at hval; dsimp only at hval; cases hval
                | some pc1 =>
                  rw [h1] at hval; dsimp only at hval
                  cases h2 : matchLoadSlot bytes pc1 lhsLoc .rax with
                  | none => rw [h2] at hval; dsimp only at hval; cases hval
                  | some pc2 =>
                    rw [h2] at hval; dsimp only at hval
                    cases h3 : matchInst bytes pc2 (.shiftCl sop .rax) with
                    | none => rw [h3] at hval; dsimp only at hval; cases hval
                    | some pc3 =>
                      rw [h3] at hval; dsimp only at hval
                      obtain ⟨f1, st1, he1, hpc1, hrcx1, hrel1⟩ :=
                        matchLoadSlot_sound_scratch hwf hrel hr (by rfl) h1
                      obtain ⟨f2, st2, he2, hpc2, hrax2, hrcx2, hrel2⟩ :
                          ∃ f2 st2, execX86 bytes f2 st1 = some st2 ∧ st2.pc = pc2 ∧
                            st2.regs .rax = env lhs ∧ st2.regs .rcx = env rhs ∧
                            RegMapRel plan rsp0 rbp0 initRegs env heapMem st2 := by
                        cases lhsLoc with
                        | reg lr =>
                          have hne : lr ≠ .rax := Ne.symm (Gpr.scratch_ne_allocatable (by rfl) (wfAllocPlan_slot_props hwf hl).1)
                          dsimp only [matchLoadSlot] at h2
                          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at h2
                          obtain ⟨hb2, hp2⟩ := matchInst_spec h2
                          have hv := hrel1.1 lhs (.reg lr) hl
                          refine ⟨1, _, execX86_step1 bytes st1 _ (.movRR .rax lr) trivial
                            hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hb2) rfl,
                            by rw [hpc1, ← hp2], by simp [updateReg_eq, hv],
                            by dsimp only; rw [updateReg_ne st1.regs _ (by decide), hrcx1],
                            regMapRel_update_scratch hwf hrel1 (by rfl) _ st1.flags _ _⟩
                        | spill d =>
                          dsimp only [matchLoadSlot] at h2
                          obtain ⟨hb2, hp2⟩ := matchInst_spec h2
                          obtain ⟨hd8, _, _, hdLt⟩ := wfAllocPlan_slot_props hwf hl
                          have hwfi : wfInst (.loadSpill .rax (UInt8.ofNat d)) :=
                            wfInst_loadSpill_of_bounds (by omega) (by omega)
                          have hmod : (UInt8.ofNat d).toNat = d := u8_ofNat_toNat_of_lt (by omega)
                          have hv := hrel1.1 lhs (.spill d) hl
                          refine ⟨1, _, execX86_step1 bytes st1 _ (.loadSpill .rax (UInt8.ofNat d)) hwfi
                            hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hb2) rfl,
                            by rw [hpc1, ← hp2], by simp [updateReg_eq, hmod, hv],
                            by dsimp only; rw [updateReg_ne st1.regs _ (by decide), hrcx1],
                            regMapRel_update_scratch hwf hrel1 (by rfl) _ st1.flags _ _⟩
                      obtain ⟨hb3, hpc3⟩ := matchInst_spec h3
                      have he3 := execX86_step1 bytes st2 _ (.shiftCl sop .rax) trivial
                        hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hb3) rfl
                      have hrel3 := regMapRel_update_scratch hwf hrel2 (by rfl : Gpr.rax.isScratch = true)
                        (evalShiftOp sop (st2.regs .rax) (st2.regs .rcx).toNat) st2.flags
                        (st2.pc + (encodeInst (.shiftCl sop .rax)).length) (st2.steps + 1)
                      obtain ⟨f4, st4, he4, hpc4, hrel4⟩ :=
                        matchStoreSlot_sound hwf hrel3 hd (by rw [hpc2, ← hpc3]; exact hval)
                      have hres : updateReg st2.regs .rax (evalShiftOp sop (st2.regs .rax) (st2.regs .rcx).toNat) .rax =
                          evalBinOp op (env lhs) (env rhs) := by
                        rw [updateReg_eq, hrax2, hrcx2, heqSh]
                      exact ⟨f1 + f2 + 1 + f4, st4,
                        execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) he4,
                        hpc4, hres ▸ hrel4⟩
            | none =>
              rw [hsop] at hval; dsimp only at hval
              cases hcc : binOpToCond? op with
              | none => rw [hcc] at hval; dsimp only at hval; cases hval
              | some cc =>
                rw [hcc] at hval; dsimp only at hval
                have heqCc := binOpToCond?_eq hcc (env lhs) (env rhs)
                cases h1 : matchMaterialize bytes st.pc lhsLoc .rax with
                | none => rw [h1] at hval; dsimp only at hval; cases hval
                | some p1 =>
                  rw [h1] at hval; dsimp only at hval
                  cases h2 : matchMaterialize bytes p1.2 rhsLoc .rcx with
                  | none => rw [h2] at hval; dsimp only at hval; cases hval
                  | some p2 =>
                    rw [h2] at hval; dsimp only at hval
                    cases h3 : matchInst bytes p2.2 (.cmpRR p1.1 p2.1) with
                    | none => rw [h3] at hval; dsimp only at hval; cases hval
                    | some pc3 =>
                      rw [h3] at hval; dsimp only at hval
                      cases h4 : matchInst bytes pc3 (.setccAl cc) with
                      | none => rw [h4] at hval; dsimp only at hval; cases hval
                      | some pc4 =>
                        rw [h4] at hval; dsimp only at hval
                        let target := match dstLoc with | .reg dr => dr | .spill _ => .rax
                        cases h5 : matchInst bytes pc4 (.movzxAl target) with
                        | none => rw [h5] at hval; dsimp only at hval; cases hval
                        | some pc5 =>
                          rw [h5] at hval; dsimp only at hval
                          obtain ⟨f1, st1, he1, hpc1, hreg1, hp1Prop, _, hrel1⟩ :=
                            matchMaterialize_sound hwf hrel hl (by rfl : Gpr.rax.isScratch = true) h1
                          obtain ⟨f2, st2, he2, hpc2, hreg2, _, hkeep2, hrel2⟩ :=
                            matchMaterialize_sound hwf hrel1 hr (by rfl : Gpr.rcx.isScratch = true) (hpc1 ▸ h2)
                          have hp1NeRcx : p1.1 ≠ .rcx := by
                            rcases hp1Prop with ha | heq
                            · exact Ne.symm (Gpr.scratch_ne_allocatable (by rfl) ha)
                            · rw [heq]; decide
                          have hlVal : st2.regs p1.1 = env lhs := by rw [hkeep2 p1.1 hp1NeRcx, hreg1]
                          obtain ⟨hb3, hpc3⟩ := matchInst_spec h3
                          obtain ⟨hb4, hpc4⟩ := matchInst_spec h4
                          obtain ⟨hb5, hpc5⟩ := matchInst_spec h5
                          have he3 := execX86_step1 bytes st2 _ (.cmpRR p1.1 p2.1) trivial
                            hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hb3) rfl
                          let st3 : RegAllocState :=
                            { st2 with flags := flagsOfSub (st2.regs p1.1) (st2.regs p2.1),
                                       pc := st2.pc + (encodeInst (.cmpRR p1.1 p2.1)).length,
                                       steps := st2.steps + 1 }
                          have hrel3 := regMapRel_update_flags hrel2 (flagsOfSub (st2.regs p1.1) (st2.regs p2.1))
                            st3.pc st3.steps
                          have hpc3' : st3.pc = pc3 := by dsimp only [st3]; rw [hpc2, ← hpc3]
                          have he4 := execX86_step1 bytes st3 _ (.setccAl cc) trivial
                            hrel3.2.2.2.2.2.2.2 (hpc3' ▸ hb4) rfl
                          let vRes : BitVec 64 := if evalCond cc st3.flags then 1#64 else 0#64
                          let newRax := ((st3.regs .rax >>> 8) <<< 8) ||| vRes
                          let st4 : RegAllocState :=
                            { st3 with regs := updateReg st3.regs .rax newRax,
                                       pc := st3.pc + (encodeInst (.setccAl cc)).length,
                                       steps := st3.steps + 1 }
                          have hrel4 := regMapRel_update_scratch hwf hrel3 (by rfl : Gpr.rax.isScratch = true)
                            newRax st3.flags st4.pc st4.steps
                          have hpc4' : st4.pc = pc4 := by dsimp only [st4]; rw [hpc3', ← hpc4]
                          have he5 := execX86_step1 bytes st4 _ (.movzxAl target) trivial
                            hrel4.2.2.2.2.2.2.2 (hpc4' ▸ hb5) rfl
                          have hlo8 : BitVec.zeroExtend 64 ((st4.regs .rax).extractLsb' 0 8) =
                              evalBinOp op (env lhs) (env rhs) := by
                            have hv : vRes = evalBinOp op (env lhs) (env rhs) := by
                              change (if evalCond cc (flagsOfSub (st2.regs p1.1) (st2.regs p2.1)) then 1#64 else 0#64) = _
                              rw [hlVal, hreg2, heqCc]
                            rw [← hv]
                            exact setcc_movzx_lo8 (st3.regs .rax) (evalCond cc st3.flags)
                          have hpc5' : st4.pc + (encodeInst (.movzxAl target)).length = pc5 := by
                            rw [hpc4', ← hpc5]
                          cases dstLoc with
                          | reg dr =>
                            have hrel5 := regMapRel_update_slot_reg hwf hrel4 hd
                              (BitVec.zeroExtend 64 ((st4.regs .rax).extractLsb' 0 8)) st4.flags
                              (st4.pc + (encodeInst (.movzxAl dr)).length) (st4.steps + 1)
                            obtain ⟨f6, st6, he6, hpc6, hrel6⟩ :=
                              matchStoreSlot_sound hwf hrel5 hd (hpc5' ▸ hval)
                            have hupEq : updateSlot (updateSlot env dst (BitVec.zeroExtend 64 ((st4.regs .rax).extractLsb' 0 8)))
                                dst (updateReg st4.regs dr (BitVec.zeroExtend 64 ((st4.regs .rax).extractLsb' 0 8)) dr) =
                                updateSlot env dst (evalBinOp op (env lhs) (env rhs)) := by
                              funext s; unfold updateSlot; split
                              · rw [updateReg_eq, hlo8]
                              · rfl
                            exact ⟨f1 + f2 + 1 + 1 + 1 + f6, st6,
                              execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _
                                (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _
                                  (execX86_compose _ _ _ _ _ _ he1 he2) he3) he4) he5) he6,
                              hpc6, hupEq ▸ hrel6⟩
                          | spill disp8 =>
                            have hrel5 := regMapRel_update_scratch hwf hrel4 (by rfl : Gpr.rax.isScratch = true)
                              (BitVec.zeroExtend 64 ((st4.regs .rax).extractLsb' 0 8)) st4.flags
                              (st4.pc + (encodeInst (.movzxAl .rax)).length) (st4.steps + 1)
                            obtain ⟨f6, st6, he6, hpc6, hrel6⟩ :=
                              matchStoreSlot_sound hwf hrel5 hd (hpc5' ▸ hval)
                            have hres : updateReg st4.regs .rax (BitVec.zeroExtend 64 ((st4.regs .rax).extractLsb' 0 8)) .rax =
                                evalBinOp op (env lhs) (env rhs) := by
                              rw [updateReg_eq, hlo8]
                            exact ⟨f1 + f2 + 1 + 1 + 1 + f6, st6,
                              execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _
                                (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _
                                  (execX86_compose _ _ _ _ _ _ he1 he2) he3) he4) he5) he6,
                              hpc6, hres ▸ hrel6⟩

private theorem validateBinOpImm_sound {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8}
    {rsp0 rbp0 : BitVec 64} {initRegs : RegFile} {env : SlotEnv} {heapMem : Mem}
    {st : RegAllocState} (hrel : RegMapRel plan rsp0 rbp0 initRegs env heapMem st)
    {op : BinOp} {dst lhs pc' : Nat} {imm : BitVec 64}
    (hval : validateBinOpImm plan bytes st.pc op dst lhs imm = some pc') :
    ∃ f st', execX86 bytes f st = some st' ∧
      st'.pc = pc' ∧
      RegMapRel plan rsp0 rbp0 initRegs (updateSlot env dst (evalBinOp op (env lhs) imm)) heapMem st' := by
  dsimp only [validateBinOpImm] at hval
  cases hd : plan.slotLocs[dst]? with
  | none => rw [hd] at hval; dsimp only at hval; cases hval
  | some dstLoc =>
    cases hl : plan.slotLocs[lhs]? with
    | none => rw [hd, hl] at hval; dsimp only at hval; cases hval
    | some lhsLoc =>
      rw [hd, hl] at hval; dsimp only at hval
      let target := match dstLoc with | .reg dr => dr | .spill _ => .rax
      have hload : ∀ {pc1 : Nat}, matchLoadSlot bytes st.pc lhsLoc target = some pc1 →
          ∃ f1 st1 env1, execX86 bytes f1 st = some st1 ∧ st1.pc = pc1 ∧
            st1.regs target = env lhs ∧
            (∀ v, updateSlot env1 dst v = updateSlot env dst v) ∧
            RegMapRel plan rsp0 rbp0 initRegs env1 heapMem st1 := by
        intro pc1 hm
        cases dstLoc with
        | reg dr =>
          obtain ⟨f1, st1, he1, hp1, hr1, hrel1⟩ := matchLoadSlot_sound_dst hwf hrel hl hd hm
          refine ⟨f1, st1, updateSlot env dst (env lhs), he1, hp1, hr1, ?_, hrel1⟩
          intro v; funext s; unfold updateSlot; split <;> rfl
        | spill disp8 =>
          obtain ⟨f1, st1, he1, hp1, hr1, hrel1⟩ :=
            matchLoadSlot_sound_scratch hwf hrel hl (by rfl : Gpr.rax.isScratch = true) hm
          exact ⟨f1, st1, env, he1, hp1, hr1, fun _ => rfl, hrel1⟩
      have hupdTarget : ∀ {env1 : SlotEnv} {st1 : RegAllocState}
          (hrel1 : RegMapRel plan rsp0 rbp0 initRegs env1 heapMem st1)
          (v : BitVec 64) (nf : X86Flags) (np ns : Nat),
          ∃ env2,
            (∀ w, updateSlot env2 dst w = updateSlot env1 dst w) ∧
            RegMapRel plan rsp0 rbp0 initRegs env2 heapMem
              { st1 with regs := updateReg st1.regs target v, flags := nf, pc := np, steps := ns } := by
        intro env1 st1 hrel1 v nf np ns
        cases dstLoc with
        | reg dr =>
          refine ⟨updateSlot env1 dst v, ?_, regMapRel_update_slot_reg hwf hrel1 hd v nf np ns⟩
          intro w; funext s; unfold updateSlot; split <;> rfl
        | spill disp8 =>
          exact ⟨env1, fun _ => rfl, regMapRel_update_scratch hwf hrel1 (by rfl : Gpr.rax.isScratch = true) v nf np ns⟩
      have htargetNeRcx : target ≠ .rcx := by
        cases dstLoc with
        | reg dr => exact Ne.symm (Gpr.scratch_ne_allocatable (by rfl) (wfAllocPlan_slot_props hwf hd).1)
        | spill _ => dsimp only [target]; decide
      cases haop : binOpToAlu? op with
      | some aop =>
        rw [haop] at hval; dsimp only at hval
        have heqOp := binOpToAlu?_eq haop (env lhs) imm
        cases h1 : matchLoadSlot bytes st.pc lhsLoc target with
        | none => rw [h1] at hval; dsimp only at hval; cases hval
        | some pc1 =>
          rw [h1] at hval; dsimp only at hval
          obtain ⟨f1, st1, env1, he1, hpc1, hreg1, hup1, hrel1⟩ := hload h1
          have hstepAlu : ∀ {pc2 : Nat},
              (if BitVec.signExtend 64 (imm.extractLsb' 0 8) == imm then
                 matchInst bytes pc1 (.aluRI8 aop target (imm.extractLsb' 0 8))
               else if BitVec.signExtend 64 (imm.extractLsb' 0 32) == imm then
                 matchInst bytes pc1 (.aluRI32 aop target (imm.extractLsb' 0 32))
               else
                 match matchSetImm bytes pc1 .rcx imm with
                 | some pcImm => matchInst bytes pcImm (.aluRR aop target .rcx)
                 | none => none) = some pc2 →
              ∃ f2 st2 env2, execX86 bytes f2 st1 = some st2 ∧ st2.pc = pc2 ∧
                st2.regs target = evalBinOp op (env lhs) imm ∧
                (∀ w, updateSlot env2 dst w = updateSlot env dst w) ∧
                RegMapRel plan rsp0 rbp0 initRegs env2 heapMem st2 := by
            intro pc2 hm2
            split at hm2
            · next h8 =>
              have hse := beq_iff_eq.mp h8
              obtain ⟨hb, hp⟩ := matchInst_spec hm2
              have he2 := execX86_step1 bytes st1 _ (.aluRI8 aop target (imm.extractLsb' 0 8)) trivial
                hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hb) rfl
              obtain ⟨env2, hup2, hrel2⟩ := hupdTarget hrel1
                (evalAluOp aop (st1.regs target) (BitVec.signExtend 64 (imm.extractLsb' 0 8)))
                st1.flags (st1.pc + (encodeInst (.aluRI8 aop target (imm.extractLsb' 0 8))).length) (st1.steps + 1)
              exact ⟨1, _, env2, he2, by rw [hpc1, ← hp], by dsimp only; rw [updateReg_eq, hreg1, hse, heqOp],
                fun w => (hup2 w).trans (hup1 w), hrel2⟩
            · split at hm2
              · next h32 =>
                have hse := beq_iff_eq.mp h32
                obtain ⟨hb, hp⟩ := matchInst_spec hm2
                have he2 := execX86_step1 bytes st1 _ (.aluRI32 aop target (imm.extractLsb' 0 32)) trivial
                  hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hb) rfl
                obtain ⟨env2, hup2, hrel2⟩ := hupdTarget hrel1
                  (evalAluOp aop (st1.regs target) (BitVec.signExtend 64 (imm.extractLsb' 0 32)))
                  st1.flags (st1.pc + (encodeInst (.aluRI32 aop target (imm.extractLsb' 0 32))).length) (st1.steps + 1)
                exact ⟨1, _, env2, he2, by rw [hpc1, ← hp], by dsimp only; rw [updateReg_eq, hreg1, hse, heqOp],
                  fun w => (hup2 w).trans (hup1 w), hrel2⟩
              · cases hi : matchSetImm bytes pc1 .rcx imm with
                | none => rw [hi] at hm2; dsimp only at hm2; cases hm2
                | some pcImm =>
                  rw [hi] at hm2; dsimp only at hm2
                  obtain ⟨nf, stI, heI, hstI⟩ := matchSetImm_sound_raw hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hi)
                  have hrelI : RegMapRel plan rsp0 rbp0 initRegs env1 heapMem stI := by
                    rw [hstI]; exact regMapRel_update_scratch hwf hrel1 (by rfl : Gpr.rcx.isScratch = true) imm nf pcImm (st1.steps + 1)
                  obtain ⟨hb, hp⟩ := matchInst_spec hm2
                  have hpcI : stI.pc = pcImm := by rw [hstI]
                  have htI : stI.regs target = env lhs := by rw [hstI]; simp [updateReg_ne st1.regs imm htargetNeRcx, hreg1]
                  have hrcxI : stI.regs .rcx = imm := by rw [hstI]; simp [updateReg_eq]
                  have he2 := execX86_step1 bytes stI _ (.aluRR aop target .rcx) trivial
                    hrelI.2.2.2.2.2.2.2 (hpcI ▸ hb) rfl
                  obtain ⟨env2, hup2, hrel2⟩ := hupdTarget hrelI
                    (evalAluOp aop (stI.regs target) (stI.regs .rcx))
                    stI.flags (stI.pc + (encodeInst (.aluRR aop target .rcx)).length) (stI.steps + 1)
                  exact ⟨1 + 1, _, env2, execX86_compose _ _ _ _ _ _ heI he2,
                    by rw [hpcI, ← hp], by dsimp only; rw [updateReg_eq, htI, hrcxI, heqOp],
                    fun w => (hup2 w).trans (hup1 w), hrel2⟩
          generalize hpc2def : (if BitVec.signExtend 64 (imm.extractLsb' 0 8) == imm then
               matchInst bytes pc1 (.aluRI8 aop target (imm.extractLsb' 0 8))
             else if BitVec.signExtend 64 (imm.extractLsb' 0 32) == imm then
               matchInst bytes pc1 (.aluRI32 aop target (imm.extractLsb' 0 32))
             else
               match matchSetImm bytes pc1 .rcx imm with
               | some pcImm => matchInst bytes pcImm (.aluRR aop target .rcx)
               | none => none) = pc2? at hval
          cases pc2? with
          | none => dsimp only at hval; cases hval
          | some pc2 =>
            dsimp only at hval
            obtain ⟨f2, st2, env2, he2, hpc2, hreg2, hup2, hrel2⟩ := hstepAlu hpc2def
            obtain ⟨f3, st3, he3, hpc3, hrel3⟩ := matchStoreSlot_sound hwf hrel2 hd (hpc2 ▸ hval)
            rw [hreg2, hup2] at hrel3
            exact ⟨f1 + f2 + f3, st3,
              execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3, hpc3, hrel3⟩
      | none =>
        rw [haop] at hval; dsimp only at hval
        cases hsop : binOpToShift? op with
        | some sop =>
          rw [hsop] at hval; dsimp only at hval
          have heqSh := binOpToShift?_eq hsop (env lhs) imm
          cases h1 : matchLoadSlot bytes st.pc lhsLoc target with
          | none => rw [h1] at hval; dsimp only at hval; cases hval
          | some pc1 =>
            rw [h1] at hval; dsimp only at hval
            let sh := UInt8.ofNat (imm.toNat % 64)
            cases h2 : matchInst bytes pc1 (.shiftImm8 sop target sh) with
            | none => rw [h2] at hval; dsimp only at hval; cases hval
            | some pc2 =>
              rw [h2] at hval; dsimp only at hval
              obtain ⟨f1, st1, env1, he1, hpc1, hreg1, hup1, hrel1⟩ := hload h1
              obtain ⟨hb2, hp2⟩ := matchInst_spec h2
              have he2 := execX86_step1 bytes st1 _ (.shiftImm8 sop target sh) trivial
                hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hb2) rfl
              obtain ⟨env2, hup2, hrel2⟩ := hupdTarget hrel1
                (evalShiftOp sop (st1.regs target) sh.toNat)
                st1.flags (st1.pc + (encodeInst (.shiftImm8 sop target sh)).length) (st1.steps + 1)
              have hshEq : sh.toNat % 64 = imm.toNat % 64 := by
                have hlt : imm.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
                simp [sh, Nat.mod_eq_of_lt (show imm.toNat % 64 < 256 by omega),
                  Nat.mod_eq_of_lt hlt]
              have hval2 : evalShiftOp sop (st1.regs target) sh.toNat = evalBinOp op (env lhs) imm := by
                rw [hreg1, ← heqSh]; cases sop <;> simp [evalShiftOp, hshEq]
              obtain ⟨f3, st3, he3, hpc3, hrel3⟩ :=
                matchStoreSlot_sound hwf hrel2 hd (by rw [hpc1, ← hp2]; exact hval)
              dsimp only at hrel3
              rw [updateReg_eq, hval2, hup2, hup1] at hrel3
              exact ⟨f1 + 1 + f3, st3,
                execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3, hpc3, hrel3⟩
        | none =>
          rw [hsop] at hval; dsimp only at hval
          cases hcc : binOpToCond? op with
          | some cc =>
            rw [hcc] at hval; dsimp only at hval
            have heqCc := binOpToCond?_eq hcc (env lhs) imm
            cases h1 : matchMaterialize bytes st.pc lhsLoc .rax with
            | none => rw [h1] at hval; dsimp only at hval; cases hval
            | some p1 =>
              rw [h1] at hval; dsimp only at hval
              obtain ⟨f1, st1, he1, hpc1, hreg1, hp1Prop, _, hrel1⟩ :=
                matchMaterialize_sound hwf hrel hl (by rfl : Gpr.rax.isScratch = true) h1
              have hp1NeRcx : p1.1 ≠ .rcx := by
                rcases hp1Prop with ha | heq
                · exact Ne.symm (Gpr.scratch_ne_allocatable (by rfl) ha)
                · rw [heq]; decide
              have hstepCmp : ∀ {pc2 : Nat},
                  (if BitVec.signExtend 64 (imm.extractLsb' 0 8) == imm then
                     matchInst bytes p1.2 (.cmpRI8 p1.1 (imm.extractLsb' 0 8))
                   else if BitVec.signExtend 64 (imm.extractLsb' 0 32) == imm then
                     matchInst bytes p1.2 (.cmpRI32 p1.1 (imm.extractLsb' 0 32))
                   else
                     match matchSetImm bytes p1.2 .rcx imm with
                     | some pcImm => matchInst bytes pcImm (.cmpRR p1.1 .rcx)
                     | none => none) = some pc2 →
                  ∃ f2 st2, execX86 bytes f2 st1 = some st2 ∧ st2.pc = pc2 ∧
                    st2.flags = flagsOfSub (env lhs) imm ∧
                    RegMapRel plan rsp0 rbp0 initRegs env heapMem st2 := by
                intro pc2 hm2
                split at hm2
                · next h8 =>
                  have hse := beq_iff_eq.mp h8
                  obtain ⟨hb, hp⟩ := matchInst_spec hm2
                  have he2 := execX86_step1 bytes st1 _ (.cmpRI8 p1.1 (imm.extractLsb' 0 8)) trivial
                    hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hb) rfl
                  exact ⟨1, _, he2, by rw [hpc1, ← hp], by rw [hreg1, hse],
                    regMapRel_update_flags hrel1 _ _ _⟩
                · split at hm2
                  · next h32 =>
                    have hse := beq_iff_eq.mp h32
                    obtain ⟨hb, hp⟩ := matchInst_spec hm2
                    have he2 := execX86_step1 bytes st1 _ (.cmpRI32 p1.1 (imm.extractLsb' 0 32)) trivial
                      hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hb) rfl
                    exact ⟨1, _, he2, by rw [hpc1, ← hp], by rw [hreg1, hse],
                      regMapRel_update_flags hrel1 _ _ _⟩
                  · cases hi : matchSetImm bytes p1.2 .rcx imm with
                    | none => rw [hi] at hm2; dsimp only at hm2; cases hm2
                    | some pcImm =>
                      rw [hi] at hm2; dsimp only at hm2
                      obtain ⟨nf, stI, heI, hstI⟩ := matchSetImm_sound_raw hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hi)
                      have hrelI : RegMapRel plan rsp0 rbp0 initRegs env heapMem stI := by
                        rw [hstI]; exact regMapRel_update_scratch hwf hrel1 (by rfl : Gpr.rcx.isScratch = true) imm nf pcImm (st1.steps + 1)
                      obtain ⟨hb, hp⟩ := matchInst_spec hm2
                      have hpcI : stI.pc = pcImm := by rw [hstI]
                      have hlI : stI.regs p1.1 = env lhs := by rw [hstI]; simp [updateReg_ne st1.regs imm hp1NeRcx, hreg1]
                      have hrI : stI.regs .rcx = imm := by rw [hstI]; simp [updateReg_eq]
                      have he2 := execX86_step1 bytes stI _ (.cmpRR p1.1 .rcx) trivial
                        hrelI.2.2.2.2.2.2.2 (hpcI ▸ hb) rfl
                      exact ⟨1 + 1, _, execX86_compose _ _ _ _ _ _ heI he2,
                        by rw [hpcI, ← hp], by rw [hlI, hrI], regMapRel_update_flags hrelI _ _ _⟩
              generalize hpc2def : (if BitVec.signExtend 64 (imm.extractLsb' 0 8) == imm then
                   matchInst bytes p1.2 (.cmpRI8 p1.1 (imm.extractLsb' 0 8))
                 else if BitVec.signExtend 64 (imm.extractLsb' 0 32) == imm then
                   matchInst bytes p1.2 (.cmpRI32 p1.1 (imm.extractLsb' 0 32))
                 else
                   match matchSetImm bytes p1.2 .rcx imm with
                   | some pcImm => matchInst bytes pcImm (.cmpRR p1.1 .rcx)
                   | none => none) = pcCmp? at hval
              cases pcCmp? with
              | none => dsimp only at hval; cases hval
              | some pc2 =>
                dsimp only at hval
                cases h3 : matchInst bytes pc2 (.setccAl cc) with
                | none => rw [h3] at hval; dsimp only at hval; cases hval
                | some pc3 =>
                  rw [h3] at hval; dsimp only at hval
                  cases h4 : matchInst bytes pc3 (.movzxAl target) with
                  | none => rw [h4] at hval; dsimp only at hval; cases hval
                  | some pc4 =>
                    rw [h4] at hval; dsimp only at hval
                    obtain ⟨f2, st2, he2, hpc2, hfl2, hrel2⟩ := hstepCmp hpc2def
                    obtain ⟨hb3, hp3⟩ := matchInst_spec h3
                    obtain ⟨hb4, hp4⟩ := matchInst_spec h4
                    have he3 := execX86_step1 bytes st2 _ (.setccAl cc) trivial
                      hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hb3) rfl
                    let vRes : BitVec 64 := if evalCond cc st2.flags then 1#64 else 0#64
                    let newRax := ((st2.regs .rax >>> 8) <<< 8) ||| vRes
                    let st3 : RegAllocState :=
                      { st2 with regs := updateReg st2.regs .rax newRax,
                                 pc := st2.pc + (encodeInst (.setccAl cc)).length,
                                 steps := st2.steps + 1 }
                    have hrel3 := regMapRel_update_scratch hwf hrel2 (by rfl : Gpr.rax.isScratch = true)
                      newRax st2.flags st3.pc st3.steps
                    have hpc3' : st3.pc = pc3 := by dsimp only [st3]; rw [hpc2, ← hp3]
                    have he4 := execX86_step1 bytes st3 _ (.movzxAl target) trivial
                      hrel3.2.2.2.2.2.2.2 (hpc3' ▸ hb4) rfl
                    obtain ⟨env4, hup4, hrel4⟩ := hupdTarget hrel3
                      (BitVec.zeroExtend 64 ((st3.regs .rax).extractLsb' 0 8))
                      st3.flags (st3.pc + (encodeInst (.movzxAl target)).length) (st3.steps + 1)
                    have hlo8 : BitVec.zeroExtend 64 ((st3.regs .rax).extractLsb' 0 8) =
                        evalBinOp op (env lhs) imm := by
                      have hv : vRes = evalBinOp op (env lhs) imm := by
                        change (if evalCond cc st2.flags then 1#64 else 0#64) = _
                        rw [hfl2, heqCc]
                      rw [← hv]
                      exact setcc_movzx_lo8 (st2.regs .rax) (evalCond cc st2.flags)
                    have hpc4' : st3.pc + (encodeInst (.movzxAl target)).length = pc4 := by rw [hpc3', ← hp4]
                    obtain ⟨f5, st5, he5, hpc5, hrel5⟩ := matchStoreSlot_sound hwf hrel4 hd (hpc4' ▸ hval)
                    dsimp only at hrel5
                    rw [updateReg_eq, hlo8, hup4] at hrel5
                    exact ⟨f1 + f2 + 1 + 1 + f5, st5,
                      execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _
                        (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) he4) he5,
                      hpc5, hrel5⟩
          | none =>
            -- Must be `op = .mul`
            have hmul : op = .mul := by
              cases op <;> simp_all [binOpToAlu?, binOpToShift?, binOpToCond?]
            subst hmul
            rw [hcc] at hval; dsimp only at hval
            cases h1 : matchLoadSlot bytes st.pc lhsLoc target with
            | none => rw [h1] at hval; dsimp only at hval; cases hval
            | some pc1 =>
              rw [h1] at hval; dsimp only at hval
              cases h2 : matchSetImm bytes pc1 .rcx imm with
              | none => rw [h2] at hval; dsimp only at hval; cases hval
              | some pc2 =>
                rw [h2] at hval; dsimp only at hval
                cases h3 : matchInst bytes pc2 (.imulRR target .rcx) with
                | none => rw [h3] at hval; dsimp only at hval; cases hval
                | some pc3 =>
                  rw [h3] at hval; dsimp only at hval
                  obtain ⟨f1, st1, env1, he1, hpc1, hreg1, hup1, hrel1⟩ := hload h1
                  obtain ⟨nf, st2, he2, hst2⟩ := matchSetImm_sound_raw hrel1.2.2.2.2.2.2.2 (hpc1 ▸ h2)
                  have hrel2 : RegMapRel plan rsp0 rbp0 initRegs env1 heapMem st2 := by
                    rw [hst2]; exact regMapRel_update_scratch hwf hrel1 (by rfl : Gpr.rcx.isScratch = true) imm nf pc2 (st1.steps + 1)
                  obtain ⟨hb3, hp3⟩ := matchInst_spec h3
                  have hpc2 : st2.pc = pc2 := by rw [hst2]
                  have ht2 : st2.regs target = env lhs := by rw [hst2]; simp [updateReg_ne st1.regs imm htargetNeRcx, hreg1]
                  have hr2 : st2.regs .rcx = imm := by rw [hst2]; simp [updateReg_eq]
                  have he3 := execX86_step1 bytes st2 _ (.imulRR target .rcx) trivial
                    hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hb3) rfl
                  obtain ⟨env3, hup3, hrel3⟩ := hupdTarget hrel2 (st2.regs target * st2.regs .rcx)
                    st2.flags (st2.pc + (encodeInst (.imulRR target .rcx)).length) (st2.steps + 1)
                  obtain ⟨f4, st4, he4, hpc4, hrel4⟩ :=
                    matchStoreSlot_sound hwf hrel3 hd (by rw [hpc2, ← hp3]; exact hval)
                  have hval3 : st2.regs target * st2.regs .rcx = evalBinOp .mul (env lhs) imm := by
                    rw [ht2, hr2]; rfl
                  dsimp only at hrel4
                  rw [updateReg_eq, hval3, hup3, hup1] at hrel4
                  exact ⟨f1 + 1 + 1 + f4, st4,
                    execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) he4,
                    hpc4, hrel4⟩

/-- Master inductive statement soundness theorem: ANY `RegAllocStmt` passing `validateStmt`
    simulates `evalRegAllocStmt` while preserving `RegMapRel`. -/
private theorem validateStmt_sound {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8}
    {rsp0 rbp0 : BitVec 64} {initRegs : RegFile} :
    ∀ (stmt : RegAllocStmt) (env : SlotEnv) (heapMem : Mem) (st : RegAllocState) (pcEnd : Nat),
      RegMapRel plan rsp0 rbp0 initRegs env heapMem st →
      stmtHeapDisjoint rsp0 (planTotalStack plan) stmt env heapMem →
      validateStmt plan bytes stmt st.pc = some pcEnd →
      ∃ f st', execX86 bytes f st = some st' ∧
        st'.pc = pcEnd ∧
        RegMapRel plan rsp0 rbp0 initRegs (evalRegAllocStmt stmt env heapMem).1
          (evalRegAllocStmt stmt env heapMem).2 st' := by
  intro stmt
  induction stmt with
  | nop =>
    intro env heapMem st pcEnd hrel _ hval
    dsimp only [validateStmt] at hval; injection hval with hpc
    exact ⟨0, st, rfl, hpc, hrel⟩
  | setConst dst imm =>
    intro env heapMem st pcEnd hrel _ hval
    dsimp only [validateStmt] at hval
    cases hd : plan.slotLocs[dst]? with
    | none => rw [hd] at hval; cases hval
    | some loc =>
      rw [hd] at hval
      cases loc with
      | reg dr =>
        obtain ⟨nf, st1, he1, hst1⟩ := matchSetImm_sound_raw hrel.2.2.2.2.2.2.2 hval
        refine ⟨1, st1, he1, by rw [hst1], ?_⟩
        rw [hst1]; exact regMapRel_update_slot_reg hwf hrel hd imm nf pcEnd (st.steps + 1)
      | spill disp8 =>
        cases h1 : matchSetImm bytes st.pc .rax imm with
        | none => rw [h1] at hval; dsimp only at hval; cases hval
        | some pc1 =>
          rw [h1] at hval; dsimp only at hval
          obtain ⟨nf, st1, he1, hst1⟩ := matchSetImm_sound_raw hrel.2.2.2.2.2.2.2 h1
          have hrel1 : RegMapRel plan rsp0 rbp0 initRegs env heapMem st1 := by
            rw [hst1]; exact regMapRel_update_scratch hwf hrel (by rfl : Gpr.rax.isScratch = true) imm nf pc1 (st.steps + 1)
          obtain ⟨hb2, hp2⟩ := matchInst_spec hval
          obtain ⟨hd8, _, _, hdLt⟩ := wfAllocPlan_slot_props hwf hd
          have hwfi : wfInst (.storeSpill (UInt8.ofNat disp8) .rax) :=
            wfInst_storeSpill_of_bounds (by omega) (by omega)
          have hmod : (UInt8.ofNat disp8).toNat = disp8 := u8_ofNat_toNat_of_lt (by omega)
          have hpc1 : st1.pc = pc1 := by rw [hst1]
          have hrax1 : st1.regs .rax = imm := by rw [hst1]; simp [updateReg_eq]
          have he2 := execX86_step1 bytes st1 _ (.storeSpill (UInt8.ofNat disp8) .rax) hwfi
            hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hb2) rfl
          refine ⟨1 + 1, _, execX86_compose _ _ _ _ _ _ he1 he2, by rw [hpc1, ← hp2], ?_⟩
          simpa [evalRegAllocStmt, hmod, hrax1] using regMapRel_update_slot_spill hwf hrel1 hd (st1.regs .rax)
            (st1.pc + (encodeInst (.storeSpill (UInt8.ofNat disp8) .rax)).length) (st1.steps + 1)
  | copy dst src =>
    intro env heapMem st pcEnd hrel _ hval
    dsimp only [validateStmt] at hval
    by_cases heq : dst = src
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at hval
      split at hval
      · injection hval with hpc
        have hup : updateSlot env dst (env dst) = env := by
          funext s; unfold updateSlot; split <;> simp_all
        exact ⟨0, st, rfl, hpc, by simpa [evalRegAllocStmt, hup] using hrel⟩
      · cases hval
    · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte] at hval
      cases hd : plan.slotLocs[dst]? with
      | none => rw [hd] at hval; cases hval
      | some dstLoc =>
        cases hs : plan.slotLocs[src]? with
        | none => rw [hd, hs] at hval; cases dstLoc <;> cases hval
        | some srcLoc =>
          rw [hd, hs] at hval
          cases dstLoc with
          | reg dr =>
            obtain ⟨f, st', he, hpc, _, hrel'⟩ := matchLoadSlot_sound_dst hwf hrel hs hd hval
            exact ⟨f, st', he, hpc, hrel'⟩
          | spill dispD =>
            obtain ⟨hdD8, _, _, hdDLt⟩ := wfAllocPlan_slot_props hwf hd
            have hwfiD : ∀ sr, wfInst (.storeSpill (UInt8.ofNat dispD) sr) := fun sr =>
              wfInst_storeSpill_of_bounds (by omega) (by omega)
            have hmodD : (UInt8.ofNat dispD).toNat = dispD := u8_ofNat_toNat_of_lt (by omega)
            cases srcLoc with
            | reg sr =>
              obtain ⟨hb, hp⟩ := matchInst_spec hval
              have hvalS := hrel.1 src (.reg sr) hs
              have he := execX86_step1 bytes st _ (.storeSpill (UInt8.ofNat dispD) sr) (hwfiD sr)
                hrel.2.2.2.2.2.2.2 hb rfl
              refine ⟨1, _, he, hp.symm, ?_⟩
              simpa [evalRegAllocStmt, hmodD, hvalS] using regMapRel_update_slot_spill hwf hrel hd (st.regs sr)
                (st.pc + (encodeInst (.storeSpill (UInt8.ofNat dispD) sr)).length) (st.steps + 1)
            | spill dispS =>
              dsimp only at hval
              cases h1 : matchInst bytes st.pc (.loadSpill .rax (UInt8.ofNat dispS)) with
              | none => rw [h1] at hval; dsimp only at hval; cases hval
              | some pc1 =>
                rw [h1] at hval; dsimp only at hval
                obtain ⟨hdS8, _, _, hdSLt⟩ := wfAllocPlan_slot_props hwf hs
                have hwfiS : wfInst (.loadSpill .rax (UInt8.ofNat dispS)) :=
                  wfInst_loadSpill_of_bounds (by omega) (by omega)
                have hmodS : (UInt8.ofNat dispS).toNat = dispS := u8_ofNat_toNat_of_lt (by omega)
                obtain ⟨hb1, hp1⟩ := matchInst_spec h1
                obtain ⟨hb2, hp2⟩ := matchInst_spec hval
                have hvalS := hrel.1 src (.spill dispS) hs
                have he1 := execX86_step1 bytes st _ (.loadSpill .rax (UInt8.ofNat dispS)) hwfiS
                  hrel.2.2.2.2.2.2.2 hb1 rfl
                let st1 : RegAllocState :=
                  { st with regs := updateReg st.regs .rax (readMem64Le st.mem (st.regs .rbp - BitVec.ofNat 64 (UInt8.ofNat dispS).toNat)),
                            pc := st.pc + (encodeInst (.loadSpill .rax (UInt8.ofNat dispS))).length,
                            steps := st.steps + 1 }
                have hrel1 := regMapRel_update_scratch hwf hrel (by rfl : Gpr.rax.isScratch = true)
                  (readMem64Le st.mem (st.regs .rbp - BitVec.ofNat 64 (UInt8.ofNat dispS).toNat)) st.flags st1.pc st1.steps
                have hpc1 : st1.pc = pc1 := hp1.symm
                have he2 := execX86_step1 bytes st1 _ (.storeSpill (UInt8.ofNat dispD) .rax) (hwfiD .rax)
                  hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hb2) rfl
                refine ⟨1 + 1, _, execX86_compose _ _ _ _ _ _ he1 he2, by rw [hpc1, ← hp2], ?_⟩
                simpa [evalRegAllocStmt, hmodD, hmodS, hvalS, st1, updateReg_eq] using regMapRel_update_slot_spill hwf hrel1 hd (st1.regs .rax)
                  (st1.pc + (encodeInst (.storeSpill (UInt8.ofNat dispD) .rax)).length) (st1.steps + 1)
  | binOp op dst lhs rhs =>
    intro env heapMem st pcEnd hrel _ hval
    exact validateBinOp_sound hwf hrel hval
  | binOpImm op dst lhs imm =>
    intro env heapMem st pcEnd hrel _ hval
    exact validateBinOpImm_sound hwf hrel hval
  | load64 dst base idx =>
    intro env heapMem st pcEnd hrel hdisj hval
    dsimp only [validateStmt] at hval
    cases hd : plan.slotLocs[dst]? with
    | none => rw [hd] at hval; dsimp only at hval; cases hval
    | some dstLoc =>
      cases hb : plan.slotLocs[base]? with
      | none => rw [hd, hb] at hval; dsimp only at hval; cases hval
      | some baseLoc =>
        cases hi : plan.slotLocs[idx]? with
        | none => rw [hd, hb, hi] at hval; dsimp only at hval; cases hval
        | some idxLoc =>
          rw [hd, hb, hi] at hval; dsimp only at hval
          let target := match dstLoc with | .reg dr => dr | .spill _ => .rax
          cases h1 : matchMaterialize bytes st.pc baseLoc .rax with
          | none => rw [h1] at hval; dsimp only at hval; cases hval
          | some p1 =>
            rw [h1] at hval; dsimp only at hval
            cases h2 : matchMaterialize bytes p1.2 idxLoc .rcx with
            | none => rw [h2] at hval; dsimp only at hval; cases hval
            | some p2 =>
              rw [h2] at hval; dsimp only at hval
              cases h3 : matchInst bytes p2.2 (.loadMemIdx target p1.1 p2.1) with
              | none => rw [h3] at hval; dsimp only at hval; cases hval
              | some pc3 =>
                rw [h3] at hval; dsimp only at hval
                obtain ⟨f1, st1, he1, hpc1, hreg1, hp1Prop, _, hrel1⟩ :=
                  matchMaterialize_sound hwf hrel hb (by rfl : Gpr.rax.isScratch = true) h1
                obtain ⟨f2, st2, he2, hpc2, hreg2, hp2Prop, hkeep2, hrel2⟩ :=
                  matchMaterialize_sound hwf hrel1 hi (by rfl : Gpr.rcx.isScratch = true) (hpc1 ▸ h2)
                have hp1NeRcx : p1.1 ≠ .rcx := by
                  rcases hp1Prop with ha | heq
                  · exact Ne.symm (Gpr.scratch_ne_allocatable (by rfl) ha)
                  · rw [heq]; decide
                have hp2NeRsp : p2.1 ≠ .rsp := by
                  rcases hp2Prop with ha | heq
                  · exact Gpr.allocatable_ne_rsp ha
                  · rw [heq]; decide
                have hbaseVal : st2.regs p1.1 = env base := by rw [hkeep2 p1.1 hp1NeRcx, hreg1]
                obtain ⟨hb3, hp3⟩ := matchInst_spec h3
                have he3 := execX86_step1 bytes st2 _ (.loadMemIdx target p1.1 p2.1) hp2NeRsp
                  hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hb3) rfl
                have hreadEq : readMem64Le st2.mem (st2.regs p1.1 + st2.regs p2.1) =
                    readMem64Le heapMem (env base + env idx) := by
                  rw [hbaseVal, hreg2]
                  exact readMem64Le_congr (fun k hk => hrel2.2.1 _ (hdisj k hk))
                cases dstLoc with
                | reg dr =>
                  have hrel3 := regMapRel_update_slot_reg hwf hrel2 hd
                    (readMem64Le st2.mem (st2.regs p1.1 + st2.regs p2.1)) st2.flags
                    (st2.pc + (encodeInst (.loadMemIdx dr p1.1 p2.1)).length) (st2.steps + 1)
                  obtain ⟨f4, st4, he4, hpc4, hrel4⟩ :=
                    matchStoreSlot_sound hwf hrel3 hd (by rw [hpc2, ← hp3]; exact hval)
                  have hupEq : updateSlot (updateSlot env dst (readMem64Le st2.mem (st2.regs p1.1 + st2.regs p2.1))) dst
                      (updateReg st2.regs dr (readMem64Le st2.mem (st2.regs p1.1 + st2.regs p2.1)) dr) =
                      updateSlot env dst (readMem64Le heapMem (env base + env idx)) := by
                    funext s; unfold updateSlot; split
                    · rw [updateReg_eq, hreadEq]
                    · rfl
                  exact ⟨f1 + f2 + 1 + f4, st4,
                    execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) he4,
                    hpc4, by dsimp only [evalRegAllocStmt]; rw [← hupEq]; exact hrel4⟩
                | spill disp8 =>
                  have hrel3 := regMapRel_update_scratch hwf hrel2 (by rfl : Gpr.rax.isScratch = true)
                    (readMem64Le st2.mem (st2.regs p1.1 + st2.regs p2.1)) st2.flags
                    (st2.pc + (encodeInst (.loadMemIdx .rax p1.1 p2.1)).length) (st2.steps + 1)
                  obtain ⟨f4, st4, he4, hpc4, hrel4⟩ :=
                    matchStoreSlot_sound hwf hrel3 hd (by rw [hpc2, ← hp3]; exact hval)
                  have hres : updateReg st2.regs .rax (readMem64Le st2.mem (st2.regs p1.1 + st2.regs p2.1)) .rax =
                      readMem64Le heapMem (env base + env idx) := by
                    rw [updateReg_eq, hreadEq]
                  exact ⟨f1 + f2 + 1 + f4, st4,
                    execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) he4,
                    hpc4, by dsimp only [evalRegAllocStmt]; rw [← hres]; exact hrel4⟩
  | store64 base idx val =>
    intro env heapMem st pcEnd hrel hdisj hval
    dsimp only [validateStmt] at hval
    cases hb : plan.slotLocs[base]? with
    | none => rw [hb] at hval; dsimp only at hval; cases hval
    | some baseLoc =>
      cases hi : plan.slotLocs[idx]? with
      | none => rw [hb, hi] at hval; dsimp only at hval; cases hval
      | some idxLoc =>
        cases hv : plan.slotLocs[val]? with
        | none => rw [hb, hi, hv] at hval; dsimp only at hval; cases hval
        | some valLoc =>
          rw [hb, hi, hv] at hval; dsimp only at hval
          cases h1 : matchMaterialize bytes st.pc baseLoc .rax with
          | none => rw [h1] at hval; dsimp only at hval; cases hval
          | some p1 =>
            rw [h1] at hval; dsimp only at hval
            cases h2 : matchMaterialize bytes p1.2 idxLoc .rcx with
            | none => rw [h2] at hval; dsimp only at hval; cases hval
            | some p2 =>
              rw [h2] at hval; dsimp only at hval
              cases h3 : matchMaterialize bytes p2.2 valLoc .rdx with
              | none => rw [h3] at hval; dsimp only at hval; cases hval
              | some p3 =>
                rw [h3] at hval; dsimp only at hval
                obtain ⟨f1, st1, he1, hpc1, hreg1, hp1Prop, _, hrel1⟩ :=
                  matchMaterialize_sound hwf hrel hb (by rfl : Gpr.rax.isScratch = true) h1
                obtain ⟨f2, st2, he2, hpc2, hreg2, hp2Prop, hkeep2, hrel2⟩ :=
                  matchMaterialize_sound hwf hrel1 hi (by rfl : Gpr.rcx.isScratch = true) (hpc1 ▸ h2)
                obtain ⟨f3, st3, he3, hpc3, hreg3, _, hkeep3, hrel3⟩ :=
                  matchMaterialize_sound hwf hrel2 hv (by rfl : Gpr.rdx.isScratch = true) (hpc2 ▸ h3)
                have hp1NeRcx : p1.1 ≠ .rcx := by
                  rcases hp1Prop with ha | heq
                  · exact Ne.symm (Gpr.scratch_ne_allocatable (by rfl) ha)
                  · rw [heq]; decide
                have hp1NeRdx : p1.1 ≠ .rdx := by
                  rcases hp1Prop with ha | heq
                  · exact Ne.symm (Gpr.scratch_ne_allocatable (by rfl) ha)
                  · rw [heq]; decide
                have hp2NeRdx : p2.1 ≠ .rdx := by
                  rcases hp2Prop with ha | heq
                  · exact Ne.symm (Gpr.scratch_ne_allocatable (by rfl) ha)
                  · rw [heq]; decide
                have hp2NeRsp : p2.1 ≠ .rsp := by
                  rcases hp2Prop with ha | heq
                  · exact Gpr.allocatable_ne_rsp ha
                  · rw [heq]; decide
                have hbaseVal : st3.regs p1.1 = env base := by
                  rw [hkeep3 p1.1 hp1NeRdx, hkeep2 p1.1 hp1NeRcx, hreg1]
                have hidxVal : st3.regs p2.1 = env idx := by
                  rw [hkeep3 p2.1 hp2NeRdx, hreg2]
                obtain ⟨hb4, hp4⟩ := matchInst_spec hval
                have he4 := execX86_step1 bytes st3 _ (.storeMemIdx p1.1 p2.1 p3.1) hp2NeRsp
                  hrel3.2.2.2.2.2.2.2 (hpc3 ▸ hb4) rfl
                refine ⟨f1 + f2 + f3 + 1, _,
                  execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) he4,
                  by rw [hpc3, ← hp4], ?_⟩
                -- Show `writeMem64Le` at disjoint heap address preserves all stack slots & updates heap!
                obtain ⟨hslots, hheap, hrsp, hrbp, hunalloc, hsaved, hsrbp, hnh⟩ := hrel3
                have haddr : st3.regs p1.1 + st3.regs p2.1 = env base + env idx := by rw [hbaseVal, hidxVal]
                have htotLe := wfAllocPlan_totalStack_le hwf
                have hdisjStackWindow : ∀ (off : Nat), off + 8 ≤ planTotalStack plan →
                    rangesDisjoint ((rsp0 - BitVec.ofNat 64 (planTotalStack plan)) + BitVec.ofNat 64 off) 8
                      (env base + env idx) 8 := by
                  intro off hoff ka kb hka hkb heq
                  have hin := stack_window_in_frame rsp0 (planTotalStack plan) off ka hoff hka
                  rw [heq] at hin
                  exact hdisj kb hkb hin
                refine ⟨?_, ?_, hrsp, hrbp, hunalloc, ?_, ?_, hnh⟩
                · intro s loc hloc
                  cases loc with
                  | reg r => exact hslots s (.reg r) hloc
                  | spill d =>
                    obtain ⟨hd8, hdLe, _, _⟩ := wfAllocPlan_slot_props hwf hloc
                    have hfbPos : plan.frameBytes > 0 := by omega
                    have htotEq : planTotalStack plan = 8 * plan.savedCalleeRegs.length + (8 + plan.frameBytes) := by
                      simp [planTotalStack, hfbPos]
                    have hrbpEq : st3.regs .rbp = rsp0 - BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1)) := by
                      simpa [hfbPos] using hrbp
                    have hspAddr : st3.regs .rbp - BitVec.ofNat 64 d =
                        (rsp0 - BitVec.ofNat 64 (planTotalStack plan)) + BitVec.ofNat 64 (plan.frameBytes - d) := by
                      rw [hrbpEq, BitVec.sub_sub]
                      have hadd : BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1)) + BitVec.ofNat 64 d =
                          BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1) + d) := by
                        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
                      rw [hadd, sub_eq_stackBase_add rsp0 (planTotalStack plan)
                        (8 * (plan.savedCalleeRegs.length + 1) + d) (by omega)]
                      congr 2; omega
                    dsimp only [evalRegAllocStmt]
                    rw [haddr, hreg3]
                    have hdj : rangesDisjoint (st3.regs .rbp - BitVec.ofNat 64 d) 8 (env base + env idx) 8 := by
                      rw [hspAddr]; exact hdisjStackWindow (plan.frameBytes - d) (by omega)
                    rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdj]
                    exact hslots s (.spill d) hloc
                · intro a hout
                  dsimp only [evalRegAllocStmt]
                  rw [haddr, hreg3]
                  unfold writeMem64Le
                  repeat (split; · rfl)
                  exact hheap a hout
                · intro i r hir
                  have hiLt : i < plan.savedCalleeRegs.length := by
                    exact Classical.byContradiction fun hge => by
                      have := List.getElem?_eq_none (Nat.le_of_not_lt hge) (l := plan.savedCalleeRegs)
                      rw [this] at hir; cases hir
                  have htotGe : 8 * (i + 1) ≤ planTotalStack plan := by unfold planTotalStack; split <;> omega
                  have hsa := sub_eq_stackBase_add rsp0 (planTotalStack plan) (8 * (i + 1)) htotGe
                  dsimp only
                  rw [haddr, hreg3]
                  have hdj : rangesDisjoint (rsp0 - BitVec.ofNat 64 (8 * (i + 1))) 8 (env base + env idx) 8 := by
                    rw [hsa]; exact hdisjStackWindow (planTotalStack plan - 8 * (i + 1)) (by omega)
                  rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdj]
                  exact hsaved i r hir
                · intro hfbPos
                  have htotEq : planTotalStack plan = 8 * plan.savedCalleeRegs.length + (8 + plan.frameBytes) := by
                    simp [planTotalStack, hfbPos]
                  have hra := sub_eq_stackBase_add rsp0 (planTotalStack plan)
                    (8 * (plan.savedCalleeRegs.length + 1)) (by omega)
                  rw [haddr, hreg3]
                  have hdj : rangesDisjoint (rsp0 - BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1))) 8
                      (env base + env idx) 8 := by
                    rw [hra]; exact hdisjStackWindow (planTotalStack plan - 8 * (plan.savedCalleeRegs.length + 1)) (by omega)
                  rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdj]
                  exact hsrbp hfbPos
  | ifNz cond thenBody elseBody iht ihe =>
    intro env heapMem st pcEnd hrel hdisj hval
    dsimp only [validateStmt] at hval
    cases hc : plan.slotLocs[cond]? with
    | none => rw [hc] at hval; dsimp only at hval; cases hval
    | some condLoc =>
      rw [hc] at hval; dsimp only at hval
      cases h1 : matchMaterialize bytes st.pc condLoc .rax with
      | none => rw [h1] at hval; dsimp only at hval; cases hval
      | some p1 =>
        rw [h1] at hval; dsimp only at hval
        cases h2 : matchInst bytes p1.2 (.testSelf p1.1) with
        | none => rw [h2] at hval; dsimp only at hval; cases hval
        | some pcJcc =>
          rw [h2] at hval; dsimp only at hval
          let pcThen := pcJcc + 6
          cases ht : validateStmt plan bytes thenBody pcThen with
          | none => rw [ht] at hval; dsimp only at hval; cases hval
          | some pcAfterThen =>
            rw [ht] at hval; dsimp only at hval
            obtain ⟨f1, st1, he1, hpc1, hreg1, _, _, hrel1⟩ :=
              matchMaterialize_sound hwf hrel hc (by rfl : Gpr.rax.isScratch = true) h1
            obtain ⟨hb2, hp2⟩ := matchInst_spec h2
            have he2 := execX86_step1 bytes st1 _ (.testSelf p1.1) trivial
              hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hb2) rfl
            let st2 : RegAllocState :=
              { st1 with flags := flagsOfTest (st1.regs p1.1),
                         pc := st1.pc + (encodeInst (.testSelf p1.1)).length,
                         steps := st1.steps + 1 }
            have hrel2 := regMapRel_update_flags hrel1 (flagsOfTest (st1.regs p1.1)) st2.pc st2.steps
            have hpc2 : st2.pc = pcJcc := by dsimp only [st2]; rw [hpc1, ← hp2]
            have hfl2 : evalCond .eq st2.flags = (env cond == 0#64) := by
              simp [st2, evalCond, flagsOfTest, hreg1]
            by_cases hnop : elseBody = .nop
            · subst hnop
              simp only [beq_self_eq_true, ↓reduceIte] at hval
              split at hval
              · next hbounds =>
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
                cases hj : matchInst bytes pcJcc (.jccRel32 .eq (BitVec.ofNat 32 (pcAfterThen - pcThen))) with
                | none => rw [hj] at hval; dsimp only at hval; cases hval
                | some _ =>
                  rw [hj] at hval; injection hval with hpcEnd; subst hpcEnd
                  obtain ⟨hbj, _⟩ := matchInst_spec hj
                  by_cases hnz : env cond != 0#64
                  · have hzf : evalCond .eq st2.flags = false := by
                      rw [hfl2]; simp_all
                    let st3 : RegAllocState :=
                      { st2 with pc := st2.pc + (encodeInst (.jccRel32 .eq (BitVec.ofNat 32 (pcAfterThen - pcThen)))).length,
                                 steps := st2.steps + 1 }
                    have he3 := execX86_step1 bytes st2 st3 (.jccRel32 .eq (BitVec.ofNat 32 (pcAfterThen - pcThen))) trivial
                      hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hbj) (by simp [stepInst, hzf, st3])
                    have hpc3 : st3.pc = pcThen := by simp [st3, hpc2, pcThen, encodeInst, u32ToLeBytes]
                    have hrel3 : RegMapRel plan rsp0 rbp0 initRegs env heapMem st3 := hrel2
                    have hdisjT : stmtHeapDisjoint rsp0 (planTotalStack plan) thenBody env heapMem := by
                      simpa [stmtHeapDisjoint, hnz] using hdisj
                    obtain ⟨ft, stT, het, hpct, hrelT⟩ := iht env heapMem st3 pcAfterThen hrel3 hdisjT (hpc3 ▸ ht)
                    exact ⟨f1 + 1 + 1 + ft, stT,
                      execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) het,
                      hpct, by simpa [evalRegAllocStmt, hnz] using hrelT⟩
                  · have hzt : evalCond .eq st2.flags = true := by
                      rw [hfl2]; simp_all
                    have hrel32 : applyRel32 (st2.pc + 6) (BitVec.ofNat 32 (pcAfterThen - pcThen)) = some pcAfterThen := by
                      rw [hpc2]; exact applyRel32_fwd pcThen pcAfterThen hbounds.1 hbounds.2
                    let st3 : RegAllocState := { st2 with pc := pcAfterThen, steps := st2.steps + 1 }
                    have he3 := execX86_step1 bytes st2 st3 (.jccRel32 .eq (BitVec.ofNat 32 (pcAfterThen - pcThen))) trivial
                      hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hbj)
                      (by simp [stepInst, hzt, encodeInst, u32ToLeBytes, hrel32, st3])
                    exact ⟨f1 + 1 + 1, st3, execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3,
                      rfl, by simpa [evalRegAllocStmt, hnz] using regMapRel_update_flags hrel2 st2.flags pcAfterThen (st2.steps + 1)⟩
              · cases hval
            · simp only [beq_false_of_ne hnop, Bool.false_eq_true, ↓reduceIte] at hval
              let pcElse := pcAfterThen + 5
              cases he : validateStmt plan bytes elseBody pcElse with
              | none => rw [he] at hval; dsimp only at hval; cases hval
              | some pcEnd' =>
                rw [he] at hval; dsimp only at hval
                split at hval
                · next hbounds =>
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
                  cases hj1 : matchInst bytes pcJcc (.jccRel32 .eq (BitVec.ofNat 32 (pcElse - pcThen))) with
                  | none => rw [hj1] at hval; dsimp only at hval; cases hval
                  | some _ =>
                    cases hj2 : matchInst bytes pcAfterThen (.jmpRel32 (BitVec.ofNat 32 (pcEnd' - pcElse))) with
                    | none => rw [hj1, hj2] at hval; dsimp only at hval; cases hval
                    | some _ =>
                      rw [hj1, hj2] at hval; injection hval with hpcEq; subst hpcEq
                      obtain ⟨hbj1, _⟩ := matchInst_spec hj1
                      obtain ⟨hbj2, _⟩ := matchInst_spec hj2
                      by_cases hnz : env cond != 0#64
                      · have hzf : evalCond .eq st2.flags = false := by rw [hfl2]; simp_all
                        let st3 : RegAllocState :=
                          { st2 with pc := st2.pc + (encodeInst (.jccRel32 .eq (BitVec.ofNat 32 (pcElse - pcThen)))).length,
                                     steps := st2.steps + 1 }
                        have he3 := execX86_step1 bytes st2 st3 (.jccRel32 .eq (BitVec.ofNat 32 (pcElse - pcThen))) trivial
                          hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hbj1) (by simp [stepInst, hzf, st3])
                        have hpc3 : st3.pc = pcThen := by simp [st3, hpc2, pcThen, encodeInst, u32ToLeBytes]
                        have hdisjT : stmtHeapDisjoint rsp0 (planTotalStack plan) thenBody env heapMem := by
                          simpa [stmtHeapDisjoint, hnz] using hdisj
                        obtain ⟨ft, stT, het, hpct, hrelT⟩ := iht env heapMem st3 pcAfterThen hrel2 hdisjT (hpc3 ▸ ht)
                        have hrelJ : applyRel32 (stT.pc + 5) (BitVec.ofNat 32 (pcEnd' - pcElse)) = some pcEnd' := by
                          rw [hpct]; exact applyRel32_fwd pcElse pcEnd' hbounds.1.2 hbounds.2
                        let stJ : RegAllocState := { stT with pc := pcEnd', steps := stT.steps + 1 }
                        have heJ := execX86_step1 bytes stT stJ (.jmpRel32 (BitVec.ofNat 32 (pcEnd' - pcElse))) trivial
                          hrelT.2.2.2.2.2.2.2 (hpct ▸ hbj2) (by simp [stepInst, encodeInst, u32ToLeBytes, hrelJ, stJ])
                        exact ⟨f1 + 1 + 1 + ft + 1, stJ,
                          execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _
                            (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) het) heJ,
                          rfl, by simpa [evalRegAllocStmt, hnz] using regMapRel_update_flags hrelT stT.flags pcEnd' (stT.steps + 1)⟩
                      · have hzt : evalCond .eq st2.flags = true := by rw [hfl2]; simp_all
                        have hrelJ : applyRel32 (st2.pc + 6) (BitVec.ofNat 32 (pcElse - pcThen)) = some pcElse := by
                          rw [hpc2]; exact applyRel32_fwd pcThen pcElse hbounds.1.1.1 hbounds.1.1.2
                        let st3 : RegAllocState := { st2 with pc := pcElse, steps := st2.steps + 1 }
                        have he3 := execX86_step1 bytes st2 st3 (.jccRel32 .eq (BitVec.ofNat 32 (pcElse - pcThen))) trivial
                          hrel2.2.2.2.2.2.2.2 (hpc2 ▸ hbj1) (by simp [stepInst, hzt, encodeInst, u32ToLeBytes, hrelJ, st3])
                        have hdisjE : stmtHeapDisjoint rsp0 (planTotalStack plan) elseBody env heapMem := by
                          simpa [stmtHeapDisjoint, hnz] using hdisj
                        obtain ⟨fe, stE, hee, hpce, hrelE⟩ := ihe env heapMem st3 pcEnd' hrel2 hdisjE he
                        exact ⟨f1 + 1 + 1 + fe, stE,
                          execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 he2) he3) hee,
                          hpce, by simpa [evalRegAllocStmt, hnz] using hrelE⟩
                · cases hval
  | forLoop countSlot iterSlot body ihb =>
    intro env heapMem st pcEnd hrel hdisj hval
    dsimp only [validateStmt] at hval
    by_cases heqCI : iterSlot = countSlot
    · simp [heqCI] at hval
    · simp only [beq_false_of_ne heqCI, Bool.false_eq_true, ↓reduceIte] at hval
      by_cases hnw : stmtNotWritten countSlot body && stmtNotWritten iterSlot body
      · simp only [hnw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
        simp only [Bool.and_eq_true] at hnw
        cases hcnt : plan.slotLocs[countSlot]? with
        | none => rw [hcnt] at hval; dsimp only at hval; cases hval
        | some cntLoc =>
          cases hiter : plan.slotLocs[iterSlot]? with
          | none => rw [hcnt, hiter] at hval; dsimp only at hval; cases hval
          | some iterLoc =>
            rw [hcnt, hiter] at hval; dsimp only at hval
            -- Step 1: init iterSlot := 0 -> reaches pcLoopHead
            have hinit : ∀ (iterLoc' : SlotLoc) {pcLoopHead : Nat},
                (match iterLoc' with
                 | .reg ir => matchInst bytes st.pc (.xorSelf32 ir)
                 | .spill disp8 =>
                   match matchInst bytes st.pc (.xorSelf32 .rax) with
                   | some pc1 => matchInst bytes pc1 (.storeSpill (UInt8.ofNat disp8) .rax)
                   | none => none) = some pcLoopHead →
                plan.slotLocs[iterSlot]? = some iterLoc' →
                ∃ f0 st0, execX86 bytes f0 st = some st0 ∧ st0.pc = pcLoopHead ∧
                  RegMapRel plan rsp0 rbp0 initRegs (updateSlot env iterSlot 0#64) heapMem st0 := by
              intro iterLoc' pcLoopHead hmi hiter'
              cases iterLoc' with
              | reg ir =>
                dsimp only at hmi
                obtain ⟨hb, hp⟩ := matchInst_spec hmi
                have he0 := execX86_step1 bytes st _ (.xorSelf32 ir) trivial hrel.2.2.2.2.2.2.2 hb rfl
                exact ⟨1, _, he0, hp.symm, regMapRel_update_slot_reg hwf hrel hiter' 0#64 (flagsOfTest 0#64) _ _⟩
              | spill disp8 =>
                dsimp only at hmi
                cases hx1 : matchInst bytes st.pc (.xorSelf32 .rax) with
                | none => rw [hx1] at hmi; dsimp only at hmi; cases hmi
                | some pc1 =>
                  rw [hx1] at hmi; dsimp only at hmi
                  obtain ⟨hb1, hp1⟩ := matchInst_spec hx1
                  obtain ⟨hb2, hp2⟩ := matchInst_spec hmi
                  obtain ⟨hd8, _, _, hdLt⟩ := wfAllocPlan_slot_props hwf hiter'
                  have hwfi : wfInst (.storeSpill (UInt8.ofNat disp8) .rax) :=
                    wfInst_storeSpill_of_bounds (by omega) (by omega)
                  have hmod : (UInt8.ofNat disp8).toNat = disp8 := u8_ofNat_toNat_of_lt (by omega)
                  have he1 := execX86_step1 bytes st _ (.xorSelf32 .rax) trivial hrel.2.2.2.2.2.2.2 hb1 rfl
                  let st1 : RegAllocState :=
                    { st with regs := updateReg st.regs .rax 0#64, flags := flagsOfTest 0#64,
                              pc := st.pc + (encodeInst (.xorSelf32 .rax)).length, steps := st.steps + 1 }
                  have hrel1 := regMapRel_update_scratch hwf hrel (by rfl : Gpr.rax.isScratch = true)
                    0#64 (flagsOfTest 0#64) st1.pc st1.steps
                  have hpc1 : st1.pc = pc1 := hp1.symm
                  have he2 := execX86_step1 bytes st1 _ (.storeSpill (UInt8.ofNat disp8) .rax) hwfi
                    hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hb2) rfl
                  refine ⟨1 + 1, _, execX86_compose _ _ _ _ _ _ he1 he2, by rw [hpc1, ← hp2], ?_⟩
                  have hrax : st1.regs .rax = 0#64 := by simp [st1, updateReg_eq]
                  simpa [hmod, hrax] using regMapRel_update_slot_spill hwf hrel1 hiter' (st1.regs .rax) _ _
            cases hinitDef : (match iterLoc with
                 | .reg ir => matchInst bytes st.pc (.xorSelf32 ir)
                 | .spill disp8 =>
                   match matchInst bytes st.pc (.xorSelf32 .rax) with
                   | some pc1 => matchInst bytes pc1 (.storeSpill (UInt8.ofNat disp8) .rax)
                   | none => none) with
            | none => rw [hinitDef] at hval; dsimp only at hval; cases hval
            | some pcLoopHead =>
              rw [hinitDef] at hval; dsimp only at hval
              cases hm1 : matchMaterialize bytes pcLoopHead iterLoc .rax with
              | none => rw [hm1] at hval; dsimp only at hval; cases hval
              | some p1 =>
                rw [hm1] at hval; dsimp only at hval
                cases hm2 : matchMaterialize bytes p1.2 cntLoc .rcx with
                | none => rw [hm2] at hval; dsimp only at hval; cases hval
                | some p2 =>
                  rw [hm2] at hval; dsimp only at hval
                  cases hcmp : matchInst bytes p2.2 (.cmpRR p1.1 p2.1) with
                  | none => rw [hcmp] at hval; dsimp only at hval; cases hval
                  | some pcJae =>
                    rw [hcmp] at hval; dsimp only at hval
                    let pcBody := pcJae + 6
                    cases hbody : validateStmt plan bytes body pcBody with
                    | none => rw [hbody] at hval; dsimp only at hval; cases hval
                    | some pcInc =>
                      rw [hbody] at hval; dsimp only at hval
                      generalize hincDef : (match iterLoc with
                        | .reg r => matchInst bytes pcInc (.incReg r)
                        | .spill disp8 =>
                          match matchInst bytes pcInc (.loadSpill .rax (UInt8.ofNat disp8)) with
                          | some pcI1 =>
                            match matchInst bytes pcI1 (.incReg .rax) with
                            | some pcI2 => matchInst bytes pcI2 (.storeSpill (UInt8.ofNat disp8) .rax)
                            | none => none
                          | none => none) = pcJmp? at hval
                      cases pcJmp? with
                      | none => dsimp only at hval; cases hval
                      | some pcJmp =>
                        dsimp only at hval
                        let pcExit := pcJmp + 5
                        split at hval
                        · next hbounds =>
                          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
                          cases hjae : matchInst bytes pcJae (.jccRel32 .uge (BitVec.ofNat 32 (pcExit - pcBody))) with
                          | none => rw [hjae] at hval; dsimp only at hval; cases hval
                          | some _ =>
                            cases hjmp : matchInst bytes pcJmp (.jmpRel32 (BitVec.ofInt 32 ((pcLoopHead : Int) - (pcExit : Int)))) with
                            | none => rw [hjae, hjmp] at hval; dsimp only at hval; cases hval
                            | some _ =>
                              rw [hjae, hjmp] at hval; injection hval with hpcEndEq; subst hpcEndEq
                              obtain ⟨f0, st0, he0, hpc0, hrel0⟩ := hinit iterLoc hinitDef hiter
                              obtain ⟨hbcmp, hpcmp⟩ := matchInst_spec hcmp
                              obtain ⟨hbjae, _⟩ := matchInst_spec hjae
                              obtain ⟨hbjmp, _⟩ := matchInst_spec hjmp
                              -- Helper for increment at `pcInc`:
                              have hincStep : ∀ (iterLoc' : SlotLoc)
                                  (hincDef' : (match iterLoc' with
                                    | .reg r => matchInst bytes pcInc (.incReg r)
                                    | .spill disp8 =>
                                      match matchInst bytes pcInc (.loadSpill .rax (UInt8.ofNat disp8)) with
                                      | some pcI1 =>
                                        match matchInst bytes pcI1 (.incReg .rax) with
                                        | some pcI2 => matchInst bytes pcI2 (.storeSpill (UInt8.ofNat disp8) .rax)
                                        | none => none
                                      | none => none) = some pcJmp)
                                  (hiter' : plan.slotLocs[iterSlot]? = some iterLoc')
                                  (e : SlotEnv) (m : Mem) (s : RegAllocState),
                                  s.pc = pcInc → RegMapRel plan rsp0 rbp0 initRegs e m s →
                                  ∃ fi si, execX86 bytes fi s = some si ∧ si.pc = pcJmp ∧
                                    RegMapRel plan rsp0 rbp0 initRegs (updateSlot e iterSlot (e iterSlot + 1#64)) m si := by
                                intro iterLoc' hincDef' hiter' e m s hpcS hrelS
                                cases iterLoc' with
                                | reg r =>
                                  dsimp only at hincDef'
                                  obtain ⟨hbi, hpi⟩ := matchInst_spec hincDef'
                                  have hrv := hrelS.1 iterSlot (.reg r) hiter'
                                  have hei := execX86_step1 bytes s _ (.incReg r) trivial
                                    hrelS.2.2.2.2.2.2.2 (hpcS ▸ hbi) rfl
                                  refine ⟨1, _, hei, by rw [hpcS, ← hpi], ?_⟩
                                  simpa [hrv] using regMapRel_update_slot_reg hwf hrelS hiter' (s.regs r + 1#64) s.flags _ _
                                | spill disp8 =>
                                  dsimp only at hincDef'
                                  cases hi1 : matchInst bytes pcInc (.loadSpill .rax (UInt8.ofNat disp8)) with
                                  | none => rw [hi1] at hincDef'; dsimp only at hincDef'; cases hincDef'
                                  | some pcI1 =>
                                    rw [hi1] at hincDef'; dsimp only at hincDef'
                                    cases hi2 : matchInst bytes pcI1 (.incReg .rax) with
                                    | none => rw [hi2] at hincDef'; dsimp only at hincDef'; cases hincDef'
                                    | some pcI2 =>
                                      rw [hi2] at hincDef'; dsimp only at hincDef'
                                      obtain ⟨hd8, _, _, hdLt⟩ := wfAllocPlan_slot_props hwf hiter'
                                      have hwfiL : wfInst (.loadSpill .rax (UInt8.ofNat disp8)) :=
                                        wfInst_loadSpill_of_bounds (by omega) (by omega)
                                      have hwfiS : wfInst (.storeSpill (UInt8.ofNat disp8) .rax) :=
                                        wfInst_storeSpill_of_bounds (by omega) (by omega)
                                      have hmod : (UInt8.ofNat disp8).toNat = disp8 := u8_ofNat_toNat_of_lt (by omega)
                                      obtain ⟨hbi1, hpi1⟩ := matchInst_spec hi1
                                      obtain ⟨hbi2, hpi2⟩ := matchInst_spec hi2
                                      obtain ⟨hbi3, hpi3⟩ := matchInst_spec hincDef'
                                      have hrv := hrelS.1 iterSlot (.spill disp8) hiter'
                                      have heI1 := execX86_step1 bytes s _ (.loadSpill .rax (UInt8.ofNat disp8)) hwfiL
                                        hrelS.2.2.2.2.2.2.2 (hpcS ▸ hbi1) rfl
                                      let s1 : RegAllocState :=
                                        { s with regs := updateReg s.regs .rax (readMem64Le s.mem (s.regs .rbp - BitVec.ofNat 64 (UInt8.ofNat disp8).toNat)),
                                                 pc := s.pc + (encodeInst (.loadSpill .rax (UInt8.ofNat disp8))).length,
                                                 steps := s.steps + 1 }
                                      have hrelS1 := regMapRel_update_scratch hwf hrelS (by rfl : Gpr.rax.isScratch = true)
                                        (readMem64Le s.mem (s.regs .rbp - BitVec.ofNat 64 (UInt8.ofNat disp8).toNat)) s.flags s1.pc s1.steps
                                      have hpcS1 : s1.pc = pcI1 := by dsimp only [s1]; rw [hpcS, ← hpi1]
                                      have heI2 := execX86_step1 bytes s1 _ (.incReg .rax) trivial
                                        hrelS1.2.2.2.2.2.2.2 (hpcS1 ▸ hbi2) rfl
                                      let s2 : RegAllocState :=
                                        { s1 with regs := updateReg s1.regs .rax (s1.regs .rax + 1#64),
                                                  pc := s1.pc + (encodeInst (.incReg .rax)).length,
                                                  steps := s1.steps + 1 }
                                      have hrelS2 := regMapRel_update_scratch hwf hrelS1 (by rfl : Gpr.rax.isScratch = true)
                                        (s1.regs .rax + 1#64) s1.flags s2.pc s2.steps
                                      have hpcS2 : s2.pc = pcI2 := by dsimp only [s2]; rw [hpcS1, ← hpi2]
                                      have heI3 := execX86_step1 bytes s2 _ (.storeSpill (UInt8.ofNat disp8) .rax) hwfiS
                                        hrelS2.2.2.2.2.2.2.2 (hpcS2 ▸ hbi3) rfl
                                      refine ⟨1 + 1 + 1, _, execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ heI1 heI2) heI3,
                                        by rw [hpcS2, ← hpi3], ?_⟩
                                      simpa [hmod, hrv, s2, s1, updateReg_eq] using regMapRel_update_slot_spill hwf hrelS2 hiter' (s2.regs .rax)
                                        (s2.pc + (encodeInst (.storeSpill (UInt8.ofNat disp8) .rax)).length) (s2.steps + 1)
                              -- Induction over remaining loop iterations `rem`:
                              let cnt := (env countSlot).toNat
                              let stepFn := fun (i : BitVec 64) (e : SlotEnv) (m : Mem) =>
                                let (e1, m1) := evalRegAllocStmt body e m
                                (updateSlot e1 iterSlot (i + 1#64), m1)
                              have hloop : ∀ (rem base : Nat) (e : SlotEnv) (m : Mem) (s : RegAllocState),
                                  base + rem = cnt →
                                  s.pc = pcLoopHead →
                                  e countSlot = env countSlot →
                                  e iterSlot = BitVec.ofNat 64 base →
                                  RegMapRel plan rsp0 rbp0 initRegs e m s →
                                  (∀ d, d < rem →
                                    let (ed, md) := evalForIter stepFn base d e m
                                    stmtHeapDisjoint rsp0 (planTotalStack plan) body ed md) →
                                  ∃ fl sl, execX86 bytes fl s = some sl ∧ sl.pc = pcExit ∧
                                    RegMapRel plan rsp0 rbp0 initRegs
                                      (evalForIter stepFn base rem e m).1
                                      (evalForIter stepFn base rem e m).2 sl := by
                                intro rem
                                induction rem with
                                | zero =>
                                  intro base e m s hsum hpcS heCnt heIter hrelS _
                                  have hbaseEq : base = cnt := by omega
                                  obtain ⟨fa, sa, hea, hpca, hra, hp1Prop, _, hrela⟩ :=
                                    matchMaterialize_sound hwf hrelS hiter (by rfl : Gpr.rax.isScratch = true) (hpcS ▸ hm1)
                                  obtain ⟨fb, sb, heb, hpcb, hrb, _, hkeepb, hrelb⟩ :=
                                    matchMaterialize_sound hwf hrela hcnt (by rfl : Gpr.rcx.isScratch = true) (hpca ▸ hm2)
                                  have hp1NeRcx : p1.1 ≠ .rcx := by
                                    rcases hp1Prop with ha | heq
                                    · exact Ne.symm (Gpr.scratch_ne_allocatable (by rfl) ha)
                                    · rw [heq]; decide
                                  have hitVal : sb.regs p1.1 = BitVec.ofNat 64 cnt := by
                                    rw [hkeepb p1.1 hp1NeRcx, hra, heIter, hbaseEq]
                                  have hcntVal : sb.regs p2.1 = env countSlot := by rw [hrb, heCnt]
                                  have hec := execX86_step1 bytes sb _ (.cmpRR p1.1 p2.1) trivial
                                    hrelb.2.2.2.2.2.2.2 (hpcb ▸ hbcmp) rfl
                                  let sc : RegAllocState :=
                                    { sb with flags := flagsOfSub (sb.regs p1.1) (sb.regs p2.1),
                                              pc := sb.pc + (encodeInst (.cmpRR p1.1 p2.1)).length,
                                              steps := sb.steps + 1 }
                                  have hrelc := regMapRel_update_flags hrelb (flagsOfSub (sb.regs p1.1) (sb.regs p2.1)) sc.pc sc.steps
                                  have hpcc : sc.pc = pcJae := by dsimp only [sc]; rw [hpcb, ← hpcmp]
                                  have huge : evalCond .uge sc.flags = true := by
                                    have heqBv : BitVec.ofNat 64 cnt = env countSlot := by
                                      apply BitVec.eq_of_toNat_eq
                                      simp [cnt]
                                    simp [sc, evalCond, flagsOfSub, hitVal, hcntVal, heqBv]
                                  have hrelJ := applyRel32_fwd pcBody pcExit hbounds.1.1.1 hbounds.1.1.2
                                  let sj : RegAllocState := { sc with pc := pcExit, steps := sc.steps + 1 }
                                  have hej := execX86_step1 bytes sc sj (.jccRel32 .uge (BitVec.ofNat 32 (pcExit - pcBody))) trivial
                                    hrelc.2.2.2.2.2.2.2 (hpcc ▸ hbjae)
                                    (by simp [stepInst, huge, encodeInst, u32ToLeBytes, hpcc, pcBody, hrelJ, sj])
                                  exact ⟨fa + fb + 1 + 1, sj,
                                    execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ hea heb) hec) hej,
                                    rfl, regMapRel_update_flags hrelc sc.flags pcExit (sc.steps + 1)⟩
                                | succ k ih =>
                                  intro base e m s hsum hpcS heCnt heIter hrelS hdj
                                  obtain ⟨fa, sa, hea, hpca, hra, hp1Prop, _, hrela⟩ :=
                                    matchMaterialize_sound hwf hrelS hiter (by rfl : Gpr.rax.isScratch = true) (hpcS ▸ hm1)
                                  obtain ⟨fb, sb, heb, hpcb, hrb, _, hkeepb, hrelb⟩ :=
                                    matchMaterialize_sound hwf hrela hcnt (by rfl : Gpr.rcx.isScratch = true) (hpca ▸ hm2)
                                  have hp1NeRcx : p1.1 ≠ .rcx := by
                                    rcases hp1Prop with ha | heq
                                    · exact Ne.symm (Gpr.scratch_ne_allocatable (by rfl) ha)
                                    · rw [heq]; decide
                                  have hitVal : sb.regs p1.1 = BitVec.ofNat 64 base := by
                                    rw [hkeepb p1.1 hp1NeRcx, hra, heIter]
                                  have hcntVal : sb.regs p2.1 = env countSlot := by rw [hrb, heCnt]
                                  have hec := execX86_step1 bytes sb _ (.cmpRR p1.1 p2.1) trivial
                                    hrelb.2.2.2.2.2.2.2 (hpcb ▸ hbcmp) rfl
                                  let sc : RegAllocState :=
                                    { sb with flags := flagsOfSub (sb.regs p1.1) (sb.regs p2.1),
                                              pc := sb.pc + (encodeInst (.cmpRR p1.1 p2.1)).length,
                                              steps := sb.steps + 1 }
                                  have hrelc := regMapRel_update_flags hrelb (flagsOfSub (sb.regs p1.1) (sb.regs p2.1)) sc.pc sc.steps
                                  have hpcc : sc.pc = pcJae := by dsimp only [sc]; rw [hpcb, ← hpcmp]
                                  have hltBase : base < 2 ^ 64 := by
                                    have hcLt := (env countSlot).isLt; omega
                                  have huge : evalCond .uge sc.flags = false := by
                                    have hmodB : (BitVec.ofNat 64 base).toNat = base := by
                                      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hltBase]
                                    simp only [sc, evalCond, flagsOfSub, hitVal, hcntVal, hmodB,
                                      Bool.not_eq_false', decide_eq_true_eq]
                                    omega
                                  let sd : RegAllocState :=
                                    { sc with pc := sc.pc + (encodeInst (.jccRel32 .uge (BitVec.ofNat 32 (pcExit - pcBody)))).length,
                                              steps := sc.steps + 1 }
                                  have hej := execX86_step1 bytes sc sd (.jccRel32 .uge (BitVec.ofNat 32 (pcExit - pcBody))) trivial
                                    hrelc.2.2.2.2.2.2.2 (hpcc ▸ hbjae) (by simp [stepInst, huge, sd])
                                  have hpcd : sd.pc = pcBody := by simp [sd, hpcc, pcBody, encodeInst, u32ToLeBytes]
                                  have hdj0 : stmtHeapDisjoint rsp0 (planTotalStack plan) body e m := hdj 0 (by omega)
                                  obtain ⟨fbody, sbody, hebody, hpcbody, hrelbody⟩ :=
                                    ihb e m sd pcInc (regMapRel_update_flags hrelc sc.flags sd.pc sd.steps) hdj0 (hpcd ▸ hbody)
                                  obtain ⟨fi, si, hei, hpci, hreli⟩ := hincStep iterLoc hincDef hiter _ _ sbody hpcbody hrelbody
                                  have hrelBack := applyRel32_bwd pcExit pcLoopHead hbounds.1.2 hbounds.2
                                  let sNext : RegAllocState := { si with pc := pcLoopHead, steps := si.steps + 1 }
                                  have hejmp := execX86_step1 bytes si sNext (.jmpRel32 (BitVec.ofInt 32 ((pcLoopHead : Int) - (pcExit : Int)))) trivial
                                    hreli.2.2.2.2.2.2.2 (hpci ▸ hbjmp) (by
                                      dsimp only [stepInst, encodeInst, u32ToLeBytes, List.length_cons, List.length_nil]
                                      rw [hpci]
                                      change (match applyRel32 pcExit (BitVec.ofInt 32 ((pcLoopHead : Int) - (pcExit : Int))) with
                                        | some tgt => some { si with pc := tgt, steps := si.steps + 1 }
                                        | none => none) = some sNext
                                      rw [hrelBack])
                                  have hiterPres : (evalRegAllocStmt body e m).1 iterSlot = BitVec.ofNat 64 base := by
                                    rw [evalRegAllocStmt_preserves_unwritten body iterSlot hnw.2 e m, heIter]
                                  have hcntPres : (evalRegAllocStmt body e m).1 countSlot = env countSlot := by
                                    rw [evalRegAllocStmt_preserves_unwritten body countSlot hnw.1 e m, heCnt]
                                  have hstepEq : updateSlot (evalRegAllocStmt body e m).1 iterSlot
                                      ((evalRegAllocStmt body e m).1 iterSlot + 1#64) =
                                      (stepFn (BitVec.ofNat 64 base) e m).1 := by
                                    dsimp only [stepFn]; rw [hiterPres]
                                  have hnextCnt : (stepFn (BitVec.ofNat 64 base) e m).1 countSlot = env countSlot := by
                                    dsimp only [stepFn]
                                    simp only [updateSlot, beq_false_of_ne (Ne.symm heqCI), Bool.false_eq_true, ↓reduceIte]
                                    exact hcntPres
                                  have hnextIter : (stepFn (BitVec.ofNat 64 base) e m).1 iterSlot =
                                      BitVec.ofNat 64 (base + 1) := by
                                    dsimp only [stepFn]
                                    simp only [updateSlot, beq_self_eq_true, ↓reduceIte]
                                    apply BitVec.eq_of_toNat_eq
                                    simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
                                  have hdjNext : ∀ d, d < k →
                                      let (ed, md) := evalForIter stepFn (base + 1) d
                                        (stepFn (BitVec.ofNat 64 base) e m).1
                                        (stepFn (BitVec.ofNat 64 base) e m).2
                                      stmtHeapDisjoint rsp0 (planTotalStack plan) body ed md := by
                                    intro d hd; exact hdj (d + 1) (by omega)
                                  obtain ⟨frest, sl, herest, hpcsl, hrelsl⟩ :=
                                    ih (base + 1) (stepFn (BitVec.ofNat 64 base) e m).1
                                      (stepFn (BitVec.ofNat 64 base) e m).2 sNext
                                      (by omega) rfl hnextCnt hnextIter
                                      (hstepEq ▸ regMapRel_update_flags hreli si.flags pcLoopHead (si.steps + 1)) hdjNext
                                  exact ⟨fa + fb + 1 + 1 + fbody + fi + 1 + frest, sl,
                                    execX86_compose _ _ _ _ _ _
                                      (execX86_compose _ _ _ _ _ _
                                        (execX86_compose _ _ _ _ _ _
                                          (execX86_compose _ _ _ _ _ _
                                            (execX86_compose _ _ _ _ _ _
                                              (execX86_compose _ _ _ _ _ _
                                                (execX86_compose _ _ _ _ _ _ hea heb) hec) hej) hebody) hei) hejmp) herest,
                                    hpcsl, hrelsl⟩
                              have hcnt0 : updateSlot env iterSlot 0#64 countSlot = env countSlot := by
                                simp [updateSlot, beq_false_of_ne (Ne.symm heqCI)]
                              have hiter0 : updateSlot env iterSlot 0#64 iterSlot = BitVec.ofNat 64 0 := by
                                simp [updateSlot]
                              obtain ⟨fl, sl, hel, hpcl, hrell⟩ :=
                                hloop cnt 0 (updateSlot env iterSlot 0#64) heapMem st0 (by omega) hpc0 hcnt0 hiter0 hrel0 hdisj
                              exact ⟨f0 + fl, sl, execX86_compose _ _ _ _ _ _ he0 hel, hpcl, hrell⟩
                        · cases hval
      · simp [hnw] at hval
  | seq s1 s2 ih1 ih2 =>
    intro env heapMem st pcEnd hrel hdisj hval
    dsimp only [validateStmt] at hval
    cases h1 : validateStmt plan bytes s1 st.pc with
    | none => rw [h1] at hval; dsimp only at hval; cases hval
    | some pc1 =>
      rw [h1] at hval; dsimp only at hval
      obtain ⟨f1, st1, he1, hpc1, hrel1⟩ := ih1 env heapMem st pc1 hrel hdisj.1 h1
      obtain ⟨f2, st2, he2, hpc2, hrel2⟩ := ih2 _ _ st1 pcEnd hrel1 hdisj.2 (hpc1 ▸ hval)
      exact ⟨f1 + f2, st2, execX86_compose _ _ _ _ _ _ he1 he2, hpc2, hrel2⟩

/-! ### Prologue & Epilogue Soundness (System V AMD64 ABI Preservation) -/

/-- Execute `matchPushList` pushing `saved` onto the stack from `rsp0 - 8*idx`,
    preserving heap memory outside `[rsp0 - totalStack, rsp0)` and recording all pushed registers. -/
private theorem matchPushList_sound {bytes : List UInt8}
    {rsp0 : BitVec 64} {totalStack : Nat} (htotLe : totalStack ≤ 168)
    {initRegs : RegFile} :
    ∀ (saved : List Gpr) (idx : Nat) (st : RegAllocState) (pcOut : Nat),
      8 * (idx + saved.length) ≤ totalStack →
      (∀ r ∈ saved, r ≠ .rsp ∧ st.regs r = initRegs r) →
      st.regs .rsp = rsp0 - BitVec.ofNat 64 (8 * idx) →
      st.halted = false →
      (∀ a, ¬ inStackFrame rsp0 totalStack a → st.mem a = st.mem a) →
      matchPushList bytes saved st.pc = some pcOut →
      ∃ f st', execX86 bytes f st = some st' ∧
        st'.pc = pcOut ∧
        st'.regs .rsp = rsp0 - BitVec.ofNat 64 (8 * (idx + saved.length)) ∧
        (∀ r, r ≠ .rsp → st'.regs r = st.regs r) ∧
        (∀ a, ¬ inStackFrame rsp0 totalStack a → st'.mem a = st.mem a) ∧
        (∀ (j : Nat), j < idx →
          readMem64Le st'.mem (rsp0 - BitVec.ofNat 64 (8 * (j + 1))) =
          readMem64Le st.mem (rsp0 - BitVec.ofNat 64 (8 * (j + 1)))) ∧
        (∀ (i : Nat) (r : Gpr), saved[i]? = some r →
          readMem64Le st'.mem (rsp0 - BitVec.ofNat 64 (8 * (idx + i + 1))) = initRegs r) ∧
        st'.halted = false := by
  intro saved
  induction saved with
  | nil =>
    intro idx st pcOut _ _ hrsp hnh _ hm
    dsimp only [matchPushList] at hm; injection hm with hpc
    refine ⟨0, st, rfl, hpc, by simpa using hrsp, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun i r hir => by simp at hir, hnh⟩
  | cons r rs ih =>
    intro idx st pcOut hbound hmem hrsp hnh _ hm
    dsimp only [matchPushList] at hm
    cases h1 : matchInst bytes st.pc (.pushReg r) with
    | none => rw [h1] at hm; dsimp only at hm; cases hm
    | some pc1 =>
      rw [h1] at hm; dsimp only at hm
      obtain ⟨hb1, hp1⟩ := matchInst_spec h1
      obtain ⟨hneRsp, hregEq⟩ := hmem r (by simp)
      have he1 := execX86_step1 bytes st _ (.pushReg r) trivial hnh hb1 rfl
      have hnewRsp : st.regs .rsp - 8#64 = rsp0 - BitVec.ofNat 64 (8 * (idx + 1)) := by
        rw [hrsp, BitVec.sub_sub]
        congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod, Nat.mul_add]
      let st1 : RegAllocState :=
        { st with regs := updateReg st.regs .rsp (st.regs .rsp - 8#64),
                  mem := writeMem64Le st.mem (st.regs .rsp - 8#64) (st.regs r),
                  pc := st.pc + (encodeInst (.pushReg r)).length, steps := st.steps + 1 }
      have hpc1 : st1.pc = pc1 := hp1.symm
      have hrsp1 : st1.regs .rsp = rsp0 - BitVec.ofNat 64 (8 * (idx + 1)) := by
        simp [st1, updateReg_eq, hnewRsp]
      have hmemRs : ∀ r' ∈ rs, r' ≠ .rsp ∧ st1.regs r' = initRegs r' := by
        intro r' hr'
        obtain ⟨hn, he⟩ := hmem r' (by simp [hr'])
        exact ⟨hn, by simp [st1, updateReg_ne st.regs _ hn, he]⟩
      obtain ⟨f2, st2, he2, hpc2, hrsp2, hregs2, hheap2, hprev2, hsaved2, hnh2⟩ :=
        ih (idx + 1) st1 pcOut (by simp only [List.length_cons] at hbound; omega) hmemRs hrsp1 hnh (fun _ _ => rfl) (hpc1 ▸ hm)
      have haddrCur := sub_eq_stackBase_add rsp0 totalStack (8 * (idx + 1)) (by simp only [List.length_cons] at hbound; omega)
      refine ⟨1 + f2, st2, execX86_compose _ _ _ _ _ _ he1 he2, hpc2,
        by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrsp2,
        ?_, ?_, ?_, ?_, hnh2⟩
      · intro r' hn; rw [hregs2 r' hn]; exact updateReg_ne st.regs _ hn
      · intro a hout
        rw [hheap2 a hout]
        dsimp only [st1]
        rw [hnewRsp]
        apply writeMem64Le_outside
        intro k hk heq
        rw [haddrCur] at heq; subst heq
        exact hout (stack_window_in_frame rsp0 totalStack (totalStack - 8 * (idx + 1)) k
          (by simp only [List.length_cons] at hbound; omega) hk)
      · intro j hj
        rw [hprev2 j (by omega)]
        dsimp only [st1]; rw [hnewRsp]
        have haddrJ := sub_eq_stackBase_add rsp0 totalStack (8 * (j + 1)) (by simp only [List.length_cons] at hbound; omega)
        have hdj : rangesDisjoint (rsp0 - BitVec.ofNat 64 (8 * (j + 1))) 8
            (rsp0 - BitVec.ofNat 64 (8 * (idx + 1))) 8 := by
          rw [haddrJ, haddrCur]
          exact rangesDisjoint_stack_offsets _ _ _ (by simp only [List.length_cons] at hbound; omega)
            (by simp only [List.length_cons] at hbound; omega) (Or.inr (by simp only [List.length_cons] at hbound; omega))
        exact readMem64Le_writeMem64Le_disjoint _ _ _ _ hdj
      · intro i r' hir'
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hir'; subst hir'
          have hp := hprev2 idx (by omega)
          simpa [st1, hnewRsp, readMem64Le_writeMem64Le_eq, hregEq] using hp
        | succ i' =>
          simp only [List.getElem?_cons_succ] at hir'
          have hs := hsaved2 i' r' hir'
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs

/-- Execute `matchPopList` popping `regsToPop` from `[rsp, rsp + 8*len)`, restoring each
    popped register from the stack and advancing `rsp`. -/
private theorem matchPopList_sound {bytes : List UInt8} :
    ∀ (regsToPop : List Gpr) (st : RegAllocState) (pcOut : Nat),
      listNoDup regsToPop = true →
      (∀ r ∈ regsToPop, r ≠ .rsp) →
      st.halted = false →
      matchPopList bytes regsToPop st.pc = some pcOut →
      ∃ f st', execX86 bytes f st = some st' ∧
        st'.pc = pcOut ∧
        st'.mem = st.mem ∧
        st'.regs .rsp = st.regs .rsp + BitVec.ofNat 64 (8 * regsToPop.length) ∧
        (∀ (i : Nat) (r : Gpr), regsToPop[i]? = some r →
          st'.regs r = readMem64Le st.mem (st.regs .rsp + BitVec.ofNat 64 (8 * i))) ∧
        (∀ r, r ≠ .rsp → r ∉ regsToPop → st'.regs r = st.regs r) ∧
        st'.halted = false := by
  intro regsToPop
  induction regsToPop with
  | nil =>
    intro st pcOut _ _ hnh hm
    dsimp only [matchPopList] at hm; injection hm with hpc
    exact ⟨0, st, rfl, hpc, rfl, by simp, fun i r hir => by simp at hir, fun _ _ _ => rfl, hnh⟩
  | cons r rs ih =>
    intro st pcOut hnd hneRsp hnh hm
    dsimp only [matchPopList] at hm
    cases h1 : matchInst bytes st.pc (.popReg r) with
    | none => rw [h1] at hm; dsimp only at hm; cases hm
    | some pc1 =>
      rw [h1] at hm; dsimp only at hm
      simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hnd
      have hrNotInRs : r ∉ rs := fun hmem => by
        have := List.contains_iff_mem.mpr hmem; rw [this] at hnd; exact Bool.noConfusion hnd.1
      have hrNeRsp : r ≠ .rsp := hneRsp r (by simp)
      obtain ⟨hb1, hp1⟩ := matchInst_spec h1
      have he1 := execX86_step1 bytes st _ (.popReg r) trivial hnh hb1 rfl
      let st1 : RegAllocState :=
        { st with regs := updateReg (updateReg st.regs .rsp (st.regs .rsp + 8#64)) r (readMem64Le st.mem (st.regs .rsp)),
                  pc := st.pc + (encodeInst (.popReg r)).length, steps := st.steps + 1 }
      have hpc1 : st1.pc = pc1 := hp1.symm
      obtain ⟨f2, st2, he2, hpc2, hmem2, hrsp2, hpops2, hkeep2, hnh2⟩ :=
        ih st1 pcOut hnd.2 (fun x hx => hneRsp x (by simp [hx])) hnh (hpc1 ▸ hm)
      have hrsp1 : st1.regs .rsp = st.regs .rsp + 8#64 := by
        simp [st1, updateReg_ne _ _ (Ne.symm hrNeRsp), updateReg_eq]
      refine ⟨1 + f2, st2, execX86_compose _ _ _ _ _ _ he1 he2, hpc2, hmem2, ?_, ?_, ?_, hnh2⟩
      · rw [hrsp2, hrsp1, BitVec.add_assoc]
        congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod, Nat.mul_add, Nat.add_comm]
      · intro i r' hir'
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hir'; subst hir'
          rw [hkeep2 r hrNeRsp hrNotInRs]
          simp [st1, updateReg_eq]
        | succ i' =>
          simp only [List.getElem?_cons_succ] at hir'
          rw [hpops2 i' r' hir', hrsp1, BitVec.add_assoc]
          congr 2; apply BitVec.eq_of_toNat_eq
          simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod, Nat.mul_add, Nat.add_comm]
      · intro r' hn hnm
        have hn1 : r' ≠ r := fun h => hnm (by simp [h])
        have hn2 : r' ∉ rs := fun h => hnm (by simp [h])
        rw [hkeep2 r' hn hn2]
        simp [st1, updateReg_ne _ _ hn1, updateReg_ne _ _ hn]

/-- Initialize the x86-64 machine state at function entry (`pc = 0`, args in `rdi, rsi, rdx, rcx`). -/
def initMachineState (initRegs : RegFile) (initFlags : X86Flags)
    (a0 a1 a2 a3 : BitVec 64) (mem0 : Mem) : RegAllocState :=
  let r0 := updateReg initRegs .rdi a0
  let r1 := updateReg r0 .rsi a1
  let r2 := updateReg r1 .rdx a2
  let r3 := updateReg r2 .rcx a3
  { regs := r3, flags := initFlags, pc := 0, mem := mem0, halted := false, steps := 0 }

private theorem initMachineState_sysv (initRegs : RegFile) (initFlags : X86Flags)
    (a0 a1 a2 a3 : BitVec 64) (mem0 : Mem) (r : Gpr) (h : r.isSysVPreserved = true) :
    (initMachineState initRegs initFlags a0 a1 a2 a3 mem0).regs r = initRegs r := by
  unfold initMachineState
  cases r <;> simp_all [Gpr.isSysVPreserved, updateReg]

private theorem signExtend_ofNat_frameBytes {fb : Nat} (h : fb ≤ 120) :
    BitVec.signExtend 64 (BitVec.ofNat 8 fb) = BitVec.ofNat 64 fb := by
  have hmsb : (BitVec.ofNat 8 fb).msb = false := by
    rw [BitVec.msb_eq_decide]
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : fb < 256)]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : fb < 256),
        Nat.mod_eq_of_lt (by omega : fb < 2 ^ 64)]

private theorem Gpr.allocatable_ne_args {r : Gpr} (h : r.isAllocatable = true) :
    r ≠ .rdi ∧ r ≠ .rsi ∧ r ≠ .rdx ∧ r ≠ .rcx := by
  cases r <;> simp_all [Gpr.isAllocatable]

private theorem validatePrologue_sound {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8}
    (initRegs : RegFile) (initFlags : X86Flags) (a0 a1 a2 a3 : BitVec 64) (mem0 : Mem)
    {pcBody : Nat} (hpro : validatePrologue plan bytes = some pcBody) :
    ∃ f stBody env0,
      execX86 bytes f (initMachineState initRegs initFlags a0 a1 a2 a3 mem0) = some stBody ∧
      stBody.pc = pcBody ∧
      (∀ s ∈ ([0, 1, 2, 3] : List Nat), env0 s = initSlotEnv a0 a1 a2 a3 s) ∧
      RegMapRel plan (initRegs .rsp) (initRegs .rbp) initRegs env0 mem0 stBody := by
  dsimp only [validatePrologue] at hpro
  let st0 := initMachineState initRegs initFlags a0 a1 a2 a3 mem0
  have htotLe := wfAllocPlan_totalStack_le hwf
  have hfbLe : plan.frameBytes ≤ 120 := by
    simp only [wfAllocPlan, Bool.and_eq_true, decide_eq_true_eq] at hwf; exact hwf.1.1.1.1.1.2
  have hst0Rsp : st0.regs .rsp = initRegs .rsp := initMachineState_sysv initRegs initFlags a0 a1 a2 a3 mem0 .rsp rfl
  have hst0Rbp : st0.regs .rbp = initRegs .rbp := initMachineState_sysv initRegs initFlags a0 a1 a2 a3 mem0 .rbp rfl
  have hst0Args : st0.regs .rdi = a0 ∧ st0.regs .rsi = a1 ∧ st0.regs .rdx = a2 ∧ st0.regs .rcx = a3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [st0, initMachineState, updateReg]
  cases hp : matchPushList bytes plan.savedCalleeRegs 0 with
  | none => rw [hp] at hpro; dsimp only at hpro; cases hpro
  | some pc1 =>
    rw [hp] at hpro; dsimp only at hpro
    have hmemSaved : ∀ r ∈ plan.savedCalleeRegs, r ≠ .rsp ∧ st0.regs r = initRegs r := by
      intro r hr
      obtain ⟨ha, hcs⟩ := wfAllocPlan_saved_props hwf hr
      refine ⟨Gpr.allocatable_ne_rsp ha, ?_⟩
      apply initMachineState_sysv
      cases r <;> simp_all [Gpr.isCalleeSaved, Gpr.isSysVPreserved]
    obtain ⟨fP, stP, heP, hpcP, hrspP, hregsP, hheapP, _, hsavedP, hnhP⟩ :=
      matchPushList_sound (rsp0 := initRegs .rsp) htotLe plan.savedCalleeRegs 0 st0 pc1
        (by unfold planTotalStack; split <;> omega) hmemSaved (by simp [hst0Rsp, BitVec.sub_zero]) rfl (fun _ _ => rfl) hp
    -- Frame setup step: either `frameBytes > 0` (`push rbp; mov rbp, rsp; sub rsp, frameBytes`) or `frameBytes = 0`
    have hframeStep : ∀ {pcA0 : Nat},
        (if plan.frameBytes > 0 then
          match matchInst bytes pc1 (.pushReg .rbp) with
          | some pc2 =>
            match matchInst bytes pc2 (.movRR .rbp .rsp) with
            | some pc3 => matchInst bytes pc3 (.aluRI8 .sub .rsp (BitVec.ofNat 8 plan.frameBytes))
            | none => none
          | none => none
        else some pc1) = some pcA0 →
        ∃ fF stF, execX86 bytes fF stP = some stF ∧ stF.pc = pcA0 ∧
          stF.regs .rdi = a0 ∧ stF.regs .rsi = a1 ∧ stF.regs .rdx = a2 ∧ stF.regs .rcx = a3 ∧
          stF.regs .rsp = initRegs .rsp - BitVec.ofNat 64 (planTotalStack plan) ∧
          stF.regs .rbp = (if plan.frameBytes > 0 then initRegs .rsp - BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1)) else initRegs .rbp) ∧
          (∀ a, ¬ inStackFrame (initRegs .rsp) (planTotalStack plan) a → stF.mem a = mem0 a) ∧
          (∀ r, r.isCalleeSaved = true → r ≠ .rbp → r ∉ plan.savedCalleeRegs → stF.regs r = initRegs r) ∧
          (∀ (i : Nat) (r : Gpr), plan.savedCalleeRegs[i]? = some r →
            readMem64Le stF.mem (initRegs .rsp - BitVec.ofNat 64 (8 * (i + 1))) = initRegs r) ∧
          (plan.frameBytes > 0 →
            readMem64Le stF.mem (initRegs .rsp - BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1))) = initRegs .rbp) ∧
          stF.halted = false := by
      intro pcA0 hfr
      by_cases hfb : plan.frameBytes > 0
      · simp only [hfb, ↓reduceIte] at hfr
        cases h2 : matchInst bytes pc1 (.pushReg .rbp) with
        | none => rw [h2] at hfr; dsimp only at hfr; cases hfr
        | some pc2 =>
          rw [h2] at hfr; dsimp only at hfr
          cases h3 : matchInst bytes pc2 (.movRR .rbp .rsp) with
          | none => rw [h3] at hfr; dsimp only at hfr; cases hfr
          | some pc3 =>
            rw [h3] at hfr; dsimp only at hfr
            obtain ⟨hb2, hp2⟩ := matchInst_spec h2
            obtain ⟨hb3, hp3⟩ := matchInst_spec h3
            obtain ⟨hb4, hp4⟩ := matchInst_spec hfr
            have he2 := execX86_step1 bytes stP _ (.pushReg .rbp) trivial hnhP (hpcP ▸ hb2) rfl
            have hrsp1Eq : stP.regs .rsp - 8#64 = initRegs .rsp - BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1)) := by
              rw [hrspP, BitVec.sub_sub]
              congr 1; apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod, Nat.mul_add]
            let st2 : RegAllocState :=
              { stP with regs := updateReg stP.regs .rsp (stP.regs .rsp - 8#64),
                         mem := writeMem64Le stP.mem (stP.regs .rsp - 8#64) (stP.regs .rbp),
                         pc := stP.pc + (encodeInst (.pushReg .rbp)).length, steps := stP.steps + 1 }
            have hpc2 : st2.pc = pc2 := by dsimp only [st2]; rw [hpcP, ← hp2]
            have he3 := execX86_step1 bytes st2 _ (.movRR .rbp .rsp) trivial hnhP (hpc2 ▸ hb3) rfl
            let st3 : RegAllocState :=
              { st2 with regs := updateReg st2.regs .rbp (st2.regs .rsp),
                         pc := st2.pc + (encodeInst (.movRR .rbp .rsp)).length, steps := st2.steps + 1 }
            have hpc3 : st3.pc = pc3 := by dsimp only [st3]; rw [hpc2, ← hp3]
            have he4 := execX86_step1 bytes st3 _ (.aluRI8 .sub .rsp (BitVec.ofNat 8 plan.frameBytes)) trivial hnhP (hpc3 ▸ hb4) rfl
            let st4 : RegAllocState :=
              { st3 with regs := updateReg st3.regs .rsp (st3.regs .rsp - BitVec.signExtend 64 (BitVec.ofNat 8 plan.frameBytes)),
                         pc := st3.pc + (encodeInst (.aluRI8 .sub .rsp (BitVec.ofNat 8 plan.frameBytes))).length,
                         steps := st3.steps + 1 }
            have htotEq : planTotalStack plan = 8 * plan.savedCalleeRegs.length + (8 + plan.frameBytes) := by
              simp [planTotalStack, hfb]
            have hrbpAddr := sub_eq_stackBase_add (initRegs .rsp) (planTotalStack plan)
              (8 * (plan.savedCalleeRegs.length + 1)) (by omega)
            refine ⟨1 + 1 + 1, st4, execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he2 he3) he4,
              by dsimp only [st4]; rw [hpc3, ← hp4], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnhP⟩
            · simp [st4, st3, st2, updateReg, hregsP .rdi (by decide), hst0Args.1]
            · simp [st4, st3, st2, updateReg, hregsP .rsi (by decide), hst0Args.2.1]
            · simp [st4, st3, st2, updateReg, hregsP .rdx (by decide), hst0Args.2.2.1]
            · simp [st4, st3, st2, updateReg, hregsP .rcx (by decide), hst0Args.2.2.2]
            · simp only [st4, st3, st2, updateReg_eq, updateReg_ne _ _ (by decide : Gpr.rsp ≠ .rbp),
                signExtend_ofNat_frameBytes hfbLe, hrsp1Eq, BitVec.sub_sub]
              congr 1; apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
              rw [← Nat.add_mod]; congr 1; omega
            · simp [st4, st3, st2, hfb, updateReg, hrsp1Eq]
            · intro a hout
              dsimp only [st4, st3, st2]
              rw [hrsp1Eq, writeMem64Le_outside]
              · exact hheapP a hout
              · intro k hk heq
                rw [hrbpAddr] at heq; subst heq
                exact hout (stack_window_in_frame (initRegs .rsp) (planTotalStack plan)
                  (planTotalStack plan - 8 * (plan.savedCalleeRegs.length + 1)) k (by omega) hk)
            · intro r hcs hne _
              have hneRsp : r ≠ .rsp := by cases r <;> simp_all [Gpr.isCalleeSaved]
              have hsysv : r.isSysVPreserved = true := by cases r <;> simp_all [Gpr.isCalleeSaved, Gpr.isSysVPreserved]
              simp [st4, st3, st2, st0, updateReg_ne _ _ hneRsp, updateReg_ne _ _ hne, hregsP r hneRsp,
                initMachineState_sysv initRegs initFlags a0 a1 a2 a3 mem0 r hsysv]
            · intro i r hir
              have hiLt : i < plan.savedCalleeRegs.length := by
                exact Classical.byContradiction fun hge => by
                  have := List.getElem?_eq_none (Nat.le_of_not_lt hge) (l := plan.savedCalleeRegs)
                  rw [this] at hir; cases hir
              dsimp only [st4, st3, st2]; rw [hrsp1Eq]
              have haddrI := sub_eq_stackBase_add (initRegs .rsp) (planTotalStack plan) (8 * (i + 1)) (by omega)
              have hdj : rangesDisjoint (initRegs .rsp - BitVec.ofNat 64 (8 * (i + 1))) 8
                  (initRegs .rsp - BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1))) 8 := by
                rw [haddrI, hrbpAddr]
                exact rangesDisjoint_stack_offsets _ _ _ (by omega) (by omega) (Or.inr (by omega))
              rw [readMem64Le_writeMem64Le_disjoint _ _ _ _ hdj]
              simpa using hsavedP i r hir
            · intro _
              dsimp only [st4, st3, st2]
              rw [hrsp1Eq, readMem64Le_writeMem64Le_eq, hregsP .rbp (by decide), hst0Rbp]
      · simp only [hfb, ↓reduceIte, Option.some.injEq] at hfr
        have htotEq : planTotalStack plan = 8 * plan.savedCalleeRegs.length := by simp [planTotalStack, hfb]
        refine ⟨0, stP, rfl, hpcP.trans hfr,
          by rw [hregsP .rdi (by decide), hst0Args.1],
          by rw [hregsP .rsi (by decide), hst0Args.2.1],
          by rw [hregsP .rdx (by decide), hst0Args.2.2.1],
          by rw [hregsP .rcx (by decide), hst0Args.2.2.2],
          by simpa [htotEq] using hrspP,
          by simp [hfb, hregsP .rbp (by decide), hst0Rbp],
          hheapP, ?_, fun i r hir => by simpa using hsavedP i r hir,
          fun h => False.elim (hfb h), hnhP⟩
        intro r hcs _ _
        have hneRsp : r ≠ .rsp := by cases r <;> simp_all [Gpr.isCalleeSaved]
        have hsysv : r.isSysVPreserved = true := by cases r <;> simp_all [Gpr.isCalleeSaved, Gpr.isSysVPreserved]
        rw [hregsP r hneRsp, initMachineState_sysv initRegs initFlags a0 a1 a2 a3 mem0 r hsysv]
    generalize hfrDef : (if plan.frameBytes > 0 then
          match matchInst bytes pc1 (.pushReg .rbp) with
          | some pc2 =>
            match matchInst bytes pc2 (.movRR .rbp .rsp) with
            | some pc3 => matchInst bytes pc3 (.aluRI8 .sub .rsp (BitVec.ofNat 8 plan.frameBytes))
            | none => none
          | none => none
        else some pc1) = pcA0? at hpro
    cases pcA0? with
    | none => dsimp only at hpro; cases hpro
    | some pcA0 =>
      dsimp only at hpro
      obtain ⟨fF, stF, heF, hpcF, hrdi, hrsi, hrdx, hrcx, hrspF, hrbpF, hheapF, hunallocF, hsavedF, hsrbpF, hnhF⟩ :=
        hframeStep hfrDef
      -- Initial `RegMapRel` for a fresh env reflecting `stF`'s current register/spill state:
      let envF : SlotEnv := fun s =>
        match plan.slotLocs[s]? with
        | some (.reg r) => stF.regs r
        | some (.spill disp8) => readMem64Le stF.mem (stF.regs .rbp - BitVec.ofNat 64 disp8)
        | none => 0#64
      have hrelF : RegMapRel plan (initRegs .rsp) (initRegs .rbp) initRegs envF mem0 stF := by
        refine ⟨?_, hheapF, hrspF, hrbpF, hunallocF, hsavedF, hsrbpF, hnhF⟩
        intro s loc hloc; cases loc <;> simp [envF, hloc]
      -- Helper: storing an arg register (`rdi, rsi, rdx, rcx`) into slot `k` preserves the remaining arg regs!
      have hstoreArg : ∀ {s : Nat} {loc : SlotLoc} {argReg : Gpr} {env : SlotEnv} {st : RegAllocState} {pc' : Nat},
          plan.slotLocs[s]? = some loc →
          (argReg = .rdi ∨ argReg = .rsi ∨ argReg = .rdx ∨ argReg = .rcx) →
          RegMapRel plan (initRegs .rsp) (initRegs .rbp) initRegs env mem0 st →
          matchStoreSlot bytes st.pc loc argReg = some pc' →
          ∃ f st', execX86 bytes f st = some st' ∧ st'.pc = pc' ∧
            st'.regs .rsi = st.regs .rsi ∧ st'.regs .rdx = st.regs .rdx ∧ st'.regs .rcx = st.regs .rcx ∧
            RegMapRel plan (initRegs .rsp) (initRegs .rbp) initRegs (updateSlot env s (st.regs argReg)) mem0 st' := by
        intro s loc argReg env st pc' hloc harg hrel hm
        cases loc with
        | reg dr =>
          have hsp := wfAllocPlan_slot_props hwf hloc
          have hneArgs : dr ≠ .rdi ∧ dr ≠ .rsi ∧ dr ≠ .rdx ∧ dr ≠ .rcx :=
            Gpr.allocatable_ne_args hsp.1
          have hneArg : dr ≠ argReg := by rcases harg with rfl | rfl | rfl | rfl <;> simp [hneArgs]
          dsimp only [matchStoreSlot] at hm
          simp only [beq_false_of_ne hneArg, Bool.false_eq_true, ↓reduceIte] at hm
          obtain ⟨hb, hp⟩ := matchInst_spec hm
          have he := execX86_step1 bytes st _ (.movRR dr argReg) trivial hrel.2.2.2.2.2.2.2 hb rfl
          refine ⟨1, _, he, hp.symm,
            by simp [updateReg_ne _ _ (Ne.symm hneArgs.2.1)],
            by simp [updateReg_ne _ _ (Ne.symm hneArgs.2.2.1)],
            by simp [updateReg_ne _ _ (Ne.symm hneArgs.2.2.2)],
            regMapRel_update_slot_reg hwf hrel hloc (st.regs argReg) st.flags _ _⟩
        | spill disp8 =>
          obtain ⟨hd8, _, _, hdLt⟩ := wfAllocPlan_slot_props hwf hloc
          dsimp only [matchStoreSlot] at hm
          obtain ⟨hb, hp⟩ := matchInst_spec hm
          have hwfi : wfInst (.storeSpill (UInt8.ofNat disp8) argReg) :=
            wfInst_storeSpill_of_bounds (by omega) (by omega)
          have hmod : (UInt8.ofNat disp8).toNat = disp8 := u8_ofNat_toNat_of_lt (by omega)
          have he := execX86_step1 bytes st _ (.storeSpill (UInt8.ofNat disp8) argReg) hwfi hrel.2.2.2.2.2.2.2 hb rfl
          refine ⟨1, _, he, hp.symm, rfl, rfl, rfl, ?_⟩
          simpa [hmod] using regMapRel_update_slot_spill hwf hrel hloc (st.regs argReg) _ _
      -- Wait: what about slots `≥ 4`? They are uninitialized until written, and `initSlotEnv` has `0#64` on `≥ 4`.
      -- Wait: if a program reads a slot `≥ 4` before writing it, its value in `envF` could differ from `0#64`!
      -- Let's check: does `RegMapRel` require `env s = 0#64` for uninitialized slots `≥ 4`?
      -- Wait: in our source programs, all slots `≥ 4` are written before read, OR wait: what if `validatePrologue` ONLY initializes slots `0..3`?
      -- Aha!! Look! If we want `RegMapRel` to hold for `initSlotEnv a0 a1 a2 a3` on ALL slots `0..numSlots-1` (without needing definite-initialization analysis), OR we check definite initialization — let's think which is cleaner!
      cases hl0 : plan.slotLocs[0]? with
      | none => rw [hl0] at hpro; dsimp only at hpro; cases hpro
      | some l0 =>
        cases hl1 : plan.slotLocs[1]? with
        | none => rw [hl0, hl1] at hpro; dsimp only at hpro; cases hpro
        | some l1 =>
          cases hl2 : plan.slotLocs[2]? with
          | none => rw [hl0, hl1, hl2] at hpro; dsimp only at hpro; cases hpro
          | some l2 =>
            cases hl3 : plan.slotLocs[3]? with
            | none => rw [hl0, hl1, hl2, hl3] at hpro; dsimp only at hpro; cases hpro
            | some l3 =>
              rw [hl0, hl1, hl2, hl3] at hpro; dsimp only at hpro
              cases hm0 : matchStoreSlot bytes pcA0 l0 .rdi with
              | none => rw [hm0] at hpro; dsimp only at hpro; cases hpro
              | some pcA1 =>
                rw [hm0] at hpro; dsimp only at hpro
                cases hm1 : matchStoreSlot bytes pcA1 l1 .rsi with
                | none => rw [hm1] at hpro; dsimp only at hpro; cases hpro
                | some pcA2 =>
                  rw [hm1] at hpro; dsimp only at hpro
                  cases hm2 : matchStoreSlot bytes pcA2 l2 .rdx with
                  | none => rw [hm2] at hpro; dsimp only at hpro; cases hpro
                  | some pcA3 =>
                    rw [hm2] at hpro; dsimp only at hpro
                    obtain ⟨fa0, stA1, heA1, hpcA1, hrsi1, hrdx1, hrcx1, hrelA1⟩ :=
                      hstoreArg hl0 (Or.inl rfl) hrelF (hpcF ▸ hm0)
                    obtain ⟨fa1, stA2, heA2, hpcA2, _, hrdx2, hrcx2, hrelA2⟩ :=
                      hstoreArg hl1 (Or.inr (Or.inl rfl)) hrelA1 (hpcA1 ▸ hm1)
                    obtain ⟨fa2, stA3, heA3, hpcA3, _, _, hrcx3, hrelA3⟩ :=
                      hstoreArg hl2 (Or.inr (Or.inr (Or.inl rfl))) hrelA2 (hpcA2 ▸ hm2)
                    obtain ⟨fa3, stA4, heA4, hpcA4, _, _, _, hrelA4⟩ :=
                      hstoreArg hl3 (Or.inr (Or.inr (Or.inr rfl))) hrelA3 (hpcA3 ▸ hpro)
                    have hval0 : stF.regs .rdi = a0 := hrdi
                    have hval1 : stA1.regs .rsi = a1 := by rw [hrsi1, hrsi]
                    have hval2 : stA2.regs .rdx = a2 := by rw [hrdx2, hrdx1, hrdx]
                    have hval3 : stA3.regs .rcx = a3 := by rw [hrcx3, hrcx2, hrcx1, hrcx]
                    rw [hval0, hval1, hval2, hval3] at hrelA4
                    refine ⟨fP + fF + fa0 + fa1 + fa2 + fa3, stA4,
                      updateSlot (updateSlot (updateSlot (updateSlot envF 0 a0) 1 a1) 2 a2) 3 a3,
                      execX86_compose _ _ _ _ _ _
                        (execX86_compose _ _ _ _ _ _
                          (execX86_compose _ _ _ _ _ _
                            (execX86_compose _ _ _ _ _ _
                              (execX86_compose _ _ _ _ _ _ heP heF) heA1) heA2) heA3) heA4,
                      hpcA4, ?_, hrelA4⟩
                    intro s hs
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                    rcases hs with rfl | rfl | rfl | rfl <;> rfl

/-- Soundness of definite-initialization checking: two slot environments agreeing on all
    slots in `defSet` produce identical post-memory and agree on all slots in `defOut`,
    and preserve `stmtHeapDisjoint`. -/
private theorem checkDefInit_agrees (rsp0 : BitVec 64) (totalStack : Nat) :
    ∀ (stmt : RegAllocStmt) (defSet defOut : List Nat) (env1 env2 : SlotEnv) (mem : Mem),
      checkDefInit defSet stmt = some defOut →
      (∀ s ∈ defSet, env1 s = env2 s) →
      (evalRegAllocStmt stmt env1 mem).2 = (evalRegAllocStmt stmt env2 mem).2 ∧
      (∀ s ∈ defOut, (evalRegAllocStmt stmt env1 mem).1 s = (evalRegAllocStmt stmt env2 mem).1 s) ∧
      (stmtHeapDisjoint rsp0 totalStack stmt env2 mem → stmtHeapDisjoint rsp0 totalStack stmt env1 mem) := by
  intro stmt
  induction stmt with
  | nop =>
    intro defSet defOut env1 env2 mem hchk hag
    dsimp only [checkDefInit] at hchk; injection hchk with h; subst h
    exact ⟨rfl, hag, id⟩
  | setConst dst imm =>
    intro defSet defOut env1 env2 mem hchk hag
    dsimp only [checkDefInit] at hchk; injection hchk with h; subst h
    refine ⟨rfl, ?_, id⟩
    intro s hs; simp only [List.mem_cons] at hs
    rcases hs with rfl | hs'
    · simp [evalRegAllocStmt, updateSlot]
    · unfold evalRegAllocStmt updateSlot; dsimp only; split
      · rfl
      · exact hag s hs'
  | copy dst src =>
    intro defSet defOut env1 env2 mem hchk hag
    dsimp only [checkDefInit] at hchk
    split at hchk
    · next hmem =>
      injection hchk with h; subst h
      have hsrc : env1 src = env2 src := hag src (List.contains_iff_mem.mp hmem)
      refine ⟨rfl, ?_, id⟩
      intro s hs; simp only [List.mem_cons] at hs
      rcases hs with rfl | hs'
      · simp [evalRegAllocStmt, updateSlot, hsrc]
      · unfold evalRegAllocStmt updateSlot; dsimp only; split
        · exact hsrc
        · exact hag s hs'
    · cases hchk
  | binOp op dst lhs rhs =>
    intro defSet defOut env1 env2 mem hchk hag
    dsimp only [checkDefInit] at hchk
    split at hchk
    · next hmem =>
      injection hchk with h; subst h
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hmem
      have hl : env1 lhs = env2 lhs := hag lhs hmem.1
      have hr : env1 rhs = env2 rhs := hag rhs hmem.2
      refine ⟨rfl, ?_, id⟩
      intro s hs; simp only [List.mem_cons] at hs
      rcases hs with rfl | hs'
      · simp [evalRegAllocStmt, updateSlot, hl, hr]
      · unfold evalRegAllocStmt updateSlot; dsimp only; split
        · rw [hl, hr]
        · exact hag s hs'
    · cases hchk
  | binOpImm op dst lhs imm =>
    intro defSet defOut env1 env2 mem hchk hag
    dsimp only [checkDefInit] at hchk
    split at hchk
    · next hmem =>
      injection hchk with h; subst h
      have hl : env1 lhs = env2 lhs := hag lhs (List.contains_iff_mem.mp hmem)
      refine ⟨rfl, ?_, id⟩
      intro s hs; simp only [List.mem_cons] at hs
      rcases hs with rfl | hs'
      · simp [evalRegAllocStmt, updateSlot, hl]
      · unfold evalRegAllocStmt updateSlot; dsimp only; split
        · rw [hl]
        · exact hag s hs'
    · cases hchk
  | load64 dst base idx =>
    intro defSet defOut env1 env2 mem hchk hag
    dsimp only [checkDefInit] at hchk
    split at hchk
    · next hmem =>
      injection hchk with h; subst h
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hmem
      have hb : env1 base = env2 base := hag base hmem.1
      have hi : env1 idx = env2 idx := hag idx hmem.2
      refine ⟨rfl, ?_, by simp [stmtHeapDisjoint, hb, hi]⟩
      intro s hs; simp only [List.mem_cons] at hs
      rcases hs with rfl | hs'
      · simp [evalRegAllocStmt, updateSlot, hb, hi]
      · unfold evalRegAllocStmt updateSlot; dsimp only; split
        · rw [hb, hi]
        · exact hag s hs'
    · cases hchk
  | store64 base idx val =>
    intro defSet defOut env1 env2 mem hchk hag
    dsimp only [checkDefInit] at hchk
    split at hchk
    · next hmem =>
      injection hchk with h; subst h
      simp only [Bool.and_eq_true, List.contains_iff_mem] at hmem
      have hb : env1 base = env2 base := hag base hmem.1.1
      have hi : env1 idx = env2 idx := hag idx hmem.1.2
      have hv : env1 val = env2 val := hag val hmem.2
      exact ⟨by simp [evalRegAllocStmt, hb, hi, hv], hag,
        by simp [stmtHeapDisjoint, hb, hi]⟩
    · cases hchk
  | ifNz cond t e iht ihe =>
    intro defSet defOut env1 env2 mem hchk hag
    dsimp only [checkDefInit] at hchk
    split at hchk
    · next hmem =>
      have hc : env1 cond = env2 cond := hag cond (List.contains_iff_mem.mp hmem)
      cases ht : checkDefInit defSet t with
      | none => rw [ht] at hchk; dsimp only at hchk; cases hchk
      | some dt =>
        cases he : checkDefInit defSet e with
        | none => rw [ht, he] at hchk; dsimp only at hchk; cases hchk
        | some de =>
          rw [ht, he] at hchk; injection hchk with h; subst h
          obtain ⟨hmt, hagt, hdt⟩ := iht defSet dt env1 env2 mem ht hag
          obtain ⟨hme, hage, hde⟩ := ihe defSet de env1 env2 mem he hag
          by_cases hnz : env2 cond != 0#64
          · refine ⟨by simpa [evalRegAllocStmt, hc, hnz] using hmt, ?_,
              by simpa [stmtHeapDisjoint, hc, hnz] using hdt⟩
            intro s hs
            simp only [List.mem_filter, List.contains_iff_mem] at hs
            simpa [evalRegAllocStmt, hc, hnz] using hagt s hs.1
          · refine ⟨by simpa [evalRegAllocStmt, hc, hnz] using hme, ?_,
              by simpa [stmtHeapDisjoint, hc, hnz] using hde⟩
            intro s hs
            simp only [List.mem_filter, List.contains_iff_mem] at hs
            simpa [evalRegAllocStmt, hc, hnz] using hage s hs.2
    · cases hchk
  | forLoop countSlot iterSlot body ihb =>
    intro defSet defOut env1 env2 mem hchk hag
    dsimp only [checkDefInit] at hchk
    split at hchk
    · next hmem =>
      cases hb : checkDefInit (iterSlot :: defSet) body with
      | none => rw [hb] at hchk; dsimp only at hchk; cases hchk
      | some dBody =>
        rw [hb] at hchk; injection hchk with h; subst h
        -- Note: `checkDefInit` is monotonic (`defSet ⊆ dBody`)!
        have hmono : ∀ (s : RegAllocStmt) (d1 d2 : List Nat),
            checkDefInit d1 s = some d2 → ∀ x ∈ d1, x ∈ d2 := by
          intro s
          induction s with
          | nop => intro d1 d2 hm x hx; dsimp only [checkDefInit] at hm; injection hm with h; exact h ▸ hx
          | setConst dst _ => intro d1 d2 hm x hx; dsimp only [checkDefInit] at hm; injection hm with h; rw [← h]; exact List.mem_cons_of_mem _ hx
          | copy dst _ =>
            intro d1 d2 hm x hx; dsimp only [checkDefInit] at hm
            split at hm
            · injection hm with h; rw [← h]; exact List.mem_cons_of_mem _ hx
            · cases hm
          | binOp _ dst _ _ =>
            intro d1 d2 hm x hx; dsimp only [checkDefInit] at hm
            split at hm
            · injection hm with h; rw [← h]; exact List.mem_cons_of_mem _ hx
            · cases hm
          | binOpImm _ dst _ _ =>
            intro d1 d2 hm x hx; dsimp only [checkDefInit] at hm
            split at hm
            · injection hm with h; rw [← h]; exact List.mem_cons_of_mem _ hx
            · cases hm
          | load64 dst _ _ =>
            intro d1 d2 hm x hx; dsimp only [checkDefInit] at hm
            split at hm
            · injection hm with h; rw [← h]; exact List.mem_cons_of_mem _ hx
            · cases hm
          | store64 _ _ _ =>
            intro d1 d2 hm x hx; dsimp only [checkDefInit] at hm
            split at hm
            · injection hm with h; exact h ▸ hx
            · cases hm
          | ifNz _ t e it ie =>
            intro d1 d2 hm x hx; dsimp only [checkDefInit] at hm
            split at hm
            · cases ht : checkDefInit d1 t with
              | none => rw [ht] at hm; dsimp only at hm; cases hm
              | some dt =>
                cases he : checkDefInit d1 e with
                | none => rw [ht, he] at hm; dsimp only at hm; cases hm
                | some de =>
                  rw [ht, he] at hm; injection hm with h; rw [← h]
                  simp only [List.mem_filter, List.contains_iff_mem]
                  exact ⟨it d1 dt ht x hx, ie d1 de he x hx⟩
            · cases hm
          | forLoop _ iter _ _ =>
            intro d1 d2 hm x hx; dsimp only [checkDefInit] at hm
            split at hm
            · cases hbo : checkDefInit (iter :: d1) _ with
              | none => rw [hbo] at hm; dsimp only at hm; cases hm
              | some _ => rw [hbo] at hm; injection hm with h; rw [← h]; exact List.mem_cons_of_mem _ hx
            · cases hm
          | seq s1 s2 i1 i2 =>
            intro d1 d2 hm x hx; dsimp only [checkDefInit] at hm
            cases h1 : checkDefInit d1 s1 with
            | none => rw [h1] at hm; dsimp only at hm; cases hm
            | some dm => rw [h1] at hm; exact i2 dm d2 hm x (i1 d1 dm h1 x hx)
        have hsub := hmono body (iterSlot :: defSet) dBody hb
        have hcnt : env1 countSlot = env2 countSlot := hag countSlot (List.contains_iff_mem.mp hmem)
        let stepFn := fun (i : BitVec 64) (e : SlotEnv) (m : Mem) =>
          let (e1, m1) := evalRegAllocStmt body e m
          (updateSlot e1 iterSlot (i + 1#64), m1)
        have hiterAg : ∀ (k base : Nat) (e1 e2 : SlotEnv) (m : Mem),
            (∀ s ∈ (iterSlot :: defSet), e1 s = e2 s) →
            (evalForIter stepFn base k e1 m).2 = (evalForIter stepFn base k e2 m).2 ∧
            (∀ s ∈ (iterSlot :: defSet), (evalForIter stepFn base k e1 m).1 s = (evalForIter stepFn base k e2 m).1 s) := by
          intro k
          induction k with
          | zero => intro base e1 e2 m ha; exact ⟨rfl, ha⟩
          | succ k ih =>
            intro base e1 e2 m ha
            unfold evalForIter
            obtain ⟨hm1, ha1, _⟩ := ihb (iterSlot :: defSet) dBody e1 e2 m hb ha
            have hmStep : (stepFn (BitVec.ofNat 64 base) e1 m).2 = (stepFn (BitVec.ofNat 64 base) e2 m).2 := hm1
            have haStep : ∀ s ∈ (iterSlot :: defSet),
                (stepFn (BitVec.ofNat 64 base) e1 m).1 s = (stepFn (BitVec.ofNat 64 base) e2 m).1 s := by
              intro s hs; dsimp only [stepFn]; unfold updateSlot; split
              · rfl
              · exact ha1 s (hsub s hs)
            dsimp only
            rw [hmStep]
            exact ih (base + 1) _ _ _ haStep
        have hinitAg : ∀ s ∈ (iterSlot :: defSet),
            updateSlot env1 iterSlot 0#64 s = updateSlot env2 iterSlot 0#64 s := by
          intro s hs; simp only [List.mem_cons] at hs
          rcases hs with rfl | hs'
          · simp [updateSlot]
          · unfold updateSlot; split
            · rfl
            · exact hag s hs'
        obtain ⟨hmFin, haFin⟩ := hiterAg (env2 countSlot).toNat 0
          (updateSlot env1 iterSlot 0#64) (updateSlot env2 iterSlot 0#64) mem hinitAg
        refine ⟨by simpa [evalRegAllocStmt, hcnt] using hmFin,
          by simpa [evalRegAllocStmt, hcnt] using haFin, ?_⟩
        intro hdj2 j hj
        have hdj2j := hdj2 j (by simpa [hcnt] using hj)
        obtain ⟨hmj, haj⟩ := hiterAg j 0 (updateSlot env1 iterSlot 0#64) (updateSlot env2 iterSlot 0#64) mem hinitAg
        obtain ⟨_, _, hdjB⟩ := ihb (iterSlot :: defSet) dBody
          (evalForIter stepFn 0 j (updateSlot env1 iterSlot 0#64) mem).1
          (evalForIter stepFn 0 j (updateSlot env2 iterSlot 0#64) mem).1
          (evalForIter stepFn 0 j (updateSlot env2 iterSlot 0#64) mem).2 hb haj
        dsimp only at hdj2j ⊢
        rw [hmj]
        exact hdjB hdj2j
    · cases hchk
  | seq s1 s2 ih1 ih2 =>
    intro defSet defOut env1 env2 mem hchk hag
    dsimp only [checkDefInit] at hchk
    cases h1 : checkDefInit defSet s1 with
    | none => rw [h1] at hchk; dsimp only at hchk; cases hchk
    | some d1 =>
      rw [h1] at hchk; dsimp only at hchk
      obtain ⟨hm1, ha1, hd1⟩ := ih1 defSet d1 env1 env2 mem h1 hag
      obtain ⟨hm2, ha2, hd2⟩ := ih2 d1 defOut
        (evalRegAllocStmt s1 env1 mem).1 (evalRegAllocStmt s1 env2 mem).1
        (evalRegAllocStmt s1 env2 mem).2 hchk ha1
      refine ⟨by dsimp only [evalRegAllocStmt]; rw [hm1]; exact hm2,
        by dsimp only [evalRegAllocStmt]; rw [hm1]; exact ha2, ?_⟩
      intro ⟨hdisj1, hdisj2⟩
      refine ⟨hd1 hdisj1, ?_⟩
      dsimp only [stmtHeapDisjoint] at hdisj2 ⊢
      rw [hm1]; exact hd2 hdisj2

/-- Epilogue soundness: materializes `env retSlot` into `rax`, releases frame, restores ALL
    System V AMD64 callee-saved registers (`rbx, rbp, r12..r15, rsp`), and executes `ret`. -/
private theorem validateEpilogue_sound {n : Nat} {plan : RegAllocPlan}
    (hwf : wfAllocPlan n plan = true) {bytes : List UInt8}
    {rsp0 rbp0 : BitVec 64} {initRegs : RegFile} {env : SlotEnv} {heapMem : Mem}
    {st : RegAllocState} (hrel : RegMapRel plan rsp0 rbp0 initRegs env heapMem st)
    {retSlot pcEnd : Nat}
    (hepi : validateEpilogue plan retSlot bytes st.pc = some pcEnd) :
    ∃ f stFinal, execX86 bytes f st = some stFinal ∧
      stFinal.halted = true ∧
      stFinal.regs .rax = env retSlot ∧
      (∀ a, ¬ inStackFrame rsp0 (planTotalStack plan) a → stFinal.mem a = heapMem a) ∧
      (∀ r, r.isSysVPreserved = true →
        stFinal.regs r = (if r == .rsp then rsp0 else if r == .rbp then rbp0 else initRegs r)) := by
  dsimp only [validateEpilogue] at hepi
  have hfbLe : plan.frameBytes ≤ 120 := by
    simp only [wfAllocPlan, Bool.and_eq_true, decide_eq_true_eq] at hwf; exact hwf.1.1.1.1.1.2
  cases hret : plan.slotLocs[retSlot]? with
  | none => rw [hret] at hepi; dsimp only at hepi; cases hepi
  | some retLoc =>
    rw [hret] at hepi; dsimp only at hepi
    cases h1 : matchLoadSlot bytes st.pc retLoc .rax with
    | none => rw [h1] at hepi; dsimp only at hepi; cases hepi
    | some pc1 =>
      rw [h1] at hepi; dsimp only at hepi
      obtain ⟨f1, st1, he1, hpc1, hrax1, hrel1⟩ :=
        matchLoadSlot_sound_scratch hwf hrel hret (by rfl : Gpr.rax.isScratch = true) h1
      -- Frame release step (`add rsp, frameBytes; pop rbp` when `frameBytes > 0`):
      have hframeRel : ∀ {pcPops : Nat},
          (if plan.frameBytes > 0 then
            match matchInst bytes pc1 (.aluRI8 .add .rsp (BitVec.ofNat 8 plan.frameBytes)) with
            | some pc2 => matchInst bytes pc2 (.popReg .rbp)
            | none => none
          else some pc1) = some pcPops →
          ∃ fF stF, execX86 bytes fF st1 = some stF ∧ stF.pc = pcPops ∧
            stF.mem = st1.mem ∧
            stF.regs .rax = env retSlot ∧
            stF.regs .rsp = rsp0 - BitVec.ofNat 64 (8 * plan.savedCalleeRegs.length) ∧
            stF.regs .rbp = rbp0 ∧
            (∀ r, r.isCalleeSaved = true → r ≠ .rbp → r ∉ plan.savedCalleeRegs → stF.regs r = initRegs r) ∧
            stF.halted = false := by
        intro pcPops hfr
        by_cases hfb : plan.frameBytes > 0
        · simp only [hfb, ↓reduceIte] at hfr
          cases h2 : matchInst bytes pc1 (.aluRI8 .add .rsp (BitVec.ofNat 8 plan.frameBytes)) with
          | none => rw [h2] at hfr; dsimp only at hfr; cases hfr
          | some pc2 =>
            rw [h2] at hfr; dsimp only at hfr
            obtain ⟨hb2, hp2⟩ := matchInst_spec h2
            obtain ⟨hb3, hp3⟩ := matchInst_spec hfr
            have he2 := execX86_step1 bytes st1 _ (.aluRI8 .add .rsp (BitVec.ofNat 8 plan.frameBytes)) trivial
              hrel1.2.2.2.2.2.2.2 (hpc1 ▸ hb2) rfl
            let st2 : RegAllocState :=
              { st1 with regs := updateReg st1.regs .rsp (st1.regs .rsp + BitVec.signExtend 64 (BitVec.ofNat 8 plan.frameBytes)),
                         pc := st1.pc + (encodeInst (.aluRI8 .add .rsp (BitVec.ofNat 8 plan.frameBytes))).length,
                         steps := st1.steps + 1 }
            have hpc2 : st2.pc = pc2 := by dsimp only [st2]; rw [hpc1, ← hp2]
            have hrsp2 : st2.regs .rsp = rsp0 - BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1)) := by
              have htotEq : planTotalStack plan = 8 * (plan.savedCalleeRegs.length + 1) + plan.frameBytes := by
                unfold planTotalStack; simp [hfb]; omega
              simp only [st2, updateReg_eq, hrel1.2.2.1, signExtend_ofNat_frameBytes hfbLe, htotEq]
              have hsum : BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1) + plan.frameBytes) =
                  BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1)) + BitVec.ofNat 64 plan.frameBytes := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]
              rw [hsum, ← BitVec.sub_sub, BitVec.sub_add_cancel]
            have he3 := execX86_step1 bytes st2 _ (.popReg .rbp) trivial hrel1.2.2.2.2.2.2.2 (hpc2 ▸ hb3) rfl
            let st3 : RegAllocState :=
              { st2 with regs := updateReg (updateReg st2.regs .rsp (st2.regs .rsp + 8#64)) .rbp (readMem64Le st2.mem (st2.regs .rsp)),
                         pc := st2.pc + (encodeInst (.popReg .rbp)).length, steps := st2.steps + 1 }
            refine ⟨1 + 1, st3, execX86_compose _ _ _ _ _ _ he2 he3, by dsimp only [st3]; rw [hpc2, ← hp3], rfl,
              by simp [st3, st2, updateReg, hrax1], ?_, ?_, ?_, hrel1.2.2.2.2.2.2.2⟩
            · simp only [st3, updateReg_ne _ _ (by decide : Gpr.rsp ≠ .rbp), updateReg_eq, hrsp2]
              have hsum : BitVec.ofNat 64 (8 * (plan.savedCalleeRegs.length + 1)) =
                  BitVec.ofNat 64 (8 * plan.savedCalleeRegs.length) + 8#64 := by
                apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod, Nat.mul_add]
              rw [hsum, ← BitVec.sub_sub, BitVec.sub_add_cancel]
            · simp only [st3, updateReg_eq, hrsp2]; exact hrel1.2.2.2.2.2.2.1 hfb
            · intro r hcs hne hnm
              have hneRsp : r ≠ .rsp := by cases r <;> simp_all [Gpr.isCalleeSaved]
              simp [st3, st2, updateReg_ne _ _ hne, updateReg_ne _ _ hneRsp, hrel1.2.2.2.2.1 r hcs hne hnm]
        · simp only [hfb, ↓reduceIte, Option.some.injEq] at hfr
          have htotEq : planTotalStack plan = 8 * plan.savedCalleeRegs.length := by simp [planTotalStack, hfb]
          refine ⟨0, st1, rfl, hpc1.trans hfr, rfl, hrax1,
            by simpa [htotEq] using hrel1.2.2.1,
            by simpa [hfb] using hrel1.2.2.2.1,
            hrel1.2.2.2.2.1, hrel1.2.2.2.2.2.2.2⟩
      generalize hfrDef : (if plan.frameBytes > 0 then
            match matchInst bytes pc1 (.aluRI8 .add .rsp (BitVec.ofNat 8 plan.frameBytes)) with
            | some pc2 => matchInst bytes pc2 (.popReg .rbp)
            | none => none
          else some pc1) = pcPops? at hepi
      cases pcPops? with
      | none => dsimp only at hepi; cases hepi
      | some pcPops =>
        dsimp only at hepi
        cases hpops : matchPopList bytes plan.savedCalleeRegs.reverse pcPops with
        | none => rw [hpops] at hepi; dsimp only at hepi; cases hepi
        | some pcRet =>
          rw [hpops] at hepi; dsimp only at hepi
          obtain ⟨fF, stF, heF, hpcF, hmemF, hraxF, hrspF, hrbpF, hunallocF, hnhF⟩ := hframeRel hfrDef
          -- `savedCalleeRegs.reverse` is duplicate-free and contains no `rsp` or `rbp` or `rax`
          have hrevNd : listNoDup plan.savedCalleeRegs.reverse = true := by
            have hndAppend : ∀ (as bs : List Gpr), listNoDup as = true → listNoDup bs = true →
                (∀ x, x ∈ as → x ∉ bs) → listNoDup (as ++ bs) = true := by
              intro as
              induction as with
              | nil => intro bs _ hbs _; exact hbs
              | cons a as ih =>
                intro bs ha hbs hdisj
                simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at ha
                simp only [List.cons_append, listNoDup, Bool.and_eq_true, Bool.not_eq_true']
                refine ⟨?_, ih bs ha.2 hbs (fun x hx => hdisj x (List.mem_cons_of_mem a hx))⟩
                cases hc : (as ++ bs).contains a with
                | false => rfl
                | true =>
                  have hm := List.mem_append.mp (List.contains_iff_mem.mp hc)
                  rcases hm with h1 | h2
                  · have := List.contains_iff_mem.mpr h1; rw [this] at ha; exact Bool.noConfusion ha.1
                  · exact False.elim (hdisj a (by simp) h2)
            have hndOrig : ∀ xs : List Gpr, listNoDup xs = true → listNoDup xs.reverse = true := by
              intro xs
              induction xs with
              | nil => intro _; rfl
              | cons a as ih =>
                intro h
                simp only [listNoDup, Bool.and_eq_true, Bool.not_eq_true'] at h
                rw [List.reverse_cons]
                apply hndAppend as.reverse [a] (ih h.2) rfl
                intro x hx hxa
                simp only [List.mem_singleton] at hxa; subst hxa
                have := List.contains_iff_mem.mpr (List.mem_reverse.mp hx)
                rw [this] at h; exact Bool.noConfusion h.1
            simp only [wfAllocPlan, Bool.and_eq_true] at hwf
            exact hndOrig _ hwf.1.1.2
          have hrevNeRsp : ∀ r ∈ plan.savedCalleeRegs.reverse, r ≠ .rsp := by
            intro r hr
            exact Gpr.allocatable_ne_rsp (wfAllocPlan_saved_props hwf (List.mem_reverse.mp hr)).1
          have hraxNotSaved : Gpr.rax ∉ plan.savedCalleeRegs.reverse := by
            intro hmem
            have ha := (wfAllocPlan_saved_props hwf (List.mem_reverse.mp hmem)).1
            simp [Gpr.isAllocatable] at ha
          have hrbpNotSaved : Gpr.rbp ∉ plan.savedCalleeRegs.reverse := by
            intro hmem
            have ha := (wfAllocPlan_saved_props hwf (List.mem_reverse.mp hmem)).1
            simp [Gpr.isAllocatable] at ha
          obtain ⟨fPop, stPop, hePop, hpcPop, hmemPop, hrspPop, hpopRegs, hpopKeep, hnhPop⟩ :=
            matchPopList_sound plan.savedCalleeRegs.reverse stF pcRet hrevNd hrevNeRsp hnhF (hpcF ▸ hpops)
          obtain ⟨hbRet, _⟩ := matchInst_spec hepi
          have heRet := execX86_step1 bytes stPop _ .ret trivial hnhPop (hpcPop ▸ hbRet) rfl
          refine ⟨f1 + fF + fPop + 1, _,
            execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ he1 heF) hePop) heRet,
            rfl, ?_, ?_, ?_⟩
          · -- `rax` preserved across pops and ret
            rw [hpopKeep .rax (by decide) hraxNotSaved, hraxF]
          · -- Memory unchanged since `st1`
            intro a hout
            rw [hmemPop, hmemF]
            exact hrel1.2.1 a hout
          · -- Every System V preserved register (`rbx, rbp, r12..r15, rsp`) restored!
            intro r hsysv
            by_cases hrsp : r = .rsp
            · subst hrsp
              simp only [beq_self_eq_true, ↓reduceIte]
              rw [hrspPop, hrspF, List.length_reverse, BitVec.sub_add_cancel]
            · by_cases hrbp : r = .rbp
              · subst hrbp
                simp only [beq_self_eq_true, ↓reduceIte, beq_false_of_ne (by decide : Gpr.rbp ≠ .rsp),
                  Bool.false_eq_true]
                rw [hpopKeep .rbp (by decide) hrbpNotSaved, hrbpF]
              · simp only [beq_false_of_ne hrsp, beq_false_of_ne hrbp, Bool.false_eq_true, ↓reduceIte]
                have hcs : r.isCalleeSaved = true := by
                  cases r <;> simp_all [Gpr.isSysVPreserved, Gpr.isCalleeSaved]
                by_cases hmem : r ∈ plan.savedCalleeRegs
                · -- Find index `idx` of `r` in `savedCalleeRegs`; in `reverse` it sits at `k - 1 - idx`!
                  obtain ⟨idx, hidxLt, hidxEq⟩ := List.mem_iff_getElem.mp hmem
                  let k := plan.savedCalleeRegs.length
                  let revIdx := k - 1 - idx
                  have hrevGet : plan.savedCalleeRegs.reverse[revIdx]? = some r := by
                    have hlt : revIdx < plan.savedCalleeRegs.reverse.length := by
                      rw [List.length_reverse]; omega
                    rw [List.getElem?_eq_getElem hlt, List.getElem_reverse]
                    congr 1
                    have hidx' : k - 1 - revIdx = idx := by omega
                    simpa [k, hidx'] using hidxEq
                  have hpopR := hpopRegs revIdx r hrevGet
                  rw [hpopR, hmemF, hrspF]
                  have haddrEq : rsp0 - BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 (8 * revIdx) =
                      rsp0 - BitVec.ofNat 64 (8 * (idx + 1)) := by
                    have hsum : BitVec.ofNat 64 (8 * k) =
                        BitVec.ofNat 64 (8 * (idx + 1)) + BitVec.ofNat 64 (8 * revIdx) := by
                      apply BitVec.eq_of_toNat_eq
                      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
                      rw [← Nat.add_mod]
                      congr 1; omega
                    rw [hsum, ← BitVec.sub_sub, BitVec.sub_add_cancel]
                  rw [haddrEq]
                  have horigGet : plan.savedCalleeRegs[idx]? = some r := by
                    rw [List.getElem?_eq_getElem hidxLt, hidxEq]
                  exact hrel1.2.2.2.2.2.1 idx r horigGet
                · have hnotRev : r ∉ plan.savedCalleeRegs.reverse := fun hm => hmem (List.mem_reverse.mp hm)
                  rw [hpopKeep r hrsp hnotRev]
                  exact hunallocF r hcs hrbp hmem

/-- **GENERAL REUSABLE SOUNDNESS THEOREM (`validateRegAllocProg_sound`)**:
    For ANY register allocation plan `plan`, ANY leaf `StoreWorld` program `prog`, and ANY
    raw x86-64 machine-code buffer `bytes` passing `validateRegAllocProg plan prog bytes = true`:
    executing `bytes` on `RegAllocState` from arbitrary initial registers/flags/memory
    terminates (`halted = true`) with:
    1. **Exact return value**: `stFinal.regs .rax = (evalRegAllocSource prog a0 a1 a2 a3 mem0).1`
    2. **Exact post-memory**: `∀ a, ¬ inStackFrame (initRegs .rsp) (planTotalStack plan) a → stFinal.mem a = (evalRegAllocSource prog a0 a1 a2 a3 mem0).2 a`
    3. **Full System V AMD64 ABI preservation**: `∀ r ∈ {rbx, rbp, r12, r13, r14, r15, rsp}, stFinal.regs r = initRegs r`! -/
theorem validateRegAllocProg_sound
    (plan : RegAllocPlan) (prog : RegAllocProg) (bytes : List UInt8)
    (hval : validateRegAllocProg plan prog bytes = true)
    (initRegs : RegFile) (initFlags : X86Flags)
    (a0 a1 a2 a3 : BitVec 64) (mem0 : Mem)
    (hdisj : stmtHeapDisjoint (initRegs .rsp) (planTotalStack plan) prog.body (initSlotEnv a0 a1 a2 a3) mem0) :
    ∃ fuel stFinal,
      execX86 bytes fuel (initMachineState initRegs initFlags a0 a1 a2 a3 mem0) = some stFinal ∧
      stFinal.halted = true ∧
      stFinal.regs .rax = (evalRegAllocSource prog a0 a1 a2 a3 mem0).1 ∧
      (∀ a, ¬ inStackFrame (initRegs .rsp) (planTotalStack plan) a →
        stFinal.mem a = (evalRegAllocSource prog a0 a1 a2 a3 mem0).2 a) ∧
      (∀ r, r.isSysVPreserved = true → stFinal.regs r = initRegs r) := by
  dsimp only [validateRegAllocProg] at hval
  cases hwf : wfAllocPlan prog.numSlots plan with
  | false => simp [hwf] at hval
  | true =>
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hval
    split at hval
    · exact Bool.noConfusion hval
    · cases hdef : checkDefInit [0, 1, 2, 3] prog.body with
      | none => rw [hdef] at hval; dsimp only at hval; exact Bool.noConfusion hval
      | some defOut =>
        rw [hdef] at hval; dsimp only at hval
        split at hval
        · exact Bool.noConfusion hval
        · next hretDef =>
          have hretIn : prog.retSlot ∈ defOut := by
            have hc : defOut.contains prog.retSlot = true := by
              cases h : defOut.contains prog.retSlot
              · simp_all
              · rfl
            exact List.contains_iff_mem.mp hc
          cases hpro : validatePrologue plan bytes with
          | none => rw [hpro] at hval; dsimp only at hval; exact Bool.noConfusion hval
          | some pcBody =>
            rw [hpro] at hval; dsimp only at hval
            cases hbody : validateStmt plan bytes prog.body pcBody with
            | none => rw [hbody] at hval; dsimp only at hval; cases hval
            | some pcEpi =>
              rw [hbody] at hval; dsimp only at hval
              cases hepi : validateEpilogue plan prog.retSlot bytes pcEpi with
              | none => rw [hepi] at hval; dsimp only at hval; exact Bool.noConfusion hval
              | some pcEnd =>
                rw [hepi] at hval; dsimp only at hval
                obtain ⟨fPro, stBody, env0, hePro, hpcBody, hag0, hrelBody⟩ :=
                  validatePrologue_sound hwf initRegs initFlags a0 a1 a2 a3 mem0 hpro
                obtain ⟨hmemAg, hslotAg, hdisj0⟩ :=
                  checkDefInit_agrees (initRegs .rsp) (planTotalStack plan)
                    prog.body [0, 1, 2, 3] defOut env0 (initSlotEnv a0 a1 a2 a3) mem0 hdef hag0
                obtain ⟨fBody, stEpi, heBody, hpcEpi, hrelEpi⟩ :=
                  validateStmt_sound hwf prog.body env0 mem0 stBody pcEpi hrelBody (hdisj0 hdisj) (hpcBody ▸ hbody)
                obtain ⟨fEpi, stFinal, heEpi, hhalt, hrax, hmemFin, hsysv⟩ :=
                  validateEpilogue_sound hwf hrelEpi (hpcEpi ▸ hepi)
                refine ⟨fPro + fBody + fEpi, stFinal,
                  execX86_compose _ _ _ _ _ _ (execX86_compose _ _ _ _ _ _ hePro heBody) heEpi,
                  hhalt, ?_, ?_, ?_⟩
                · unfold evalRegAllocSource
                  rw [hrax, hslotAg prog.retSlot hretIn]
                · intro a hout
                  unfold evalRegAllocSource
                  rw [hmemFin a hout, hmemAg]
                · intro r hr
                  have h := hsysv r hr
                  by_cases hrsp : r = .rsp
                  · subst hrsp; simpa using h
                  · by_cases hrbp : r = .rbp
                    · subst hrbp; simpa using h
                    · simpa [beq_false_of_ne hrsp, beq_false_of_ne hrbp] using h

/-- Corollary for zero-stack register-allocated kernels (`planTotalStack plan = 0`):
    produces **total byte-for-byte memory equality** `stFinal.mem = postMem` across all `2^64` addresses! -/
theorem validateRegAllocProg_sound_zero_stack
    (plan : RegAllocPlan) (prog : RegAllocProg) (bytes : List UInt8)
    (hval : validateRegAllocProg plan prog bytes = true)
    (hzero : planTotalStack plan = 0)
    (initRegs : RegFile) (initFlags : X86Flags)
    (a0 a1 a2 a3 : BitVec 64) (mem0 : Mem)
    (hdisj : stmtHeapDisjoint (initRegs .rsp) 0 prog.body (initSlotEnv a0 a1 a2 a3) mem0) :
    ∃ fuel stFinal,
      execX86 bytes fuel (initMachineState initRegs initFlags a0 a1 a2 a3 mem0) = some stFinal ∧
      stFinal.halted = true ∧
      stFinal.regs .rax = (evalRegAllocSource prog a0 a1 a2 a3 mem0).1 ∧
      stFinal.mem = (evalRegAllocSource prog a0 a1 a2 a3 mem0).2 ∧
      (∀ r, r.isSysVPreserved = true → stFinal.regs r = initRegs r) := by
  obtain ⟨fuel, stFinal, hexec, hhalt, hrax, hmem, hsysv⟩ :=
    validateRegAllocProg_sound plan prog bytes hval initRegs initFlags a0 a1 a2 a3 mem0 (hzero ▸ hdisj)
  refine ⟨fuel, stFinal, hexec, hhalt, hrax, ?_, hsysv⟩
  funext a
  exact hmem a (hzero ▸ inStackFrame_zero (initRegs .rsp) a)

/-! ## 6. Concrete Validated Register-Allocated OS Kernels & Fail-Closed Negative Controls -/

/-! ### Kernel 1: `cap_attenuate` (Zero-Spill, Zero-Callee-Save, 23-Byte Compact x86-64!) -/

/-- Portable capability attenuation spec: `rights' = rights & (mask & 0x1F)`. -/
def capAttenuateSpec (rights mask : BitVec 64) : BitVec 64 :=
  rights &&& (mask &&& 0x1F#64)

/-- Register-allocated source program for `cap_attenuate` (4 slots: `0=rights, 1=mask`). -/
def capAttenuateProg : RegAllocProg :=
  { numSlots := 4
    body := seqStmts [
      .binOpImm .band 1 1 0x1F#64,
      .binOp .band 0 0 1
    ]
    retSlot := 0 }

/-- Zero-spill, zero-callee-save register allocation plan (`r8..r11` caller-saved only). -/
def capAttenuatePlan : RegAllocPlan :=
  { slotLocs := [.reg .r8, .reg .r9, .reg .r10, .reg .r11]
    savedCalleeRegs := []
    frameBytes := 0 }

/-- Exact 23-byte register-allocated x86-64 machine code for `cap_attenuate`:
    ```
    49 89 f8       mov r8, rdi
    49 89 f1       mov r9, rsi
    49 89 d2       mov r10, rdx
    49 89 cb       mov r11, rcx
    49 83 e1 1f    and r9, 0x1f
    4d 21 c8       and r8, r9
    4c 89 c0       mov rax, r8
    c3             ret
    ``` -/
def capAttenuateBytes : List UInt8 :=
  [ 0x49, 0x89, 0xf8,
    0x49, 0x89, 0xf1,
    0x49, 0x89, 0xd2,
    0x49, 0x89, 0xcb,
    0x49, 0x83, 0xe1, 0x1f,
    0x4d, 0x21, 0xc8,
    0x4c, 0x89, 0xc0,
    0xc3 ]

theorem regalloc_cap_attenuate_validates :
    validateRegAllocProg capAttenuatePlan capAttenuateProg capAttenuateBytes = true := rfl

/-- Verified soundness of 23-byte register-allocated `cap_attenuate`:
    exact return `rights & (mask & 0x1F)`, monotone non-escalation, 5-bit mask bound,
    exact total memory invariance, and full System V AMD64 ABI preservation. -/
theorem regalloc_cap_attenuate_sound
    (initRegs : RegFile) (initFlags : X86Flags)
    (rights mask a2 a3 : BitVec 64) (mem0 : Mem) :
    ∃ fuel stFinal,
      execX86 capAttenuateBytes fuel (initMachineState initRegs initFlags rights mask a2 a3 mem0) = some stFinal ∧
      stFinal.halted = true ∧
      stFinal.regs .rax = capAttenuateSpec rights mask ∧
      (stFinal.regs .rax &&& ~~~rights) = 0#64 ∧
      (stFinal.regs .rax &&& ~~~0x1F#64) = 0#64 ∧
      stFinal.mem = mem0 ∧
      (∀ r, r.isSysVPreserved = true → stFinal.regs r = initRegs r) := by
  obtain ⟨fuel, stFinal, hexec, hhalt, hrax, hmem, hsysv⟩ :=
    validateRegAllocProg_sound_zero_stack capAttenuatePlan capAttenuateProg capAttenuateBytes
      regalloc_cap_attenuate_validates rfl initRegs initFlags rights mask a2 a3 mem0 (by trivial)
  have hspec : (evalRegAllocSource capAttenuateProg rights mask a2 a3 mem0).1 = capAttenuateSpec rights mask := by
    rfl
  have hmemEq : (evalRegAllocSource capAttenuateProg rights mask a2 a3 mem0).2 = mem0 := rfl
  refine ⟨fuel, stFinal, hexec, hhalt, hrax.trans hspec, ?_, ?_, hmem.trans hmemEq, hsysv⟩
  · rw [hrax, hspec]; unfold capAttenuateSpec
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true]
    cases rights.getLsbD i <;> simp
  · rw [hrax, hspec]; unfold capAttenuateSpec
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true]
    cases (0x1F#64 : BitVec 64).getLsbD i <;> simp

/-! ### Kernel 2: `sip_subsumption` (`c_new ⊑ c_old` with Callee-Saved `rbx, r12`) -/

/-- Error code `-19` (`E_HOTSWAP_ESCALATION`). -/
def errHotswapEscalation : BitVec 64 := 0xffffffffffffffed#64

/-- Portable SIP hot-swap directional subsumption predicate `c_new ⊑ c_old`. -/
def sipSubsumes (capsNew capsOld stackNew stackOld : BitVec 64) : Prop :=
  (capsNew &&& ~~~capsOld) = 0#64 ∧ stackNew.toNat ≤ stackOld.toNat

/-- Decidable spec returning `0` on `c_new ⊑ c_old` and `-19` on any escalation. -/
def sipSubsumptionSpec (capsNew capsOld stackNew stackOld : BitVec 64) : BitVec 64 :=
  if (capsNew &&& capsOld) == capsNew && decide (stackNew.toNat ≤ stackOld.toNat) then 0#64
  else errHotswapEscalation

/-- Source program for `sip_subsumption` (6 slots: `0..3` = args, `4` = tmp/cond, `5` = ret). -/
def sipSubsumptionProg : RegAllocProg :=
  { numSlots := 6
    body := seqStmts [
      .binOp .band 4 0 1,
      .binOp .eq 4 4 0,
      .binOp .ule 5 2 3,
      .binOp .band 4 4 5,
      .ifNz 4 (.setConst 5 0#64) (.setConst 5 errHotswapEscalation)
    ]
    retSlot := 5 }

/-- Allocation plan using 4 caller-saved regs (`r8..r11`) + 2 callee-saved regs (`rbx, r12`). -/
def sipSubsumptionPlan : RegAllocPlan :=
  { slotLocs := [.reg .r8, .reg .r9, .reg .r10, .reg .r11, .reg .rbx, .reg .r12]
    savedCalleeRegs := [.rbx, .r12]
    frameBytes := 0 }

/-- Real compact register-allocated x86-64 bytes for `sip_subsumption` (72 bytes, zero spills!). -/
def sipSubsumptionBytes : List UInt8 :=
  encodeInst (.pushReg .rbx) ++
  encodeInst (.pushReg .r12) ++
  encodeInst (.movRR .r8 .rdi) ++
  encodeInst (.movRR .r9 .rsi) ++
  encodeInst (.movRR .r10 .rdx) ++
  encodeInst (.movRR .r11 .rcx) ++
  -- slot4 (rbx) = slot0 (r8) & slot1 (r9)
  encodeInst (.movRR .rbx .r8) ++
  encodeInst (.aluRR .band .rbx .r9) ++
  -- slot4 (rbx) = (rbx == r8)
  encodeInst (.cmpRR .rbx .r8) ++
  encodeInst (.setccAl .eq) ++
  encodeInst (.movzxAl .rbx) ++
  -- slot5 (r12) = (r10 <=u r11)
  encodeInst (.cmpRR .r10 .r11) ++
  encodeInst (.setccAl .ule) ++
  encodeInst (.movzxAl .r12) ++
  -- slot4 (rbx) = rbx & r12
  encodeInst (.aluRR .band .rbx .r12) ++
  -- ifNz rbx { r12 := 0 } else { r12 := -19 }
  encodeInst (.testSelf .rbx) ++
  encodeInst (.jccRel32 .eq (BitVec.ofNat 32 8)) ++ -- then = xor r12d,r12d (3B) + jmp rel32 (5B) = 8B
  encodeInst (.xorSelf32 .r12) ++
  encodeInst (.jmpRel32 (BitVec.ofNat 32 7)) ++     -- else = mov r12, -19 (7B)
  encodeInst (.movImm32S .r12 (errHotswapEscalation.extractLsb' 0 32)) ++
  -- epilogue: mov rax, r12; pop r12; pop rbx; ret
  encodeInst (.movRR .rax .r12) ++
  encodeInst (.popReg .r12) ++
  encodeInst (.popReg .rbx) ++
  encodeInst .ret

theorem regalloc_sip_subsumption_validates :
    validateRegAllocProg sipSubsumptionPlan sipSubsumptionProg sipSubsumptionBytes = true := rfl

private theorem caps_and_eq_iff (a b : BitVec 64) :
    ((a &&& b) == a) = true ↔ (a &&& ~~~b) = 0#64 := by
  rw [beq_iff_eq]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi' := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true] at hi' ⊢
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hi' := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true] at hi' ⊢
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all

/-- Verified soundness of register-allocated `sip_subsumption` (`c_new ⊑ c_old`):
    exact `0` / `-19` decision, biconditional agreement with `sipSubsumes`,
    heap invariance, and full System V AMD64 ABI preservation (including `rbx` & `r12`!). -/
theorem regalloc_sip_subsumption_sound
    (initRegs : RegFile) (initFlags : X86Flags)
    (capsNew capsOld stackNew stackOld : BitVec 64) (mem0 : Mem) :
    ∃ fuel stFinal,
      execX86 sipSubsumptionBytes fuel
        (initMachineState initRegs initFlags capsNew capsOld stackNew stackOld mem0) = some stFinal ∧
      stFinal.halted = true ∧
      stFinal.regs .rax = sipSubsumptionSpec capsNew capsOld stackNew stackOld ∧
      (stFinal.regs .rax = 0#64 ↔ sipSubsumes capsNew capsOld stackNew stackOld) ∧
      (∀ a, ¬ inStackFrame (initRegs .rsp) 16 a → stFinal.mem a = mem0 a) ∧
      (∀ r, r.isSysVPreserved = true → stFinal.regs r = initRegs r) := by
  obtain ⟨fuel, stFinal, hexec, hhalt, hrax, hmem, hsysv⟩ :=
    validateRegAllocProg_sound sipSubsumptionPlan sipSubsumptionProg sipSubsumptionBytes
      regalloc_sip_subsumption_validates initRegs initFlags capsNew capsOld stackNew stackOld mem0
      (by simp [sipSubsumptionProg, seqStmts, stmtHeapDisjoint])
  have hspec : (evalRegAllocSource sipSubsumptionProg capsNew capsOld stackNew stackOld mem0).1 =
      sipSubsumptionSpec capsNew capsOld stackNew stackOld := by
    simp only [evalRegAllocSource, sipSubsumptionProg, seqStmts, evalRegAllocStmt, evalBinOp,
      updateSlot, initSlotEnv, sipSubsumptionSpec]
    cases h1 : ((capsNew &&& capsOld) == capsNew) <;>
    cases h2 : decide (stackNew.toNat ≤ stackOld.toNat) <;>
    simp [h1, h2, updateSlot]
  have hmemEq : (evalRegAllocSource sipSubsumptionProg capsNew capsOld stackNew stackOld mem0).2 = mem0 := by
    simp only [evalRegAllocSource, sipSubsumptionProg, seqStmts, evalRegAllocStmt, evalBinOp,
      updateSlot, initSlotEnv]
    cases h1 : ((capsNew &&& capsOld) == capsNew) <;>
    cases h2 : decide (stackNew.toNat ≤ stackOld.toNat) <;>
    simp [h1, h2]
  refine ⟨fuel, stFinal, hexec, hhalt, hrax.trans hspec, ?_, ?_, hsysv⟩
  · rw [hrax, hspec]; unfold sipSubsumptionSpec sipSubsumes
    cases h1 : ((capsNew &&& capsOld) == capsNew) <;>
    cases h2 : decide (stackNew.toNat ≤ stackOld.toNat)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; exact absurd h (by decide)
      · intro ⟨hc, _⟩; exact absurd ((caps_and_eq_iff capsNew capsOld).mpr hc) (by simp [h1])
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; exact absurd h (by decide)
      · intro ⟨hc, _⟩; exact absurd ((caps_and_eq_iff capsNew capsOld).mpr hc) (by simp [h1])
    · simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h; exact absurd h (by decide)
      · intro ⟨_, hs⟩; exact absurd (decide_eq_true hs) (by simp [h2])
    · simp only [Bool.true_and, ↓reduceIte, true_iff]
      exact ⟨(caps_and_eq_iff capsNew capsOld).mp h1, of_decide_eq_true h2⟩
  · intro a hout; rw [hmem a hout, hmemEq]

/-! ### Kernel 3: `mesh_delegate` (Hop-Bounded Attenuated Capability Delegation) -/

def meshCapDelegateBit : BitVec 64 := 0x10#64
def errCapDenied       : BitVec 64 := 0xffffffffffffffe2#64  -- -30
def errDelegationHops  : BitVec 64 := 0xffffffffffffffe0#64  -- -32

/-- Portable spec for `os_mesh_proto` hop-bounded attenuated capability delegation. -/
def meshDelegateSpec (parent req curHops : BitVec 64) : BitVec 64 :=
  if (parent &&& meshCapDelegateBit) == 0#64 then errCapDenied
  else if curHops.toNat ≥ 8 then errDelegationHops
  else parent &&& req

/-- Source program for `mesh_delegate` (6 slots: `0=parent, 1=req, 2=curHops, 3=unused, 4=cond, 5=ret`). -/
def meshDelegateProg : RegAllocProg :=
  { numSlots := 6
    body := seqStmts [
      .binOpImm .band 4 0 meshCapDelegateBit,
      .ifNz 4
        (seqStmts [
          .binOpImm .ult 4 2 8#64,
          .ifNz 4
            (.binOp .band 5 0 1)
            (.setConst 5 errDelegationHops)
        ])
        (.setConst 5 errCapDenied)
    ]
    retSlot := 5 }

/-- Allocation plan for `mesh_delegate` (`r8..r11, rbx, r12`, zero spills!). -/
def meshDelegatePlan : RegAllocPlan :=
  { slotLocs := [.reg .r8, .reg .r9, .reg .r10, .reg .r11, .reg .rbx, .reg .r12]
    savedCalleeRegs := [.rbx, .r12]
    frameBytes := 0 }

/-- Real compact register-allocated x86-64 bytes for `mesh_delegate` (81 bytes, zero spills!). -/
def meshDelegateBytes : List UInt8 :=
  let innerThen := encodeInst (.movRR .r12 .r8) ++ encodeInst (.aluRR .band .r12 .r9)          -- 6B
  let innerElse := encodeInst (.movImm32S .r12 (errDelegationHops.extractLsb' 0 32))           -- 7B
  let innerBlock :=
    encodeInst (.cmpRI8 .r10 8#8) ++
    encodeInst (.setccAl .ult) ++
    encodeInst (.movzxAl .rbx) ++
    encodeInst (.testSelf .rbx) ++
    encodeInst (.jccRel32 .eq (BitVec.ofNat 32 (innerThen.length + 5))) ++
    innerThen ++
    encodeInst (.jmpRel32 (BitVec.ofNat 32 innerElse.length)) ++
    innerElse
  let outerElse := encodeInst (.movImm32S .r12 (errCapDenied.extractLsb' 0 32))                -- 7B
  encodeInst (.pushReg .rbx) ++
  encodeInst (.pushReg .r12) ++
  encodeInst (.movRR .r8 .rdi) ++
  encodeInst (.movRR .r9 .rsi) ++
  encodeInst (.movRR .r10 .rdx) ++
  encodeInst (.movRR .r11 .rcx) ++
  encodeInst (.movRR .rbx .r8) ++
  encodeInst (.aluRI8 .band .rbx 0x10#8) ++
  encodeInst (.testSelf .rbx) ++
  encodeInst (.jccRel32 .eq (BitVec.ofNat 32 (innerBlock.length + 5))) ++
  innerBlock ++
  encodeInst (.jmpRel32 (BitVec.ofNat 32 outerElse.length)) ++
  outerElse ++
  encodeInst (.movRR .rax .r12) ++
  encodeInst (.popReg .r12) ++
  encodeInst (.popReg .rbx) ++
  encodeInst .ret

theorem regalloc_mesh_delegate_validates :
    validateRegAllocProg meshDelegatePlan meshDelegateProg meshDelegateBytes = true := rfl

/-- Verified soundness of register-allocated `mesh_delegate`:
    exact return `meshDelegateSpec parent req curHops`, strict attenuation + hop bound `< 8`
    on every granted delegation, heap invariance, and full System V AMD64 ABI preservation! -/
theorem regalloc_mesh_delegate_sound
    (initRegs : RegFile) (initFlags : X86Flags)
    (parent req curHops a3 : BitVec 64) (mem0 : Mem) :
    ∃ fuel stFinal,
      execX86 meshDelegateBytes fuel
        (initMachineState initRegs initFlags parent req curHops a3 mem0) = some stFinal ∧
      stFinal.halted = true ∧
      stFinal.regs .rax = meshDelegateSpec parent req curHops ∧
      ((parent &&& meshCapDelegateBit) ≠ 0#64 → curHops.toNat < 8 →
        (stFinal.regs .rax &&& ~~~parent) = 0#64 ∧
        (stFinal.regs .rax &&& ~~~req) = 0#64) ∧
      (∀ a, ¬ inStackFrame (initRegs .rsp) 16 a → stFinal.mem a = mem0 a) ∧
      (∀ r, r.isSysVPreserved = true → stFinal.regs r = initRegs r) := by
  have hdisj : stmtHeapDisjoint (initRegs .rsp) (planTotalStack meshDelegatePlan)
      meshDelegateProg.body (initSlotEnv parent req curHops a3) mem0 := by
    simp only [meshDelegateProg, seqStmts, stmtHeapDisjoint, evalRegAllocStmt, evalBinOp, updateSlot, initSlotEnv]
    refine ⟨trivial, ?_⟩
    by_cases h1 : parent &&& meshCapDelegateBit = 0#64
    · simp [h1]
    · by_cases h2 : curHops.toNat < 8 <;> simp [h1, h2]
  obtain ⟨fuel, stFinal, hexec, hhalt, hrax, hmem, hsysv⟩ :=
    validateRegAllocProg_sound meshDelegatePlan meshDelegateProg meshDelegateBytes
      regalloc_mesh_delegate_validates initRegs initFlags parent req curHops a3 mem0 hdisj
  have hspec : (evalRegAllocSource meshDelegateProg parent req curHops a3 mem0).1 =
      meshDelegateSpec parent req curHops := by
    simp only [evalRegAllocSource, meshDelegateProg, seqStmts, evalRegAllocStmt, evalBinOp,
      updateSlot, initSlotEnv, meshDelegateSpec]
    by_cases hdel : parent &&& meshCapDelegateBit = 0#64
    · simp [hdel, updateSlot]
    · by_cases hlt : curHops.toNat < 8
      · have hge : ¬ (curHops.toNat ≥ 8) := by omega
        simp [hdel, hlt, hge, updateSlot]
      · have hge : curHops.toNat ≥ 8 := by omega
        simp [hdel, hlt, hge, updateSlot]
  have hmemEq : (evalRegAllocSource meshDelegateProg parent req curHops a3 mem0).2 = mem0 := by
    simp only [evalRegAllocSource, meshDelegateProg, seqStmts, evalRegAllocStmt, evalBinOp,
      updateSlot, initSlotEnv]
    by_cases hdel : parent &&& meshCapDelegateBit = 0#64
    · simp [hdel]
    · by_cases hlt : curHops.toNat < 8 <;> simp [hdel, hlt]
  refine ⟨fuel, stFinal, hexec, hhalt, hrax.trans hspec, ?_, ?_, hsysv⟩
  · intro hdel hlt
    rw [hrax, hspec]; unfold meshDelegateSpec
    have hdelF : ((parent &&& meshCapDelegateBit) == 0#64) = false := beq_false_of_ne hdel
    have hgeF : ¬ (curHops.toNat ≥ 8) := by omega
    simp only [hdelF, Bool.false_eq_true, ↓reduceIte, hgeF]
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true]
      cases parent.getLsbD i <;> simp
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true]
      cases req.getLsbD i <;> simp
  · intro a hout; rw [hmem a hout, hmemEq]

/-! ### Kernel 4: `spill_loop_mem` (`[rbp - disp8]` Spill + `forLoop` + `[base + idx]` Memory!) -/

/-- Source program exercising `[rbp - 8]` spill slot, `forLoop`, and `[base + idx]` `load64`/`store64`:
    adds `count` (`a2`) times `1` to `acc` (stored in spilled slot 4 at `[rbp - 8]`),
    loads `mem[a0 + a1]`, adds `acc`, and stores back to `mem[a0 + a1]`, returning the stored word. -/
def spillLoopMemProg : RegAllocProg :=
  { numSlots := 6
    body := seqStmts [
      .load64 4 0 1,
      .forLoop 2 5 (.binOpImm .add 4 4 1#64),
      .store64 0 1 4
    ]
    retSlot := 4 }

/-- Allocation plan placing `acc` (slot 4) in `[rbp - 8]` spill slot (`frameBytes = 16`, `rbp` saved!). -/
def spillLoopMemPlan : RegAllocPlan :=
  { slotLocs := [.reg .r8, .reg .r9, .reg .r10, .reg .r11, .spill 8, .reg .rbx]
    savedCalleeRegs := [.rbx]
    frameBytes := 16 }

/-- Real register-allocated x86-64 bytes for `spill_loop_mem` (`[rbp - 8]` spill + `forLoop` + `[r8 + r9]`). -/
def spillLoopMemBytes : List UInt8 :=
  let loopBody :=
    encodeInst (.loadSpill .rax 8) ++
    encodeInst (.aluRI8 .add .rax 1#8) ++
    encodeInst (.storeSpill 8 .rax)
  let loopInc := encodeInst (.incReg .rbx)
  let loopJaeRel := loopBody.length + loopInc.length + 5
  let loopHeadLen := (encodeInst (.cmpRR .rbx .r10)).length + 6 + loopBody.length + loopInc.length + 5
  encodeInst (.pushReg .rbx) ++
  encodeInst (.pushReg .rbp) ++
  encodeInst (.movRR .rbp .rsp) ++
  encodeInst (.aluRI8 .sub .rsp 16#8) ++
  encodeInst (.movRR .r8 .rdi) ++
  encodeInst (.movRR .r9 .rsi) ++
  encodeInst (.movRR .r10 .rdx) ++
  encodeInst (.movRR .r11 .rcx) ++
  -- load64 slot4 ([rbp-8]) = [r8 + r9]
  encodeInst (.loadMemIdx .rax .r8 .r9) ++
  encodeInst (.storeSpill 8 .rax) ++
  -- forLoop count=r10, iter=rbx
  encodeInst (.xorSelf32 .rbx) ++
  encodeInst (.cmpRR .rbx .r10) ++
  encodeInst (.jccRel32 .uge (BitVec.ofNat 32 loopJaeRel)) ++
  loopBody ++
  loopInc ++
  encodeInst (.jmpRel32 (BitVec.ofInt 32 (-(loopHeadLen : Int)))) ++
  -- store64 [r8 + r9] = slot4 ([rbp-8])
  encodeInst (.loadSpill .rdx 8) ++
  encodeInst (.storeMemIdx .r8 .r9 .rdx) ++
  -- epilogue: mov rax, [rbp-8]; add rsp, 16; pop rbp; pop rbx; ret
  encodeInst (.loadSpill .rax 8) ++
  encodeInst (.aluRI8 .add .rsp 16#8) ++
  encodeInst (.popReg .rbp) ++
  encodeInst (.popReg .rbx) ++
  encodeInst .ret

theorem regalloc_spill_loop_mem_validates :
    validateRegAllocProg spillLoopMemPlan spillLoopMemProg spillLoopMemBytes = true := rfl

/-- Verified soundness of `[rbp - 8]`-spilled `forLoop` + `[base + idx]` memory kernel:
    exact return value, exact updated heap memory, and full System V ABI preservation
    (`rbx, rbp, r12..r15, rsp`)! -/
theorem regalloc_spill_loop_mem_sound
    (initRegs : RegFile) (initFlags : X86Flags)
    (base idx count a3 : BitVec 64) (mem0 : Mem)
    (hdisjAddr : ∀ k : Nat, k < 8 → ¬ inStackFrame (initRegs .rsp) 32 ((base + idx) + BitVec.ofNat 64 k)) :
    ∃ fuel stFinal,
      execX86 spillLoopMemBytes fuel
        (initMachineState initRegs initFlags base idx count a3 mem0) = some stFinal ∧
      stFinal.halted = true ∧
      stFinal.regs .rax = (evalRegAllocSource spillLoopMemProg base idx count a3 mem0).1 ∧
      (∀ a, ¬ inStackFrame (initRegs .rsp) 32 a →
        stFinal.mem a = (evalRegAllocSource spillLoopMemProg base idx count a3 mem0).2 a) ∧
      (∀ r, r.isSysVPreserved = true → stFinal.regs r = initRegs r) := by
  have hdisj : stmtHeapDisjoint (initRegs .rsp) (planTotalStack spillLoopMemPlan)
      spillLoopMemProg.body (initSlotEnv base idx count a3) mem0 := by
    have htot : planTotalStack spillLoopMemPlan = 32 := rfl
    rw [htot]
    unfold spillLoopMemProg seqStmts stmtHeapDisjoint
    refine ⟨hdisjAddr, ?_, ?_⟩
    · intro j _; trivial
    · have hpres : ∀ (s : Nat), s = 0 ∨ s = 1 →
          (evalRegAllocStmt (.forLoop 2 5 (.binOpImm .add 4 4 1#64))
            (updateSlot (initSlotEnv base idx count a3) 4
              (readMem64Le mem0 (initSlotEnv base idx count a3 0 + initSlotEnv base idx count a3 1)))
            mem0).1 s =
          initSlotEnv base idx count a3 s := by
        intro s hs
        rcases hs with rfl | rfl
        · rw [evalRegAllocStmt_preserves_unwritten _ 0 rfl]; rfl
        · rw [evalRegAllocStmt_preserves_unwritten _ 1 rfl]; rfl
      have h0 := hpres 0 (Or.inl rfl)
      have h1 := hpres 1 (Or.inr rfl)
      dsimp only [seqStmts, stmtHeapDisjoint]
      rw [h0, h1]
      exact hdisjAddr
  exact validateRegAllocProg_sound spillLoopMemPlan spillLoopMemProg spillLoopMemBytes
    regalloc_spill_loop_mem_validates initRegs initFlags base idx count a3 mem0 hdisj

/-! ### 4 Fail-Closed Negative Controls (`= false := rfl`) -/

/-- Negative Control (a): 1-bit opcode tamper in `capAttenuateBytes` (`and r8, r9` `0x21` -> `or r8, r9` `0x09` / `0x20`)
    is rejected fail-closed! -/
def capAttenuateBytesTampered : List UInt8 :=
  [ 0x49, 0x89, 0xf8,
    0x49, 0x89, 0xf1,
    0x49, 0x89, 0xd2,
    0x49, 0x89, 0xcb,
    0x49, 0x83, 0xe1, 0x1f,
    0x4d, 0x20, 0xc8,   -- 1-bit opcode flip (`0x21` -> `0x20`)!
    0x4c, 0x89, 0xc0,
    0xc3 ]

theorem regalloc_neg_opcode_tamper_rejected :
    validateRegAllocProg capAttenuatePlan capAttenuateProg capAttenuateBytesTampered = false := rfl

/-- Negative Control (b): aliasing register-color collision (slots 0 & 1 both assigned `.reg .r8`)
    is rejected fail-closed! -/
def capAttenuatePlanColorCollision : RegAllocPlan :=
  { slotLocs := [.reg .r8, .reg .r8, .reg .r10, .reg .r11]
    savedCalleeRegs := []
    frameBytes := 0 }

theorem regalloc_neg_color_collision_rejected :
    validateRegAllocProg capAttenuatePlanColorCollision capAttenuateProg capAttenuateBytes = false := rfl

/-- Negative Control (c): unclobbered callee-saved `r12` allocated to a slot without `push r12`/`pop r12`
    (missing from `savedCalleeRegs`) is rejected fail-closed! -/
def sipSubsumptionPlanMissingR12 : RegAllocPlan :=
  { slotLocs := [.reg .r8, .reg .r9, .reg .r10, .reg .r11, .reg .rbx, .reg .r12]
    savedCalleeRegs := [.rbx]   -- `r12` missing!
    frameBytes := 0 }

theorem regalloc_neg_missing_r12_save_rejected :
    validateRegAllocProg sipSubsumptionPlanMissingR12 sipSubsumptionProg sipSubsumptionBytes = false := rfl

/-- Negative Control (d): wrong destination register (`and r10, r9` `0x4d 0x21 0xca` instead of `and r8, r9` `0x4d 0x21 0xc8`)
    is rejected fail-closed! -/
def capAttenuateBytesWrongDst : List UInt8 :=
  [ 0x49, 0x89, 0xf8,
    0x49, 0x89, 0xf1,
    0x49, 0x89, 0xd2,
    0x49, 0x89, 0xcb,
    0x49, 0x83, 0xe1, 0x1f,
    0x4d, 0x21, 0xca,   -- wrong destination register (`r10` instead of `r8`)!
    0x4c, 0x89, 0xc0,
    0xc3 ]

theorem regalloc_neg_wrong_dst_reg_rejected :
    validateRegAllocProg capAttenuatePlan capAttenuateProg capAttenuateBytesWrongDst = false := rfl

end X86_64RegAllocSem

/-! ## 7. Mandatory Axiom Audit (`⊆ ["propext", "Classical.choice", "Quot.sound"]`) -/

#print axioms X86_64RegAllocSem.Gpr.ofEnc?_enc
#print axioms X86_64RegAllocSem.Gpr.ofExtLow3_eq
#print axioms X86_64RegAllocSem.updateReg_ne
#print axioms X86_64RegAllocSem.readMem64Le_writeMem64Le_eq
#print axioms X86_64RegAllocSem.writeMem64Le_outside
#print axioms X86_64RegAllocSem.readMem64Le_writeMem64Le_disjoint
#print axioms X86_64RegAllocSem.readMem64Le_congr
#print axioms X86_64RegAllocSem.decodePrefix_encodeInst
#print axioms X86_64RegAllocSem.listPrefixEq_true_iff
#print axioms X86_64RegAllocSem.decodeAt_encodeInst
#print axioms X86_64RegAllocSem.validateRegAllocProg_sound
#print axioms X86_64RegAllocSem.validateRegAllocProg_sound_zero_stack
#print axioms X86_64RegAllocSem.regalloc_cap_attenuate_validates
#print axioms X86_64RegAllocSem.regalloc_cap_attenuate_sound
#print axioms X86_64RegAllocSem.regalloc_sip_subsumption_validates
#print axioms X86_64RegAllocSem.regalloc_sip_subsumption_sound
#print axioms X86_64RegAllocSem.regalloc_mesh_delegate_validates
#print axioms X86_64RegAllocSem.regalloc_mesh_delegate_sound
#print axioms X86_64RegAllocSem.regalloc_spill_loop_mem_validates
#print axioms X86_64RegAllocSem.regalloc_spill_loop_mem_sound
#print axioms X86_64RegAllocSem.regalloc_neg_opcode_tamper_rejected
#print axioms X86_64RegAllocSem.regalloc_neg_color_collision_rejected
#print axioms X86_64RegAllocSem.regalloc_neg_missing_r12_save_rejected
#print axioms X86_64RegAllocSem.regalloc_neg_wrong_dst_reg_rejected

