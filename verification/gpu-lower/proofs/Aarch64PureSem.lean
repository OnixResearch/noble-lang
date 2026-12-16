/-!
# Formal Pure-Kernel Semantics & AAPCS64 Proofs for `aarch64` (`T1_NATIVE_BYTES`)

Standalone pure Lean 4.35 formalization (`0 sorryAx`, `0` native `bv_decide` axioms —
strictly `["propext", "Classical.choice", "Quot.sound"]` or subset) giving Noble a
**4th formally verified ISA (`aarch64` alongside `x86_64`, `riscv64`, `wasm32`)**:

1. **Real 32-bit `aarch64` Machine Decoder & Architectural Semantics**:
   - 31 general-purpose 64-bit registers (`x0..x30`) + dedicated `sp` + `pc` + `NZCV` flags +
     byte-addressed 64-bit `Mem` (little-endian 64-bit `LDR`/`STR`).
   - 32-bit fixed-width little-endian instruction fetch (`wordsToLeBytes`, `fetchWord32Le`)
     and bit-accurate ARMv8-A AArch64 decoder (`decodeA64`) covering real opcodes verified
     against `llvm-mc --triple=aarch64`:
     `ADD`/`SUB`/`SUBS`/`CMP` (register & immediate), `AND`/`ORR`/`EOR` (register & bitmask
     immediate), `LSL`/`LSR` (register & immediate `UBFM`), `MOVZ`/`MOVN`, `CSINC`/`CSET`,
     `B.EQ`/`B.NE`/`B.HI` (+ full `B.cond`), `CBZ`/`CBNZ`, 64-bit unsigned-offset `LDR`/`STR`,
     and `RET`.
   - AAPCS64 calling convention (`x0..x7` args/return, `x19..x28`, `x29 (fp)`, `x30 (lr)`,
     `sp` callee-saved preservation) and bounded fuel execution (`execA64`).
   - Honest OoO timing capability (`aarch64OooCaps`: `T1_NATIVE_BYTES`, step-count grades only).
2. **Verified ARM64 Machine-Word Programs Directly on Real 32-bit Encodings**:
   - `a64_cap_attenuate_sound`: `os_cap_arena` `attenuate(rights, mask) -> rights & (mask & 0x1F)`
     proving exact return `x0`, monotone non-escalation `(x0 &&& ~~~rights) = 0#64`,
     5-bit mask bound, exact step count (`3`), memory invariance, and AAPCS64 preservation.
   - `a64_mesh_delegate_sound`: `os_mesh_proto` hop-bounded capability delegation
     (checks `CAP_DELEGATE = 0x10` & `cur_hops < 8`, returns `parent & req` or `-30`/`-32`)
     proving exact return, strict attenuation (`child ⊆ parent ∧ child ⊆ req`),
     hop bound `≤ 8`, step bound `≤ 6`, memory invariance, and AAPCS64 preservation.
   - `a64_sip_subsumption_sound`: `os_sip_exec` directional hot-swap subsumption `c_new ⊑ c_old`
     (`caps_new ⊆ caps_old ∧ stack_new ≤ stack_old ∧ budget_new ≤ budget_old`)
     proving exact accept (`0`) / reject (`-19`), step bound `≤ 9`, memory invariance,
     and AAPCS64 preservation.
   - `a64_slot_update_select_sound`: 64-bit memory `LDR`/`STR` + `ADD`/`LSL`/`LSR`/`ORR`/`EOR`/`CMP`/`CSINC`/`RET`
     kernel proving exact little-endian 64-bit load/store semantics, frame preservation outside
     `[x0+16, x0+24)`, exact conditional selection result, exact step count (`10`), and
     AAPCS64 preservation.
3. **Fail-Closed Negative Controls**:
   - Tampered ARM64 opcode words rejected (`= false := rfl`).
   - Callee-saved `x19` clobber (`movz x19, #0`) rejected (`= false := rfl`).
   - Out-of-order `aarch64` exact cycle-WCET claim rejected (`¬ canClaimExactCycleWcet aarch64OooCaps`).
-/

namespace Aarch64PureSem

/-! ## 1. Honest Verification Tiers & Fabric Timing Capabilities -/

/-- Pluggable ISA / execution-fabric verification tiers. -/
inductive VerificationTier where
  | T1_NATIVE_BYTES
  | T1_RTL_HARDWARE
  | T2_PORTABLE_BYTECODE
  | T3_ACCEL_IR
  deriving DecidableEq, Repr

/-- Target execution fabrics spanning Noble's Hourglass Architecture. -/
inductive TargetFabric where
  | x86_64_ooo
  | aarch64_ooo
  | riscv64_inorder
  | fpga_rtl
  | wasm32_portable
  | gpu_ptx
  deriving DecidableEq, Repr

/-- Honest timing-grade capabilities per execution fabric. -/
structure TargetTimingCapabilities where
  fabric                 : TargetFabric
  tier                   : VerificationTier
  exactCycleWcetProvable : Bool
  stepCountGradeOnly     : Bool
  deriving DecidableEq, Repr

/-- `aarch64-ooo`: out-of-order superscalar ARM64 CPU; step-count grades only (no fake cycle-WCET). -/
def aarch64OooCaps : TargetTimingCapabilities :=
  { fabric := .aarch64_ooo
    tier := .T1_NATIVE_BYTES
    exactCycleWcetProvable := false
    stepCountGradeOnly := true }

/-- Predicate gating whether a fabric may legally attach an `exact_cycles_wcet` grade. -/
def canClaimExactCycleWcet (caps : TargetTimingCapabilities) : Prop :=
  caps.exactCycleWcetProvable = true

/-! ## 2. ARM64 Registers, Flags, Byte-Addressed Memory & Architectural State -/

/-- The 31 general-purpose 64-bit ARM64 registers (`x0..x30`). -/
abbrev A64Reg := Fin 31

/-- 5-bit ARM64 register encoding field (`0..30` = `x0..x30`, `31` = `xzr` or `sp` by context). -/
abbrev A64Reg5 := Fin 32

def regX0  : A64Reg := ⟨0,  by decide⟩
def regX1  : A64Reg := ⟨1,  by decide⟩
def regX2  : A64Reg := ⟨2,  by decide⟩
def regX3  : A64Reg := ⟨3,  by decide⟩
def regX4  : A64Reg := ⟨4,  by decide⟩
def regX5  : A64Reg := ⟨5,  by decide⟩
def regX6  : A64Reg := ⟨6,  by decide⟩
def regX7  : A64Reg := ⟨7,  by decide⟩
def regX8  : A64Reg := ⟨8,  by decide⟩
def regX9  : A64Reg := ⟨9,  by decide⟩
def regX10 : A64Reg := ⟨10, by decide⟩
def regX11 : A64Reg := ⟨11, by decide⟩
def regX12 : A64Reg := ⟨12, by decide⟩
def regX13 : A64Reg := ⟨13, by decide⟩
def regX14 : A64Reg := ⟨14, by decide⟩
def regX15 : A64Reg := ⟨15, by decide⟩
def regX16 : A64Reg := ⟨16, by decide⟩
def regX17 : A64Reg := ⟨17, by decide⟩
def regX18 : A64Reg := ⟨18, by decide⟩
def regX19 : A64Reg := ⟨19, by decide⟩
def regX20 : A64Reg := ⟨20, by decide⟩
def regX21 : A64Reg := ⟨21, by decide⟩
def regX22 : A64Reg := ⟨22, by decide⟩
def regX23 : A64Reg := ⟨23, by decide⟩
def regX24 : A64Reg := ⟨24, by decide⟩
def regX25 : A64Reg := ⟨25, by decide⟩
def regX26 : A64Reg := ⟨26, by decide⟩
def regX27 : A64Reg := ⟨27, by decide⟩
def regX28 : A64Reg := ⟨28, by decide⟩
def regX29 : A64Reg := ⟨29, by decide⟩ -- Frame pointer (fp)
def regX30 : A64Reg := ⟨30, by decide⟩ -- Link register (lr)

def regFp : A64Reg := regX29
def regLr : A64Reg := regX30

/-- All AAPCS64 callee-saved GPRs (`x19..x28`, `x29 (fp)`, `x30 (lr)`). `sp` is tracked separately. -/
def a64CalleeSavedRegs : List A64Reg :=
  [regX19, regX20, regX21, regX22, regX23, regX24, regX25, regX26, regX27, regX28, regX29, regX30]

/-- Total 64-bit register file over `x0..x30`. -/
abbrev A64RegFile := A64Reg → BitVec 64

/-- Flat 64-bit byte-addressed memory. -/
abbrev Mem := BitVec 64 → UInt8

/-- ARM64 `NZCV` condition flags updated by `SUBS`/`CMP`. -/
structure A64Flags where
  n : Bool
  z : Bool
  c : Bool
  v : Bool
  deriving DecidableEq, Repr

/-- Default cleared flags. -/
def A64Flags.zero : A64Flags :=
  { n := false, z := false, c := false, v := false }

/-- Full architectural state of the 64-bit ARM64 (`aarch64`) machine. -/
structure A64State where
  regs    : A64RegFile
  sp      : BitVec 64
  pc      : BitVec 64
  flags   : A64Flags
  mem     : Mem
  retAddr : BitVec 64
  steps   : Nat
  halted  : Bool

/-- Read a 5-bit register operand where `31` denotes `xzr` (`0#64`). -/
def readRegZ (regs : A64RegFile) (r : A64Reg5) : BitVec 64 :=
  if h : r.val < 31 then regs ⟨r.val, h⟩ else 0#64

/-- Read a 5-bit register operand where `31` denotes `sp`. -/
def readRegSp (regs : A64RegFile) (sp : BitVec 64) (r : A64Reg5) : BitVec 64 :=
  if h : r.val < 31 then regs ⟨r.val, h⟩ else sp

/-- Write a 5-bit register destination where `31` denotes `xzr` (discarded). -/
def writeRegZ (regs : A64RegFile) (r : A64Reg5) (v : BitVec 64) : A64RegFile :=
  if h : r.val < 31 then
    let target : A64Reg := ⟨r.val, h⟩
    fun r' => if r' == target then v else regs r'
  else regs

/-- Write a 5-bit register destination where `31` denotes `sp`. -/
def writeRegSp (regs : A64RegFile) (sp : BitVec 64) (r : A64Reg5) (v : BitVec 64) :
    A64RegFile × BitVec 64 :=
  if h : r.val < 31 then
    let target : A64Reg := ⟨r.val, h⟩
    (fun r' => if r' == target then v else regs r', sp)
  else (regs, v)

/-- Read an 8-byte little-endian 64-bit word from byte-addressed `mem`. -/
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

/-- Write an 8-byte little-endian 64-bit word into byte-addressed `mem`. -/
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

private theorem extract_zero_extend_8 (x : BitVec 8) :
    BitVec.zeroExtend 64 (UInt8.ofBitVec x).toBitVec = BitVec.zeroExtend 64 x := rfl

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
  simp only [readMem64Le, writeMem64Le, BitVec.add_zero, beq_self_eq_true,
    ↓reduceIte, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43, h50, h51, h52, h53, h54,
    h60, h61, h62, h63, h64, h65, h70, h71, h72, h73, h74, h75, h76, Bool.false_eq_true]
  exact byte_reassemble_64 val

theorem writeMem64Le_outside (mem : Mem) (addr val a : BitVec 64)
    (h : ∀ k : Nat, k < 8 → a ≠ addr + BitVec.ofNat 64 k) :
    writeMem64Le mem addr val a = mem a := by
  have h0 : (a == addr) = false := beq_false_of_ne (by simpa using h 0 (by omega))
  have h1 : (a == addr + 1#64) = false := beq_false_of_ne (h 1 (by omega))
  have h2 : (a == addr + 2#64) = false := beq_false_of_ne (h 2 (by omega))
  have h3 : (a == addr + 3#64) = false := beq_false_of_ne (h 3 (by omega))
  have h4 : (a == addr + 4#64) = false := beq_false_of_ne (h 4 (by omega))
  have h5 : (a == addr + 5#64) = false := beq_false_of_ne (h 5 (by omega))
  have h6 : (a == addr + 6#64) = false := beq_false_of_ne (h 6 (by omega))
  have h7 : (a == addr + 7#64) = false := beq_false_of_ne (h 7 (by omega))
  simp [writeMem64Le, h0, h1, h2, h3, h4, h5, h6, h7]

/-! ## 3. Real 32-bit ARM64 (`aarch64`) Instruction AST & Decoder -/

/-- ARM64 condition codes (`4`-bit `cond` field). -/
inductive A64Cond where
  | eq | ne | hs | lo | mi | pl | vs | vc | hi | ls | ge | lt | gt | le | al
  deriving DecidableEq, Repr

/-- Decode a 4-bit ARM64 condition code. -/
def decodeCond (c : BitVec 4) : Option A64Cond :=
  if c == 0x0#4 then some .eq
  else if c == 0x1#4 then some .ne
  else if c == 0x2#4 then some .hs
  else if c == 0x3#4 then some .lo
  else if c == 0x4#4 then some .mi
  else if c == 0x5#4 then some .pl
  else if c == 0x6#4 then some .vs
  else if c == 0x7#4 then some .vc
  else if c == 0x8#4 then some .hi
  else if c == 0x9#4 then some .ls
  else if c == 0xa#4 then some .ge
  else if c == 0xb#4 then some .lt
  else if c == 0xc#4 then some .gt
  else if c == 0xd#4 then some .le
  else if c == 0xe#4 then some .al
  else none

/-- Evaluate an ARM64 condition code against `NZCV` flags. -/
def evalCond (f : A64Flags) : A64Cond → Bool
  | .eq => f.z
  | .ne => !f.z
  | .hs => f.c
  | .lo => !f.c
  | .mi => f.n
  | .pl => !f.n
  | .vs => f.v
  | .vc => !f.v
  | .hi => f.c && !f.z
  | .ls => !f.c || f.z
  | .ge => f.n == f.v
  | .lt => f.n != f.v
  | .gt => !f.z && (f.n == f.v)
  | .le => f.z || (f.n != f.v)
  | .al => true

/-- Decoded 64-bit ARM64 (`aarch64`) instruction AST. -/
inductive A64Instr where
  | addReg  (rd rn rm : A64Reg5)
  | subReg  (rd rn rm : A64Reg5)
  | subsReg (rd rn rm : A64Reg5)            -- `CMP Xn, Xm` = `subsReg xzr Xn Xm`
  | addImm  (rd rn : A64Reg5) (imm12 : BitVec 12)
  | subImm  (rd rn : A64Reg5) (imm12 : BitVec 12)
  | subsImm (rd rn : A64Reg5) (imm12 : BitVec 12) -- `CMP Xn, #imm12` = `subsImm xzr Xn imm12`
  | andReg  (rd rn rm : A64Reg5)
  | orrReg  (rd rn rm : A64Reg5)
  | eorReg  (rd rn rm : A64Reg5)
  | andImm  (rd rn : A64Reg5) (imm : BitVec 64)
  | orrImm  (rd rn : A64Reg5) (imm : BitVec 64)
  | eorImm  (rd rn : A64Reg5) (imm : BitVec 64)
  | lslReg  (rd rn rm : A64Reg5)
  | lsrReg  (rd rn rm : A64Reg5)
  | lslImm  (rd rn : A64Reg5) (shamt : Nat)
  | lsrImm  (rd rn : A64Reg5) (shamt : Nat)
  | movz    (rd : A64Reg5) (imm16 : BitVec 16) (hw : Nat)
  | movn    (rd : A64Reg5) (imm16 : BitVec 16) (hw : Nat)
  | csinc   (rd rn rm : A64Reg5) (cond : A64Cond)
  | bCond   (cond : A64Cond) (imm19 : BitVec 19)
  | cbz     (rt : A64Reg5) (imm19 : BitVec 19)
  | cbnz    (rt : A64Reg5) (imm19 : BitVec 19)
  | ldrbU8  (rt rn : A64Reg5) (uimm12 : BitVec 12) -- `ldrb Wt, [Xn, #uimm12]` (1-byte zero-extended load)
  | ldrU64  (rt rn : A64Reg5) (uimm12 : BitVec 12) -- `ldr Xt, [Xn, #(uimm12 * 8)]`
  | strU64  (rt rn : A64Reg5) (uimm12 : BitVec 12) -- `str Xt, [Xn, #(uimm12 * 8)]`
  | ret     (rn : A64Reg5)                         -- `ret` = `ret x30`
  deriving DecidableEq, Repr

/-- Convert a 5-bit field to `A64Reg5`. -/
@[inline] def bv5ToReg5 (b : BitVec 5) : A64Reg5 := ⟨b.toNat, b.isLt⟩

/-- Decode a 64-bit ARM64 logical bitmask immediate (`N = 1`, `immr`, `imms < 63`). -/
def decodeBitMask64 (nBit : BitVec 1) (immr imms : BitVec 6) : Option (BitVec 64) :=
  if nBit == 1#1 then
    if imms.toNat < 63 then
      let ones : BitVec 64 := (1#64 <<< (imms.toNat + 1)) - 1#64
      let r := immr.toNat
      let rot : BitVec 64 :=
        if r == 0 then ones
        else (ones >>> r) ||| (ones <<< (64 - r))
      some rot
    else none
  else none

/-- Real 32-bit ARMv8-A AArch64 machine-word decoder (verified against `llvm-mc --triple=aarch64`). -/
def decodeA64 (w : UInt32) : Option A64Instr :=
  let bv : BitVec 32 := w.toBitVec
  let rd     := bv5ToReg5 (bv.extractLsb' 0 5)
  let rn     := bv5ToReg5 (bv.extractLsb' 5 5)
  let rm     := bv5ToReg5 (bv.extractLsb' 16 5)
  let imm12  := bv.extractLsb' 10 12
  let imm16  := bv.extractLsb' 5 16
  let imm19  := bv.extractLsb' 5 19
  let hw     := (bv.extractLsb' 21 2).toNat
  let top11  := bv.extractLsb' 21 11
  let top10  := bv.extractLsb' 22 10
  let top9   := bv.extractLsb' 23 9
  let top8   := bv.extractLsb' 24 8
  -- 1. RET (unconditional branch to register): 1101011 0 0 10 11111 000000 Rn 00000
  if (bv.extractLsb' 10 22) == 0x3597c0#22 && (bv.extractLsb' 0 5) == 0#5 then
    some (.ret rn)
  -- 2. Data-processing shifted register (64-bit, shift=00, imm6=0):
  --    ADD = 0x458, SUB = 0x658, SUBS/CMP = 0x758, AND = 0x450, ORR = 0x550, EOR = 0x650
  else if (bv.extractLsb' 10 6) == 0#6 && top11 == 0x458#11 then
    some (.addReg rd rn rm)
  else if (bv.extractLsb' 10 6) == 0#6 && top11 == 0x658#11 then
    some (.subReg rd rn rm)
  else if (bv.extractLsb' 10 6) == 0#6 && top11 == 0x758#11 then
    some (.subsReg rd rn rm)
  else if (bv.extractLsb' 10 6) == 0#6 && top11 == 0x450#11 then
    some (.andReg rd rn rm)
  else if (bv.extractLsb' 10 6) == 0#6 && top11 == 0x550#11 then
    some (.orrReg rd rn rm)
  else if (bv.extractLsb' 10 6) == 0#6 && top11 == 0x650#11 then
    some (.eorReg rd rn rm)
  -- 3. Add/Sub immediate (64-bit, sh=0): ADD = 0x244, SUB = 0x344, SUBS/CMP = 0x3c4
  else if top10 == 0x244#10 then
    some (.addImm rd rn imm12)
  else if top10 == 0x344#10 then
    some (.subImm rd rn imm12)
  else if top10 == 0x3c4#10 then
    some (.subsImm rd rn imm12)
  -- 4. Logical immediate (64-bit): AND = 0x124, ORR = 0x164, EOR = 0x1a4
  else if top9 == 0x124#9 then
    match decodeBitMask64 (bv.extractLsb' 22 1) (bv.extractLsb' 16 6) (bv.extractLsb' 10 6) with
    | some imm => some (.andImm rd rn imm)
    | none => none
  else if top9 == 0x164#9 then
    match decodeBitMask64 (bv.extractLsb' 22 1) (bv.extractLsb' 16 6) (bv.extractLsb' 10 6) with
    | some imm => some (.orrImm rd rn imm)
    | none => none
  else if top9 == 0x1a4#9 then
    match decodeBitMask64 (bv.extractLsb' 22 1) (bv.extractLsb' 16 6) (bv.extractLsb' 10 6) with
    | some imm => some (.eorImm rd rn imm)
    | none => none
  -- 5. Move wide immediate (64-bit): MOVZ = 0x1a5, MOVN = 0x125
  else if top9 == 0x1a5#9 then
    some (.movz rd imm16 hw)
  else if top9 == 0x125#9 then
    some (.movn rd imm16 hw)
  -- 6. UBFM (64-bit LSL / LSR immediate): top10 = 0x34d (sf=1, opc=10, 100110, N=1)
  else if top10 == 0x34d#10 then
    let immr := (bv.extractLsb' 16 6).toNat
    let imms := (bv.extractLsb' 10 6).toNat
    if imms == 63 then
      some (.lsrImm rd rn immr)
    else if imms + 1 == immr && immr > 0 then
      some (.lslImm rd rn (64 - immr))
    else none
  -- 7. Variable shifts (64-bit LSLV / LSRV): top11 = 0x4d6
  else if top11 == 0x4d6#11 && (bv.extractLsb' 10 6) == 0x08#6 then
    some (.lslReg rd rn rm)
  else if top11 == 0x4d6#11 && (bv.extractLsb' 10 6) == 0x09#6 then
    some (.lsrReg rd rn rm)
  -- 8. CSINC (64-bit): top11 = 0x4d4, bits [11:10] = 01
  else if top11 == 0x4d4#11 && (bv.extractLsb' 10 2) == 0x1#2 then
    match decodeCond (bv.extractLsb' 12 4) with
    | some c => some (.csinc rd rn rm c)
    | none => none
  -- 9. B.cond: top8 = 0x54, bit 4 = 0
  else if top8 == 0x54#8 && (bv.extractLsb' 4 1) == 0#1 then
    match decodeCond (bv.extractLsb' 0 4) with
    | some c => some (.bCond c imm19)
    | none => none
  -- 10. CBZ / CBNZ (64-bit): top8 = 0xb4 / 0xb5
  else if top8 == 0xb4#8 then
    some (.cbz rd imm19)
  else if top8 == 0xb5#8 then
    some (.cbnz rd imm19)
  -- 11. LDRB (8-bit) / LDR / STR (64-bit) unsigned offset: top10 = 0x0e5 / 0x3e5 / 0x3e4
  else if top10 == 0x0e5#10 then
    some (.ldrbU8 rd rn imm12)
  else if top10 == 0x3e5#10 then
    some (.ldrU64 rd rn imm12)
  else if top10 == 0x3e4#10 then
    some (.strU64 rd rn imm12)
  else
    none

/-- Encode a 32-bit machine word as 4 little-endian bytes. -/
def word32ToLeBytes (w : UInt32) : List UInt8 :=
  [ UInt8.ofNat (w.toNat &&& 0xff),
    UInt8.ofNat ((w.toNat >>> 8) &&& 0xff),
    UInt8.ofNat ((w.toNat >>> 16) &&& 0xff),
    UInt8.ofNat ((w.toNat >>> 24) &&& 0xff) ]

/-- Encode a `List UInt32` ARM64 program into exact little-endian machine bytes. -/
def wordsToLeBytes : List UInt32 → List UInt8
  | [] => []
  | w :: ws => word32ToLeBytes w ++ wordsToLeBytes ws

/-- Fetch a 32-bit little-endian word from raw machine bytes at 4-byte aligned offset `off`. -/
def fetchWord32Le (bytes : List UInt8) (off : Nat) : Option UInt32 :=
  if off % 4 != 0 then none
  else
    match bytes[off]?, bytes[off + 1]?, bytes[off + 2]?, bytes[off + 3]? with
    | some b0, some b1, some b2, some b3 =>
        some (UInt32.ofNat (b0.toNat ||| (b1.toNat <<< 8) ||| (b2.toNat <<< 16) ||| (b3.toNat <<< 24)))
    | _, _, _, _ => none

/-- Fetch and decode one 32-bit ARM64 instruction from raw machine bytes at byte offset `off`. -/
def fetchDecodeA64 (bytes : List UInt8) (off : Nat) : Option A64Instr :=
  match fetchWord32Le bytes off with
  | some w => decodeA64 w
  | none => none

/-! ## 4. Small-Step `aarch64` Execution Semantics & AAPCS64 Calling Convention -/

/-- Compute ARM64 `NZCV` flags for 64-bit subtraction `a - b` (`SUBS`/`CMP`). -/
def subFlags64 (a b : BitVec 64) : A64Flags :=
  let res := a - b
  { n := res.msb
    z := res == 0#64
    c := decide (a.toNat ≥ b.toNat)
    v := (a.msb != b.msb) && (res.msb != a.msb) }

/-- Signed 64-bit branch offset from 19-bit immediate (`signExtend(imm19 ++ 00)`). -/
def branchOffset19 (imm19 : BitVec 19) : BitVec 64 :=
  BitVec.signExtend 64 (imm19 ++ 0#2)

/-- Execute one decoded 64-bit ARM64 instruction on `st`. -/
def stepInstrA64 (st : A64State) (instr : A64Instr) : Option A64State :=
  match instr with
  | .addReg rd rn rm =>
      let v := readRegZ st.regs rn + readRegZ st.regs rm
      some { st with regs := writeRegZ st.regs rd v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .subReg rd rn rm =>
      let v := readRegZ st.regs rn - readRegZ st.regs rm
      some { st with regs := writeRegZ st.regs rd v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .subsReg rd rn rm =>
      let a := readRegZ st.regs rn
      let b := readRegZ st.regs rm
      let v := a - b
      some { st with regs := writeRegZ st.regs rd v, flags := subFlags64 a b,
                     pc := st.pc + 4#64, steps := st.steps + 1 }
  | .addImm rd rn imm12 =>
      let v := readRegSp st.regs st.sp rn + BitVec.zeroExtend 64 imm12
      let (regs', sp') := writeRegSp st.regs st.sp rd v
      some { st with regs := regs', sp := sp', pc := st.pc + 4#64, steps := st.steps + 1 }
  | .subImm rd rn imm12 =>
      let v := readRegSp st.regs st.sp rn - BitVec.zeroExtend 64 imm12
      let (regs', sp') := writeRegSp st.regs st.sp rd v
      some { st with regs := regs', sp := sp', pc := st.pc + 4#64, steps := st.steps + 1 }
  | .subsImm rd rn imm12 =>
      let a := readRegSp st.regs st.sp rn
      let b := BitVec.zeroExtend 64 imm12
      let v := a - b
      some { st with regs := writeRegZ st.regs rd v, flags := subFlags64 a b,
                     pc := st.pc + 4#64, steps := st.steps + 1 }
  | .andReg rd rn rm =>
      let v := readRegZ st.regs rn &&& readRegZ st.regs rm
      some { st with regs := writeRegZ st.regs rd v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .orrReg rd rn rm =>
      let v := readRegZ st.regs rn ||| readRegZ st.regs rm
      some { st with regs := writeRegZ st.regs rd v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .eorReg rd rn rm =>
      let v := readRegZ st.regs rn ^^^ readRegZ st.regs rm
      some { st with regs := writeRegZ st.regs rd v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .andImm rd rn imm =>
      let v := readRegZ st.regs rn &&& imm
      let (regs', sp') := writeRegSp st.regs st.sp rd v
      some { st with regs := regs', sp := sp', pc := st.pc + 4#64, steps := st.steps + 1 }
  | .orrImm rd rn imm =>
      let v := readRegZ st.regs rn ||| imm
      let (regs', sp') := writeRegSp st.regs st.sp rd v
      some { st with regs := regs', sp := sp', pc := st.pc + 4#64, steps := st.steps + 1 }
  | .eorImm rd rn imm =>
      let v := readRegZ st.regs rn ^^^ imm
      let (regs', sp') := writeRegSp st.regs st.sp rd v
      some { st with regs := regs', sp := sp', pc := st.pc + 4#64, steps := st.steps + 1 }
  | .lslReg rd rn rm =>
      let sh := (readRegZ st.regs rm).toNat % 64
      let v := readRegZ st.regs rn <<< sh
      some { st with regs := writeRegZ st.regs rd v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .lsrReg rd rn rm =>
      let sh := (readRegZ st.regs rm).toNat % 64
      let v := readRegZ st.regs rn >>> sh
      some { st with regs := writeRegZ st.regs rd v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .lslImm rd rn shamt =>
      let v := readRegZ st.regs rn <<< (shamt % 64)
      some { st with regs := writeRegZ st.regs rd v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .lsrImm rd rn shamt =>
      let v := readRegZ st.regs rn >>> (shamt % 64)
      some { st with regs := writeRegZ st.regs rd v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .movz rd imm16 hw =>
      let v := (BitVec.zeroExtend 64 imm16) <<< (hw * 16)
      some { st with regs := writeRegZ st.regs rd v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .movn rd imm16 hw =>
      let v := ~~~((BitVec.zeroExtend 64 imm16) <<< (hw * 16))
      some { st with regs := writeRegZ st.regs rd v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .csinc rd rn rm cond =>
      let v := if evalCond st.flags cond then readRegZ st.regs rn else readRegZ st.regs rm + 1#64
      some { st with regs := writeRegZ st.regs rd v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .bCond cond imm19 =>
      let npc := if evalCond st.flags cond then st.pc + branchOffset19 imm19 else st.pc + 4#64
      some { st with pc := npc, steps := st.steps + 1 }
  | .cbz rt imm19 =>
      let npc := if readRegZ st.regs rt == 0#64 then st.pc + branchOffset19 imm19 else st.pc + 4#64
      some { st with pc := npc, steps := st.steps + 1 }
  | .cbnz rt imm19 =>
      let npc := if readRegZ st.regs rt != 0#64 then st.pc + branchOffset19 imm19 else st.pc + 4#64
      some { st with pc := npc, steps := st.steps + 1 }
  | .ldrbU8 rt rn uimm12 =>
      let addr := readRegSp st.regs st.sp rn + BitVec.zeroExtend 64 uimm12
      let v := BitVec.zeroExtend 64 (st.mem addr).toBitVec
      some { st with regs := writeRegZ st.regs rt v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .ldrU64 rt rn uimm12 =>
      let addr := readRegSp st.regs st.sp rn + (BitVec.zeroExtend 64 uimm12 <<< 3)
      let v := readMem64Le st.mem addr
      some { st with regs := writeRegZ st.regs rt v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .strU64 rt rn uimm12 =>
      let addr := readRegSp st.regs st.sp rn + (BitVec.zeroExtend 64 uimm12 <<< 3)
      let v := readRegZ st.regs rt
      some { st with mem := writeMem64Le st.mem addr v, pc := st.pc + 4#64, steps := st.steps + 1 }
  | .ret rn =>
      let target := readRegZ st.regs rn
      let halted' := decide (target = st.retAddr)
      some { st with pc := target, halted := halted', steps := st.steps + 1 }

/-- Hardware memory permission authority modeling MMU / `PROT_NONE` guard-page read/write checks. -/
structure MemAuth where
  canRead  : BitVec 64 → Bool
  canWrite : BitVec 64 → Bool

/-- Unrestricted memory permission authority (agrees identically with unguarded `stepInstrA64`). -/
def MemAuth.allowAll : MemAuth :=
  { canRead := fun _ => true, canWrite := fun _ => true }

/-- Every byte in `[base, base + len)` is authorized for reading (`len` bytes). -/
def MemReadableRange (auth : MemAuth) (base : BitVec 64) (len : Nat) : Prop :=
  ∀ k : Nat, k < len → auth.canRead (base + BitVec.ofNat 64 k) = true

/-- Every byte in `[base, base + len)` is authorized for writing (`len` bytes). -/
def MemWritableRange (auth : MemAuth) (base : BitVec 64) (len : Nat) : Prop :=
  ∀ k : Nat, k < len → auth.canWrite (base + BitVec.ofNat 64 k) = true

/-- Executable check that all `len` bytes `[base, base + len)` are readable under `auth`. -/
def canReadRangeBool (auth : MemAuth) (base : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => canReadRangeBool auth base n && auth.canRead (base + BitVec.ofNat 64 n)

/-- Executable check that all `len` bytes `[base, base + len)` are writable under `auth`. -/
def canWriteRangeBool (auth : MemAuth) (base : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => canWriteRangeBool auth base n && auth.canWrite (base + BitVec.ofNat 64 n)

/-- Permission-checked ARM64 instruction step:
    - `.ldrbU8` checks strictly 1 byte (`auth.canRead addr`);
    - `.ldrU64` checks all 8 bytes (`canReadRangeBool auth addr 8`);
    - `.strU64` checks all 8 bytes (`canWriteRangeBool auth addr 8`);
    - non-memory instructions delegate directly to `stepInstrA64`. -/
def stepInstrA64Auth (auth : MemAuth) (st : A64State) (instr : A64Instr) : Option A64State :=
  match instr with
  | .ldrbU8 _ rn uimm12 =>
      let addr := readRegSp st.regs st.sp rn + BitVec.zeroExtend 64 uimm12
      if auth.canRead addr then stepInstrA64 st instr else none
  | .ldrU64 _ rn uimm12 =>
      let addr := readRegSp st.regs st.sp rn + (BitVec.zeroExtend 64 uimm12 <<< 3)
      if canReadRangeBool auth addr 8 then stepInstrA64 st instr else none
  | .strU64 _ rn uimm12 =>
      let addr := readRegSp st.regs st.sp rn + (BitVec.zeroExtend 64 uimm12 <<< 3)
      if canWriteRangeBool auth addr 8 then stepInstrA64 st instr else none
  | _ => stepInstrA64 st instr

/-- Fetch-decode-execute one permission-checked ARM64 step from raw machine bytes. -/
def stepOneA64Auth (auth : MemAuth) (bytes : List UInt8) (st : A64State) : Option A64State :=
  if st.halted then some st
  else
    match fetchDecodeA64 bytes st.pc.toNat with
    | some instr => stepInstrA64Auth auth st instr
    | none => none

/-- Bounded-fuel permission-checked ARM64 execution. -/
def execA64Auth (auth : MemAuth) (bytes : List UInt8) : Nat → A64State → Option A64State
  | 0, st => if st.halted then some st else none
  | fuel + 1, st =>
      if st.halted then some st
      else
        match stepOneA64Auth auth bytes st with
        | some st' => execA64Auth auth bytes fuel st'
        | none => none

theorem stepInstrA64Auth_allowAll (st : A64State) (instr : A64Instr) :
    stepInstrA64Auth MemAuth.allowAll st instr = stepInstrA64 st instr := by
  cases instr <;> rfl

theorem execA64Auth_step {auth : MemAuth} {bytes : List UInt8} {fuel : Nat} {st st' : A64State}
    (hh : st.halted = false) (hstep : stepOneA64Auth auth bytes st = some st') :
    execA64Auth auth bytes (fuel + 1) st = execA64Auth auth bytes fuel st' := by
  simp [execA64Auth, hh, hstep]

theorem execA64Auth_halted {auth : MemAuth} {bytes : List UInt8} {fuel : Nat} {st : A64State}
    (hh : st.halted = true) :
    execA64Auth auth bytes fuel st = some st := by
  cases fuel <;> simp [execA64Auth, hh]

/-- Fetch-decode-execute one ARM64 step from raw machine bytes. -/
def stepOneA64 (bytes : List UInt8) (st : A64State) : Option A64State :=
  if st.halted then some st
  else
    match fetchDecodeA64 bytes st.pc.toNat with
    | some instr => stepInstrA64 st instr
    | none => none

/-- Bounded-fuel ARM64 execution returning `some post` iff the program halts cleanly. -/
def execA64 (bytes : List UInt8) : Nat → A64State → Option A64State
  | 0, st => if st.halted then some st else none
  | fuel + 1, st =>
      if st.halted then some st
      else
        match stepOneA64 bytes st with
        | some st' => execA64 bytes fuel st'
        | none => none

theorem stepOneA64Auth_allowAll (bytes : List UInt8) (st : A64State) :
    stepOneA64Auth MemAuth.allowAll bytes st = stepOneA64 bytes st := by
  unfold stepOneA64Auth stepOneA64
  by_cases hh : st.halted = true
  · simp [hh]
  · simp only [hh]
    cases hdec : fetchDecodeA64 bytes st.pc.toNat with
    | none => rfl
    | some instr => exact stepInstrA64Auth_allowAll st instr

theorem execA64Auth_allowAll (bytes : List UInt8) :
    ∀ (fuel : Nat) (st : A64State),
      execA64Auth MemAuth.allowAll bytes fuel st = execA64 bytes fuel st
  | 0, _ => rfl
  | fuel + 1, st => by
      unfold execA64Auth execA64
      by_cases hh : st.halted = true
      · simp [hh]
      · simp only [hh, stepOneA64Auth_allowAll]
        cases stepOneA64 bytes st with
        | none => rfl
        | some st' => exact execA64Auth_allowAll bytes fuel st'

/-- AAPCS64 ABI entry state (`pc = 0`, `x30 = retAddr`, arbitrary `sp`, `x0..x30`, `mem`). -/
structure A64AbiInit where
  regs    : A64RegFile
  sp      : BitVec 64
  mem     : Mem
  retAddr : BitVec 64

/-- Construct initial `A64State` from AAPCS64 ABI entry. -/
def initA64State (init : A64AbiInit) : A64State :=
  { regs    := init.regs
    sp      := init.sp
    pc      := 0#64
    flags   := A64Flags.zero
    mem     := init.mem
    retAddr := init.retAddr
    steps   := 0
    halted  := false }

/-- AAPCS64 entry precondition (`lr = x30 = retAddr`). -/
def a64AbiPrecond (init : A64AbiInit) : Prop :=
  init.regs regLr = init.retAddr

/-- Strict AAPCS64 callee-saved register & stack-pointer preservation (`x19..x28`, `x29`, `x30`, `sp`). -/
def a64CalleeSavedPreserved (init : A64AbiInit) (post : A64State) : Prop :=
  (∀ r ∈ a64CalleeSavedRegs, post.regs r = init.regs r) ∧ post.sp = init.sp

/-- Execute an ARM64 machine-byte program under the AAPCS64 ABI with step budget `fuel`. -/
def execA64Abi (bytes : List UInt8) (fuel : Nat) (init : A64AbiInit) : Option A64State :=
  execA64 bytes fuel (initA64State init)

/-- Execute an ARM64 machine-byte program under the AAPCS64 ABI with hardware memory permission
    authority `auth` and step budget `fuel`. -/
def execA64AbiAuth (auth : MemAuth) (bytes : List UInt8) (fuel : Nat) (init : A64AbiInit) :
    Option A64State :=
  execA64Auth auth bytes fuel (initA64State init)

theorem execA64AbiAuth_allowAll (bytes : List UInt8) (fuel : Nat) (init : A64AbiInit) :
    execA64AbiAuth MemAuth.allowAll bytes fuel init = execA64Abi bytes fuel init :=
  execA64Auth_allowAll bytes fuel (initA64State init)

/-! ## 5. Static ARM64 Machine-Word Validator (Caller-Saved Leaf Discipline) -/

/-- Returns `true` iff destination 5-bit register `r` is caller-saved (`x0..x17`) or `xzr` (`31`). -/
def isCallerSavedOrZr (r : A64Reg5) : Bool :=
  r.val < 18 || r.val == 31

/-- Returns `true` iff destination 5-bit register `r` is strictly caller-saved (`x0..x17`, not `sp`). -/
def isCallerSavedNotSp (r : A64Reg5) : Bool :=
  r.val < 18

/-- Check that a decoded ARM64 instruction writes ONLY caller-saved registers (never `x18..x30`/`sp`). -/
def instrPreservesCalleeSaved : A64Instr → Bool
  | .addReg rd _ _     => isCallerSavedOrZr rd
  | .subReg rd _ _     => isCallerSavedOrZr rd
  | .subsReg rd _ _    => isCallerSavedOrZr rd
  | .addImm rd _ _     => isCallerSavedNotSp rd
  | .subImm rd _ _     => isCallerSavedNotSp rd
  | .subsImm rd _ _    => isCallerSavedOrZr rd
  | .andReg rd _ _     => isCallerSavedOrZr rd
  | .orrReg rd _ _     => isCallerSavedOrZr rd
  | .eorReg rd _ _     => isCallerSavedOrZr rd
  | .andImm rd _ _     => isCallerSavedNotSp rd
  | .orrImm rd _ _     => isCallerSavedNotSp rd
  | .eorImm rd _ _     => isCallerSavedNotSp rd
  | .lslReg rd _ _     => isCallerSavedOrZr rd
  | .lsrReg rd _ _     => isCallerSavedOrZr rd
  | .lslImm rd _ _     => isCallerSavedOrZr rd
  | .lsrImm rd _ _     => isCallerSavedOrZr rd
  | .movz rd _ _       => isCallerSavedOrZr rd
  | .movn rd _ _       => isCallerSavedOrZr rd
  | .csinc rd _ _ _    => isCallerSavedOrZr rd
  | .bCond _ _         => true
  | .cbz _ _           => true
  | .cbnz _ _          => true
  | .ldrbU8 rt _ _     => isCallerSavedOrZr rt
  | .ldrU64 rt _ _     => isCallerSavedOrZr rt
  | .strU64 _ _ _      => true
  | .ret _             => true

/-- Validate that a sequence of 32-bit ARM64 machine words is non-empty, decodes cleanly
    under `decodeA64`, and obeys AAPCS64 leaf caller-saved register discipline. -/
def validateA64Words (words : List UInt32) : Bool :=
  !words.isEmpty &&
  words.all fun w =>
    match decodeA64 w with
    | some instr => instrPreservesCalleeSaved instr
    | none => false

/-! ## 6. Helper Lemmas for Modular 8 MiB `nanoda_bin` Proof Factoring -/

private theorem readRegZ_0  (regs : A64RegFile) : readRegZ regs ⟨0, by decide⟩  = regs regX0 := rfl
private theorem readRegZ_1  (regs : A64RegFile) : readRegZ regs ⟨1, by decide⟩  = regs regX1 := rfl
private theorem readRegZ_2  (regs : A64RegFile) : readRegZ regs ⟨2, by decide⟩  = regs regX2 := rfl
private theorem readRegZ_3  (regs : A64RegFile) : readRegZ regs ⟨3, by decide⟩  = regs regX3 := rfl
private theorem readRegZ_4  (regs : A64RegFile) : readRegZ regs ⟨4, by decide⟩  = regs regX4 := rfl
private theorem readRegZ_5  (regs : A64RegFile) : readRegZ regs ⟨5, by decide⟩  = regs regX5 := rfl
private theorem readRegZ_6  (regs : A64RegFile) : readRegZ regs ⟨6, by decide⟩  = regs regX6 := rfl
private theorem readRegZ_30 (regs : A64RegFile) : readRegZ regs ⟨30, by decide⟩ = regs regLr := rfl
private theorem readRegZ_31 (regs : A64RegFile) : readRegZ regs ⟨31, by decide⟩ = 0#64 := rfl

private theorem readRegSp_0 (regs : A64RegFile) (sp : BitVec 64) : readRegSp regs sp ⟨0, by decide⟩ = regs regX0 := rfl
private theorem readRegSp_2 (regs : A64RegFile) (sp : BitVec 64) : readRegSp regs sp ⟨2, by decide⟩ = regs regX2 := rfl

private theorem writeRegZ_eq {regs : A64RegFile} {n : Nat} (h : n < 31) (v : BitVec 64) :
    writeRegZ regs ⟨n, by omega⟩ v ⟨n, h⟩ = v := by
  simp [writeRegZ, h]

private theorem writeRegZ_ne {regs : A64RegFile} {n : Nat} (hn : n < 31) (v : BitVec 64)
    (r' : A64Reg) (hne : r'.val ≠ n) :
    writeRegZ regs ⟨n, by omega⟩ v r' = regs r' := by
  simp only [writeRegZ, hn, ↓reduceDIte]
  have hne' : (r' == (⟨n, hn⟩ : A64Reg)) = false := by
    apply beq_false_of_ne
    intro heq
    exact hne (congrArg Fin.val heq)
  simp [hne']

private theorem writeRegZ_31 (regs : A64RegFile) (v : BitVec 64) :
    writeRegZ regs ⟨31, by decide⟩ v = regs := rfl

private theorem writeRegSp_lt {regs : A64RegFile} {sp : BitVec 64} {n : Nat} (h : n < 31)
    (v : BitVec 64) :
    writeRegSp regs sp ⟨n, by omega⟩ v = (writeRegZ regs ⟨n, by omega⟩ v, sp) := by
  simp [writeRegSp, writeRegZ, h]

private theorem cs_writeZ {init : A64AbiInit} {regs : A64RegFile}
    (hpres : ∀ s ∈ a64CalleeSavedRegs, regs s = init.regs s)
    (n : Nat) (hn : n < 18) (v : BitVec 64) :
    ∀ s ∈ a64CalleeSavedRegs, writeRegZ regs ⟨n, by omega⟩ v s = init.regs s := by
  intro s hs
  have hge : 19 ≤ s.val := by
    simp only [a64CalleeSavedRegs, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  rw [writeRegZ_ne (by omega) v s (by omega)]
  exact hpres s hs

private theorem execA64_step {bytes : List UInt8} {fuel : Nat} {st st' : A64State}
    (hnh : st.halted = false) (hstep : stepOneA64 bytes st = some st') :
    execA64 bytes (fuel + 1) st = execA64 bytes fuel st' := by
  simp [execA64, hnh, hstep]

private theorem execA64_halted {bytes : List UInt8} {fuel : Nat} {st : A64State}
    (hh : st.halted = true) :
    execA64 bytes fuel st = some st := by
  cases fuel <;> simp [execA64, hh]

private theorem bv_and_not_self_l (a b : BitVec 64) : (a &&& b) &&& ~~~a = 0#64 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
  cases a[i]'hi <;> simp

private theorem bv_and_not_self_r (a b : BitVec 64) : (a &&& b) &&& ~~~b = 0#64 := by
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero]
  cases b[i]'hi <;> simp

/-! ## 7. Kernel 1: `a64_cap_attenuate` (`os_cap_arena` Attenuation) -/

/-- Portable target-agnostic spec for `os_cap_arena` capability attenuation:
    `attenuate(rights, mask) = rights & (mask & 0x1F)`. -/
def capAttenuateSpec (rights mask : BitVec 64) : BitVec 64 :=
  rights &&& (mask &&& 0x1f#64)

/-- Real 32-bit ARM64 machine words for `a64_cap_attenuate` (3 words = 12 bytes,
    verified against `llvm-mc --triple=aarch64`):
    - `0x00`: `and x1, x1, #0x1f`  (`0x92401021`)
    - `0x04`: `and x0, x0, x1`     (`0x8a010000`)
    - `0x08`: `ret`                (`0xd65f03c0`) -/
def a64_cap_attenuate_words : List UInt32 :=
  [ 0x92401021, -- 0x00: and x1, x1, #0x1f
    0x8a010000, -- 0x04: and x0, x0, x1
    0xd65f03c0  -- 0x08: ret
  ]

def a64_cap_attenuate_bytes : List UInt8 :=
  wordsToLeBytes a64_cap_attenuate_words

private theorem cap_dec_0 : fetchDecodeA64 a64_cap_attenuate_bytes 0 =
    some (.andImm ⟨1, by decide⟩ ⟨1, by decide⟩ 0x1f#64) := rfl
private theorem cap_dec_4 : fetchDecodeA64 a64_cap_attenuate_bytes 4 =
    some (.andReg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem cap_dec_8 : fetchDecodeA64 a64_cap_attenuate_bytes 8 =
    some (.ret ⟨30, by decide⟩) := rfl

/-- End-to-end ARM64 proof for `os_cap_arena` capability attenuation directly on its
    3 real 32-bit ARM64 machine words (`12` bytes):
    - Exact return value `x0 = rights &&& (mask &&& 0x1F#64)`
    - Monotone non-escalation: `(x0 &&& ~~~rights) = 0#64`
    - 5-bit rights mask invariant: `(x0 &&& ~~~0x1F#64) = 0#64`
    - Exact step count (`3`), read-only memory invariance, and AAPCS64 preservation. -/
theorem a64_cap_attenuate_sound (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 3 ≤ fuel) :
    ∃ post,
      execA64Abi a64_cap_attenuate_bytes fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = capAttenuateSpec (init.regs regX0) (init.regs regX1) ∧
      (post.regs regX0 &&& ~~~(init.regs regX0)) = 0#64 ∧
      (post.regs regX0 &&& ~~~0x1f#64) = 0#64 ∧
      post.steps = 3 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
  unfold execA64Abi initA64State
  -- Step 1: 0x00: and x1, x1, #0x1f
  have hs0 : stepOneA64 a64_cap_attenuate_bytes
      { regs := init.regs, sp := init.sp, pc := 0#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 0, halted := false } =
      some { regs := writeRegZ init.regs ⟨1, by decide⟩ (init.regs regX1 &&& 0x1f#64),
             sp := init.sp, pc := 4#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod,
      cap_dec_0, stepInstrA64, readRegZ_1]
    rw [writeRegSp_lt (by decide)]
    rfl
  rw [execA64_step rfl hs0]
  let r1 := writeRegZ init.regs ⟨1, by decide⟩ (init.regs regX1 &&& 0x1f#64)
  have hr1_0 : r1 regX0 = init.regs regX0 := writeRegZ_ne (by decide) _ regX0 (by decide)
  have hr1_1 : r1 regX1 = init.regs regX1 &&& 0x1f#64 := writeRegZ_eq (by decide) _
  -- Step 2: 0x04: and x0, x0, x1
  have hs1 : stepOneA64 a64_cap_attenuate_bytes
      { regs := r1, sp := init.sp, pc := 4#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } =
      some { regs := writeRegZ r1 ⟨0, by decide⟩ (init.regs regX0 &&& (init.regs regX1 &&& 0x1f#64)),
             sp := init.sp, pc := 8#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte, show (4#64 : BitVec 64).toNat = 4 by rfl,
      cap_dec_4, stepInstrA64, readRegZ_0, readRegZ_1, hr1_0, hr1_1]
    rfl
  rw [execA64_step rfl hs1]
  let r2 := writeRegZ r1 ⟨0, by decide⟩ (init.regs regX0 &&& (init.regs regX1 &&& 0x1f#64))
  have hr2_0 : r2 regX0 = capAttenuateSpec (init.regs regX0) (init.regs regX1) :=
    writeRegZ_eq (by decide) _
  have hcs1 : ∀ s ∈ a64CalleeSavedRegs, r1 s = init.regs s :=
    cs_writeZ (fun _ _ => rfl) 1 (by decide) _
  have hcs2 : ∀ s ∈ a64CalleeSavedRegs, r2 s = init.regs s :=
    cs_writeZ hcs1 0 (by decide) _
  have hr2_lr : r2 regLr = init.retAddr := by
    rw [hcs2 regLr (by simp [a64CalleeSavedRegs, regLr])]
    exact hpre
  -- Step 3: 0x08: ret
  have hs2 : stepOneA64 a64_cap_attenuate_bytes
      { regs := r2, sp := init.sp, pc := 8#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } =
      some { regs := r2, sp := init.sp, pc := init.retAddr, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 3, halted := true } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte, show (8#64 : BitVec 64).toNat = 8 by rfl,
      cap_dec_8, stepInstrA64, readRegZ_30, hr2_lr, decide_true]
  rw [execA64_step rfl hs2, execA64_halted rfl]
  refine ⟨_, rfl, rfl, hr2_0, ?_, ?_, rfl, rfl, ⟨hcs2, rfl⟩⟩
  · dsimp only; rw [hr2_0]; exact bv_and_not_self_l _ _
  · dsimp only; rw [hr2_0]; unfold capAttenuateSpec
    rw [← BitVec.and_assoc]
    exact bv_and_not_self_r _ _

/-! ## 8. Kernel 2: `a64_mesh_delegate` (`os_mesh_proto` Hop-Bounded Delegation) -/

/-- `CAP_DELEGATE` right bit (`0x10`) from `kernels/os/os_mesh_proto.nssa`. -/
def meshCapDelegateBit : BitVec 64 := 0x10#64

/-- `ERR_CAP_DENIED` (`-30` in two's-complement 64-bit). -/
def errCapDenied : BitVec 64 := 0xffffffffffffffe2#64

/-- `ERR_DELEGATION_HOPS` (`-32` in two's-complement 64-bit). -/
def errDelegationHops : BitVec 64 := 0xffffffffffffffe0#64

/-- Portable target-agnostic spec for `os_mesh_proto` hop-bounded capability delegation:
    - Requires `CAP_DELEGATE` (`0x10`) in `parent` (else `-30`)
    - Requires `cur_hops < 8` (else `-32`)
    - Returns strictly attenuated `parent &&& req`. -/
def meshDelegateSpec (parent req curHops : BitVec 64) : BitVec 64 :=
  if (parent &&& meshCapDelegateBit) == 0#64 then errCapDenied
  else if curHops.toNat ≥ 8 then errDelegationHops
  else parent &&& req

/-- Real 32-bit ARM64 machine words for `a64_mesh_delegate` (10 words = 40 bytes,
    verified against `llvm-mc --triple=aarch64`):
    - `0x00`: `and x3, x0, #0x10`  (`0x927c0003`)
    - `0x04`: `cbz x3, #20`        (`0xb40000a3`) -> `0x18`
    - `0x08`: `cmp x2, #7`         (`0xf1001c5f`)
    - `0x0c`: `b.hi #20`           (`0x540000a8`) -> `0x20`
    - `0x10`: `and x0, x0, x1`     (`0x8a010000`)
    - `0x14`: `ret`                (`0xd65f03c0`)
    - `0x18`: `movn x0, #29`       (`0x928003a0`, `-30`)
    - `0x1c`: `ret`                (`0xd65f03c0`)
    - `0x20`: `movn x0, #31`       (`0x928003e0`, `-32`)
    - `0x24`: `ret`                (`0xd65f03c0`) -/
def a64_mesh_delegate_words : List UInt32 :=
  [ 0x927c0003, -- 0x00: and x3, x0, #0x10
    0xb40000a3, -- 0x04: cbz x3, #20 (-> 0x18)
    0xf1001c5f, -- 0x08: cmp x2, #7
    0x540000a8, -- 0x0c: b.hi #20 (-> 0x20)
    0x8a010000, -- 0x10: and x0, x0, x1
    0xd65f03c0, -- 0x14: ret
    0x928003a0, -- 0x18: movn x0, #29 (-30)
    0xd65f03c0, -- 0x1c: ret
    0x928003e0, -- 0x20: movn x0, #31 (-32)
    0xd65f03c0  -- 0x24: ret
  ]

def a64_mesh_delegate_bytes : List UInt8 :=
  wordsToLeBytes a64_mesh_delegate_words

private theorem mesh_dec_0  : fetchDecodeA64 a64_mesh_delegate_bytes 0  = some (.andImm ⟨3, by decide⟩ ⟨0, by decide⟩ 0x10#64) := rfl
private theorem mesh_dec_4  : fetchDecodeA64 a64_mesh_delegate_bytes 4  = some (.cbz ⟨3, by decide⟩ 5#19) := rfl
private theorem mesh_dec_8  : fetchDecodeA64 a64_mesh_delegate_bytes 8  = some (.subsImm ⟨31, by decide⟩ ⟨2, by decide⟩ 7#12) := rfl
private theorem mesh_dec_12 : fetchDecodeA64 a64_mesh_delegate_bytes 12 = some (.bCond .hi 5#19) := rfl
private theorem mesh_dec_16 : fetchDecodeA64 a64_mesh_delegate_bytes 16 = some (.andReg ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem mesh_dec_20 : fetchDecodeA64 a64_mesh_delegate_bytes 20 = some (.ret ⟨30, by decide⟩) := rfl
private theorem mesh_dec_24 : fetchDecodeA64 a64_mesh_delegate_bytes 24 = some (.movn ⟨0, by decide⟩ 29#16 0) := rfl
private theorem mesh_dec_28 : fetchDecodeA64 a64_mesh_delegate_bytes 28 = some (.ret ⟨30, by decide⟩) := rfl
private theorem mesh_dec_32 : fetchDecodeA64 a64_mesh_delegate_bytes 32 = some (.movn ⟨0, by decide⟩ 31#16 0) := rfl
private theorem mesh_dec_36 : fetchDecodeA64 a64_mesh_delegate_bytes 36 = some (.ret ⟨30, by decide⟩) := rfl

private theorem evalCond_hi_sub7 (x : BitVec 64) :
    evalCond (subFlags64 x (BitVec.zeroExtend 64 7#12)) .hi = decide (x.toNat ≥ 8) := by
  have h7 : BitVec.zeroExtend 64 7#12 = 7#64 := rfl
  rw [h7]
  simp only [evalCond, subFlags64]
  have hsubz : ((x - 7#64) == 0#64) = decide (x.toNat = 7) := by
    by_cases h : x.toNat = 7
    · have hx : x = 7#64 := by apply BitVec.eq_of_toNat_eq; simpa using h
      simp [hx]
    · have hx : x ≠ 7#64 := by intro heq; exact h (by rw [heq]; rfl)
      have hsub : x - 7#64 ≠ 0#64 := by
        intro h0
        apply hx
        have h1 := congrArg (· + 7#64) h0
        rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
        exact h1
      simp [beq_false_of_ne hsub, h]
  rw [hsubz]
  by_cases hge : x.toNat ≥ 8
  · have h1 : x.toNat ≥ 7 := by omega
    have h2 : ¬ x.toNat = 7 := by omega
    simp [hge, h1, h2]
  · by_cases h7' : x.toNat = 7
    · simp [h7']
    · have h1 : ¬ x.toNat ≥ 7 := by omega
      simp [hge, h1, h7']

/-- End-to-end ARM64 proof for `os_mesh_proto` hop-bounded capability delegation directly on
    its 10 real 32-bit ARM64 machine words (`40` bytes):
    - Exact return value `x0 = meshDelegateSpec parent req cur_hops`
    - Strict attenuation on success (`child ⊆ parent ∧ child ⊆ req`)
    - Hop bound `cur_hops + 1 ≤ 8` on success
    - Exact error codes `-30` (missing `CAP_DELEGATE`) and `-32` (`cur_hops ≥ 8`)
    - Step bound `≤ 6`, read-only memory invariance, and AAPCS64 preservation. -/
theorem a64_mesh_delegate_sound (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 6 ≤ fuel) :
    ∃ post,
      execA64Abi a64_mesh_delegate_bytes fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = meshDelegateSpec (init.regs regX0) (init.regs regX1) (init.regs regX2) ∧
      (((init.regs regX0 &&& meshCapDelegateBit) ≠ 0#64 ∧ (init.regs regX2).toNat < 8) →
        (post.regs regX0 &&& ~~~(init.regs regX0)) = 0#64 ∧
        (post.regs regX0 &&& ~~~(init.regs regX1)) = 0#64 ∧
        (init.regs regX2).toNat + 1 ≤ 8) ∧
      post.steps ≤ 6 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 6 := ⟨fuel - 6, by omega⟩
  unfold execA64Abi initA64State
  let p := init.regs regX0
  let req := init.regs regX1
  let hops := init.regs regX2
  -- Step 1: 0x00: and x3, x0, #0x10
  have hs0 : stepOneA64 a64_mesh_delegate_bytes
      { regs := init.regs, sp := init.sp, pc := 0#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 0, halted := false } =
      some { regs := writeRegZ init.regs ⟨3, by decide⟩ (p &&& 0x10#64),
             sp := init.sp, pc := 4#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod,
      mesh_dec_0, stepInstrA64, readRegZ_0]
    rw [writeRegSp_lt (by decide)]
    rfl
  rw [execA64_step rfl hs0]
  let r1 := writeRegZ init.regs ⟨3, by decide⟩ (p &&& 0x10#64)
  have hr1_0 : r1 regX0 = p := writeRegZ_ne (by decide) _ regX0 (by decide)
  have hr1_1 : r1 regX1 = req := writeRegZ_ne (by decide) _ regX1 (by decide)
  have hr1_2 : r1 regX2 = hops := writeRegZ_ne (by decide) _ regX2 (by decide)
  have hr1_3 : r1 regX3 = p &&& 0x10#64 := writeRegZ_eq (by decide) _
  have hcs1 : ∀ s ∈ a64CalleeSavedRegs, r1 s = init.regs s :=
    cs_writeZ (fun _ _ => rfl) 3 (by decide) _
  -- Step 2: 0x04: cbz x3, #20
  by_cases hdel : (p &&& 0x10#64) = 0#64
  · -- Branch taken to 0x18 (24): return -30
    have hs1 : stepOneA64 a64_mesh_delegate_bytes
        { regs := r1, sp := init.sp, pc := 4#64, flags := A64Flags.zero,
          mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } =
        some { regs := r1, sp := init.sp, pc := 24#64, flags := A64Flags.zero,
               mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } := by
      simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte, show (4#64 : BitVec 64).toNat = 4 by rfl,
        mesh_dec_4, stepInstrA64, readRegZ_3, hr1_3, hdel]
      rfl
    rw [execA64_step rfl hs1]
    -- Step 3: 0x18: movn x0, #29 (= -30)
    have hs2 : stepOneA64 a64_mesh_delegate_bytes
        { regs := r1, sp := init.sp, pc := 24#64, flags := A64Flags.zero,
          mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } =
        some { regs := writeRegZ r1 ⟨0, by decide⟩ errCapDenied,
               sp := init.sp, pc := 28#64, flags := A64Flags.zero,
               mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false } := by
      simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte, show (24#64 : BitVec 64).toNat = 24 by rfl,
        mesh_dec_24, stepInstrA64]
      rfl
    rw [execA64_step rfl hs2]
    let r2 := writeRegZ r1 ⟨0, by decide⟩ errCapDenied
    have hcs2 : ∀ s ∈ a64CalleeSavedRegs, r2 s = init.regs s :=
      cs_writeZ hcs1 0 (by decide) _
    have hr2_lr : r2 regLr = init.retAddr := by
      rw [hcs2 regLr (by simp [a64CalleeSavedRegs, regLr])]; exact hpre
    -- Step 4: 0x1c: ret
    have hs3 : stepOneA64 a64_mesh_delegate_bytes
        { regs := r2, sp := init.sp, pc := 28#64, flags := A64Flags.zero,
          mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false } =
        some { regs := r2, sp := init.sp, pc := init.retAddr, flags := A64Flags.zero,
               mem := init.mem, retAddr := init.retAddr, steps := 4, halted := true } := by
      simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte, show (28#64 : BitVec 64).toNat = 28 by rfl,
        mesh_dec_28, stepInstrA64, readRegZ_30, hr2_lr, decide_true]
    rw [execA64_step rfl hs3, execA64_halted rfl]
    have hr2_0 : r2 regX0 = errCapDenied := writeRegZ_eq (n := 0) (by decide) _
    refine ⟨_, rfl, rfl, ?_, ?_, by dsimp only; omega, rfl, ⟨hcs2, rfl⟩⟩
    · dsimp only; rw [hr2_0]; simp [meshDelegateSpec, meshCapDelegateBit, p, hdel]
    · intro ⟨hndel, _⟩; exact absurd hdel hndel
  · -- Branch not taken: pc = 8
    have hdelb : ((p &&& 0x10#64) == 0#64) = false := beq_false_of_ne hdel
    have hs1 : stepOneA64 a64_mesh_delegate_bytes
        { regs := r1, sp := init.sp, pc := 4#64, flags := A64Flags.zero,
          mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } =
        some { regs := r1, sp := init.sp, pc := 8#64, flags := A64Flags.zero,
               mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } := by
      simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte, show (4#64 : BitVec 64).toNat = 4 by rfl,
        mesh_dec_4, stepInstrA64, readRegZ_3, hr1_3, hdelb]
      rfl
    rw [execA64_step rfl hs1]
    -- Step 3: 0x08: cmp x2, #7
    let f1 := subFlags64 hops (BitVec.zeroExtend 64 7#12)
    have hs2 : stepOneA64 a64_mesh_delegate_bytes
        { regs := r1, sp := init.sp, pc := 8#64, flags := A64Flags.zero,
          mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } =
        some { regs := r1, sp := init.sp, pc := 12#64, flags := f1,
               mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false } := by
      simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte, show (8#64 : BitVec 64).toNat = 8 by rfl,
        mesh_dec_8, stepInstrA64, readRegSp_2, writeRegZ_31, hr1_2]
      rfl
    rw [execA64_step rfl hs2]
    -- Step 4: 0x0c: b.hi #20
    by_cases hhops : hops.toNat ≥ 8
    · -- Hops >= 8: branch taken to 0x20 (32) -> return -32
      have hhi : evalCond f1 .hi = true := by rw [evalCond_hi_sub7]; simp [hhops]
      have hs3 : stepOneA64 a64_mesh_delegate_bytes
          { regs := r1, sp := init.sp, pc := 12#64, flags := f1,
            mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false } =
          some { regs := r1, sp := init.sp, pc := 32#64, flags := f1,
                 mem := init.mem, retAddr := init.retAddr, steps := 4, halted := false } := by
        simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
          show (12#64 : BitVec 64).toNat = 12 by rfl, mesh_dec_12, stepInstrA64, hhi]
        rfl
      rw [execA64_step rfl hs3]
      -- Step 5: 0x20: movn x0, #31 (-32)
      have hs4 : stepOneA64 a64_mesh_delegate_bytes
          { regs := r1, sp := init.sp, pc := 32#64, flags := f1,
            mem := init.mem, retAddr := init.retAddr, steps := 4, halted := false } =
          some { regs := writeRegZ r1 ⟨0, by decide⟩ errDelegationHops,
                 sp := init.sp, pc := 36#64, flags := f1,
                 mem := init.mem, retAddr := init.retAddr, steps := 5, halted := false } := by
        simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
          show (32#64 : BitVec 64).toNat = 32 by rfl, mesh_dec_32, stepInstrA64]
        rfl
      rw [execA64_step rfl hs4]
      let r2 := writeRegZ r1 ⟨0, by decide⟩ errDelegationHops
      have hcs2 : ∀ s ∈ a64CalleeSavedRegs, r2 s = init.regs s :=
        cs_writeZ hcs1 0 (by decide) _
      have hr2_lr : r2 regLr = init.retAddr := by
        rw [hcs2 regLr (by simp [a64CalleeSavedRegs, regLr])]; exact hpre
      -- Step 6: 0x24: ret
      have hs5 : stepOneA64 a64_mesh_delegate_bytes
          { regs := r2, sp := init.sp, pc := 36#64, flags := f1,
            mem := init.mem, retAddr := init.retAddr, steps := 5, halted := false } =
          some { regs := r2, sp := init.sp, pc := init.retAddr, flags := f1,
                 mem := init.mem, retAddr := init.retAddr, steps := 6, halted := true } := by
        simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
          show (36#64 : BitVec 64).toNat = 36 by rfl, mesh_dec_36, stepInstrA64,
          readRegZ_30, hr2_lr, decide_true]
      rw [execA64_step rfl hs5, execA64_halted rfl]
      have hr2_0 : r2 regX0 = errDelegationHops := writeRegZ_eq (n := 0) (by decide) _
      refine ⟨_, rfl, rfl, ?_, ?_, by dsimp only; omega, rfl, ⟨hcs2, rfl⟩⟩
      · dsimp only; rw [hr2_0]
        simp [meshDelegateSpec, meshCapDelegateBit, p, hops, hdelb, hhops]
      · intro ⟨_, hlt⟩; exact absurd hhops (by dsimp only [hops]; omega)
    · -- Hops < 8: branch not taken -> 0x10: and x0, x0, x1; ret
      have hhi : evalCond f1 .hi = false := by rw [evalCond_hi_sub7]; simp [hhops]
      have hs3 : stepOneA64 a64_mesh_delegate_bytes
          { regs := r1, sp := init.sp, pc := 12#64, flags := f1,
            mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false } =
          some { regs := r1, sp := init.sp, pc := 16#64, flags := f1,
                 mem := init.mem, retAddr := init.retAddr, steps := 4, halted := false } := by
        simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
          show (12#64 : BitVec 64).toNat = 12 by rfl, mesh_dec_12, stepInstrA64, hhi]
        rfl
      rw [execA64_step rfl hs3]
      -- Step 5: 0x10: and x0, x0, x1
      have hs4 : stepOneA64 a64_mesh_delegate_bytes
          { regs := r1, sp := init.sp, pc := 16#64, flags := f1,
            mem := init.mem, retAddr := init.retAddr, steps := 4, halted := false } =
          some { regs := writeRegZ r1 ⟨0, by decide⟩ (p &&& req),
                 sp := init.sp, pc := 20#64, flags := f1,
                 mem := init.mem, retAddr := init.retAddr, steps := 5, halted := false } := by
        simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
          show (16#64 : BitVec 64).toNat = 16 by rfl, mesh_dec_16, stepInstrA64,
          readRegZ_0, readRegZ_1, hr1_0, hr1_1]
        rfl
      rw [execA64_step rfl hs4]
      let r2 := writeRegZ r1 ⟨0, by decide⟩ (p &&& req)
      have hcs2 : ∀ s ∈ a64CalleeSavedRegs, r2 s = init.regs s :=
        cs_writeZ hcs1 0 (by decide) _
      have hr2_lr : r2 regLr = init.retAddr := by
        rw [hcs2 regLr (by simp [a64CalleeSavedRegs, regLr])]; exact hpre
      -- Step 6: 0x14: ret
      have hs5 : stepOneA64 a64_mesh_delegate_bytes
          { regs := r2, sp := init.sp, pc := 20#64, flags := f1,
            mem := init.mem, retAddr := init.retAddr, steps := 5, halted := false } =
          some { regs := r2, sp := init.sp, pc := init.retAddr, flags := f1,
                 mem := init.mem, retAddr := init.retAddr, steps := 6, halted := true } := by
        simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
          show (20#64 : BitVec 64).toNat = 20 by rfl, mesh_dec_20, stepInstrA64,
          readRegZ_30, hr2_lr, decide_true]
      rw [execA64_step rfl hs5, execA64_halted rfl]
      have hr2_0 : r2 regX0 = p &&& req := writeRegZ_eq (n := 0) (by decide) _
      refine ⟨_, rfl, rfl, ?_, ?_, by dsimp only; omega, rfl, ⟨hcs2, rfl⟩⟩
      · dsimp only; rw [hr2_0]; simp [meshDelegateSpec, meshCapDelegateBit, p, req, hops, hdelb, hhops]
      · intro ⟨_, hlt⟩
        dsimp only; rw [hr2_0]
        exact ⟨bv_and_not_self_l _ _, bv_and_not_self_r _ _, by omega⟩

/-! ## 9. Kernel 3: `a64_sip_subsumption` (`os_sip_exec` `c_new ⊑ c_old`) -/

/-- `ERR_HOTSWAP_ESCALATION` (`-19` in two's-complement 64-bit) from `kernels/os/os_sip_exec.nssa`. -/
def errHotswapEscalation : BitVec 64 := 0xffffffffffffffed#64

/-- Portable target-agnostic directional subsumption predicate `c_new ⊑ c_old`:
    `caps_new ⊆ caps_old ∧ stack_new ≤ stack_old ∧ budget_new ≤ budget_old`. -/
def sipSubsumes (capsNew capsOld stackNew stackOld budgetNew budgetOld : BitVec 64) : Prop :=
  (capsNew &&& ~~~capsOld) = 0#64 ∧
  stackNew.toNat ≤ stackOld.toNat ∧
  budgetNew.toNat ≤ budgetOld.toNat

/-- Decidable spec returning `0` on `c_new ⊑ c_old` and `-19` on any escalation. -/
def sipSubsumptionSpec (capsNew capsOld stackNew stackOld budgetNew budgetOld : BitVec 64) : BitVec 64 :=
  if (capsNew &&& capsOld) == capsNew &&
     decide (stackNew.toNat ≤ stackOld.toNat) &&
     decide (budgetNew.toNat ≤ budgetOld.toNat)
  then 0#64
  else errHotswapEscalation

/-- Real 32-bit ARM64 machine words for `a64_sip_subsumption` (11 words = 44 bytes,
    verified against `llvm-mc --triple=aarch64`):
    - `0x00`: `and x6, x0, x1`   (`0x8a010006`)
    - `0x04`: `cmp x6, x0`       (`0xeb0000df`)
    - `0x08`: `b.ne #28`         (`0x540000e1`) -> `0x24`
    - `0x0c`: `cmp x2, x3`       (`0xeb03005f`)
    - `0x10`: `b.hi #20`         (`0x540000a8`) -> `0x24`
    - `0x14`: `cmp x4, x5`       (`0xeb05009f`)
    - `0x18`: `b.hi #12`         (`0x54000068`) -> `0x24`
    - `0x1c`: `movz x0, #0`      (`0xd2800000`)
    - `0x20`: `ret`              (`0xd65f03c0`)
    - `0x24`: `movn x0, #18`     (`0x92800240`, `-19`)
    - `0x28`: `ret`              (`0xd65f03c0`) -/
def a64_sip_subsumption_words : List UInt32 :=
  [ 0x8a010006, -- 0x00: and x6, x0, x1
    0xeb0000df, -- 0x04: cmp x6, x0
    0x540000e1, -- 0x08: b.ne #28 (-> 0x24)
    0xeb03005f, -- 0x0c: cmp x2, x3
    0x540000a8, -- 0x10: b.hi #20 (-> 0x24)
    0xeb05009f, -- 0x14: cmp x4, x5
    0x54000068, -- 0x18: b.hi #12 (-> 0x24)
    0xd2800000, -- 0x1c: movz x0, #0
    0xd65f03c0, -- 0x20: ret
    0x92800240, -- 0x24: movn x0, #18 (-19)
    0xd65f03c0  -- 0x28: ret
  ]

def a64_sip_subsumption_bytes : List UInt8 :=
  wordsToLeBytes a64_sip_subsumption_words

private theorem sip_dec_0  : fetchDecodeA64 a64_sip_subsumption_bytes 0  = some (.andReg ⟨6, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem sip_dec_4  : fetchDecodeA64 a64_sip_subsumption_bytes 4  = some (.subsReg ⟨31, by decide⟩ ⟨6, by decide⟩ ⟨0, by decide⟩) := rfl
private theorem sip_dec_8  : fetchDecodeA64 a64_sip_subsumption_bytes 8  = some (.bCond .ne 7#19) := rfl
private theorem sip_dec_12 : fetchDecodeA64 a64_sip_subsumption_bytes 12 = some (.subsReg ⟨31, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩) := rfl
private theorem sip_dec_16 : fetchDecodeA64 a64_sip_subsumption_bytes 16 = some (.bCond .hi 5#19) := rfl
private theorem sip_dec_20 : fetchDecodeA64 a64_sip_subsumption_bytes 20 = some (.subsReg ⟨31, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩) := rfl
private theorem sip_dec_24 : fetchDecodeA64 a64_sip_subsumption_bytes 24 = some (.bCond .hi 3#19) := rfl
private theorem sip_dec_28 : fetchDecodeA64 a64_sip_subsumption_bytes 28 = some (.movz ⟨0, by decide⟩ 0#16 0) := rfl
private theorem sip_dec_32 : fetchDecodeA64 a64_sip_subsumption_bytes 32 = some (.ret ⟨30, by decide⟩) := rfl
private theorem sip_dec_36 : fetchDecodeA64 a64_sip_subsumption_bytes 36 = some (.movn ⟨0, by decide⟩ 18#16 0) := rfl
private theorem sip_dec_40 : fetchDecodeA64 a64_sip_subsumption_bytes 40 = some (.ret ⟨30, by decide⟩) := rfl

private theorem evalCond_ne_sub (a b : BitVec 64) :
    evalCond (subFlags64 a b) .ne = decide (a ≠ b) := by
  simp only [evalCond, subFlags64]
  by_cases h : a = b
  · subst h; simp
  · have hsub : a - b ≠ 0#64 := by
      intro h0
      apply h
      have h1 := congrArg (· + b) h0
      rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
      exact h1
    simp [beq_false_of_ne hsub, h]

private theorem evalCond_hi_sub (a b : BitVec 64) :
    evalCond (subFlags64 a b) .hi = decide (b.toNat < a.toNat) := by
  simp only [evalCond, subFlags64]
  have hsubz : ((a - b) == 0#64) = decide (a.toNat = b.toNat) := by
    by_cases h : a.toNat = b.toNat
    · have hab : a = b := BitVec.eq_of_toNat_eq h
      simp [hab]
    · have hab : a ≠ b := by intro heq; exact h (congrArg BitVec.toNat heq)
      have hsub : a - b ≠ 0#64 := by
        intro h0
        apply hab
        have h1 := congrArg (· + b) h0
        rw [BitVec.sub_add_cancel, BitVec.zero_add] at h1
        exact h1
      simp [beq_false_of_ne hsub, h]
  rw [hsubz]
  by_cases hgt : b.toNat < a.toNat
  · have h1 : a.toNat ≥ b.toNat := by omega
    have h2 : ¬ a.toNat = b.toNat := by omega
    simp [hgt, h1, h2]
  · by_cases heq : a.toNat = b.toNat
    · simp [heq]
    · have h1 : ¬ a.toNat ≥ b.toNat := by omega
      simp [hgt, h1, heq]

private theorem caps_subset_iff (cnew cold : BitVec 64) :
    (cnew &&& cold) = cnew ↔ (cnew &&& ~~~cold) = 0#64 := by
  constructor
  · intro h
    ext i hi
    have hb := congrArg (fun v : BitVec 64 => v[i]'hi) h
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hb ⊢
    cases h1 : cnew[i]'hi <;> cases h2 : cold[i]'hi <;> simp_all
  · intro h
    ext i hi
    have hb := congrArg (fun v : BitVec 64 => v[i]'hi) h
    simp only [BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_zero] at hb ⊢
    cases h1 : cnew[i]'hi <;> cases h2 : cold[i]'hi <;> simp_all

/-- Helper lemma for the shared reject tail (`0x24: movn x0, #18; 0x28: ret`). -/
private theorem sip_reject_tail (init : A64AbiInit) (r1 : A64RegFile) (f : A64Flags)
    (steps fuel : Nat) (hpre : a64AbiPrecond init) (hfuel : 2 ≤ fuel)
    (hcs1 : ∀ s ∈ a64CalleeSavedRegs, r1 s = init.regs s) :
    ∃ post,
      execA64 a64_sip_subsumption_bytes fuel
        { regs := r1, sp := init.sp, pc := 36#64, flags := f,
          mem := init.mem, retAddr := init.retAddr, steps := steps, halted := false } = some post ∧
      post.halted = true ∧
      post.regs regX0 = errHotswapEscalation ∧
      post.steps = steps + 2 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 2 := ⟨fuel - 2, by omega⟩
  have hs0 : stepOneA64 a64_sip_subsumption_bytes
      { regs := r1, sp := init.sp, pc := 36#64, flags := f,
        mem := init.mem, retAddr := init.retAddr, steps := steps, halted := false } =
      some { regs := writeRegZ r1 ⟨0, by decide⟩ errHotswapEscalation,
             sp := init.sp, pc := 40#64, flags := f,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 1, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (36#64 : BitVec 64).toNat = 36 by rfl, sip_dec_36, stepInstrA64]
    rfl
  rw [execA64_step rfl hs0]
  let r2 := writeRegZ r1 ⟨0, by decide⟩ errHotswapEscalation
  have hcs2 : ∀ s ∈ a64CalleeSavedRegs, r2 s = init.regs s :=
    cs_writeZ hcs1 0 (by decide) _
  have hr2_lr : r2 regLr = init.retAddr := by
    rw [hcs2 regLr (by simp [a64CalleeSavedRegs, regLr])]; exact hpre
  have hs1 : stepOneA64 a64_sip_subsumption_bytes
      { regs := r2, sp := init.sp, pc := 40#64, flags := f,
        mem := init.mem, retAddr := init.retAddr, steps := steps + 1, halted := false } =
      some { regs := r2, sp := init.sp, pc := init.retAddr, flags := f,
             mem := init.mem, retAddr := init.retAddr, steps := steps + 2, halted := true } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (40#64 : BitVec 64).toNat = 40 by rfl, sip_dec_40, stepInstrA64,
      readRegZ_30, hr2_lr, decide_true]
  rw [execA64_step rfl hs1, execA64_halted rfl]
  exact ⟨_, rfl, rfl, writeRegZ_eq (regs := r1) (n := 0) (by decide) _, rfl, rfl, ⟨hcs2, rfl⟩⟩

/-- End-to-end ARM64 proof for `os_sip_exec` hot-swap subsumption `c_new ⊑ c_old` directly
    on its 11 real 32-bit ARM64 machine words (`44` bytes):
    - Returns `0#64` iff `caps_new ⊆ caps_old ∧ stack_new ≤ stack_old ∧ budget_new ≤ budget_old`
    - Returns `-19` (`ERR_HOTSWAP_ESCALATION`) on ANY capability, stack, or budget escalation
    - Step bound `≤ 9`, read-only memory invariance, and AAPCS64 preservation. -/
theorem a64_sip_subsumption_sound (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 9 ≤ fuel) :
    ∃ post,
      execA64Abi a64_sip_subsumption_bytes fuel init = some post ∧
      post.halted = true ∧
      post.regs regX0 = sipSubsumptionSpec
        (init.regs regX0) (init.regs regX1) (init.regs regX2)
        (init.regs regX3) (init.regs regX4) (init.regs regX5) ∧
      (post.regs regX0 = 0#64 ↔
        sipSubsumes (init.regs regX0) (init.regs regX1) (init.regs regX2)
          (init.regs regX3) (init.regs regX4) (init.regs regX5)) ∧
      post.steps ≤ 9 ∧
      post.mem = init.mem ∧
      a64CalleeSavedPreserved init post := by
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 9 := ⟨fuel - 9, by omega⟩
  unfold execA64Abi initA64State
  let cnew := init.regs regX0
  let cold := init.regs regX1
  let snew := init.regs regX2
  let sold := init.regs regX3
  let bnew := init.regs regX4
  let bold := init.regs regX5
  -- Step 1: 0x00: and x6, x0, x1
  have hs0 : stepOneA64 a64_sip_subsumption_bytes
      { regs := init.regs, sp := init.sp, pc := 0#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 0, halted := false } =
      some { regs := writeRegZ init.regs ⟨6, by decide⟩ (cnew &&& cold),
             sp := init.sp, pc := 4#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod,
      sip_dec_0, stepInstrA64, readRegZ_0, readRegZ_1]
    rfl
  rw [execA64_step rfl hs0]
  let r1 := writeRegZ init.regs ⟨6, by decide⟩ (cnew &&& cold)
  have hr1_0 : r1 regX0 = cnew := writeRegZ_ne (by decide) _ regX0 (by decide)
  have hr1_2 : r1 regX2 = snew := writeRegZ_ne (by decide) _ regX2 (by decide)
  have hr1_3 : r1 regX3 = sold := writeRegZ_ne (by decide) _ regX3 (by decide)
  have hr1_4 : r1 regX4 = bnew := writeRegZ_ne (by decide) _ regX4 (by decide)
  have hr1_5 : r1 regX5 = bold := writeRegZ_ne (by decide) _ regX5 (by decide)
  have hr1_6 : r1 regX6 = cnew &&& cold := writeRegZ_eq (by decide) _
  have hcs1 : ∀ s ∈ a64CalleeSavedRegs, r1 s = init.regs s :=
    cs_writeZ (fun _ _ => rfl) 6 (by decide) _
  -- Step 2: 0x04: cmp x6, x0
  let f1 := subFlags64 (cnew &&& cold) cnew
  have hs1 : stepOneA64 a64_sip_subsumption_bytes
      { regs := r1, sp := init.sp, pc := 4#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } =
      some { regs := r1, sp := init.sp, pc := 8#64, flags := f1,
             mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (4#64 : BitVec 64).toNat = 4 by rfl, sip_dec_4, stepInstrA64, writeRegZ_31,
      readRegZ_6, readRegZ_0, hr1_6, hr1_0]
    rfl
  rw [execA64_step rfl hs1]
  -- Step 3: 0x08: b.ne #28 (-> 0x24)
  by_cases hcap : (cnew &&& cold) = cnew
  · have hne : evalCond f1 .ne = false := by rw [evalCond_ne_sub]; simp [hcap]
    have hs2 : stepOneA64 a64_sip_subsumption_bytes
        { regs := r1, sp := init.sp, pc := 8#64, flags := f1,
          mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } =
        some { regs := r1, sp := init.sp, pc := 12#64, flags := f1,
               mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false } := by
      simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
        show (8#64 : BitVec 64).toNat = 8 by rfl, sip_dec_8, stepInstrA64, hne]
      rfl
    rw [execA64_step rfl hs2]
    -- Step 4: 0x0c: cmp x2, x3
    let f2 := subFlags64 snew sold
    have hs3 : stepOneA64 a64_sip_subsumption_bytes
        { regs := r1, sp := init.sp, pc := 12#64, flags := f1,
          mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false } =
        some { regs := r1, sp := init.sp, pc := 16#64, flags := f2,
               mem := init.mem, retAddr := init.retAddr, steps := 4, halted := false } := by
      simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
        show (12#64 : BitVec 64).toNat = 12 by rfl, sip_dec_12, stepInstrA64, writeRegZ_31,
        readRegZ_2, readRegZ_3, hr1_2, hr1_3]
      rfl
    rw [execA64_step rfl hs3]
    -- Step 5: 0x10: b.hi #20 (-> 0x24)
    by_cases hstk : snew.toNat ≤ sold.toNat
    · have hhi2 : evalCond f2 .hi = false := by
        rw [evalCond_hi_sub]; simp [show ¬ sold.toNat < snew.toNat by omega]
      have hs4 : stepOneA64 a64_sip_subsumption_bytes
          { regs := r1, sp := init.sp, pc := 16#64, flags := f2,
            mem := init.mem, retAddr := init.retAddr, steps := 4, halted := false } =
          some { regs := r1, sp := init.sp, pc := 20#64, flags := f2,
                 mem := init.mem, retAddr := init.retAddr, steps := 5, halted := false } := by
        simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
          show (16#64 : BitVec 64).toNat = 16 by rfl, sip_dec_16, stepInstrA64, hhi2]
        rfl
      rw [execA64_step rfl hs4]
      -- Step 6: 0x14: cmp x4, x5
      let f3 := subFlags64 bnew bold
      have hs5 : stepOneA64 a64_sip_subsumption_bytes
          { regs := r1, sp := init.sp, pc := 20#64, flags := f2,
            mem := init.mem, retAddr := init.retAddr, steps := 5, halted := false } =
          some { regs := r1, sp := init.sp, pc := 24#64, flags := f3,
                 mem := init.mem, retAddr := init.retAddr, steps := 6, halted := false } := by
        simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
          show (20#64 : BitVec 64).toNat = 20 by rfl, sip_dec_20, stepInstrA64, writeRegZ_31,
          readRegZ_4, readRegZ_5, hr1_4, hr1_5]
        rfl
      rw [execA64_step rfl hs5]
      -- Step 7: 0x18: b.hi #12 (-> 0x24)
      by_cases hbud : bnew.toNat ≤ bold.toNat
      · have hhi3 : evalCond f3 .hi = false := by
          rw [evalCond_hi_sub]; simp [show ¬ bold.toNat < bnew.toNat by omega]
        have hs6 : stepOneA64 a64_sip_subsumption_bytes
            { regs := r1, sp := init.sp, pc := 24#64, flags := f3,
              mem := init.mem, retAddr := init.retAddr, steps := 6, halted := false } =
            some { regs := r1, sp := init.sp, pc := 28#64, flags := f3,
                   mem := init.mem, retAddr := init.retAddr, steps := 7, halted := false } := by
          simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
            show (24#64 : BitVec 64).toNat = 24 by rfl, sip_dec_24, stepInstrA64, hhi3]
          rfl
        rw [execA64_step rfl hs6]
        -- Step 8: 0x1c: movz x0, #0
        have hs7 : stepOneA64 a64_sip_subsumption_bytes
            { regs := r1, sp := init.sp, pc := 28#64, flags := f3,
              mem := init.mem, retAddr := init.retAddr, steps := 7, halted := false } =
            some { regs := writeRegZ r1 ⟨0, by decide⟩ 0#64,
                   sp := init.sp, pc := 32#64, flags := f3,
                   mem := init.mem, retAddr := init.retAddr, steps := 8, halted := false } := by
          simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
            show (28#64 : BitVec 64).toNat = 28 by rfl, sip_dec_28, stepInstrA64]
          rfl
        rw [execA64_step rfl hs7]
        let r2 := writeRegZ r1 ⟨0, by decide⟩ 0#64
        have hcs2 : ∀ s ∈ a64CalleeSavedRegs, r2 s = init.regs s :=
          cs_writeZ hcs1 0 (by decide) _
        have hr2_lr : r2 regLr = init.retAddr := by
          rw [hcs2 regLr (by simp [a64CalleeSavedRegs, regLr])]; exact hpre
        -- Step 9: 0x20: ret
        have hs8 : stepOneA64 a64_sip_subsumption_bytes
            { regs := r2, sp := init.sp, pc := 32#64, flags := f3,
              mem := init.mem, retAddr := init.retAddr, steps := 8, halted := false } =
            some { regs := r2, sp := init.sp, pc := init.retAddr, flags := f3,
                   mem := init.mem, retAddr := init.retAddr, steps := 9, halted := true } := by
          simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
            show (32#64 : BitVec 64).toNat = 32 by rfl, sip_dec_32, stepInstrA64,
            readRegZ_30, hr2_lr, decide_true]
        rw [execA64_step rfl hs8, execA64_halted rfl]
        have hr2_0 : r2 regX0 = 0#64 := writeRegZ_eq (n := 0) (by decide) _
        refine ⟨_, rfl, rfl, ?_, ?_, by dsimp only; omega, rfl, ⟨hcs2, rfl⟩⟩
        · dsimp only; rw [hr2_0]; simp [sipSubsumptionSpec, cnew, cold, snew, sold, bnew, bold, hcap, hstk, hbud]
        · dsimp only; rw [hr2_0]; exact ⟨fun _ => ⟨(caps_subset_iff cnew cold).mp hcap, hstk, hbud⟩, fun _ => rfl⟩
      · -- budget escalation -> jump to 0x24
        have hhi3 : evalCond f3 .hi = true := by
          rw [evalCond_hi_sub]; simp [show bold.toNat < bnew.toNat by omega]
        have hs6 : stepOneA64 a64_sip_subsumption_bytes
            { regs := r1, sp := init.sp, pc := 24#64, flags := f3,
              mem := init.mem, retAddr := init.retAddr, steps := 6, halted := false } =
            some { regs := r1, sp := init.sp, pc := 36#64, flags := f3,
                   mem := init.mem, retAddr := init.retAddr, steps := 7, halted := false } := by
          simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
            show (24#64 : BitVec 64).toNat = 24 by rfl, sip_dec_24, stepInstrA64, hhi3]
          rfl
        rw [execA64_step rfl hs6]
        obtain ⟨post, hex, hhalt, hx0, hst, hmem, hcs⟩ :=
          sip_reject_tail init r1 f3 7 (k + 2) hpre (by omega) hcs1
        refine ⟨post, hex, hhalt, ?_, ?_, by omega, hmem, hcs⟩
        · rw [hx0]; simp [sipSubsumptionSpec, bnew, bold, hbud]
        · rw [hx0]
          exact ⟨fun h => absurd h (by decide), fun ⟨_, _, hb⟩ => absurd hb hbud⟩
    · -- stack escalation -> jump to 0x24
      have hhi2 : evalCond f2 .hi = true := by
        rw [evalCond_hi_sub]; simp [show sold.toNat < snew.toNat by omega]
      have hs4 : stepOneA64 a64_sip_subsumption_bytes
          { regs := r1, sp := init.sp, pc := 16#64, flags := f2,
            mem := init.mem, retAddr := init.retAddr, steps := 4, halted := false } =
          some { regs := r1, sp := init.sp, pc := 36#64, flags := f2,
                 mem := init.mem, retAddr := init.retAddr, steps := 5, halted := false } := by
        simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
          show (16#64 : BitVec 64).toNat = 16 by rfl, sip_dec_16, stepInstrA64, hhi2]
        rfl
      rw [execA64_step rfl hs4]
      obtain ⟨post, hex, hhalt, hx0, hst, hmem, hcs⟩ :=
        sip_reject_tail init r1 f2 5 (k + 4) hpre (by omega) hcs1
      refine ⟨post, hex, hhalt, ?_, ?_, by omega, hmem, hcs⟩
      · rw [hx0]; simp [sipSubsumptionSpec, snew, sold, hstk]
      · rw [hx0]
        exact ⟨fun h => absurd h (by decide), fun ⟨_, hs, _⟩ => absurd hs hstk⟩
  · -- capability escalation -> jump to 0x24
    have hne : evalCond f1 .ne = true := by rw [evalCond_ne_sub]; simp [hcap]
    have hs2 : stepOneA64 a64_sip_subsumption_bytes
        { regs := r1, sp := init.sp, pc := 8#64, flags := f1,
          mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } =
        some { regs := r1, sp := init.sp, pc := 36#64, flags := f1,
               mem := init.mem, retAddr := init.retAddr, steps := 3, halted := false } := by
      simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
        show (8#64 : BitVec 64).toNat = 8 by rfl, sip_dec_8, stepInstrA64, hne]
      rfl
    rw [execA64_step rfl hs2]
    obtain ⟨post, hex, hhalt, hx0, hst, hmem, hcs⟩ :=
      sip_reject_tail init r1 f1 3 (k + 6) hpre (by omega) hcs1
    refine ⟨post, hex, hhalt, ?_, ?_, by omega, hmem, hcs⟩
    · rw [hx0]; simp [sipSubsumptionSpec, cnew, cold, beq_false_of_ne hcap]
    · rw [hx0]
      exact ⟨fun h => absurd h (by decide), fun ⟨hc, _, _⟩ => absurd ((caps_subset_iff cnew cold).mpr hc) hcap⟩

/-! ## 10. Kernel 4: `a64_slot_update_select` (`LDR`/`STR`/`ADD`/`LSL`/`LSR`/`ORR`/`EOR`/`CMP`/`CSINC`/`RET`) -/

/-- Real 32-bit ARM64 machine words exercising 64-bit unsigned-offset `LDR`/`STR`,
    `ADD`, `LSL`, `LSR`, `ORR`, `EOR`, `CMP`, `CSINC`/`CSET`, and `RET` (10 words = 40 bytes,
    verified against `llvm-mc --triple=aarch64`).
    - Reads 64-bit word `v = mem[x0 + 8]`
    - Computes `s = v + x1` and stores `s` to `mem[x0 + 16]`
    - Masks off the top 4 bits via `LSL #4; LSR #4`, rounds through `ORR x2; EOR x2`
    - Returns `1#64` iff `((s <<< 4) >>> 4 ||| x2) ^^^ x2 = s` via `CMP; CSINC x0, xzr, xzr, ne`. -/
def a64_slot_update_select_words : List UInt32 :=
  [ 0xf9400403, -- 0x00: ldr  x3, [x0, #8]
    0x8b010063, -- 0x04: add  x3, x3, x1
    0xf9000803, -- 0x08: str  x3, [x0, #16]
    0xd37cec64, -- 0x0c: lsl  x4, x3, #4
    0xd344fc84, -- 0x10: lsr  x4, x4, #4
    0xaa020084, -- 0x14: orr  x4, x4, x2
    0xca020084, -- 0x18: eor  x4, x4, x2
    0xeb03009f, -- 0x1c: cmp  x4, x3
    0x9a9f17e0, -- 0x20: csinc x0, xzr, xzr, ne  (cset x0, eq)
    0xd65f03c0  -- 0x24: ret
  ]

def a64_slot_update_select_bytes : List UInt8 :=
  wordsToLeBytes a64_slot_update_select_words

private theorem sl_dec_0  : fetchDecodeA64 a64_slot_update_select_bytes 0  = some (.ldrU64 ⟨3, by decide⟩ ⟨0, by decide⟩ 1#12) := rfl
private theorem sl_dec_4  : fetchDecodeA64 a64_slot_update_select_bytes 4  = some (.addReg ⟨3, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩) := rfl
private theorem sl_dec_8  : fetchDecodeA64 a64_slot_update_select_bytes 8  = some (.strU64 ⟨3, by decide⟩ ⟨0, by decide⟩ 2#12) := rfl
private theorem sl_dec_12 : fetchDecodeA64 a64_slot_update_select_bytes 12 = some (.lslImm ⟨4, by decide⟩ ⟨3, by decide⟩ 4) := rfl
private theorem sl_dec_16 : fetchDecodeA64 a64_slot_update_select_bytes 16 = some (.lsrImm ⟨4, by decide⟩ ⟨4, by decide⟩ 4) := rfl
private theorem sl_dec_20 : fetchDecodeA64 a64_slot_update_select_bytes 20 = some (.orrReg ⟨4, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩) := rfl
private theorem sl_dec_24 : fetchDecodeA64 a64_slot_update_select_bytes 24 = some (.eorReg ⟨4, by decide⟩ ⟨4, by decide⟩ ⟨2, by decide⟩) := rfl
private theorem sl_dec_28 : fetchDecodeA64 a64_slot_update_select_bytes 28 = some (.subsReg ⟨31, by decide⟩ ⟨4, by decide⟩ ⟨3, by decide⟩) := rfl
private theorem sl_dec_32 : fetchDecodeA64 a64_slot_update_select_bytes 32 = some (.csinc ⟨0, by decide⟩ ⟨31, by decide⟩ ⟨31, by decide⟩ .ne) := rfl
private theorem sl_dec_36 : fetchDecodeA64 a64_slot_update_select_bytes 36 = some (.ret ⟨30, by decide⟩) := rfl

/-- End-to-end ARM64 proof for 64-bit memory `LDR`/`STR` + ALU/Shift/`CSINC` directly on
    10 real 32-bit ARM64 machine words (`40` bytes):
    - Exact 64-bit write `readMem64Le post.mem (x0 + 16) = readMem64Le init.mem (x0 + 8) + x1`
    - Strict memory frame preservation outside `[x0 + 16, x0 + 24)`
    - Exact `CSINC`/`CSET` return value in `x0`
    - Exact step count (`10`) and AAPCS64 callee-saved preservation. -/
theorem a64_slot_update_select_sound (init : A64AbiInit) (fuel : Nat)
    (hpre : a64AbiPrecond init) (hfuel : 10 ≤ fuel) :
    let base := init.regs regX0
    let delta := init.regs regX1
    let tag := init.regs regX2
    let updated := readMem64Le init.mem (base + 8#64) + delta
    let masked := (((updated <<< 4) >>> 4) ||| tag) ^^^ tag
    ∃ post,
      execA64Abi a64_slot_update_select_bytes fuel init = some post ∧
      post.halted = true ∧
      readMem64Le post.mem (base + 16#64) = updated ∧
      (∀ a, (∀ k : Nat, k < 8 → a ≠ (base + 16#64) + BitVec.ofNat 64 k) → post.mem a = init.mem a) ∧
      post.regs regX0 = (if masked = updated then 1#64 else 0#64) ∧
      post.steps = 10 ∧
      a64CalleeSavedPreserved init post := by
  intro base delta tag updated masked
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 10 := ⟨fuel - 10, by omega⟩
  unfold execA64Abi initA64State
  let loaded := readMem64Le init.mem (base + 8#64)
  -- Step 1: 0x00: ldr x3, [x0, #8]
  have hs0 : stepOneA64 a64_slot_update_select_bytes
      { regs := init.regs, sp := init.sp, pc := 0#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 0, halted := false } =
      some { regs := writeRegZ init.regs ⟨3, by decide⟩ loaded,
             sp := init.sp, pc := 4#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofNat, Nat.zero_mod,
      sl_dec_0, stepInstrA64, readRegSp_0]
    rfl
  rw [execA64_step rfl hs0]
  let r1 := writeRegZ init.regs ⟨3, by decide⟩ loaded
  have hr1_0 : r1 regX0 = base := writeRegZ_ne (by decide) _ regX0 (by decide)
  have hr1_1 : r1 regX1 = delta := writeRegZ_ne (by decide) _ regX1 (by decide)
  have hr1_2 : r1 regX2 = tag := writeRegZ_ne (by decide) _ regX2 (by decide)
  have hr1_3 : r1 regX3 = loaded := writeRegZ_eq (by decide) _
  -- Step 2: 0x04: add x3, x3, x1
  have hs1 : stepOneA64 a64_slot_update_select_bytes
      { regs := r1, sp := init.sp, pc := 4#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 1, halted := false } =
      some { regs := writeRegZ r1 ⟨3, by decide⟩ updated,
             sp := init.sp, pc := 8#64, flags := A64Flags.zero,
             mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (4#64 : BitVec 64).toNat = 4 by rfl, sl_dec_4, stepInstrA64,
      readRegZ_3, readRegZ_1, hr1_3, hr1_1]
    rfl
  rw [execA64_step rfl hs1]
  let r2 := writeRegZ r1 ⟨3, by decide⟩ updated
  have hr2_0 : r2 regX0 = base := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX0 (by decide)) hr1_0
  have hr2_2 : r2 regX2 = tag := Eq.trans (writeRegZ_ne (n := 3) (by decide) _ regX2 (by decide)) hr1_2
  have hr2_3 : r2 regX3 = updated := writeRegZ_eq (n := 3) (by decide) _
  -- Step 3: 0x08: str x3, [x0, #16]
  let mem1 := writeMem64Le init.mem (base + 16#64) updated
  have hs2 : stepOneA64 a64_slot_update_select_bytes
      { regs := r2, sp := init.sp, pc := 8#64, flags := A64Flags.zero,
        mem := init.mem, retAddr := init.retAddr, steps := 2, halted := false } =
      some { regs := r2, sp := init.sp, pc := 12#64, flags := A64Flags.zero,
             mem := mem1, retAddr := init.retAddr, steps := 3, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (8#64 : BitVec 64).toNat = 8 by rfl, sl_dec_8, stepInstrA64,
      readRegSp_0, readRegZ_3, hr2_0, hr2_3]
    rfl
  rw [execA64_step rfl hs2]
  -- Step 4: 0x0c: lsl x4, x3, #4
  have hs3 : stepOneA64 a64_slot_update_select_bytes
      { regs := r2, sp := init.sp, pc := 12#64, flags := A64Flags.zero,
        mem := mem1, retAddr := init.retAddr, steps := 3, halted := false } =
      some { regs := writeRegZ r2 ⟨4, by decide⟩ (updated <<< 4),
             sp := init.sp, pc := 16#64, flags := A64Flags.zero,
             mem := mem1, retAddr := init.retAddr, steps := 4, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (12#64 : BitVec 64).toNat = 12 by rfl, sl_dec_12, stepInstrA64, readRegZ_3, hr2_3]
    rfl
  rw [execA64_step rfl hs3]
  let r3 := writeRegZ r2 ⟨4, by decide⟩ (updated <<< 4)
  have hr3_2 : r3 regX2 = tag := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX2 (by decide)) hr2_2
  have hr3_3 : r3 regX3 = updated := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX3 (by decide)) hr2_3
  have hr3_4 : r3 regX4 = updated <<< 4 := writeRegZ_eq (n := 4) (by decide) _
  -- Step 5: 0x10: lsr x4, x4, #4
  have hs4 : stepOneA64 a64_slot_update_select_bytes
      { regs := r3, sp := init.sp, pc := 16#64, flags := A64Flags.zero,
        mem := mem1, retAddr := init.retAddr, steps := 4, halted := false } =
      some { regs := writeRegZ r3 ⟨4, by decide⟩ ((updated <<< 4) >>> 4),
             sp := init.sp, pc := 20#64, flags := A64Flags.zero,
             mem := mem1, retAddr := init.retAddr, steps := 5, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (16#64 : BitVec 64).toNat = 16 by rfl, sl_dec_16, stepInstrA64, readRegZ_4, hr3_4]
    rfl
  rw [execA64_step rfl hs4]
  let r4 := writeRegZ r3 ⟨4, by decide⟩ ((updated <<< 4) >>> 4)
  have hr4_2 : r4 regX2 = tag := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX2 (by decide)) hr3_2
  have hr4_3 : r4 regX3 = updated := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX3 (by decide)) hr3_3
  have hr4_4 : r4 regX4 = (updated <<< 4) >>> 4 := writeRegZ_eq (n := 4) (by decide) _
  -- Step 6: 0x14: orr x4, x4, x2
  have hs5 : stepOneA64 a64_slot_update_select_bytes
      { regs := r4, sp := init.sp, pc := 20#64, flags := A64Flags.zero,
        mem := mem1, retAddr := init.retAddr, steps := 5, halted := false } =
      some { regs := writeRegZ r4 ⟨4, by decide⟩ (((updated <<< 4) >>> 4) ||| tag),
             sp := init.sp, pc := 24#64, flags := A64Flags.zero,
             mem := mem1, retAddr := init.retAddr, steps := 6, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (20#64 : BitVec 64).toNat = 20 by rfl, sl_dec_20, stepInstrA64,
      readRegZ_4, readRegZ_2, hr4_4, hr4_2]
    rfl
  rw [execA64_step rfl hs5]
  let r5 := writeRegZ r4 ⟨4, by decide⟩ (((updated <<< 4) >>> 4) ||| tag)
  have hr5_2 : r5 regX2 = tag := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX2 (by decide)) hr4_2
  have hr5_3 : r5 regX3 = updated := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX3 (by decide)) hr4_3
  have hr5_4 : r5 regX4 = ((updated <<< 4) >>> 4) ||| tag := writeRegZ_eq (n := 4) (by decide) _
  -- Step 7: 0x18: eor x4, x4, x2
  have hs6 : stepOneA64 a64_slot_update_select_bytes
      { regs := r5, sp := init.sp, pc := 24#64, flags := A64Flags.zero,
        mem := mem1, retAddr := init.retAddr, steps := 6, halted := false } =
      some { regs := writeRegZ r5 ⟨4, by decide⟩ masked,
             sp := init.sp, pc := 28#64, flags := A64Flags.zero,
             mem := mem1, retAddr := init.retAddr, steps := 7, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (24#64 : BitVec 64).toNat = 24 by rfl, sl_dec_24, stepInstrA64,
      readRegZ_4, readRegZ_2, hr5_4, hr5_2]
    rfl
  rw [execA64_step rfl hs6]
  let r6 := writeRegZ r5 ⟨4, by decide⟩ masked
  have hr6_3 : r6 regX3 = updated := Eq.trans (writeRegZ_ne (n := 4) (by decide) _ regX3 (by decide)) hr5_3
  have hr6_4 : r6 regX4 = masked := writeRegZ_eq (n := 4) (by decide) _
  -- Step 8: 0x1c: cmp x4, x3
  let f1 := subFlags64 masked updated
  have hs7 : stepOneA64 a64_slot_update_select_bytes
      { regs := r6, sp := init.sp, pc := 28#64, flags := A64Flags.zero,
        mem := mem1, retAddr := init.retAddr, steps := 7, halted := false } =
      some { regs := r6, sp := init.sp, pc := 32#64, flags := f1,
             mem := mem1, retAddr := init.retAddr, steps := 8, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (28#64 : BitVec 64).toNat = 28 by rfl, sl_dec_28, stepInstrA64, writeRegZ_31,
      readRegZ_4, readRegZ_3, hr6_4, hr6_3]
    rfl
  rw [execA64_step rfl hs7]
  -- Step 9: 0x20: csinc x0, xzr, xzr, ne
  let resVal : BitVec 64 := if masked = updated then 1#64 else 0#64
  have hcsinc_val :
      (if evalCond f1 .ne then readRegZ r6 ⟨31, by decide⟩ else readRegZ r6 ⟨31, by decide⟩ + 1#64) =
      resVal := by
    rw [evalCond_ne_sub, readRegZ_31]
    by_cases h : masked = updated
    · simp [resVal, h]
    · simp [resVal, h]
  have hs8 : stepOneA64 a64_slot_update_select_bytes
      { regs := r6, sp := init.sp, pc := 32#64, flags := f1,
        mem := mem1, retAddr := init.retAddr, steps := 8, halted := false } =
      some { regs := writeRegZ r6 ⟨0, by decide⟩ resVal,
             sp := init.sp, pc := 36#64, flags := f1,
             mem := mem1, retAddr := init.retAddr, steps := 9, halted := false } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (32#64 : BitVec 64).toNat = 32 by rfl, sl_dec_32, stepInstrA64, hcsinc_val]
    rfl
  rw [execA64_step rfl hs8]
  let r7 := writeRegZ r6 ⟨0, by decide⟩ resVal
  have hcs1 : ∀ s ∈ a64CalleeSavedRegs, r1 s = init.regs s := cs_writeZ (fun _ _ => rfl) 3 (by decide) _
  have hcs2 : ∀ s ∈ a64CalleeSavedRegs, r2 s = init.regs s := cs_writeZ hcs1 3 (by decide) _
  have hcs3 : ∀ s ∈ a64CalleeSavedRegs, r3 s = init.regs s := cs_writeZ hcs2 4 (by decide) _
  have hcs4 : ∀ s ∈ a64CalleeSavedRegs, r4 s = init.regs s := cs_writeZ hcs3 4 (by decide) _
  have hcs5 : ∀ s ∈ a64CalleeSavedRegs, r5 s = init.regs s := cs_writeZ hcs4 4 (by decide) _
  have hcs6 : ∀ s ∈ a64CalleeSavedRegs, r6 s = init.regs s := cs_writeZ hcs5 4 (by decide) _
  have hcs7 : ∀ s ∈ a64CalleeSavedRegs, r7 s = init.regs s := cs_writeZ hcs6 0 (by decide) _
  have hr7_lr : r7 regLr = init.retAddr := by
    rw [hcs7 regLr (by simp [a64CalleeSavedRegs, regLr])]; exact hpre
  -- Step 10: 0x24: ret
  have hs9 : stepOneA64 a64_slot_update_select_bytes
      { regs := r7, sp := init.sp, pc := 36#64, flags := f1,
        mem := mem1, retAddr := init.retAddr, steps := 9, halted := false } =
      some { regs := r7, sp := init.sp, pc := init.retAddr, flags := f1,
             mem := mem1, retAddr := init.retAddr, steps := 10, halted := true } := by
    simp only [stepOneA64, Bool.false_eq_true, ↓reduceIte,
      show (36#64 : BitVec 64).toNat = 36 by rfl, sl_dec_36, stepInstrA64,
      readRegZ_30, hr7_lr, decide_true]
  rw [execA64_step rfl hs9, execA64_halted rfl]
  refine ⟨_, rfl, rfl, readMem64Le_writeMem64Le_eq init.mem (base + 16#64) updated,
    fun a ha => writeMem64Le_outside init.mem (base + 16#64) updated a ha,
    writeRegZ_eq (regs := r6) (n := 0) (by decide) _, rfl, ⟨hcs7, rfl⟩⟩

/-! ## 11. Decoder Coverage & Fail-Closed Negative Controls -/

/-- All 4 verified ARM64 machine-word kernels pass static opcode + AAPCS64 leaf validation. -/
theorem a64_all_kernels_validate :
    validateA64Words a64_cap_attenuate_words = true ∧
    validateA64Words a64_mesh_delegate_words = true ∧
    validateA64Words a64_sip_subsumption_words = true ∧
    validateA64Words a64_slot_update_select_words = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Bit-exact `decodeA64` coverage proof over real LLVM-21-encoded ARM64 words for
    `ADD`/`SUB` (reg & imm), `AND`/`ORR`/`EOR` (reg & imm), `LSL`/`LSR` (reg & imm),
    `MOVZ`/`MOVN`, `CMP`/`CSINC`, `B.EQ`/`B.NE`/`B.HI`, `CBZ`/`CBNZ`, `LDR`/`STR`, `RET`. -/
def a64_isa_coverage_words : List UInt32 :=
  [ 0x9100a820, -- add  x0, x1, #42
    0xd100a820, -- sub  x0, x1, #42
    0x8b020020, -- add  x0, x1, x2
    0xcb020020, -- sub  x0, x1, x2
    0x8a020020, -- and  x0, x1, x2
    0xaa020020, -- orr  x0, x1, x2
    0xca020020, -- eor  x0, x1, x2
    0x92401021, -- and  x1, x1, #0x1f
    0xb2401020, -- orr  x0, x1, #0x1f
    0xd2401020, -- eor  x0, x1, #0x1f
    0x9ac22020, -- lsl  x0, x1, x2
    0x9ac22420, -- lsr  x0, x1, x2
    0xd37cec64, -- lsl  x4, x3, #4
    0xd344fc84, -- lsr  x4, x4, #4
    0xd2800000, -- movz x0, #0
    0x92800240, -- movn x0, #18
    0xf1001c5f, -- cmp  x2, #7
    0x9a9f17e0, -- csinc x0, xzr, xzr, ne
    0x54000080, -- b.eq #16
    0x540000e1, -- b.ne #28
    0x540000a8, -- b.hi #20
    0xb40000a3, -- cbz  x3, #20
    0xb5000083, -- cbnz x3, #16
    0x39400021, -- ldrb w1, [x1, #0]
    0xf9400403, -- ldr  x3, [x0, #8]
    0xf9000803, -- str  x3, [x0, #16]
    0xd65f03c0  -- ret
  ]

theorem a64_decoder_coverage_ok :
    validateA64Words a64_isa_coverage_words = true := rfl

/-- Fail-closed negative control 1: tampered invalid ARM64 opcode word in `cap_attenuate` fails validation. -/
theorem a64_tampered_cap_opcode_rejected :
    validateA64Words (a64_cap_attenuate_words.set 0 0x00000000) = false := rfl

/-- Fail-closed negative control 2: tampered invalid ARM64 opcode word in `mesh_delegate` fails validation. -/
theorem a64_tampered_mesh_opcode_rejected :
    validateA64Words (a64_mesh_delegate_words.set 3 0xffffffff) = false := rfl

/-- Fail-closed negative control 3: tampered invalid ARM64 opcode word in `sip_subsumption` fails validation. -/
theorem a64_tampered_sip_opcode_rejected :
    validateA64Words (a64_sip_subsumption_words.set 1 0xdeadbeef) = false := rfl

/-- Fail-closed negative control 4: clobbering AAPCS64 callee-saved `x19` (`movz x19, #0`) fails validation. -/
theorem a64_callee_saved_clobber_rejected :
    validateA64Words [0xd2800013] = false := rfl

/-- Fail-closed negative control 5: out-of-order `aarch64` CANNOT attach fake exact cycle-WCET grades. -/
theorem a64_ooo_exact_wcet_rejected :
    ¬ canClaimExactCycleWcet aarch64OooCaps := by
  intro h
  cases h

end Aarch64PureSem

#print axioms Aarch64PureSem.readMem64Le_writeMem64Le_eq
#print axioms Aarch64PureSem.writeMem64Le_outside
#print axioms Aarch64PureSem.a64_cap_attenuate_sound
#print axioms Aarch64PureSem.a64_mesh_delegate_sound
#print axioms Aarch64PureSem.a64_sip_subsumption_sound
#print axioms Aarch64PureSem.a64_slot_update_select_sound
#print axioms Aarch64PureSem.a64_all_kernels_validate
#print axioms Aarch64PureSem.a64_decoder_coverage_ok
#print axioms Aarch64PureSem.a64_tampered_cap_opcode_rejected
#print axioms Aarch64PureSem.a64_tampered_mesh_opcode_rejected
#print axioms Aarch64PureSem.a64_tampered_sip_opcode_rejected
#print axioms Aarch64PureSem.a64_callee_saved_clobber_rejected
#print axioms Aarch64PureSem.a64_ooo_exact_wcet_rejected
