import NobleNativeRefineExt

/-!
# Noble Proved Rewrite-Trace Rules, Separate Constant-Time Gate & Alpha-Refactor Cutoff

Pure Lean 4.35 formalization (`0 sorryAx`, `0 bv_decide`, `0 native_decide`;
axioms strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`) implementing:

1. **Rewrite Instruction Model, Exact x86-64 Byte Encoding & Leakage Trace (`RewriteInst`,
   `encodeRWInst`, `LeakEvent`, `execRW`)**:
   - Exact x86-64 encodings (`shlImm8 r 1` = 4 B `49 C1 E7 01` vs `shlOne r` = 3 B `49 D1 E7`,
     `movRR` = 3 B, `bswap64` = 3 B, `rol64` = 4 B, `zext32` = 3 B, etc.).
   - Explicit non-default initial state `(regs0 : RegFile) (mem0 : Mem)`, restricted-flag
     discipline (`flags := none` after arithmetic/shift/bswap/rol/alu32), and instruction-derived
     observable constant-time leakage trace (`LeakEvent.fetchPC`, `LeakEvent.branchTaken`,
     `LeakEvent.memAccess`).
2. **Five Proved Length-Changing Rewrite Rules (`RewriteSideCond`, `RewriteRule`)**:
   - `rule1_compact_shift_one`: `[shlImm8 r 1]` (4 B) -> `[shlOne r]` (3 B, `-1 B`).
   - `rule2_dead_self_mov_elim`: `[movRR r r]` (3 B) -> `[]` (0 B, `-3 B`, `-1` inst).
   - `rule3_double_bswap64_cancel`: `[bswap64 r, bswap64 r]` (6 B) -> `[]` (0 B, `-6 B`,
     `-2` insts, reusing `NobleNativeExt.bswap64_involution`).
   - `rule4_rotate64_fuse`: `[movRR tmp r, shlImm8 r k, shrImm8 tmp (64 - k), orRR r tmp]`
     (14 B) -> `[rol64 r k]` (4 B, `-10 B`, `-3` insts; requires `0 < k < 64`, `tmp ≠ r`,
     `scratchDead tmp`, `flagsDeadAfterWindow`).
   - `rule5_redundant_zext32_elim`: `[alu32 op dst src, zext32 dst]` -> `[alu32 op dst src]`
     (`-3 B`, `-1` inst, reusing `NobleNativeExt.evalAlu32_upper_zero`).
3. **Content-Addressed Trace Replay & One-Time Soundness (`RewriteTraceStep`, `applyRewriteTrace`,
   `replayRewriteTrace_sound`)**:
   - Purely functional recipe replay `new_prog = applyRewriteTrace old_prog trace` over any
     valid `RewriteTrace` of the 5 certified rules with branch-target remapping, proving exact
     functional equivalence (`rax`, all System V live/preserved registers, final `mem`) AND
     monotonically non-increasing instruction count and encoded byte length across arbitrary
     loops and branches.
4. **Separate Constant-Time Verification Gate (`checkProgramCT`, `checkProgramCT_sound`)**:
   - Because length-changing rewrites alter instruction fetch byte PCs relative to the original
     program, CT is proved directly on the final optimized program as 2-run observational
     non-interference over `LeakEvent`.
   - Concrete multi-rule positive instance (applying all 5 rules, shrinking 14 insts / 42 B ->
     7 insts / 19 B) passing both `replayRewriteTrace_sound` and `checkProgramCT_sound`.
   - Concrete fail-closed negative controls (`neg_secret_branch_rewrite_rejected` and
     `neg_secret_addr_rewrite_rejected`) exhibiting functionally equivalent rewrites rejected
     by `checkProgramCT` together with explicit 2-state witnesses with diverging `LeakEvent`s.
5. **Proof-Preserving `.nssa` Alpha-Refactor Theorem (`alphaRenameEnv`,
   `alphaRefactor_preserves_eval_and_spec`)**:
   - Formalizes Semantic Early Cutoff Level 1: bijective variable renaming over `.nssa`
     expressions and statements preserves evaluation and every behavioral `spec` with zero
     re-proving.

Zero core types (`Region`, `Layout`, `Call`, `Cpu`, `Mem`, `X86Flags`, `Gpr`, `AluOp`,
`ShiftOp`, `CondCode`, `RegFile`) are re-declared here.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace NobleRewriteTrace

open X86_64RegAllocSem (Gpr RegFile Mem X86Flags CondCode
  updateReg updateReg_eq updateReg_ne readMem64Le writeMem64Le
  evalCond flagsOfSub u32ToLeBytes)
open X86_64ScalarSuperoptSem (W)
open NobleNativeExt (ExtAlu32Op alu32Opcode bswap64 bswap64_involution
  rol64 evalAlu32 evalAlu32_upper_zero)

/-! ============================================================================
    SECTION 1: Rewrite Instruction Set, Exact x86-64 Byte Encoding & Semantics
    ============================================================================ -/

/-- Compact x86-64 instruction set for proved rewrite-trace replay and CT verification. -/
inductive RewriteInst where
  | movRR      (dst src : Gpr)
  | shlImm8    (r : Gpr) (imm : UInt8)
  | shlOne     (r : Gpr)
  | shrImm8    (r : Gpr) (imm : UInt8)
  | orRR       (dst src : Gpr)
  | bswap64    (r : Gpr)
  | rol64      (r : Gpr) (imm : UInt8)
  | alu32      (op : ExtAlu32Op) (dst src : Gpr)
  | zext32     (r : Gpr)
  | loadMem    (dst addrReg : Gpr)
  | storeMem   (addrReg valReg : Gpr)
  | cmpRR      (lhs rhs : Gpr)
  | condBranch (cc : CondCode) (target : Nat)
  | ret
  deriving DecidableEq, Repr

/-- Exact x86-64 condition-code second opcode byte (`0x0F 0x80+cc`). -/
def rwCondOpcode : CondCode → UInt8
  | .eq  => 0x84
  | .ne  => 0x85
  | .ult => 0x82
  | .uge => 0x83
  | .ule => 0x86
  | .ugt => 0x87
  | .slt => 0x8C
  | .sge => 0x8D
  | .sle => 0x8E
  | .sgt => 0x8F

/-- Helper for REX.W byte with `reg` (R bit = 4) and `rm` (B bit = 1). -/
def rwRexW (reg rm : Gpr) : UInt8 :=
  (0x48 : UInt8) ||| (if reg.isExt then 4 else 0) ||| (if rm.isExt then 1 else 0)

/-- Helper for register-register ModRM byte (`mod = 11`). -/
def rwModRmRR (reg rm : Gpr) : UInt8 :=
  (0xC0 : UInt8) ||| (reg.low3 <<< 3) ||| rm.low3

/-- Exact x86-64 machine-byte encoding of each `RewriteInst`.
    Key length-changing pairs:
    - `shlImm8 .r15 1` = `[0x49, 0xC1, 0xE7, 0x01]` (4 B) vs `shlOne .r15` = `[0x49, 0xD1, 0xE7]` (3 B)
    - `movRR dst src` = 3 B
    - `bswap64 r` = 3 B
    - `rol64 r imm` = 4 B
    - `zext32 r` (`REX mov r32, r32`) = 3 B
    - `condBranch cc target` (`0F 8x rel32`) = 6 B
    - `ret` (`C3`) = 1 B. -/
def encodeRWInst : RewriteInst → List UInt8
  | .movRR dst src =>
    [rwRexW src dst, 0x89, rwModRmRR src dst]
  | .shlImm8 r imm =>
    [if r.isExt then 0x49 else 0x48, 0xC1, (0xE0 : UInt8) + r.low3, imm]
  | .shlOne r =>
    [if r.isExt then 0x49 else 0x48, 0xD1, (0xE0 : UInt8) + r.low3]
  | .shrImm8 r imm =>
    [if r.isExt then 0x49 else 0x48, 0xC1, (0xE8 : UInt8) + r.low3, imm]
  | .orRR dst src =>
    [rwRexW src dst, 0x09, rwModRmRR src dst]
  | .bswap64 r =>
    [if r.isExt then 0x49 else 0x48, 0x0F, (0xC8 : UInt8) + r.low3]
  | .rol64 r imm =>
    [if r.isExt then 0x49 else 0x48, 0xC1, (0xC0 : UInt8) + r.low3, imm]
  | .alu32 op dst src =>
    let rb : UInt8 := (if src.isExt then (4 : UInt8) else 0) ||| (if dst.isExt then 1 else 0)
    (if rb == 0 then [] else [(0x40 : UInt8) ||| rb]) ++ [alu32Opcode op, rwModRmRR src dst]
  | .zext32 r =>
    let rb : UInt8 := if r.isExt then 5 else 0
    [(0x40 : UInt8) ||| rb, 0x89, rwModRmRR r r]
  | .loadMem dst addrReg =>
    if addrReg.low3 == 4 then
      [rwRexW dst addrReg, 0x8B, (dst.low3 <<< 3) ||| 4, 0x24]
    else if addrReg.low3 == 5 then
      [rwRexW dst addrReg, 0x8B, (0x40 : UInt8) ||| (dst.low3 <<< 3) ||| 5, 0x00]
    else
      [rwRexW dst addrReg, 0x8B, (dst.low3 <<< 3) ||| addrReg.low3]
  | .storeMem addrReg valReg =>
    if addrReg.low3 == 4 then
      [rwRexW valReg addrReg, 0x89, (valReg.low3 <<< 3) ||| 4, 0x24]
    else if addrReg.low3 == 5 then
      [rwRexW valReg addrReg, 0x89, (0x40 : UInt8) ||| (valReg.low3 <<< 3) ||| 5, 0x00]
    else
      [rwRexW valReg addrReg, 0x89, (valReg.low3 <<< 3) ||| addrReg.low3]
  | .cmpRR lhs rhs =>
    [rwRexW rhs lhs, 0x39, rwModRmRR rhs lhs]
  | .condBranch cc target =>
    [0x0F, rwCondOpcode cc] ++ u32ToLeBytes (BitVec.ofNat 32 target)
  | .ret =>
    [0xC3]

/-- Concrete byte-level witness: `shlImm8 .r15 1` encodes to `49 C1 E7 01` (4 bytes). -/
theorem encodeRWInst_shlImm8_r15_one :
    encodeRWInst (.shlImm8 .r15 1) = [0x49, 0xC1, 0xE7, 0x01] := rfl

/-- Concrete byte-level witness: `shlOne .r15` encodes to `49 D1 E7` (3 bytes). -/
theorem encodeRWInst_shlOne_r15 :
    encodeRWInst (.shlOne .r15) = [0x49, 0xD1, 0xE7] := rfl

/-- Exact encoded machine byte stream of a `RewriteInst` program. -/
def encodeRWProg (prog : List RewriteInst) : List UInt8 :=
  prog.flatMap encodeRWInst

/-- Total encoded byte length of a `RewriteInst` program. -/
def encodedBytesLen (prog : List RewriteInst) : Nat :=
  (encodeRWProg prog).length

/-- Exact byte offset (instruction fetch PC) of instruction index `pc` in `prog`. -/
def byteOffsetRW (prog : List RewriteInst) (pc : Nat) : Nat :=
  encodedBytesLen (prog.take pc)

theorem encodedBytesLen_nil : encodedBytesLen [] = 0 := rfl

theorem encodedBytesLen_cons (ins : RewriteInst) (rest : List RewriteInst) :
    encodedBytesLen (ins :: rest) = (encodeRWInst ins).length + encodedBytesLen rest := by
  simp [encodedBytesLen, encodeRWProg]

theorem encodedBytesLen_append (p q : List RewriteInst) :
    encodedBytesLen (p ++ q) = encodedBytesLen p + encodedBytesLen q := by
  induction p with
  | nil => simp [encodedBytesLen_nil]
  | cons x xs ih =>
    simp [List.cons_append, encodedBytesLen_cons, ih, Nat.add_assoc]

/-- Observable constant-time leakage event emitted directly from each executed instruction. -/
inductive LeakEvent where
  | fetchPC     (pc : Nat)
  | branchTaken (pc : Nat) (taken : Bool)
  | memAccess   (pc : Nat) (addr : W)
  deriving DecidableEq, Repr

/-- Explicit machine state (zero default memory; initial state always takes arbitrary
    caller-supplied `(regs0 : RegFile)` and `(mem0 : Mem)`). -/
structure RWState where
  pc     : Nat
  regs   : RegFile
  flags  : Option X86Flags
  mem    : Mem
  halted : Bool
  fault  : Bool

/-- Construct an initial machine state with explicit non-default registers and memory. -/
def mkInitRWState (regs0 : RegFile) (mem0 : Mem) : RWState :=
  { pc := 0, regs := regs0, flags := none, mem := mem0, halted := false, fault := false }

/-- 32-bit zero extension into a 64-bit word (`mov r32, r32`). -/
def zext32Val (v : W) : W :=
  (v.setWidth 32).setWidth 64

/-- Pure single-instruction execution (restricted flag rule: arithmetic, shift, `orRR`,
    `bswap64`, `rol64`, and `alu32` clear `flags := none`; only `cmpRR` writes `some flags`). -/
def stepRWInst (bpc : Nat) (ins : RewriteInst) (s : RWState) : RWState × List LeakEvent :=
  let fetchEv := LeakEvent.fetchPC bpc
  match ins with
  | .movRR dst src =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs dst (s.regs src) }, [fetchEv])
  | .shlImm8 r imm =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs r (s.regs r <<< (imm.toNat % 64)),
              flags := none }, [fetchEv])
  | .shlOne r =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs r (s.regs r <<< 1),
              flags := none }, [fetchEv])
  | .shrImm8 r imm =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs r (s.regs r >>> (imm.toNat % 64)),
              flags := none }, [fetchEv])
  | .orRR dst src =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs dst (s.regs dst ||| s.regs src),
              flags := none }, [fetchEv])
  | .bswap64 r =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs r (bswap64 (s.regs r)),
              flags := none }, [fetchEv])
  | .rol64 r imm =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs r (rol64 (s.regs r) imm.toNat),
              flags := none }, [fetchEv])
  | .alu32 op dst src =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs dst (evalAlu32 op (s.regs dst) (s.regs src)),
              flags := none }, [fetchEv])
  | .zext32 r =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs r (zext32Val (s.regs r)) }, [fetchEv])
  | .loadMem dst addrReg =>
    let addr := s.regs addrReg
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs dst (readMem64Le s.mem addr) },
     [fetchEv, .memAccess bpc addr])
  | .storeMem addrReg valReg =>
    let addr := s.regs addrReg
    ({ s with pc := s.pc + 1,
              mem := writeMem64Le s.mem addr (s.regs valReg) },
     [fetchEv, .memAccess bpc addr])
  | .cmpRR lhs rhs =>
    ({ s with pc := s.pc + 1,
              flags := some (flagsOfSub (s.regs lhs) (s.regs rhs)) }, [fetchEv])
  | .condBranch cc target =>
    match s.flags with
    | none => ({ s with fault := true }, [fetchEv])
    | some fl =>
      let taken := evalCond cc fl
      ({ s with pc := if taken then target else s.pc + 1 },
       [fetchEv, .branchTaken bpc taken])
  | .ret =>
    ({ s with halted := true }, [fetchEv])

/-- Fetch-and-step one instruction from `prog` at `s.pc`. -/
def stepRW (prog : List RewriteInst) (s : RWState) : RWState × List LeakEvent :=
  if s.halted || s.fault then
    (s, [])
  else
    match prog[s.pc]? with
    | none => ({ s with fault := true }, [])
    | some ins => stepRWInst (byteOffsetRW prog s.pc) ins s

/-- Deterministic fuel-bounded execution returning `(finalState, leakTrace)` upon clean `ret`. -/
def execRW (prog : List RewriteInst) : Nat → RWState → Option (RWState × List LeakEvent)
  | 0, s => if s.halted && !s.fault then some (s, []) else none
  | fuel + 1, s =>
    if s.fault then none
    else if s.halted then some (s, [])
    else
      let (s', evs) := stepRW prog s
      match execRW prog fuel s' with
      | none => none
      | some (sf, rest) => some (sf, evs ++ rest)

/-- Functional equivalence on halted final states: exact return register `rax`,
    all System V AMD64 live/preserved registers (`rbx, rbp, r12..r15, rsp`), and exact final `mem`. -/
def RWFunctionalEquiv (sf₁ sf₂ : RWState) : Prop :=
  sf₁.halted = true ∧ sf₂.halted = true ∧
  sf₁.fault = false ∧ sf₂.fault = false ∧
  sf₂.regs .rax = sf₁.regs .rax ∧
  sf₂.mem = sf₁.mem ∧
  (∀ r : Gpr, r.isSysVPreserved = true → sf₂.regs r = sf₁.regs r)

theorem RWFunctionalEquiv.refl {s : RWState} (hh : s.halted = true) (hf : s.fault = false) :
    RWFunctionalEquiv s s :=
  ⟨hh, hh, hf, hf, rfl, rfl, fun _ _ => rfl⟩

theorem RWFunctionalEquiv.trans {s₁ s₂ s₃ : RWState}
    (h12 : RWFunctionalEquiv s₁ s₂) (h23 : RWFunctionalEquiv s₂ s₃) :
    RWFunctionalEquiv s₁ s₃ := by
  rcases h12 with ⟨hh1, _, hf1, _, hrax12, hmem12, hsys12⟩
  rcases h23 with ⟨_, hh3, _, hf3, hrax23, hmem23, hsys23⟩
  exact ⟨hh1, hh3, hf1, hf3, hrax23.trans hrax12, hmem23.trans hmem12,
    fun r hr => (hsys23 r hr).trans (hsys12 r hr)⟩

/-- Monotonicity of `execRW` in fuel: if `prog` halts within `f₁` steps, it yields the exact
    same final state and leakage trace for any `f₂ ≥ f₁`. -/
theorem execRW_fuel_mono (prog : List RewriteInst) :
    ∀ {f₁ f₂ : Nat} {s sf : RWState} {tr : List LeakEvent},
      f₁ ≤ f₂ → execRW prog f₁ s = some (sf, tr) → execRW prog f₂ s = some (sf, tr) := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ s sf tr _ hex
    cases f₂ with
    | zero => exact hex
    | succ f₂' =>
      simp only [execRW] at hex ⊢
      by_cases hf : s.fault = true
      · simp [hf] at hex
      · by_cases hh : s.halted = true
        · simp [hf, hh] at hex ⊢; exact hex
        · simp [hf, hh] at hex
  | succ f₁' ih =>
    intro f₂ s sf tr hle hex
    cases f₂ with
    | zero => omega
    | succ f₂' =>
      simp only [execRW] at hex ⊢
      by_cases hf : s.fault = true
      · simp [hf] at hex
      · by_cases hh : s.halted = true
        · simp [hf, hh] at hex ⊢; exact hex
        · simp only [hf, hh, Bool.false_eq_true, ↓reduceIte] at hex ⊢
          cases hrec : execRW prog f₁' (stepRW prog s).1 with
          | none => rw [hrec] at hex; cases hex
          | some p =>
            rw [hrec] at hex
            have hrec2 := ih (by omega : f₁' ≤ f₂') hrec
            rw [hrec2]
            exact hex

/-! ============================================================================
    SECTION 2: Rewrite Rules, Side Conditions & Five Certified Rules
    ============================================================================ -/

/-- Side conditions attached to a rewrite rule. -/
structure RewriteSideCond where
  flagsDeadAfterWindow : Bool
  noInteriorJumpTarget : Bool
  scratchDead          : Option Gpr
  deriving DecidableEq, Repr

/-- Register-file agreement everywhere except an optional dead scratch register. -/
def agreeExcept (dead : Option Gpr) (r₁ r₂ : RegFile) : Prop :=
  ∀ g : Gpr, some g ≠ dead → r₁ g = r₂ g

private theorem agreeExcept_update_same (dead : Option Gpr) {r₁ r₂ : RegFile}
    (h : agreeExcept dead r₁ r₂) (dst : Gpr) (v : W) :
    agreeExcept dead (updateReg r₁ dst v) (updateReg r₂ dst v) := by
  intro g hg
  by_cases heq : g = dst
  · subst heq; simp [updateReg_eq]
  · rw [updateReg_ne _ _ heq, updateReg_ne _ _ heq]; exact h g hg

/-- Straight-line window check: rewrite windows contain neither `condBranch` nor `ret`. -/
def isStraightLineInst : RewriteInst → Bool
  | .condBranch _ _ => false
  | .ret            => false
  | _               => true

def isStraightLineWindow (w : List RewriteInst) : Bool :=
  w.all isStraightLineInst

/-- Pure execution of a straight-line instruction window (ignoring byte-PC leakage). -/
def execWindow : List RewriteInst → RWState → RWState
  | [], s => s
  | ins :: rest, s => execWindow rest (stepRWInst 0 ins s).1

/-- Certified rewrite rule carrying its exact side conditions, instruction/byte non-growth
    proofs, and universal semantic soundness proof obligation. -/
structure RewriteRule where
  ruleId          : Nat
  pattern         : List RewriteInst
  replacement     : List RewriteInst
  sideCond        : RewriteSideCond
  patNonEmpty     : 0 < pattern.length
  patStraightLine : isStraightLineWindow pattern = true
  repStraightLine : isStraightLineWindow replacement = true
  lenLe           : replacement.length ≤ pattern.length
  bytesLe         : encodedBytesLen replacement ≤ encodedBytesLen pattern
  scratchValid    : ∀ tmp, sideCond.scratchDead = some tmp →
                      tmp ≠ .rax ∧ tmp.isSysVPreserved = false
  sound           : ∀ (s₁ s₂ : RWState),
    s₁.halted = false → s₁.fault = false →
    s₂.halted = false → s₂.fault = false →
    s₁.mem = s₂.mem →
    agreeExcept sideCond.scratchDead s₁.regs s₂.regs →
    (sideCond.flagsDeadAfterWindow = false → s₁.flags = s₂.flags) →
    let s₁' := execWindow pattern s₁
    let s₂' := execWindow replacement s₂
    s₁'.halted = false ∧ s₁'.fault = false ∧
    s₂'.halted = false ∧ s₂'.fault = false ∧
    s₁'.mem = s₂'.mem ∧
    agreeExcept sideCond.scratchDead s₁'.regs s₂'.regs ∧
    (sideCond.flagsDeadAfterWindow = false → s₁'.flags = s₂'.flags)

/-- Helper: any 64-bit word whose upper 32 bits are zero is fixed by `zext32Val`. -/
private theorem zext32Val_of_upper_zero {v : W} (h : (v >>> (32 : Nat)) = 0#64) :
    zext32Val v = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold zext32Val
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
  by_cases h32 : i < 32
  · simp [h32]
  · simp only [decide_eq_false h32, Bool.false_and]
    have hbit := congrArg (fun x => x.getLsbD (i - 32)) h
    rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_zero] at hbit
    have hadd : 32 + (i - 32) = i := by omega
    rw [hadd] at hbit
    exact hbit.symm

/-- Reusing `NobleNativeExt.evalAlu32_upper_zero`: `zext32Val` after any 32-bit ALU op is a no-op. -/
theorem zext32Val_evalAlu32 (op : ExtAlu32Op) (x y : W) :
    zext32Val (evalAlu32 op x y) = evalAlu32 op x y :=
  zext32Val_of_upper_zero (evalAlu32_upper_zero op x y)

/-- Helper: `updateReg (updateReg regs r v₁) r v₂ = updateReg regs r v₂`. -/
private theorem updateReg_overwrite (regs : RegFile) (r : Gpr) (v₁ v₂ : W) :
    updateReg (updateReg regs r v₁) r v₂ = updateReg regs r v₂ := by
  funext g
  by_cases h : g = r
  · subst h; simp [updateReg_eq]
  · rw [updateReg_ne _ _ h, updateReg_ne _ _ h, updateReg_ne _ _ h]

/-- Helper: `updateReg regs r (regs r) = regs`. -/
private theorem updateReg_self (regs : RegFile) (r : Gpr) :
    updateReg regs r (regs r) = regs := by
  funext g
  by_cases h : g = r
  · subst h; simp [updateReg_eq]
  · rw [updateReg_ne _ _ h]

/-- **Rule 1 (`rule1_compact_shift_one`)**:
    `[shlImm8 r 1]` (4 B) -> `[shlOne r]` (3 B, `-1 B`, proved functionally equivalent for all 64-bit values). -/
def rule1_compact_shift_one (r : Gpr) : RewriteRule where
  ruleId          := 1
  pattern         := [.shlImm8 r 1]
  replacement     := [.shlOne r]
  sideCond        := { flagsDeadAfterWindow := false, noInteriorJumpTarget := true, scratchDead := none }
  patNonEmpty     := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe           := Nat.le_refl 1
  bytesLe         := by simp [encodedBytesLen, encodeRWProg, encodeRWInst]
  scratchValid    := fun _ h => by cases h
  sound           := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hmem hregs _
    have hregEq : s₁.regs = s₂.regs := funext fun g => hregs g (by simp)
    refine ⟨hh1, hf1, hh2, hf2, hmem, ?_, fun _ => rfl⟩
    intro g _
    simp only [execWindow, stepRWInst, hregEq]
    rfl

/-- Exact byte savings of Rule 1: `4 B -> 3 B` (`-1 B`). -/
theorem rule1_byte_savings (r : Gpr) :
    encodedBytesLen (rule1_compact_shift_one r).pattern = 4 ∧
    encodedBytesLen (rule1_compact_shift_one r).replacement = 3 := by
  constructor <;> simp [rule1_compact_shift_one, encodedBytesLen, encodeRWProg, encodeRWInst]

/-- **Rule 2 (`rule2_dead_self_mov_elim`)**:
    `[movRR r r]` (3 B) -> `[]` (0 B, `-3 B`, `-1` inst). -/
def rule2_dead_self_mov_elim (r : Gpr) : RewriteRule where
  ruleId          := 2
  pattern         := [.movRR r r]
  replacement     := []
  sideCond        := { flagsDeadAfterWindow := false, noInteriorJumpTarget := true, scratchDead := none }
  patNonEmpty     := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe           := Nat.zero_le 1
  bytesLe         := Nat.zero_le _
  scratchValid    := fun _ h => by cases h
  sound           := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hmem hregs hfl
    have hregEq : s₁.regs = s₂.regs := funext fun g => hregs g (by simp)
    refine ⟨hh1, hf1, hh2, hf2, hmem, ?_, fun h => hfl h⟩
    intro g _
    simp only [execWindow, stepRWInst, updateReg_self, hregEq]

/-- Exact byte & instruction savings of Rule 2: `3 B -> 0 B`, `1 -> 0` inst. -/
theorem rule2_byte_savings (r : Gpr) :
    encodedBytesLen (rule2_dead_self_mov_elim r).pattern = 3 ∧
    encodedBytesLen (rule2_dead_self_mov_elim r).replacement = 0 := by
  constructor <;> simp [rule2_dead_self_mov_elim, encodedBytesLen, encodeRWProg, encodeRWInst]

/-- **Rule 3 (`rule3_double_bswap64_cancel`)**:
    `[bswap64 r, bswap64 r]` (6 B) -> `[]` (0 B, `-6 B`, `-2` insts),
    directly reusing `NobleNativeExt.bswap64_involution`. -/
def rule3_double_bswap64_cancel (r : Gpr) : RewriteRule where
  ruleId          := 3
  pattern         := [.bswap64 r, .bswap64 r]
  replacement     := []
  sideCond        := { flagsDeadAfterWindow := true, noInteriorJumpTarget := true, scratchDead := none }
  patNonEmpty     := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe           := Nat.zero_le 2
  bytesLe         := Nat.zero_le _
  scratchValid    := fun _ h => by cases h
  sound           := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hmem hregs _
    have hregEq : s₁.regs = s₂.regs := funext fun g => hregs g (by simp)
    refine ⟨hh1, hf1, hh2, hf2, hmem, ?_, fun h => Bool.noConfusion h⟩
    intro g _
    simp only [execWindow, stepRWInst, updateReg_eq, updateReg_overwrite,
      bswap64_involution, updateReg_self, hregEq]

/-- Exact byte & instruction savings of Rule 3: `6 B -> 0 B`, `2 -> 0` insts. -/
theorem rule3_byte_savings (r : Gpr) :
    encodedBytesLen (rule3_double_bswap64_cancel r).pattern = 6 ∧
    encodedBytesLen (rule3_double_bswap64_cancel r).replacement = 0 := by
  constructor <;> simp [rule3_double_bswap64_cancel, encodedBytesLen, encodeRWProg, encodeRWInst]

/-- Algebraic core for Rule 4: shift-left + shift-right + OR equals `rol64` for `0 < k < 64`. -/
private theorem shift_or_eq_rol64 (v : W) (k : UInt8) (hk0 : 0 < k.toNat) (hk64 : k.toNat < 64) :
    (v <<< (k.toNat % 64)) ||| (v >>> (((64 : UInt8) - k).toNat % 64)) = rol64 v k.toNat := by
  have hkmod : k.toNat % 64 = k.toNat := Nat.mod_eq_of_lt hk64
  have hksub : ((64 : UInt8) - k).toNat = 64 - k.toNat := by
    have hle : k ≤ (64 : UInt8) := UInt8.le_iff_toNat_le.mpr (Nat.le_of_lt hk64)
    rw [UInt8.toNat_sub_of_le (64 : UInt8) k hle]
    rfl
  have hksubmod : ((64 : UInt8) - k).toNat % 64 = 64 - k.toNat := by
    rw [hksub]; exact Nat.mod_eq_of_lt (by omega)
  have hne0 : (k.toNat == 0) = false := beq_false_of_ne (by omega)
  simp only [rol64, hkmod, hksubmod, hne0, Bool.false_eq_true, ↓reduceIte]

/-- **Rule 4 (`rule4_rotate64_fuse`)**:
    `[movRR tmp r, shlImm8 r k, shrImm8 tmp (64 - k), orRR r tmp]` (14 B, 4 insts) ->
    `[rol64 r k]` (4 B, 1 inst; `-10 B`, `-3` insts),
    requiring `0 < k < 64`, `tmp ≠ r`, `scratchDead tmp`, and `flagsDeadAfterWindow`. -/
def rule4_rotate64_fuse (r tmp : Gpr) (k : UInt8)
    (hk0 : 0 < k.toNat) (hk64 : k.toNat < 64)
    (hne : tmp ≠ r) (htmpRax : tmp ≠ .rax) (htmpSysV : tmp.isSysVPreserved = false) :
    RewriteRule where
  ruleId          := 4
  pattern         := [.movRR tmp r, .shlImm8 r k, .shrImm8 tmp ((64 : UInt8) - k), .orRR r tmp]
  replacement     := [.rol64 r k]
  sideCond        := { flagsDeadAfterWindow := true, noInteriorJumpTarget := true, scratchDead := some tmp }
  patNonEmpty     := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe           := by simp
  bytesLe         := by simp [encodedBytesLen, encodeRWProg, encodeRWInst]
  scratchValid    := by
    intro t ht
    injection ht with hteq
    subst hteq
    exact ⟨htmpRax, htmpSysV⟩
  sound           := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hmem hregs _
    have hr_ne_tmp : r ≠ tmp := hne.symm
    have hsr : s₁.regs r = s₂.regs r := hregs r (fun h => by injection h with h'; exact hr_ne_tmp h')
    refine ⟨hh1, hf1, hh2, hf2, hmem, ?_, fun h => Bool.noConfusion h⟩
    intro g hg
    have hg_ne_tmp : g ≠ tmp := fun h => hg (congrArg some h)
    simp only [execWindow, stepRWInst]
    rw [updateReg_ne _ _ hr_ne_tmp, updateReg_ne _ _ hne, updateReg_eq,
        updateReg_ne _ _ hr_ne_tmp, updateReg_eq, updateReg_eq, hsr]
    by_cases hgr : g = r
    · subst hgr
      rw [updateReg_eq, updateReg_eq]
      exact shift_or_eq_rol64 (s₂.regs g) k hk0 hk64
    · rw [updateReg_ne _ _ hgr, updateReg_ne _ _ hg_ne_tmp, updateReg_ne _ _ hgr,
          updateReg_ne _ _ hg_ne_tmp, updateReg_ne _ _ hgr]
      exact hregs g hg

/-- Exact byte & instruction savings of Rule 4: `14 B -> 4 B` (`-10 B`), `4 -> 1` insts (`-3`). -/
theorem rule4_byte_savings (r tmp : Gpr) (k : UInt8)
    (hk0 : 0 < k.toNat) (hk64 : k.toNat < 64)
    (hne : tmp ≠ r) (htmpRax : tmp ≠ .rax) (htmpSysV : tmp.isSysVPreserved = false) :
    encodedBytesLen (rule4_rotate64_fuse r tmp k hk0 hk64 hne htmpRax htmpSysV).pattern = 14 ∧
    encodedBytesLen (rule4_rotate64_fuse r tmp k hk0 hk64 hne htmpRax htmpSysV).replacement = 4 := by
  constructor <;> simp [rule4_rotate64_fuse, encodedBytesLen, encodeRWProg, encodeRWInst]

/-- **Rule 5 (`rule5_redundant_zext32_elim`)**:
    `[alu32 op dst src, zext32 dst]` -> `[alu32 op dst src]` (`-3 B`, `-1` inst),
    directly reusing `NobleNativeExt.evalAlu32_upper_zero`. -/
def rule5_redundant_zext32_elim (op : ExtAlu32Op) (dst src : Gpr) : RewriteRule where
  ruleId          := 5
  pattern         := [.alu32 op dst src, .zext32 dst]
  replacement     := [.alu32 op dst src]
  sideCond        := { flagsDeadAfterWindow := false, noInteriorJumpTarget := true, scratchDead := none }
  patNonEmpty     := by simp
  patStraightLine := rfl
  repStraightLine := rfl
  lenLe           := by simp
  bytesLe         := by
    simp [encodedBytesLen, encodeRWProg, encodeRWInst]
  scratchValid    := fun _ h => by cases h
  sound           := by
    intro s₁ s₂ hh1 hf1 hh2 hf2 hmem hregs _
    have hregEq : s₁.regs = s₂.regs := funext fun g => hregs g (by simp)
    refine ⟨hh1, hf1, hh2, hf2, hmem, ?_, fun _ => rfl⟩
    intro g _
    simp only [execWindow, stepRWInst, updateReg_eq, updateReg_overwrite,
      zext32Val_evalAlu32, hregEq]

/-- Exact byte savings of Rule 5: `encodedBytesLen pat = encodedBytesLen rep + 3` (`-3 B`). -/
theorem rule5_byte_savings (op : ExtAlu32Op) (dst src : Gpr) :
    encodedBytesLen (rule5_redundant_zext32_elim op dst src).pattern =
    encodedBytesLen (rule5_redundant_zext32_elim op dst src).replacement + 3 := by
  simp [rule5_redundant_zext32_elim, encodedBytesLen, encodeRWProg, encodeRWInst]

/-! ============================================================================
    SECTION 3: Content-Addressed Trace Replay & One-Time Soundness Theorem
    ============================================================================ -/

/-- A single content-addressed rewrite trace step (`drvcs`-style recipe entry). -/
structure RewriteTraceStep where
  offset : Nat
  ruleId : Nat
  deriving DecidableEq, Repr

/-- A full rewrite recipe trace. -/
abbrev RewriteTrace := List RewriteTraceStep

/-- Remap a target instruction index after replacing `[off, off + oldLen)` with length `newLen`. -/
def remapIndex (off oldLen newLen tgt : Nat) : Nat :=
  if tgt ≤ off then tgt else tgt - oldLen + newLen

/-- Remap any `condBranch` target inside an instruction. -/
def remapInst (off oldLen newLen : Nat) : RewriteInst → RewriteInst
  | .condBranch cc tgt => .condBranch cc (remapIndex off oldLen newLen tgt)
  | ins                => ins

private theorem encodeRWInst_remapInst_len (off oldLen newLen : Nat) (ins : RewriteInst) :
    (encodeRWInst (remapInst off oldLen newLen ins)).length = (encodeRWInst ins).length := by
  cases ins <;> simp [remapInst, encodeRWInst, u32ToLeBytes]

private theorem encodedBytesLen_map_remap (off oldLen newLen : Nat) (p : List RewriteInst) :
    encodedBytesLen (p.map (remapInst off oldLen newLen)) = encodedBytesLen p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    simp [encodedBytesLen_cons, encodeRWInst_remapInst_len, ih]

/-- Splice `replacement` in place of `[off, off + oldLen)` and remap all external branch targets. -/
def spliceAndRemap (prog : List RewriteInst) (off oldLen : Nat)
    (replacement : List RewriteInst) : List RewriteInst :=
  let pre  := (prog.take off).map (remapInst off oldLen replacement.length)
  let post := (prog.drop (off + oldLen)).map (remapInst off oldLen replacement.length)
  pre ++ replacement ++ post

/-- Check that no `condBranch` in `prog` targets strictly inside `(off, off + oldLen)`. -/
def checkNoInteriorJumpTarget (prog : List RewriteInst) (off oldLen : Nat) : Bool :=
  prog.all fun ins =>
    match ins with
    | .condBranch _ tgt => decide (tgt ≤ off ∨ off + oldLen ≤ tgt)
    | _                 => true

/-- Conservative forward check proving flags are overwritten or never read starting from `pc`. -/
def checkFlagsDeadFrom (prog : List RewriteInst) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, pc =>
    match prog[pc]? with
    | none => false
    | some .ret => true
    | some (.cmpRR _ _) => true
    | some (.shlImm8 _ _) | some (.shlOne _) | some (.shrImm8 _ _)
    | some (.orRR _ _) | some (.bswap64 _) | some (.rol64 _ _) | some (.alu32 _ _ _) => true
    | some (.condBranch _ _) => false
    | some (.movRR _ _) | some (.zext32 _) | some (.loadMem _ _) | some (.storeMem _ _) =>
      checkFlagsDeadFrom prog fuel (pc + 1)

/-- Whether instruction `ins` reads register `r` (or observes it on `ret`). -/
def instReadsReg (ins : RewriteInst) (r : Gpr) : Bool :=
  match ins with
  | .movRR _ src          => src == r
  | .shlImm8 dst _        => dst == r
  | .shlOne dst           => dst == r
  | .shrImm8 dst _        => dst == r
  | .orRR dst src         => dst == r || src == r
  | .bswap64 dst          => dst == r
  | .rol64 dst _          => dst == r
  | .alu32 _ dst src      => dst == r || src == r
  | .zext32 dst           => dst == r
  | .loadMem _ addrReg    => addrReg == r
  | .storeMem addrReg val => addrReg == r || val == r
  | .cmpRR lhs rhs        => lhs == r || rhs == r
  | .condBranch _ _       => false
  | .ret                  => r == .rax || r.isSysVPreserved

/-- Check that scratch register `tmp` is never read anywhere outside `[off, off + oldLen)`. -/
def checkScratchDeadOutside (prog : List RewriteInst) (off oldLen : Nat) (tmp : Gpr) : Bool :=
  (prog.take off).all (fun ins => !instReadsReg ins tmp) &&
  (prog.drop (off + oldLen)).all (fun ins => !instReadsReg ins tmp)

/-- Decidable check that `prog` at `off` satisfies all side conditions of `rule`. -/
def checkSideCond (prog : List RewriteInst) (off : Nat) (rule : RewriteRule) : Bool :=
  let noJumpOk := checkNoInteriorJumpTarget prog off rule.pattern.length
  let flagsOk :=
    if rule.sideCond.flagsDeadAfterWindow then
      checkFlagsDeadFrom prog (prog.length + 1) (off + rule.pattern.length)
    else
      true
  let scratchOk :=
    match rule.sideCond.scratchDead with
    | none     => true
    | some tmp => checkScratchDeadOutside prog off rule.pattern.length tmp
  noJumpOk && flagsOk && scratchOk

/-- Resolve one of the 5 certified `RewriteRule`s matching `prog.drop step.offset` for `step.ruleId`. -/
def resolveRuleAt (prog : List RewriteInst) (step : RewriteTraceStep) : Option RewriteRule :=
  if decide (step.offset ≤ prog.length) then
    match step.ruleId, prog.drop step.offset with
    | 1, .shlImm8 r imm :: _ =>
      if imm == 1 then some (rule1_compact_shift_one r) else none
    | 2, .movRR r r' :: _ =>
      if r == r' then some (rule2_dead_self_mov_elim r) else none
    | 3, .bswap64 r :: .bswap64 r' :: _ =>
      if r == r' then some (rule3_double_bswap64_cancel r) else none
    | 4, .movRR tmp r :: .shlImm8 r₁ k :: .shrImm8 tmp₁ k' :: .orRR r₂ tmp₂ :: _ =>
      if h : (r₁ = r) ∧ (r₂ = r) ∧ (tmp₁ = tmp) ∧ (tmp₂ = tmp) ∧
             (k' = (64 : UInt8) - k) ∧ (0 < k.toNat) ∧ (k.toNat < 64) ∧
             (tmp ≠ r) ∧ (tmp ≠ .rax) ∧ (tmp.isSysVPreserved = false) then
        some (rule4_rotate64_fuse r tmp k h.2.2.2.2.2.1 h.2.2.2.2.2.2.1
                h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2)
      else
        none
    | 5, .alu32 op dst src :: .zext32 dst' :: _ =>
      if dst' == dst then some (rule5_redundant_zext32_elim op dst src) else none
    | _, _ => none
  else
    none

/-- Check whether a single `RewriteTraceStep` is valid on `prog`. -/
def checkStepValid (prog : List RewriteInst) (step : RewriteTraceStep) : Bool :=
  match resolveRuleAt prog step with
  | none      => false
  | some rule => checkSideCond prog step.offset rule

/-- Purely functional single-step trace application (fail-closed: invalid step leaves `prog` unchanged). -/
def applyRewriteStep (prog : List RewriteInst) (step : RewriteTraceStep) : List RewriteInst :=
  match resolveRuleAt prog step with
  | none      => prog
  | some rule =>
    if checkSideCond prog step.offset rule then
      spliceAndRemap prog step.offset rule.pattern.length rule.replacement
    else
      prog

/-- Validate an entire rewrite trace step-by-step. -/
def checkRewriteTrace (prog : List RewriteInst) : RewriteTrace → Bool
  | []           => true
  | step :: rest =>
    checkStepValid prog step && checkRewriteTrace (applyRewriteStep prog step) rest

/-- Purely functional recipe replay (`new_prog = applyRewriteTrace old_prog trace`). -/
def applyRewriteTrace (prog : List RewriteInst) : RewriteTrace → List RewriteInst
  | []           => prog
  | step :: rest => applyRewriteTrace (applyRewriteStep prog step) rest

/-! ### Helper Lemmas for Splicing, Indexing, Window Execution & Simulation -/

private theorem resolveRuleAt_decomp {prog : List RewriteInst} {step : RewriteTraceStep}
    {rule : RewriteRule} (h : resolveRuleAt prog step = some rule) :
    step.offset ≤ prog.length ∧
    prog = prog.take step.offset ++ rule.pattern ++ prog.drop (step.offset + rule.pattern.length) := by
  unfold resolveRuleAt at h
  by_cases hle : step.offset ≤ prog.length
  · simp only [hle, decide_true, ↓reduceIte] at h
    have hsplit : prog = prog.take step.offset ++ prog.drop step.offset :=
      (List.take_append_drop step.offset prog).symm
    cases hrid : step.ruleId with
    | zero => simp [hrid] at h
    | succ n =>
      cases n with
      | zero =>
        cases hd : prog.drop step.offset with
        | nil => simp [hrid, hd] at h
        | cons i rest =>
          cases i <;> simp [hrid, hd] at h
          case shlImm8 r imm =>
            rcases h with ⟨himm, hrule⟩
            subst himm; subst hrule
            refine ⟨hle, ?_⟩
            have hdrop : prog.drop (step.offset + 1) = rest := by
              rw [← List.drop_drop, hd]; rfl
            simp only [rule1_compact_shift_one, List.length_cons, List.length_nil, Nat.zero_add,
              hdrop, List.append_assoc, List.cons_append, List.nil_append]
            rw [← hd]; exact hsplit
      | succ n =>
        cases n with
        | zero =>
          cases hd : prog.drop step.offset with
          | nil => simp [hrid, hd] at h
          | cons i rest =>
            cases i <;> simp [hrid, hd] at h
            case movRR r r' =>
              rcases h with ⟨hrr, hrule⟩
              subst hrr; subst hrule
              refine ⟨hle, ?_⟩
              have hdrop : prog.drop (step.offset + 1) = rest := by
                rw [← List.drop_drop, hd]; rfl
              simp only [rule2_dead_self_mov_elim, List.length_cons, List.length_nil, Nat.zero_add,
                hdrop, List.append_assoc, List.cons_append, List.nil_append]
              rw [← hd]; exact hsplit
        | succ n =>
          cases n with
          | zero =>
            cases hd : prog.drop step.offset with
            | nil => simp [hrid, hd] at h
            | cons i1 r1 =>
              cases i1 <;> simp [hrid, hd] at h
              case bswap64 r =>
                cases r1 with
                | nil => simp at h
                | cons i2 r2 =>
                  cases i2 <;> simp at h
                  case bswap64 r' =>
                    rcases h with ⟨hrr, hrule⟩
                    subst hrr; subst hrule
                    refine ⟨hle, ?_⟩
                    have hdrop : prog.drop (step.offset + 2) = r2 := by
                      rw [← List.drop_drop, hd]; rfl
                    simp only [rule3_double_bswap64_cancel, List.length_cons, List.length_nil,
                      Nat.zero_add, hdrop, List.append_assoc, List.cons_append, List.nil_append]
                    rw [← hd]; exact hsplit
          | succ n =>
            cases n with
            | zero =>
              cases hd : prog.drop step.offset with
              | nil => simp [hrid, hd] at h
              | cons i1 r1 =>
                cases i1 <;> simp [hrid, hd] at h
                case movRR tmp r =>
                  cases r1 with
                  | nil => simp at h
                  | cons i2 r2 =>
                    cases i2 <;> try (simp at h)
                    case shlImm8 r₁ k =>
                      cases r2 with
                      | nil => simp at h
                      | cons i3 r3 =>
                        cases i3 <;> try (simp at h)
                        case shrImm8 tmp₁ k' =>
                          cases r3 with
                          | nil => simp at h
                          | cons i4 r4 =>
                            cases i4 <;> try (simp at h)
                            case orRR r₂ tmp₂ =>
                              rcases h with ⟨hc, hrule⟩
                              subst hrule
                              rcases hc with ⟨hr1, hr2, ht1, ht2, hk', _⟩
                              subst hr1; subst hr2; subst ht1; subst ht2; subst hk'
                              refine ⟨hle, ?_⟩
                              have hdrop : prog.drop (step.offset + 4) = r4 := by
                                rw [← List.drop_drop, hd]; rfl
                              simp only [rule4_rotate64_fuse, List.length_cons, List.length_nil,
                                Nat.zero_add, hdrop, List.append_assoc, List.cons_append,
                                List.nil_append]
                              rw [← hd]; exact hsplit
            | succ n =>
              cases n with
              | zero =>
                cases hd : prog.drop step.offset with
                | nil => simp [hrid, hd] at h
                | cons i1 r1 =>
                  cases i1 <;> simp [hrid, hd] at h
                  case alu32 op dst src =>
                    cases r1 with
                    | nil => simp at h
                    | cons i2 r2 =>
                      cases i2 <;> simp at h
                      case zext32 dst' =>
                        rcases h with ⟨hdst, hrule⟩
                        subst hdst; subst hrule
                        refine ⟨hle, ?_⟩
                        have hdrop : prog.drop (step.offset + 2) = r2 := by
                          rw [← List.drop_drop, hd]; rfl
                        simp only [rule5_redundant_zext32_elim, List.length_cons, List.length_nil,
                          Nat.zero_add, hdrop, List.append_assoc, List.cons_append, List.nil_append]
                        rw [← hd]; exact hsplit
              | succ _ => simp [hrid] at h
  · simp [hle] at h

private theorem applyRewriteStep_length_le (prog : List RewriteInst) (step : RewriteTraceStep) :
    (applyRewriteStep prog step).length ≤ prog.length := by
  unfold applyRewriteStep
  cases hres : resolveRuleAt prog step with
  | none => exact Nat.le_refl _
  | some rule =>
    simp only
    split
    · obtain ⟨_, hdecomp⟩ := resolveRuleAt_decomp hres
      have hlenOrig : prog.length =
          (prog.take step.offset).length + rule.pattern.length +
          (prog.drop (step.offset + rule.pattern.length)).length := by
        conv => lhs; rw [hdecomp]
        simp [Nat.add_assoc]
      have hlenNew : (spliceAndRemap prog step.offset rule.pattern.length rule.replacement).length =
          (prog.take step.offset).length + rule.replacement.length +
          (prog.drop (step.offset + rule.pattern.length)).length := by
        simp [spliceAndRemap, Nat.add_assoc]
      have hruleLen := rule.lenLe
      omega
    · exact Nat.le_refl _

private theorem applyRewriteStep_bytes_le (prog : List RewriteInst) (step : RewriteTraceStep) :
    encodedBytesLen (applyRewriteStep prog step) ≤ encodedBytesLen prog := by
  unfold applyRewriteStep
  cases hres : resolveRuleAt prog step with
  | none => exact Nat.le_refl _
  | some rule =>
    simp only
    split
    · obtain ⟨_, hdecomp⟩ := resolveRuleAt_decomp hres
      have hbytesOrig : encodedBytesLen prog =
          encodedBytesLen (prog.take step.offset) + encodedBytesLen rule.pattern +
          encodedBytesLen (prog.drop (step.offset + rule.pattern.length)) := by
        conv => lhs; rw [hdecomp]
        simp [encodedBytesLen_append, Nat.add_assoc]
      have hbytesNew : encodedBytesLen (spliceAndRemap prog step.offset rule.pattern.length rule.replacement) =
          encodedBytesLen (prog.take step.offset) + encodedBytesLen rule.replacement +
          encodedBytesLen (prog.drop (step.offset + rule.pattern.length)) := by
        simp only [spliceAndRemap, encodedBytesLen_append, encodedBytesLen_map_remap, Nat.add_assoc]
      have hruleBytes := rule.bytesLe
      omega
    · exact Nat.le_refl _

private theorem stepRWInst_bpc_irrel (b₁ b₂ : Nat) (ins : RewriteInst) (s : RWState) :
    (stepRWInst b₁ ins s).1 = (stepRWInst b₂ ins s).1 := by
  cases ins <;> simp [stepRWInst]
  case condBranch cc tgt =>
    cases s.flags <;> rfl

private theorem stepRWInst_straightLine_effects {bpc : Nat} {ins : RewriteInst} {s : RWState}
    (hsl : isStraightLineInst ins = true)
    (hh : s.halted = false) (hf : s.fault = false) :
    (stepRWInst bpc ins s).1.pc = s.pc + 1 ∧
    (stepRWInst bpc ins s).1.halted = false ∧
    (stepRWInst bpc ins s).1.fault = false := by
  cases ins <;> simp [isStraightLineInst] at hsl <;> simp [stepRWInst, hh, hf]

private theorem execWindow_straightLine_halted_fault (w : List RewriteInst)
    (hsl : isStraightLineWindow w = true) :
    ∀ (s : RWState), s.halted = false → s.fault = false →
      (execWindow w s).halted = false ∧ (execWindow w s).fault = false ∧
      (execWindow w s).pc = s.pc + w.length := by
  induction w with
  | nil => intro s hh hf; simp [execWindow, hh, hf]
  | cons ins rest ih =>
    intro s hh hf
    simp only [isStraightLineWindow, List.all_cons, Bool.and_eq_true] at hsl
    have h1 := stepRWInst_straightLine_effects (bpc := 0) hsl.1 hh hf
    have h2 := ih hsl.2 (stepRWInst 0 ins s).1 h1.2.1 h1.2.2
    refine ⟨h2.1, h2.2.1, ?_⟩
    simp only [execWindow]
    rw [h2.2.2, h1.1]; simp only [List.length_cons]; omega

/-- Executing a straight-line slice `w` inside `prog = pre ++ w ++ post` starting at
    `s.pc = pre.length` advances in `w.length` steps to `execWindow w s`. -/
private theorem execRW_run_window (prog pre w post : List RewriteInst)
    (hprog : prog = pre ++ w ++ post)
    (hsl : isStraightLineWindow w = true) :
    ∀ (fuel : Nat) (s : RWState),
      s.pc = pre.length → s.halted = false → s.fault = false →
      (∀ (sf : RWState) (tr : List LeakEvent),
        execRW prog fuel s = some (sf, tr) →
        w.length ≤ fuel ∧
        ∃ trW trRest,
          tr = trW ++ trRest ∧
          execRW prog (fuel - w.length) (execWindow w s) = some (sf, trRest)) ∧
      (∀ (sf : RWState) (trRest : List LeakEvent),
        execRW prog fuel (execWindow w s) = some (sf, trRest) →
        ∃ trW,
          execRW prog (fuel + w.length) s = some (sf, trW ++ trRest)) := by
  induction w generalizing pre with
  | nil =>
    intro fuel s _ _ _
    constructor
    · intro sf tr hex
      exact ⟨Nat.zero_le _, [], tr, rfl, by simpa [execWindow] using hex⟩
    · intro sf trRest hex
      exact ⟨[], by simpa [execWindow] using hex⟩
  | cons ins rest ih =>
    intro fuel s hpc hh hf
    simp only [isStraightLineWindow, List.all_cons, Bool.and_eq_true] at hsl
    have hprog' : prog = (pre ++ [ins]) ++ rest ++ post := by
      simpa [List.append_assoc] using hprog
    have hget : prog[s.pc]? = some ins := by
      rw [hpc, hprog]
      simp [List.append_assoc]
    have hstep : (stepRW prog s).1 = (stepRWInst 0 ins s).1 := by
      simp only [stepRW, hh, hf, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hget]
      exact stepRWInst_bpc_irrel _ 0 ins s
    have h1 := stepRWInst_straightLine_effects (bpc := 0) hsl.1 hh hf
    have hpc1 : (stepRWInst 0 ins s).1.pc = (pre ++ [ins]).length := by
      rw [h1.1, hpc]; simp
    constructor
    · intro sf tr hex
      cases fuel with
      | zero =>
        simp [execRW, hh, hf] at hex
      | succ fuel' =>
        simp only [execRW, hf, hh, Bool.false_eq_true, ↓reduceIte] at hex
        rcases hst : stepRW prog s with ⟨s1, evs1⟩
        have hs1eq : s1 = (stepRWInst 0 ins s).1 := (congrArg Prod.fst hst).symm.trans hstep
        simp only [hst] at hex
        cases hrec : execRW prog fuel' s1 with
        | none => rw [hrec] at hex; cases hex
        | some p =>
          rw [hrec] at hex
          injection hex with hp
          subst hs1eq
          have hih := (ih (pre ++ [ins]) hprog' hsl.2 fuel' (stepRWInst 0 ins s).1
            hpc1 h1.2.1 h1.2.2).1 p.1 p.2 hrec
          rcases hih with ⟨hlen, trW, trRest, htrp, hexRest⟩
          refine ⟨by simp; omega, evs1 ++ trW, trRest, ?_, ?_⟩
          · have h2p : evs1 ++ p.2 = tr := congrArg Prod.snd hp
            rw [← h2p, htrp, List.append_assoc]
          · have h1p : p.1 = sf := congrArg Prod.fst hp
            rw [← h1p]
            have hsub : fuel' + 1 - (ins :: rest).length = fuel' - rest.length := by simp
            rw [hsub]
            exact hexRest
    · intro sf trRest hex
      have hih := (ih (pre ++ [ins]) hprog' hsl.2 fuel (stepRWInst 0 ins s).1
        hpc1 h1.2.1 h1.2.2).2 sf trRest hex
      rcases hih with ⟨trW, hex1⟩
      rcases hst : stepRW prog s with ⟨s1, evs1⟩
      have hs1eq : s1 = (stepRWInst 0 ins s).1 := (congrArg Prod.fst hst).symm.trans hstep
      refine ⟨evs1 ++ trW, ?_⟩
      have hadd : fuel + (ins :: rest).length = (fuel + rest.length) + 1 := by simp; omega
      rw [hadd]
      simp only [execRW, hf, hh, Bool.false_eq_true, ↓reduceIte, hst, hs1eq, hex1, List.append_assoc]

/-- Indexing correspondence between `prog` and `spliceAndRemap prog off pat.length rep`
    strictly outside `[off, off + pat.length)`. -/
private theorem spliceAndRemap_getElem?_outside
    {prog pat rep : List RewriteInst} {off pc : Nat}
    (hoff : off ≤ prog.length)
    (hpat : 0 < pat.length)
    (_hdecomp : prog = prog.take off ++ pat ++ prog.drop (off + pat.length))
    (hOut : pc < off ∨ off + pat.length ≤ pc) :
    (spliceAndRemap prog off pat.length rep)[remapIndex off pat.length rep.length pc]? =
      (prog[pc]?).map (remapInst off pat.length rep.length) := by
  have hpreLen : (prog.take off).length = off := List.length_take_of_le hoff
  rcases hOut with hlt | hge
  · have hle : pc ≤ off := Nat.le_of_lt hlt
    simp only [remapIndex, hle, ↓reduceIte, spliceAndRemap]
    have hltPre : pc < ((prog.take off).map (remapInst off pat.length rep.length)).length := by
      simp only [List.length_map, hpreLen]; exact hlt
    rw [List.append_assoc, List.getElem?_append_left hltPre, List.getElem?_map,
        List.getElem?_take_of_lt hlt]
  · have hgt : ¬ (pc ≤ off) := by omega
    simp only [remapIndex, hgt, ↓reduceIte, spliceAndRemap]
    have hpreRepLen : ((prog.take off).map (remapInst off pat.length rep.length) ++ rep).length =
        off + rep.length := by
      simp only [List.length_append, List.length_map, hpreLen]
    have hgeLeft : ((prog.take off).map (remapInst off pat.length rep.length) ++ rep).length ≤
        pc - pat.length + rep.length := by
      rw [hpreRepLen]; omega
    rw [List.getElem?_append_right hgeLeft, hpreRepLen]
    have hidx : pc - pat.length + rep.length - (off + rep.length) = pc - (off + pat.length) := by omega
    rw [hidx, List.getElem?_map, List.getElem?_drop]
    have hsum : off + pat.length + (pc - (off + pat.length)) = pc := by omega
    rw [hsum]

/-- Stepping an instruction strictly outside `[off, off + oldLen)` preserves `agreeExcept`,
    memory, halt/fault, remapped PC, and flag synchronization. -/
private theorem stepRWInst_outside_sim
    {off oldLen newLen b1 b2 : Nat} {dead : Option Gpr}
    {ins : RewriteInst} {s₁ s₂ : RWState}
    (hold : 0 < oldLen)
    (hNoRead : ∀ tmp, dead = some tmp → instReadsReg ins tmp = false)
    (hh : s₁.halted = s₂.halted) (hf : s₁.fault = s₂.fault)
    (hmem : s₁.mem = s₂.mem)
    (hregs : agreeExcept dead s₁.regs s₂.regs)
    (hfl : ∀ cc tgt, ins = .condBranch cc tgt → s₁.flags = s₂.flags)
    (hpc : remapIndex off oldLen newLen s₁.pc = s₂.pc)
    (hOut : s₁.pc < off ∨ off + oldLen ≤ s₁.pc) :
    let s₁' := (stepRWInst b1 ins s₁).1
    let s₂' := (stepRWInst b2 (remapInst off oldLen newLen ins) s₂).1
    s₁'.halted = s₂'.halted ∧ s₁'.fault = s₂'.fault ∧
    s₁'.mem = s₂'.mem ∧
    agreeExcept dead s₁'.regs s₂'.regs ∧
    remapIndex off oldLen newLen s₁'.pc = s₂'.pc ∧
    (s₁.flags = s₂.flags → s₁'.flags = s₂'.flags) ∧
    (match ins with
     | .cmpRR _ _ | .shlImm8 _ _ | .shlOne _ | .shrImm8 _ _
     | .orRR _ _ | .bswap64 _ | .rol64 _ _ | .alu32 _ _ _ => s₁'.flags = s₂'.flags
     | _ => True) := by
  have hread : ∀ r, (∀ tmp, dead = some tmp → (r == tmp) = false) → s₁.regs r = s₂.regs r := by
    intro r hr
    apply hregs r
    intro heq
    cases dead with
    | none => cases heq
    | some tmp =>
      injection heq with heq'; subst heq'
      have := hr r rfl; simp at this
  have hpcSucc : remapIndex off oldLen newLen (s₁.pc + 1) = s₂.pc + 1 := by
    rcases hOut with hlt | hge
    · have h1 : s₁.pc ≤ off := Nat.le_of_lt hlt
      have h2 : s₁.pc + 1 ≤ off := hlt
      simp only [remapIndex, h1, h2, ↓reduceIte] at hpc ⊢; omega
    · have h1 : ¬ (s₁.pc ≤ off) := by omega
      have h2 : ¬ (s₁.pc + 1 ≤ off) := by omega
      simp only [remapIndex, h1, h2, ↓reduceIte] at hpc ⊢; omega
  cases ins with
  | movRR dst src =>
    have hsrc : s₁.regs src = s₂.regs src := hread src (fun tmp hd => hNoRead tmp hd)
    refine ⟨hh, hf, hmem, ?_, hpcSucc, fun h => h, trivial⟩
    simp only [stepRWInst, remapInst, hsrc]
    exact agreeExcept_update_same dead hregs dst (s₂.regs src)
  | shlImm8 r imm =>
    have hr : s₁.regs r = s₂.regs r := hread r (fun tmp hd => hNoRead tmp hd)
    refine ⟨hh, hf, hmem, ?_, hpcSucc, fun _ => rfl, rfl⟩
    simp only [stepRWInst, remapInst, hr]
    exact agreeExcept_update_same dead hregs r _
  | shlOne r =>
    have hr : s₁.regs r = s₂.regs r := hread r (fun tmp hd => hNoRead tmp hd)
    refine ⟨hh, hf, hmem, ?_, hpcSucc, fun _ => rfl, rfl⟩
    simp only [stepRWInst, remapInst, hr]
    exact agreeExcept_update_same dead hregs r _
  | shrImm8 r imm =>
    have hr : s₁.regs r = s₂.regs r := hread r (fun tmp hd => hNoRead tmp hd)
    refine ⟨hh, hf, hmem, ?_, hpcSucc, fun _ => rfl, rfl⟩
    simp only [stepRWInst, remapInst, hr]
    exact agreeExcept_update_same dead hregs r _
  | orRR dst src =>
    have hdst : s₁.regs dst = s₂.regs dst := hread dst (fun tmp hd => by
      have h := hNoRead tmp hd; simp [instReadsReg] at h; exact beq_false_of_ne h.1)
    have hsrc : s₁.regs src = s₂.regs src := hread src (fun tmp hd => by
      have h := hNoRead tmp hd; simp [instReadsReg] at h; exact beq_false_of_ne h.2)
    refine ⟨hh, hf, hmem, ?_, hpcSucc, fun _ => rfl, rfl⟩
    simp only [stepRWInst, remapInst, hdst, hsrc]
    exact agreeExcept_update_same dead hregs dst _
  | bswap64 r =>
    have hr : s₁.regs r = s₂.regs r := hread r (fun tmp hd => hNoRead tmp hd)
    refine ⟨hh, hf, hmem, ?_, hpcSucc, fun _ => rfl, rfl⟩
    simp only [stepRWInst, remapInst, hr]
    exact agreeExcept_update_same dead hregs r _
  | rol64 r imm =>
    have hr : s₁.regs r = s₂.regs r := hread r (fun tmp hd => hNoRead tmp hd)
    refine ⟨hh, hf, hmem, ?_, hpcSucc, fun _ => rfl, rfl⟩
    simp only [stepRWInst, remapInst, hr]
    exact agreeExcept_update_same dead hregs r _
  | alu32 op dst src =>
    have hdst : s₁.regs dst = s₂.regs dst := hread dst (fun tmp hd => by
      have h := hNoRead tmp hd; simp [instReadsReg] at h; exact beq_false_of_ne h.1)
    have hsrc : s₁.regs src = s₂.regs src := hread src (fun tmp hd => by
      have h := hNoRead tmp hd; simp [instReadsReg] at h; exact beq_false_of_ne h.2)
    refine ⟨hh, hf, hmem, ?_, hpcSucc, fun _ => rfl, rfl⟩
    simp only [stepRWInst, remapInst, hdst, hsrc]
    exact agreeExcept_update_same dead hregs dst _
  | zext32 r =>
    have hr : s₁.regs r = s₂.regs r := hread r (fun tmp hd => hNoRead tmp hd)
    refine ⟨hh, hf, hmem, ?_, hpcSucc, fun h => h, trivial⟩
    simp only [stepRWInst, remapInst, hr]
    exact agreeExcept_update_same dead hregs r _
  | loadMem dst addrReg =>
    have ha : s₁.regs addrReg = s₂.regs addrReg := hread addrReg (fun tmp hd => hNoRead tmp hd)
    refine ⟨hh, hf, hmem, ?_, hpcSucc, fun h => h, trivial⟩
    simp only [stepRWInst, remapInst, ha, hmem]
    exact agreeExcept_update_same dead hregs dst _
  | storeMem addrReg valReg =>
    have ha : s₁.regs addrReg = s₂.regs addrReg := hread addrReg (fun tmp hd => by
      have h := hNoRead tmp hd; simp [instReadsReg] at h; exact beq_false_of_ne h.1)
    have hv : s₁.regs valReg = s₂.regs valReg := hread valReg (fun tmp hd => by
      have h := hNoRead tmp hd; simp [instReadsReg] at h; exact beq_false_of_ne h.2)
    refine ⟨hh, hf, ?_, hregs, hpcSucc, fun h => h, trivial⟩
    simp [stepRWInst, remapInst, ha, hv, hmem]
  | cmpRR lhs rhs =>
    have hl : s₁.regs lhs = s₂.regs lhs := hread lhs (fun tmp hd => by
      have h := hNoRead tmp hd; simp [instReadsReg] at h; exact beq_false_of_ne h.1)
    have hr : s₁.regs rhs = s₂.regs rhs := hread rhs (fun tmp hd => by
      have h := hNoRead tmp hd; simp [instReadsReg] at h; exact beq_false_of_ne h.2)
    refine ⟨hh, hf, hmem, hregs, hpcSucc, ?_, ?_⟩ <;> simp [stepRWInst, remapInst, hl, hr]
  | condBranch cc tgt =>
    have hflEq : s₁.flags = s₂.flags := hfl cc tgt rfl
    simp only [stepRWInst, remapInst, hflEq]
    cases hflags : s₂.flags with
    | none =>
      refine ⟨hh, rfl, hmem, hregs, hpc, fun _ => rfl, trivial⟩
    | some fl =>
      refine ⟨hh, hf, hmem, hregs, ?_, fun _ => rfl, trivial⟩
      simp only
      cases evalCond cc fl with
      | false => exact hpcSucc
      | true  => rfl
  | ret =>
    refine ⟨rfl, hf, hmem, hregs, hpc, fun h => h, trivial⟩

/-- Main single-step rewrite simulation lemma over arbitrary loops and branches. -/
private theorem singleStep_sim
    {prog : List RewriteInst} {step : RewriteTraceStep} {rule : RewriteRule}
    (hres : resolveRuleAt prog step = some rule)
    (hside : checkSideCond prog step.offset rule = true) :
    let newProg := spliceAndRemap prog step.offset rule.pattern.length rule.replacement
    ∀ (fuel : Nat) (s₁ s₂ : RWState) (flagsOk : Bool),
      s₁.halted = s₂.halted →
      s₁.fault = s₂.fault →
      s₁.mem = s₂.mem →
      agreeExcept rule.sideCond.scratchDead s₁.regs s₂.regs →
      (flagsOk = true → s₁.flags = s₂.flags) →
      (flagsOk = false →
        step.offset + rule.pattern.length ≤ s₁.pc ∧
        ∃ k, checkFlagsDeadFrom prog k s₁.pc = true) →
      remapIndex step.offset rule.pattern.length rule.replacement.length s₁.pc = s₂.pc →
      (s₁.pc ≤ step.offset ∨ step.offset + rule.pattern.length ≤ s₁.pc) →
      ∀ (sf₁ : RWState) (tr₁ : List LeakEvent),
        execRW prog fuel s₁ = some (sf₁, tr₁) →
        ∃ (sf₂ : RWState) (tr₂ : List LeakEvent),
          execRW newProg fuel s₂ = some (sf₂, tr₂) ∧
          RWFunctionalEquiv sf₁ sf₂ := by
  intro newProg
  obtain ⟨hoff, hdecomp⟩ := resolveRuleAt_decomp hres
  have hpreLen : (prog.take step.offset).length = step.offset := List.length_take_of_le hoff
  have hnewDecomp : newProg =
      (prog.take step.offset).map (remapInst step.offset rule.pattern.length rule.replacement.length) ++
      rule.replacement ++
      (prog.drop (step.offset + rule.pattern.length)).map
        (remapInst step.offset rule.pattern.length rule.replacement.length) := rfl
  have hnewPreLen :
      ((prog.take step.offset).map (remapInst step.offset rule.pattern.length rule.replacement.length)).length =
      step.offset := by simp only [List.length_map, hpreLen]
  -- Extract side conditions
  unfold checkSideCond at hside
  simp only [Bool.and_eq_true] at hside
  rcases hside with ⟨⟨hNoJumpAll, hFlagsCheck⟩, hScratchCheck⟩
  have hNoJumpAt : ∀ (pc : Nat) (ins : RewriteInst), prog[pc]? = some ins →
      match ins with
      | RewriteInst.condBranch _ tgt => tgt ≤ step.offset ∨ step.offset + rule.pattern.length ≤ tgt
      | _ => True := by
    intro pc ins hget
    have hmem : ins ∈ prog := List.mem_of_getElem? hget
    have hall := List.all_eq_true.mp hNoJumpAll ins hmem
    cases ins with
    | condBranch cc tgt => exact of_decide_eq_true hall
    | _ => trivial
  have hNoReadOutside : ∀ pc ins, prog[pc]? = some ins →
      (pc < step.offset ∨ step.offset + rule.pattern.length ≤ pc) →
      ∀ tmp, rule.sideCond.scratchDead = some tmp → instReadsReg ins tmp = false := by
    intro pc ins hget hout tmp htmp
    rw [htmp] at hScratchCheck
    simp only [checkScratchDeadOutside, Bool.and_eq_true] at hScratchCheck
    rcases hout with hlt | hge
    · have htake : (prog.take step.offset)[pc]? = some ins := by
        rw [List.getElem?_take_of_lt hlt]; exact hget
      have hmem : ins ∈ prog.take step.offset := List.mem_of_getElem? htake
      have h := List.all_eq_true.mp hScratchCheck.1 ins hmem
      simpa using h
    · have hdrop : (prog.drop (step.offset + rule.pattern.length))[pc - (step.offset + rule.pattern.length)]? = some ins := by
        rw [List.getElem?_drop]
        have hsum : step.offset + rule.pattern.length + (pc - (step.offset + rule.pattern.length)) = pc := by omega
        rw [hsum]; exact hget
      have hmem : ins ∈ prog.drop (step.offset + rule.pattern.length) := List.mem_of_getElem? hdrop
      have h := List.all_eq_true.mp hScratchCheck.2 ins hmem
      simpa using h
  -- Strong induction on `fuel`
  intro fuel
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
    intro s₁ s₂ flagsOk hh hf hmem hregs hflTrue hflFalse hpc hLoc sf₁ tr₁ hex₁
    -- Base: fault or halted
    by_cases hfault : s₁.fault = true
    · cases fuel with
      | zero => simp [execRW, hfault] at hex₁
      | succ _ => simp [execRW, hfault] at hex₁
    have hf1 : s₁.fault = false := Bool.eq_false_iff.mpr hfault
    have hf2 : s₂.fault = false := hf.symm.trans hf1
    by_cases hhalt : s₁.halted = true
    · have hh2 : s₂.halted = true := hh.symm.trans hhalt
      have hsf1 : sf₁ = s₁ := by
        cases fuel with
        | zero => simp [execRW, hhalt, hf1] at hex₁; exact hex₁.1.symm
        | succ _ => simp [execRW, hhalt, hf1] at hex₁; exact hex₁.1.symm
      subst hsf1
      have hex₂ : execRW newProg fuel s₂ = some (s₂, []) := by
        cases fuel with
        | zero => simp [execRW, hh2, hf2]
        | succ _ => simp [execRW, hh2, hf2]
      refine ⟨s₂, [], hex₂, hhalt, hh2, hf1, hf2, ?_, hmem.symm, ?_⟩
      · cases hd : rule.sideCond.scratchDead with
        | none => exact (hregs .rax (by rw [hd]; simp)).symm
        | some tmp =>
          have hne := (rule.scratchValid tmp hd).1
          exact (hregs .rax (by rw [hd]; intro h; injection h with h'; exact hne h'.symm)).symm
      · intro r hr
        cases hd : rule.sideCond.scratchDead with
        | none => exact (hregs r (by rw [hd]; simp)).symm
        | some tmp =>
          have hns := (rule.scratchValid tmp hd).2
          have hne : r ≠ tmp := by intro h; subst h; rw [hr] at hns; cases hns
          exact (hregs r (by rw [hd]; intro h; injection h with h'; exact hne h')).symm
    have hh1 : s₁.halted = false := Bool.eq_false_iff.mpr hhalt
    have hh2 : s₂.halted = false := hh.symm.trans hh1
    -- Non-halted, non-faulted: distinguish entering window (`s₁.pc = step.offset`) vs outside
    by_cases hAtOff : s₁.pc = step.offset
    · -- Case 1: entering the rewrite window at `step.offset`
      have hflOkTrue : flagsOk = true := by
        cases hfo : flagsOk with
        | true => rfl
        | false =>
          have ⟨hge, _⟩ := hflFalse hfo
          have hpos := rule.patNonEmpty
          omega
      have hflEq : s₁.flags = s₂.flags := hflTrue hflOkTrue
      have hs2pc : s₂.pc = step.offset := by
        rw [← hpc, hAtOff]; simp [remapIndex]
      have hrun₁ := (execRW_run_window prog (prog.take step.offset) rule.pattern
        (prog.drop (step.offset + rule.pattern.length)) hdecomp rule.patStraightLine
        fuel s₁ (by rw [hAtOff, hpreLen]) hh1 hf1).1 sf₁ tr₁ hex₁
      rcases hrun₁ with ⟨hlenFuel, trW1, trRest1, _, hexRest1⟩
      have hwinSound := rule.sound s₁ s₂ hh1 hf1 hh2 hf2 hmem hregs (fun _ => hflEq)
      rcases hwinSound with ⟨hh1', hf1', hh2', hf2', hmem', hregs', hfl'⟩
      have hpc1' : (execWindow rule.pattern s₁).pc = step.offset + rule.pattern.length := by
        have := (execWindow_straightLine_halted_fault rule.pattern rule.patStraightLine s₁ hh1 hf1).2.2
        rw [this, hAtOff]
      have hpc2' : (execWindow rule.replacement s₂).pc = step.offset + rule.replacement.length := by
        have := (execWindow_straightLine_halted_fault rule.replacement rule.repStraightLine s₂ hh2 hf2).2.2
        rw [this, hs2pc]
      have hremap' : remapIndex step.offset rule.pattern.length rule.replacement.length
          (execWindow rule.pattern s₁).pc = (execWindow rule.replacement s₂).pc := by
        rw [hpc1', hpc2']
        have hpos := rule.patNonEmpty
        have hnotle : ¬ (step.offset + rule.pattern.length ≤ step.offset) := by omega
        simp [remapIndex, hnotle]
      have hfuelLt : fuel - rule.pattern.length < fuel := by
        have hpos := rule.patNonEmpty; omega
      let nextFlagsOk : Bool := !rule.sideCond.flagsDeadAfterWindow
      have hnextFlTrue : nextFlagsOk = true → (execWindow rule.pattern s₁).flags = (execWindow rule.replacement s₂).flags := by
        intro hnf
        have hfd : rule.sideCond.flagsDeadAfterWindow = false := by
          cases h : rule.sideCond.flagsDeadAfterWindow <;> simp [nextFlagsOk, h] at hnf ⊢
        exact hfl' hfd
      have hnextFlFalse : nextFlagsOk = false →
          step.offset + rule.pattern.length ≤ (execWindow rule.pattern s₁).pc ∧
          ∃ k, checkFlagsDeadFrom prog k (execWindow rule.pattern s₁).pc = true := by
        intro hnf
        have hfd : rule.sideCond.flagsDeadAfterWindow = true := by
          cases h : rule.sideCond.flagsDeadAfterWindow <;> simp [nextFlagsOk, h] at hnf ⊢
        rw [hfd] at hFlagsCheck
        refine ⟨by omega, prog.length + 1, ?_⟩
        rw [hpc1']
        exact hFlagsCheck
      have hih := ih (fuel - rule.pattern.length) hfuelLt
        (execWindow rule.pattern s₁) (execWindow rule.replacement s₂) nextFlagsOk
        (hh1'.trans hh2'.symm) (hf1'.trans hf2'.symm) hmem' hregs'
        hnextFlTrue hnextFlFalse hremap' (Or.inr (by omega)) sf₁ trRest1 hexRest1
      rcases hih with ⟨sf₂, trRest2, hexRest2, hequiv⟩
      have hrun₂ := (execRW_run_window newProg
        ((prog.take step.offset).map (remapInst step.offset rule.pattern.length rule.replacement.length))
        rule.replacement
        ((prog.drop (step.offset + rule.pattern.length)).map
          (remapInst step.offset rule.pattern.length rule.replacement.length))
        hnewDecomp rule.repStraightLine (fuel - rule.pattern.length) s₂
        (by rw [hs2pc, hnewPreLen]) hh2 hf2).2 sf₂ trRest2 hexRest2
      rcases hrun₂ with ⟨trW2, hex₂⟩
      have hfuelLe : fuel - rule.pattern.length + rule.replacement.length ≤ fuel := by
        have := rule.lenLe; omega
      exact ⟨sf₂, trW2 ++ trRest2, execRW_fuel_mono newProg hfuelLe hex₂, hequiv⟩
    · -- Case 2: strictly outside `[step.offset, step.offset + rule.pattern.length)`
      have hOut : s₁.pc < step.offset ∨ step.offset + rule.pattern.length ≤ s₁.pc := by
        rcases hLoc with hle | hge
        · exact Or.inl (by omega)
        · exact Or.inr hge
      cases fuel with
      | zero => simp [execRW, hh1, hf1] at hex₁
      | succ fuel' =>
        simp only [execRW, hf1, hh1, Bool.false_eq_true, ↓reduceIte] at hex₁
        have hget₂ : newProg[s₂.pc]? =
            (prog[s₁.pc]?).map (remapInst step.offset rule.pattern.length rule.replacement.length) := by
          rw [← hpc]
          exact spliceAndRemap_getElem?_outside hoff rule.patNonEmpty hdecomp hOut
        cases hget₁ : prog[s₁.pc]? with
        | none =>
          simp only [stepRW, hh1, hf1, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hget₁] at hex₁
          cases fuel' with
          | zero => simp [execRW] at hex₁
          | succ _ => simp [execRW] at hex₁
        | some ins =>
          rw [hget₁] at hget₂
          have hflForBranch : ∀ cc tgt, ins = .condBranch cc tgt → s₁.flags = s₂.flags := by
            intro cc tgt heq
            subst heq
            cases hfo : flagsOk with
            | true => exact hflTrue hfo
            | false =>
              obtain ⟨_, k, hk⟩ := hflFalse hfo
              cases k with
              | zero => simp [checkFlagsDeadFrom] at hk
              | succ k' => simp [checkFlagsDeadFrom, hget₁] at hk
          have hsim := stepRWInst_outside_sim
            (b1 := byteOffsetRW prog s₁.pc) (b2 := byteOffsetRW newProg s₂.pc)
            rule.patNonEmpty
            (hNoReadOutside s₁.pc ins hget₁ hOut)
            (hh1.trans hh2.symm) (hf1.trans hf2.symm) hmem hregs hflForBranch hpc hOut
          rcases hsim with ⟨hh', hf', hmem', hregs', hpc', hflKeep, hflReset⟩
          have hst₁ : (stepRW prog s₁).1 = (stepRWInst (byteOffsetRW prog s₁.pc) ins s₁).1 := by
            simp [stepRW, hh1, hf1, hget₁]
          have hst₂ : (stepRW newProg s₂).1 =
              (stepRWInst (byteOffsetRW newProg s₂.pc)
                (remapInst step.offset rule.pattern.length rule.replacement.length ins) s₂).1 := by
            simp [stepRW, hh2, hf2, hget₂]
          rcases hstep1 : stepRW prog s₁ with ⟨s₁', evs₁⟩
          have hs1'eq : s₁' = (stepRWInst (byteOffsetRW prog s₁.pc) ins s₁).1 :=
            (congrArg Prod.fst hstep1).symm.trans hst₁
          simp only [hstep1] at hex₁
          cases hrec₁ : execRW prog fuel' s₁' with
          | none => rw [hrec₁] at hex₁; cases hex₁
          | some p =>
            rw [hrec₁] at hex₁
            injection hex₁ with hp
            rcases p with ⟨pf, ptr⟩
            have hp1 : pf = sf₁ := congrArg Prod.fst hp
            subst hp1
            subst hs1'eq
            -- Compute `nextFlagsOk` and prove next location is outside `(off, off + pat.length)`
            have hLoc' : (stepRWInst (byteOffsetRW prog s₁.pc) ins s₁).1.pc ≤ step.offset ∨
                step.offset + rule.pattern.length ≤ (stepRWInst (byteOffsetRW prog s₁.pc) ins s₁).1.pc := by
              have hnj := hNoJumpAt s₁.pc ins hget₁
              cases ins with
              | condBranch cc tgt =>
                simp only [stepRWInst]
                cases s₁.flags with
                | none =>
                  simp only
                  rcases hOut with h | h
                  · exact Or.inl (by omega)
                  · exact Or.inr h
                | some fl =>
                  simp only
                  cases evalCond cc fl with
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rcases hOut with h | h
                    · exact Or.inl (by omega)
                    · exact Or.inr (by omega)
                  | true  =>
                    simp only [↓reduceIte]
                    exact hnj
              | ret =>
                simp only [stepRWInst]
                rcases hOut with h | h
                · exact Or.inl (by omega)
                · exact Or.inr h
              | _ =>
                simp only [stepRWInst]
                rcases hOut with h | h
                · exact Or.inl (by omega)
                · exact Or.inr (by omega)
            -- Choose `nextFlagsOk`
            let nextFlagsOk : Bool :=
              match ins with
              | .cmpRR _ _ | .shlImm8 _ _ | .shlOne _ | .shrImm8 _ _
              | .orRR _ _ | .bswap64 _ | .rol64 _ _ | .alu32 _ _ _ => true
              | _ => flagsOk
            have hnextFlTrue : nextFlagsOk = true →
                (stepRWInst (byteOffsetRW prog s₁.pc) ins s₁).1.flags =
                (stepRWInst (byteOffsetRW newProg s₂.pc)
                  (remapInst step.offset rule.pattern.length rule.replacement.length ins) s₂).1.flags := by
              intro hnf
              cases ins with
              | cmpRR _ _ | shlImm8 _ _ | shlOne _ | shrImm8 _ _
              | orRR _ _ | bswap64 _ | rol64 _ _ | alu32 _ _ _ => exact hflReset
              | _ => exact hflKeep (hflTrue hnf)
            have hnextFlFalse : nextFlagsOk = false →
                step.offset + rule.pattern.length ≤ (stepRWInst (byteOffsetRW prog s₁.pc) ins s₁).1.pc ∧
                ∃ k, checkFlagsDeadFrom prog k (stepRWInst (byteOffsetRW prog s₁.pc) ins s₁).1.pc = true := by
              intro hnf
              cases ins with
              | cmpRR _ _ | shlImm8 _ _ | shlOne _ | shrImm8 _ _
              | orRR _ _ | bswap64 _ | rol64 _ _ | alu32 _ _ _ =>
                simp [nextFlagsOk] at hnf
              | condBranch _ _ =>
                have hfo : flagsOk = false := hnf
                obtain ⟨_, k, hk⟩ := hflFalse hfo
                cases k with
                | zero => simp [checkFlagsDeadFrom] at hk
                | succ k' => simp [checkFlagsDeadFrom, hget₁] at hk
              | ret =>
                have hfo : flagsOk = false := hnf
                obtain ⟨hge, k, hk⟩ := hflFalse hfo
                exact ⟨hge, k, hk⟩
              | movRR _ _ | zext32 _ | loadMem _ _ | storeMem _ _ =>
                have hfo : flagsOk = false := hnf
                obtain ⟨hge, k, hk⟩ := hflFalse hfo
                cases k with
                | zero => simp [checkFlagsDeadFrom] at hk
                | succ k' =>
                  simp only [checkFlagsDeadFrom, hget₁] at hk
                  exact ⟨by simp [stepRWInst]; omega, k', hk⟩
            have hih := ih fuel' (Nat.lt_succ_self fuel')
              (stepRWInst (byteOffsetRW prog s₁.pc) ins s₁).1
              (stepRWInst (byteOffsetRW newProg s₂.pc)
                (remapInst step.offset rule.pattern.length rule.replacement.length ins) s₂).1
              nextFlagsOk hh' hf' hmem' hregs' hnextFlTrue hnextFlFalse hpc' hLoc' pf ptr hrec₁
            rcases hih with ⟨sf₂, tr₂', hex₂', hequiv⟩
            rcases hstep2 : stepRW newProg s₂ with ⟨s₂', evs₂⟩
            have hs2'eq : s₂' = (stepRWInst (byteOffsetRW newProg s₂.pc)
                (remapInst step.offset rule.pattern.length rule.replacement.length ins) s₂).1 :=
              (congrArg Prod.fst hstep2).symm.trans hst₂
            refine ⟨sf₂, evs₂ ++ tr₂', ?_, hequiv⟩
            simp only [execRW, hf2, hh2, Bool.false_eq_true, ↓reduceIte, hstep2, hs2'eq, hex₂']

/-- Single-step trace soundness: any valid rewrite step preserves functional semantics
    and monotonically shrinks or maintains instruction count and byte length. -/
theorem applyRewriteStep_sound (prog : List RewriteInst) (step : RewriteTraceStep)
    (hvalid : checkStepValid prog step = true) :
    (applyRewriteStep prog step).length ≤ prog.length ∧
    encodedBytesLen (applyRewriteStep prog step) ≤ encodedBytesLen prog ∧
    ∀ (fuel : Nat) (regs0 : RegFile) (mem0 : Mem) (sf₁ : RWState) (tr₁ : List LeakEvent),
      execRW prog fuel (mkInitRWState regs0 mem0) = some (sf₁, tr₁) →
      ∃ (sf₂ : RWState) (tr₂ : List LeakEvent),
        execRW (applyRewriteStep prog step) fuel (mkInitRWState regs0 mem0) = some (sf₂, tr₂) ∧
        RWFunctionalEquiv sf₁ sf₂ := by
  refine ⟨applyRewriteStep_length_le prog step, applyRewriteStep_bytes_le prog step, ?_⟩
  unfold checkStepValid at hvalid
  cases hres : resolveRuleAt prog step with
  | none => rw [hres] at hvalid; cases hvalid
  | some rule =>
    rw [hres] at hvalid
    have happ : applyRewriteStep prog step =
        spliceAndRemap prog step.offset rule.pattern.length rule.replacement := by
      simp [applyRewriteStep, hres, hvalid]
    rw [happ]
    intro fuel regs0 mem0 sf₁ tr₁ hex₁
    exact singleStep_sim hres hvalid fuel (mkInitRWState regs0 mem0) (mkInitRWState regs0 mem0)
      true rfl rfl rfl (fun _ _ => rfl) (fun _ => rfl) (fun h => Bool.noConfusion h)
      (by simp [mkInitRWState, remapIndex]) (Or.inl (Nat.zero_le _)) sf₁ tr₁ hex₁

private theorem execRW_halted_not_fault (prog : List RewriteInst) :
    ∀ (f : Nat) (s sf : RWState) (evs : List LeakEvent),
      execRW prog f s = some (sf, evs) → sf.halted = true ∧ sf.fault = false := by
  intro f
  induction f with
  | zero =>
    intro s sf evs hex
    simp only [execRW] at hex
    cases hh : s.halted <;> cases hf : s.fault <;> simp [hh, hf] at hex
    rw [← hex.1]; exact ⟨hh, hf⟩
  | succ f' ih =>
    intro s sf evs hex
    simp only [execRW] at hex
    cases hf : s.fault <;> simp [hf] at hex
    cases hh : s.halted <;> simp [hh] at hex
    · cases hrec : execRW prog f' (stepRW prog s).1 with
      | none => rw [hrec] at hex; cases hex
      | some p =>
        rw [hrec] at hex
        injection hex with hp
        have hp1 : p.1 = sf := congrArg Prod.fst hp
        rw [← hp1]
        exact ih (stepRW prog s).1 p.1 p.2 hrec
    · rw [← hex.1]; exact ⟨hh, hf⟩

/-- **Trace Composition Soundness Theorem (`replayRewriteTrace_sound`)**:
    Proved ONCE for ANY valid `RewriteTrace` over the 5 certified rules:
    1. Monotonically non-increasing instruction count: `(applyRewriteTrace prog tr).length ≤ prog.length`.
    2. Monotonically non-increasing encoded x86-64 byte length:
       `encodedBytesLen (applyRewriteTrace prog tr) ≤ encodedBytesLen prog`.
    3. Exact functional equivalence (`rax`, all System V AMD64 preserved registers, final `mem`)
       for every explicit non-default initial state `(regs0, mem0)` and arbitrary fuel/loops/branches. -/
theorem replayRewriteTrace_sound (prog : List RewriteInst) (tr : RewriteTrace)
    (hvalid : checkRewriteTrace prog tr = true) :
    (applyRewriteTrace prog tr).length ≤ prog.length ∧
    encodedBytesLen (applyRewriteTrace prog tr) ≤ encodedBytesLen prog ∧
    ∀ (fuel : Nat) (regs0 : RegFile) (mem0 : Mem) (sf₁ : RWState) (evs₁ : List LeakEvent),
      execRW prog fuel (mkInitRWState regs0 mem0) = some (sf₁, evs₁) →
      ∃ (sf₂ : RWState) (evs₂ : List LeakEvent),
        execRW (applyRewriteTrace prog tr) fuel (mkInitRWState regs0 mem0) = some (sf₂, evs₂) ∧
        RWFunctionalEquiv sf₁ sf₂ := by
  induction tr generalizing prog with
  | nil =>
    refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
    intro fuel regs0 mem0 sf₁ evs₁ hex₁
    have hhalt := execRW_halted_not_fault prog fuel (mkInitRWState regs0 mem0) sf₁ evs₁ hex₁
    exact ⟨sf₁, evs₁, hex₁, RWFunctionalEquiv.refl hhalt.1 hhalt.2⟩
  | cons step rest ih =>
    simp only [checkRewriteTrace, Bool.and_eq_true] at hvalid
    rcases hvalid with ⟨hstep, hrest⟩
    have hs1 := applyRewriteStep_sound prog step hstep
    rcases hs1 with ⟨hlen1, hbytes1, hsem1⟩
    have hs2 := ih (applyRewriteStep prog step) hrest
    rcases hs2 with ⟨hlen2, hbytes2, hsem2⟩
    refine ⟨Nat.le_trans hlen2 hlen1, Nat.le_trans hbytes2 hbytes1, ?_⟩
    intro fuel regs0 mem0 sf₁ evs₁ hex₁
    obtain ⟨sfMid, evsMid, hexMid, heq1⟩ := hsem1 fuel regs0 mem0 sf₁ evs₁ hex₁
    obtain ⟨sf₂, evs₂, hex₂, heq2⟩ := hsem2 fuel regs0 mem0 sfMid evsMid hexMid
    exact ⟨sf₂, evs₂, hex₂, RWFunctionalEquiv.trans heq1 heq2⟩

/-! ============================================================================
    SECTION 4: Separate Constant-Time Verification Gate & Negative Controls
    ============================================================================ -/

/-- All 16 x86-64 GPRs for decidable taint lattice checks. -/
def allGprs : List Gpr :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
   .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

private theorem mem_allGprs (g : Gpr) : g ∈ allGprs := by
  cases g <;> decide

/-- Two-point security taint lattice (`pub ⊑ sec`). -/
inductive Taint where
  | pub
  | sec
  deriving DecidableEq, Repr

/-- Lattice join: public iff both inputs are public. -/
def Taint.join : Taint → Taint → Taint
  | .pub, .pub => .pub
  | _, _       => .sec

/-- Lattice order (`a ⊑ b`). -/
def Taint.leq : Taint → Taint → Bool
  | .pub, _    => true
  | .sec, .sec => true
  | .sec, .pub => false

/-- Abstract taint state over all 16 GPRs, CPU flags, and memory contents. -/
structure CTTaintState where
  regTaint   : Gpr → Taint
  flagsTaint : Taint
  memTaint   : Taint

def updateTaint (f : Gpr → Taint) (r : Gpr) (t : Taint) : Gpr → Taint :=
  fun g => if g == r then t else f g

private theorem updateTaint_eq (f : Gpr → Taint) (r : Gpr) (t : Taint) :
    updateTaint f r t r = t := by simp [updateTaint]

private theorem updateTaint_ne (f : Gpr → Taint) {r g : Gpr} (t : Taint) (h : g ≠ r) :
    updateTaint f r t g = f g := by simp [updateTaint, beq_false_of_ne h]

def CTTaintState.join (a b : CTTaintState) : CTTaintState :=
  { regTaint   := fun g => Taint.join (a.regTaint g) (b.regTaint g)
    flagsTaint := Taint.join a.flagsTaint b.flagsTaint
    memTaint   := Taint.join a.memTaint b.memTaint }

def CTTaintState.leq (a b : CTTaintState) : Bool :=
  allGprs.all (fun g => Taint.leq (a.regTaint g) (b.regTaint g)) &&
  Taint.leq a.flagsTaint b.flagsTaint &&
  Taint.leq a.memTaint b.memTaint

/-- Abstract constant-time transfer function for a single `RewriteInst`.
    Fails closed (`none`) on any `condBranch` with secret flags or any
    `loadMem`/`storeMem` with a secret address register! -/
def stepCTTaint (ins : RewriteInst) (ts : CTTaintState) : Option CTTaintState :=
  match ins with
  | .movRR dst src =>
    some { ts with regTaint := updateTaint ts.regTaint dst (ts.regTaint src) }
  | .shlImm8 _ _ | .shlOne _ | .shrImm8 _ _ | .bswap64 _ | .rol64 _ _ =>
    some { ts with flagsTaint := .pub }
  | .orRR dst src | .alu32 _ dst src =>
    some { ts with
      regTaint   := updateTaint ts.regTaint dst (Taint.join (ts.regTaint dst) (ts.regTaint src))
      flagsTaint := .pub }
  | .zext32 _ =>
    some ts
  | .loadMem dst addrReg =>
    if ts.regTaint addrReg == .sec then none
    else some { ts with regTaint := updateTaint ts.regTaint dst ts.memTaint }
  | .storeMem addrReg valReg =>
    if ts.regTaint addrReg == .sec then none
    else some { ts with memTaint := Taint.join ts.memTaint (ts.regTaint valReg) }
  | .cmpRR lhs rhs =>
    some { ts with flagsTaint := Taint.join (ts.regTaint lhs) (ts.regTaint rhs) }
  | .condBranch _ _ =>
    if ts.flagsTaint == .sec then none
    else some ts
  | .ret =>
    some ts

/-- Join a taint state into slot `idx` of a per-PC invariant table. -/
def setCTEntry (tbl : List (Option CTTaintState)) (idx : Nat) (ts : CTTaintState) :
    List (Option CTTaintState) :=
  match tbl[idx]? with
  | none => tbl
  | some none => tbl.set idx (some ts)
  | some (some old) => tbl.set idx (some (CTTaintState.join old ts))

/-- One forward propagation pass over `prog` to synthesize a per-PC taint table. -/
def propagateCTOnce (prog : List RewriteInst) (tbl : List (Option CTTaintState)) :
    List (Option CTTaintState) :=
  (List.range prog.length).foldl (fun acc pc =>
    match acc[pc]?, prog[pc]? with
    | some (some ts), some ins =>
      match stepCTTaint ins ts with
      | none => acc
      | some ts' =>
        match ins with
        | .ret => acc
        | .condBranch _ tgt =>
          setCTEntry (setCTEntry acc tgt ts') (pc + 1) ts'
        | _ =>
          setCTEntry acc (pc + 1) ts'
    | _, _ => acc) tbl

/-- Iterate forward taint propagation (untrusted fixpoint synthesis; verified by `verifyCTTable`). -/
def computeCTTable (prog : List RewriteInst) (initTaint : CTTaintState) :
    List (Option CTTaintState) :=
  let tbl0 := setCTEntry (List.replicate prog.length none) 0 initTaint
  let rec loop : Nat → List (Option CTTaintState) → List (Option CTTaintState)
    | 0, t => t
    | n + 1, t => loop n (propagateCTOnce prog t)
  loop (prog.length + 18) tbl0

/-- Check edge soundness: target `dst` holds an invariant `tsDst` with `ts' ⊑ tsDst`. -/
def checkCTEdge (tbl : List (Option CTTaintState)) (dst : Nat) (ts' : CTTaintState) : Bool :=
  match tbl[dst]? with
  | some (some tsDst) => CTTaintState.leq ts' tsDst
  | _ => false

/-- Sound inductive verifier for a per-PC constant-time taint table (handles arbitrary loops
    and branches without trusting `computeCTTable`). -/
def verifyCTTable (prog : List RewriteInst) (initTaint : CTTaintState)
    (tbl : List (Option CTTaintState)) : Bool :=
  (tbl.length == prog.length) &&
  decide (0 < prog.length) &&
  checkCTEdge tbl 0 initTaint &&
  (List.range prog.length).all fun pc =>
    match tbl[pc]? with
    | none => false
    | some none => true
    | some (some ts) =>
      match prog[pc]? with
      | none => false
      | some ins =>
        match stepCTTaint ins ts with
        | none => false
        | some ts' =>
          match ins with
          | .ret => true
          | .condBranch _ tgt =>
            checkCTEdge tbl tgt ts' && checkCTEdge tbl (pc + 1) ts'
          | _ =>
            checkCTEdge tbl (pc + 1) ts'

/-- **Separate Constant-Time Verification Gate (`checkProgramCT`)**:
    Computes and inductively verifies a taint invariant over `prog` from `initTaint`,
    rejecting any secret-dependent `condBranch` or secret-dependent `loadMem`/`storeMem`. -/
def checkProgramCT (prog : List RewriteInst) (initTaint : CTTaintState) : Bool :=
  verifyCTTable prog initTaint (computeCTTable prog initTaint)

/-- Two concrete states agree on all public values according to taint assignment `ts`. -/
def PubAgree (ts : CTTaintState) (s₁ s₂ : RWState) : Prop :=
  s₁.pc = s₂.pc ∧
  s₁.halted = s₂.halted ∧
  s₁.fault = s₂.fault ∧
  (∀ g : Gpr, ts.regTaint g = .pub → s₁.regs g = s₂.regs g) ∧
  (ts.flagsTaint = .pub → s₁.flags = s₂.flags) ∧
  (ts.memTaint = .pub → s₁.mem = s₂.mem)

private theorem pubAgree_mono {ts₁ ts₂ : CTTaintState} {s₁ s₂ : RWState}
    (hle : CTTaintState.leq ts₁ ts₂ = true) (h : PubAgree ts₁ s₁ s₂) :
    PubAgree ts₂ s₁ s₂ := by
  unfold CTTaintState.leq at hle
  simp only [Bool.and_eq_true] at hle
  rcases hle with ⟨⟨hregs, hfl⟩, hmem⟩
  rcases h with ⟨hpc, hh, hf, hr, hflg, hm⟩
  refine ⟨hpc, hh, hf, ?_, ?_, ?_⟩
  · intro g hg
    have hall := List.all_eq_true.mp hregs g (mem_allGprs g)
    have h1 : ts₁.regTaint g = .pub := by
      rw [hg] at hall
      cases h' : ts₁.regTaint g <;> simp [Taint.leq, h'] at hall ⊢
    exact hr g h1
  · intro hfg
    have h1 : ts₁.flagsTaint = .pub := by
      rw [hfg] at hfl
      cases h' : ts₁.flagsTaint <;> simp [Taint.leq, h'] at hfl ⊢
    exact hflg h1
  · intro hmg
    have h1 : ts₁.memTaint = .pub := by
      rw [hmg] at hmem
      cases h' : ts₁.memTaint <;> simp [Taint.leq, h'] at hmem ⊢
    exact hm h1

private theorem taint_join_pub_iff {a b : Taint} :
    Taint.join a b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [Taint.join]

private theorem stepRWInst_ct_preserve
    {bpc : Nat} {ins : RewriteInst} {ts ts' : CTTaintState} {s₁ s₂ : RWState}
    (hct : stepCTTaint ins ts = some ts')
    (hpub : PubAgree ts s₁ s₂) :
    (stepRWInst bpc ins s₁).2 = (stepRWInst bpc ins s₂).2 ∧
    PubAgree ts' (stepRWInst bpc ins s₁).1 (stepRWInst bpc ins s₂).1 := by
  rcases hpub with ⟨hpc, hh, hf, hr, hfl, hmem⟩
  cases ins with
  | movRR dst src =>
    simp only [stepCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, hfl, hmem⟩
    intro g hg
    by_cases hgd : g = dst
    · subst hgd
      simp only [updateTaint_eq] at hg
      simp only [stepRWInst, updateReg_eq]
      exact hr src hg
    · simp only [updateTaint_ne _ _ hgd] at hg
      simp only [stepRWInst, updateReg_ne _ _ hgd]
      exact hr g hg
  | shlImm8 r imm =>
    simp only [stepCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, fun _ => rfl, hmem⟩
    intro g hg
    by_cases hgr : g = r
    · subst hgr; simp [stepRWInst, updateReg_eq, hr g hg]
    · simp [stepRWInst, updateReg_ne _ _ hgr, hr g hg]
  | shlOne r =>
    simp only [stepCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, fun _ => rfl, hmem⟩
    intro g hg
    by_cases hgr : g = r
    · subst hgr; simp [stepRWInst, updateReg_eq, hr g hg]
    · simp [stepRWInst, updateReg_ne _ _ hgr, hr g hg]
  | shrImm8 r imm =>
    simp only [stepCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, fun _ => rfl, hmem⟩
    intro g hg
    by_cases hgr : g = r
    · subst hgr; simp [stepRWInst, updateReg_eq, hr g hg]
    · simp [stepRWInst, updateReg_ne _ _ hgr, hr g hg]
  | orRR dst src =>
    simp only [stepCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, fun _ => rfl, hmem⟩
    intro g hg
    by_cases hgd : g = dst
    · subst hgd
      simp only [updateTaint_eq, taint_join_pub_iff] at hg
      simp [stepRWInst, updateReg_eq, hr g hg.1, hr src hg.2]
    · simp only [updateTaint_ne _ _ hgd] at hg
      simp [stepRWInst, updateReg_ne _ _ hgd, hr g hg]
  | bswap64 r =>
    simp only [stepCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, fun _ => rfl, hmem⟩
    intro g hg
    by_cases hgr : g = r
    · subst hgr; simp [stepRWInst, updateReg_eq, hr g hg]
    · simp [stepRWInst, updateReg_ne _ _ hgr, hr g hg]
  | rol64 r imm =>
    simp only [stepCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, fun _ => rfl, hmem⟩
    intro g hg
    by_cases hgr : g = r
    · subst hgr; simp [stepRWInst, updateReg_eq, hr g hg]
    · simp [stepRWInst, updateReg_ne _ _ hgr, hr g hg]
  | alu32 op dst src =>
    simp only [stepCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, fun _ => rfl, hmem⟩
    intro g hg
    by_cases hgd : g = dst
    · subst hgd
      simp only [updateTaint_eq, taint_join_pub_iff] at hg
      simp [stepRWInst, updateReg_eq, hr g hg.1, hr src hg.2]
    · simp only [updateTaint_ne _ _ hgd] at hg
      simp [stepRWInst, updateReg_ne _ _ hgd, hr g hg]
  | zext32 r =>
    simp only [stepCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, ?_, hfl, hmem⟩
    intro g hg
    by_cases hgr : g = r
    · subst hgr; simp [stepRWInst, updateReg_eq, hr g hg]
    · simp [stepRWInst, updateReg_ne _ _ hgr, hr g hg]
  | loadMem dst addrReg =>
    simp only [stepCTTaint] at hct
    cases ha : ts.regTaint addrReg with
    | sec => simp [ha] at hct
    | pub =>
      simp only [ha] at hct
      injection hct with hts; subst hts
      have haddr : s₁.regs addrReg = s₂.regs addrReg := hr addrReg ha
      refine ⟨by simp [stepRWInst, haddr], congrArg (· + 1) hpc, hh, hf, ?_, hfl, hmem⟩
      intro g hg
      by_cases hgd : g = dst
      · subst hgd
        simp only [updateTaint_eq] at hg
        simp [stepRWInst, updateReg_eq, haddr, hmem hg]
      · simp only [updateTaint_ne _ _ hgd] at hg
        simp [stepRWInst, updateReg_ne _ _ hgd, hr g hg]
  | storeMem addrReg valReg =>
    simp only [stepCTTaint] at hct
    cases ha : ts.regTaint addrReg with
    | sec => simp [ha] at hct
    | pub =>
      simp only [ha] at hct
      injection hct with hts; subst hts
      have haddr : s₁.regs addrReg = s₂.regs addrReg := hr addrReg ha
      refine ⟨by simp [stepRWInst, haddr], congrArg (· + 1) hpc, hh, hf, hr, hfl, ?_⟩
      intro hmp
      simp only [taint_join_pub_iff] at hmp
      simp [stepRWInst, haddr, hr valReg hmp.2, hmem hmp.1]
  | cmpRR lhs rhs =>
    simp only [stepCTTaint] at hct; injection hct with hts; subst hts
    refine ⟨rfl, congrArg (· + 1) hpc, hh, hf, hr, ?_, hmem⟩
    intro hfp
    simp only [taint_join_pub_iff] at hfp
    simp [stepRWInst, hr lhs hfp.1, hr rhs hfp.2]
  | condBranch cc tgt =>
    simp only [stepCTTaint] at hct
    cases hft : ts.flagsTaint with
    | sec => simp [hft] at hct
    | pub =>
      simp only [hft] at hct
      injection hct with hts; subst hts
      have hflEq : s₁.flags = s₂.flags := hfl hft
      simp only [stepRWInst, hflEq]
      cases hfl2 : s₂.flags with
      | none =>
        refine ⟨rfl, ?_⟩
        exact ⟨hpc, hh, rfl, hr, fun _ => rfl, hmem⟩
      | some fl =>
        cases hev : evalCond cc fl with
        | false =>
          refine ⟨rfl, ?_⟩
          simp only [hev, Bool.false_eq_true, ↓reduceIte]
          exact ⟨congrArg (· + 1) hpc, hh, hf, hr, fun _ => rfl, hmem⟩
        | true =>
          refine ⟨rfl, ?_⟩
          simp only [hev, ↓reduceIte]
          exact ⟨rfl, hh, hf, hr, fun _ => rfl, hmem⟩
  | ret =>
    simp only [stepCTTaint] at hct; injection hct with hts; subst hts
    exact ⟨rfl, hpc, rfl, hf, hr, hfl, hmem⟩

private theorem verifyCTTable_sound
    {prog : List RewriteInst} {initTaint : CTTaintState} {tbl : List (Option CTTaintState)}
    (hver : verifyCTTable prog initTaint tbl = true) :
    ∀ (fuel : Nat) (s₁ s₂ : RWState) (ts : CTTaintState),
      tbl[s₁.pc]? = some (some ts) →
      PubAgree ts s₁ s₂ →
      ∀ (sf₁ : RWState) (tr₁ : List LeakEvent),
        execRW prog fuel s₁ = some (sf₁, tr₁) →
        ∃ sf₂, execRW prog fuel s₂ = some (sf₂, tr₁) := by
  unfold verifyCTTable at hver
  simp only [Bool.and_eq_true] at hver
  rcases hver with ⟨⟨⟨htblLen, _⟩, _⟩, hallPc⟩
  have hlenEq : tbl.length = prog.length := beq_iff_eq.mp htblLen
  intro fuel
  induction fuel with
  | zero =>
    intro s₁ s₂ ts _ hpub sf₁ tr₁ hex₁
    rcases hpub with ⟨_, hh, hf, _, _, _⟩
    simp only [execRW] at hex₁ ⊢
    rw [← hh, ← hf]
    cases h1 : s₁.halted <;> cases h2 : s₁.fault <;> simp [h1, h2] at hex₁ ⊢
    exact hex₁.2
  | succ fuel' ih =>
    intro s₁ s₂ ts htbl hpub sf₁ tr₁ hex₁
    rcases hpub with ⟨hpc, hh, hf, hr, hfl, hmem⟩
    have hpubFull : PubAgree ts s₁ s₂ := ⟨hpc, hh, hf, hr, hfl, hmem⟩
    simp only [execRW] at hex₁ ⊢
    rw [← hf, ← hh]
    by_cases hflt : s₁.fault = true
    · simp [hflt] at hex₁
    by_cases hhl : s₁.halted = true
    · simp [hflt, hhl] at hex₁ ⊢; exact hex₁.2
    simp only [hflt, hhl, Bool.false_eq_true, ↓reduceIte] at hex₁ ⊢
    have hpcLt : s₁.pc < prog.length := by
      have : s₁.pc < tbl.length :=
        Nat.lt_of_not_le fun hge => by
          have hnone : tbl[s₁.pc]? = none := List.getElem?_eq_none hge
          rw [hnone] at htbl; cases htbl
      omega
    have hpcMem : s₁.pc ∈ List.range prog.length := List.mem_range.mpr hpcLt
    have hpcOk := List.all_eq_true.mp hallPc s₁.pc hpcMem
    simp only [htbl] at hpcOk
    cases hget : prog[s₁.pc]? with
    | none => simp only [hget] at hpcOk; cases hpcOk
    | some ins =>
      simp only [hget] at hpcOk
      cases hct : stepCTTaint ins ts with
      | none => simp only [hct] at hpcOk; cases hpcOk
      | some ts' =>
        simp only [hct] at hpcOk
        have hstep1 : stepRW prog s₁ = stepRWInst (byteOffsetRW prog s₁.pc) ins s₁ := by
          simp [stepRW, hhl, hflt, hget]
        have hstep2 : stepRW prog s₂ = stepRWInst (byteOffsetRW prog s₁.pc) ins s₂ := by
          simp [stepRW, ← hh, ← hf, hhl, hflt, ← hpc, hget]
        rw [hstep1] at hex₁
        rw [hstep2]
        have hpres := stepRWInst_ct_preserve (bpc := byteOffsetRW prog s₁.pc) hct hpubFull
        rcases hpres with ⟨hevEq, hpub'⟩
        rw [← hevEq]
        cases hrec : execRW prog fuel' (stepRWInst (byteOffsetRW prog s₁.pc) ins s₁).1 with
        | none => rw [hrec] at hex₁; cases hex₁
        | some p =>
          rw [hrec] at hex₁
          injection hex₁ with hp
          have hp2 : (stepRWInst (byteOffsetRW prog s₁.pc) ins s₁).2 ++ p.2 = tr₁ :=
            congrArg Prod.snd hp
          -- Find next table invariant for `s₁'.pc`
          have hnext : ∃ tsNext,
              tbl[(stepRWInst (byteOffsetRW prog s₁.pc) ins s₁).1.pc]? = some (some tsNext) ∧
              PubAgree tsNext
                (stepRWInst (byteOffsetRW prog s₁.pc) ins s₁).1
                (stepRWInst (byteOffsetRW prog s₁.pc) ins s₂).1 := by
            cases ins with
            | ret =>
              simp only [stepCTTaint] at hct
              injection hct with hts; subst hts
              exact ⟨ts, by simpa [stepRWInst] using htbl, hpub'⟩
            | condBranch cc tgt =>
              have hts : ts' = ts := by
                cases hft : ts.flagsTaint <;> simp [stepCTTaint, hft] at hct
                exact hct.symm
              simp only [Bool.and_eq_true] at hpcOk
              simp only [stepRWInst] at hpub' ⊢
              cases hfl1 : s₁.flags with
              | none =>
                exact ⟨ts, by simpa [hfl1] using htbl, by subst hts; simpa [hfl1] using hpub'⟩
              | some fl =>
                cases hev : evalCond cc fl with
                | false =>
                  have hEdge := hpcOk.2
                  unfold checkCTEdge at hEdge
                  cases hdst : tbl[s₁.pc + 1]? with
                  | none => rw [hdst] at hEdge; cases hEdge
                  | some o =>
                    cases o with
                    | none => rw [hdst] at hEdge; cases hEdge
                    | some tsNext =>
                      rw [hdst] at hEdge
                      exact ⟨tsNext, by simpa [hfl1, hev] using hdst,
                        by simpa [hfl1] using pubAgree_mono hEdge hpub'⟩
                | true =>
                  have hEdge := hpcOk.1
                  unfold checkCTEdge at hEdge
                  cases hdst : tbl[tgt]? with
                  | none => rw [hdst] at hEdge; cases hEdge
                  | some o =>
                    cases o with
                    | none => rw [hdst] at hEdge; cases hEdge
                    | some tsNext =>
                      rw [hdst] at hEdge
                      exact ⟨tsNext, by simpa [hfl1, hev] using hdst,
                        by simpa [hfl1] using pubAgree_mono hEdge hpub'⟩
            | _ =>
              unfold checkCTEdge at hpcOk
              cases hdst : tbl[s₁.pc + 1]? with
              | none => rw [hdst] at hpcOk; cases hpcOk
              | some o =>
                cases o with
                | none => rw [hdst] at hpcOk; cases hpcOk
                | some tsNext =>
                  rw [hdst] at hpcOk
                  exact ⟨tsNext, by simpa [stepRWInst] using hdst, pubAgree_mono hpcOk hpub'⟩
          rcases hnext with ⟨tsNext, htblNext, hpubNext⟩
          obtain ⟨sf₂, hex₂⟩ := ih
            (stepRWInst (byteOffsetRW prog s₁.pc) ins s₁).1
            (stepRWInst (byteOffsetRW prog s₁.pc) ins s₂).1
            tsNext htblNext hpubNext p.1 p.2 hrec
          rw [hex₂]
          exact ⟨sf₂, by dsimp only; rw [hp2]⟩

/-- **Constant-Time Verification Gate Soundness (`checkProgramCT_sound`)**:
    If `checkProgramCT prog initTaint = true`, then for ANY two initial states `(regs₁, mem₁)`
    and `(regs₂, mem₂)` agreeing on all public inputs (`PubAgree initTaint`), executing `prog`
    produces **identical `LeakEvent` traces** (identical fetch PCs, branch outcomes, and
    memory addresses). -/
theorem checkProgramCT_sound (prog : List RewriteInst) (initTaint : CTTaintState)
    (hct : checkProgramCT prog initTaint = true) :
    ∀ (fuel : Nat) (regs₁ regs₂ : RegFile) (mem₁ mem₂ : Mem)
      (sf₁ sf₂ : RWState) (tr₁ tr₂ : List LeakEvent),
      PubAgree initTaint (mkInitRWState regs₁ mem₁) (mkInitRWState regs₂ mem₂) →
      execRW prog fuel (mkInitRWState regs₁ mem₁) = some (sf₁, tr₁) →
      execRW prog fuel (mkInitRWState regs₂ mem₂) = some (sf₂, tr₂) →
      tr₁ = tr₂ := by
  intro fuel regs₁ regs₂ mem₁ mem₂ sf₁ sf₂ tr₁ tr₂ hpub hex₁ hex₂
  unfold checkProgramCT at hct
  have hEntry : checkCTEdge (computeCTTable prog initTaint) 0 initTaint = true := by
    unfold verifyCTTable at hct
    simp only [Bool.and_eq_true] at hct
    exact hct.1.2
  unfold checkCTEdge at hEntry
  cases h0 : (computeCTTable prog initTaint)[0]? with
  | none => rw [h0] at hEntry; cases hEntry
  | some o =>
    cases o with
    | none => rw [h0] at hEntry; cases hEntry
    | some ts0 =>
      rw [h0] at hEntry
      have hpub0 := pubAgree_mono hEntry hpub
      obtain ⟨sf₂', hex₂'⟩ := verifyCTTable_sound hct fuel
        (mkInitRWState regs₁ mem₁) (mkInitRWState regs₂ mem₂) ts0 h0 hpub0 sf₁ tr₁ hex₁
      rw [hex₂'] at hex₂
      injection hex₂ with hp
      exact congrArg Prod.snd hp

/-! ### Concrete Positive Multi-Rule Instance & Fail-Closed Negative Controls -/

/-- Security policy: `rdi` and `rsi` carry secrets; `rdx` (public table pointer) and all
    other registers / memory carry public values. -/
def demoInitTaint : CTTaintState :=
  { regTaint   := fun g => if g == .rdi || g == .rsi then .sec else .pub
    flagsTaint := .pub
    memTaint   := .pub }

/-- Original 14-instruction / 42-byte program exercising ALL 5 rewrite patterns:
    - `[0..3]`: 4-inst 14 B rotate-left by 13 using dead scratch `rcx` (Rule 4 -> `rol64 .rdi 13`, 4 B)
    - `[4]`:    `shlImm8 .rdi 1` (4 B) (Rule 1 -> `shlOne .rdi`, 3 B)
    - `[5..6]`: `bswap64 .rdi; bswap64 .rdi` (6 B) (Rule 3 -> `[]`, 0 B)
    - `[7]`:    `movRR .rdi .rdi` (3 B) (Rule 2 -> `[]`, 0 B)
    - `[8..9]`: `alu32 .xor32 .rdi .rsi; zext32 .rdi` (5 B) (Rule 5 -> `alu32 .xor32 .rdi .rsi`, 2 B)
    - `[10..13]`: `movRR .rax .rdi; loadMem .r8 .rdx; orRR .rax .r8; ret` (10 B, public addr `.rdx`). -/
def demoOrigProg : List RewriteInst :=
  [ .movRR .rcx .rdi,
    .shlImm8 .rdi 13,
    .shrImm8 .rcx 51,
    .orRR .rdi .rcx,
    .shlImm8 .rdi 1,
    .bswap64 .rdi,
    .bswap64 .rdi,
    .movRR .rdi .rdi,
    .alu32 .xor32 .rdi .rsi,
    .zext32 .rdi,
    .movRR .rax .rdi,
    .loadMem .r8 .rdx,
    .orRR .rax .r8,
    .ret ]

/-- Multi-rule length-changing rewrite recipe applying all 5 certified rules in sequence. -/
def demoTrace : RewriteTrace :=
  [ { offset := 0, ruleId := 4 },  -- 14 -> 11 insts (42 B -> 32 B)
    { offset := 1, ruleId := 1 },  -- 11 -> 11 insts (32 B -> 31 B)
    { offset := 2, ruleId := 3 },  -- 11 ->  9 insts (31 B -> 25 B)
    { offset := 2, ruleId := 2 },  --  9 ->  8 insts (25 B -> 22 B)
    { offset := 2, ruleId := 5 } ] --  8 ->  7 insts (22 B -> 19 B)

/-- Replayed final optimized program (7 instructions, 19 bytes — `-50%` insts, `-54.8%` bytes). -/
def demoOptProg : List RewriteInst :=
  applyRewriteTrace demoOrigProg demoTrace

/-- The 5-rule trace validates cleanly by kernel reduction. -/
theorem demoTrace_valid : checkRewriteTrace demoOrigProg demoTrace = true := rfl

/-- Exact code-size shrinkage: `14 -> 7` instructions (`-7`) and `42 B -> 19 B` (`-23 B`). -/
theorem demoTrace_exact_shrinkage :
    demoOrigProg.length = 14 ∧ demoOptProg.length = 7 ∧
    encodedBytesLen demoOrigProg = 42 ∧ encodedBytesLen demoOptProg = 19 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Final optimized program passes the separate constant-time verification gate. -/
theorem demoOpt_ct_valid : checkProgramCT demoOptProg demoInitTaint = true := rfl

/-- Positive Gate Theorem: `demoOptProg` is simultaneously proved functionally equivalent to
    `demoOrigProg` (via `replayRewriteTrace_sound`) AND strictly constant-time on all pairs
    of runs agreeing on public inputs (via `checkProgramCT_sound`). -/
theorem positive_multi_rule_rewrite_and_ct_sound :
    demoOptProg.length < demoOrigProg.length ∧
    encodedBytesLen demoOptProg < encodedBytesLen demoOrigProg ∧
    (∀ (fuel : Nat) (regs0 : RegFile) (mem0 : Mem) (sf₁ : RWState) (evs₁ : List LeakEvent),
      execRW demoOrigProg fuel (mkInitRWState regs0 mem0) = some (sf₁, evs₁) →
      ∃ (sf₂ : RWState) (evs₂ : List LeakEvent),
        execRW demoOptProg fuel (mkInitRWState regs0 mem0) = some (sf₂, evs₂) ∧
        RWFunctionalEquiv sf₁ sf₂) ∧
    (∀ (fuel : Nat) (regs₁ regs₂ : RegFile) (mem₁ mem₂ : Mem)
      (sf₁ sf₂ : RWState) (tr₁ tr₂ : List LeakEvent),
      PubAgree demoInitTaint (mkInitRWState regs₁ mem₁) (mkInitRWState regs₂ mem₂) →
      execRW demoOptProg fuel (mkInitRWState regs₁ mem₁) = some (sf₁, tr₁) →
      execRW demoOptProg fuel (mkInitRWState regs₂ mem₂) = some (sf₂, tr₂) →
      tr₁ = tr₂) := by
  have hrep := replayRewriteTrace_sound demoOrigProg demoTrace demoTrace_valid
  have hct  := checkProgramCT_sound demoOptProg demoInitTaint demoOpt_ct_valid
  refine ⟨by decide, by decide, hrep.2.2, hct⟩

/-- Why CT must be checked on the final optimized program: length-changing rewrites alter
    the instruction fetch byte PCs between `demoOrigProg` and `demoOptProg`. -/
theorem length_changing_rewrite_alters_fetch_trace :
    let regs0 : RegFile := fun _ => 0#64
    let mem0 : Mem := fun _ => 0
    ∃ sf₁ sf₂ tr₁ tr₂,
      execRW demoOrigProg 20 (mkInitRWState regs0 mem0) = some (sf₁, tr₁) ∧
      execRW demoOptProg  20 (mkInitRWState regs0 mem0) = some (sf₂, tr₂) ∧
      tr₁ ≠ tr₂ := by
  refine ⟨_, _, _, _, rfl, rfl, ?_⟩
  decide

/-- Baseline branchless identity kernel `[movRR .rax .rdi, ret]` (secret input in `.rdi`). -/
def baselineSecretIdProg : List RewriteInst :=
  [ .movRR .rax .rdi, .ret ]

/-- Hostile functionally equivalent "optimization" introducing a secret-dependent branch:
    sets `rax := rsi`, compares `rdi == rsi`, skips `movRR .rax .rdi` if equal —
    always returns `rax = rdi`, yet branches on secret `rdi`! -/
def badSecretBranchProg : List RewriteInst :=
  [ .movRR .rax .rsi,
    .cmpRR .rdi .rsi,
    .condBranch .eq 4,
    .movRR .rax .rdi,
    .ret ]

/-- Hostile functionally equivalent "optimization" introducing a secret-dependent memory load:
    loads from secret address `rdi` into dead scratch `r8`, then returns `rax = rdi`! -/
def badSecretAddrProg : List RewriteInst :=
  [ .loadMem .r8 .rdi,
    .movRR .rax .rdi,
    .ret ]

/-- Proof that `badSecretBranchProg` IS functionally equivalent to `baselineSecretIdProg`
    (showing why functional equivalence alone does NOT preserve constant-time security!). -/
theorem badSecretBranchProg_func_equiv (regs0 : RegFile) (mem0 : Mem) :
    ∃ sf₁ sf₂ tr₁ tr₂,
      execRW baselineSecretIdProg 8 (mkInitRWState regs0 mem0) = some (sf₁, tr₁) ∧
      execRW badSecretBranchProg  8 (mkInitRWState regs0 mem0) = some (sf₂, tr₂) ∧
      RWFunctionalEquiv sf₁ sf₂ := by
  have hbase : execRW baselineSecretIdProg 8 (mkInitRWState regs0 mem0) =
      some ({ pc := 1, regs := updateReg regs0 .rax (regs0 .rdi), flags := none,
              mem := mem0, halted := true, fault := false },
            [.fetchPC 0, .fetchPC 3]) := rfl
  by_cases h : regs0 .rdi = regs0 .rsi
  · have hbad : execRW badSecretBranchProg 8 (mkInitRWState regs0 mem0) =
        some ({ pc := 4, regs := updateReg regs0 .rax (regs0 .rsi),
                flags := some (flagsOfSub (regs0 .rdi) (regs0 .rsi)),
                mem := mem0, halted := true, fault := false },
              [.fetchPC 0, .fetchPC 3, .fetchPC 6, .branchTaken 6 true, .fetchPC 15]) := by
      simp [badSecretBranchProg, execRW, stepRW, stepRWInst, mkInitRWState,
        byteOffsetRW, encodedBytesLen, encodeRWProg, encodeRWInst, u32ToLeBytes,
        updateReg_ne _ _ (show Gpr.rdi ≠ Gpr.rax by decide),
        updateReg_ne _ _ (show Gpr.rsi ≠ Gpr.rax by decide),
        flagsOfSub, evalCond, h]
    refine ⟨_, _, _, _, hbase, hbad, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
    · simp only [updateReg_eq, h]
    · intro r hr
      have hne : r ≠ .rax := by cases r <;> simp_all [Gpr.isSysVPreserved]
      simp only [updateReg_ne _ _ hne]
  · have hbeq : (regs0 .rdi == regs0 .rsi) = false := beq_false_of_ne h
    have hbad : execRW badSecretBranchProg 8 (mkInitRWState regs0 mem0) =
        some ({ pc := 4,
                regs := updateReg (updateReg regs0 .rax (regs0 .rsi)) .rax (regs0 .rdi),
                flags := some (flagsOfSub (regs0 .rdi) (regs0 .rsi)),
                mem := mem0, halted := true, fault := false },
              [.fetchPC 0, .fetchPC 3, .fetchPC 6, .branchTaken 6 false,
               .fetchPC 12, .fetchPC 15]) := by
      simp [badSecretBranchProg, execRW, stepRW, stepRWInst, mkInitRWState,
        byteOffsetRW, encodedBytesLen, encodeRWProg, encodeRWInst, u32ToLeBytes,
        updateReg_ne _ _ (show Gpr.rdi ≠ Gpr.rax by decide),
        updateReg_ne _ _ (show Gpr.rsi ≠ Gpr.rax by decide),
        flagsOfSub, evalCond, hbeq]
    refine ⟨_, _, _, _, hbase, hbad, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
    · simp only [updateReg_eq]
    · intro r hr
      have hne : r ≠ .rax := by cases r <;> simp_all [Gpr.isSysVPreserved]
      simp only [updateReg_ne _ _ hne]

/-- Proof that `badSecretAddrProg` IS functionally equivalent to `baselineSecretIdProg`. -/
theorem badSecretAddrProg_func_equiv (regs0 : RegFile) (mem0 : Mem) :
    ∃ sf₁ sf₂ tr₁ tr₂,
      execRW baselineSecretIdProg 8 (mkInitRWState regs0 mem0) = some (sf₁, tr₁) ∧
      execRW badSecretAddrProg    8 (mkInitRWState regs0 mem0) = some (sf₂, tr₂) ∧
      RWFunctionalEquiv sf₁ sf₂ := by
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · simp [updateReg_eq, updateReg_ne _ _ (show Gpr.rdi ≠ Gpr.r8 by decide)]
  · intro r hr
    have hneA : r ≠ .rax := by cases r <;> simp_all [Gpr.isSysVPreserved]
    have hne8 : r ≠ .r8 := by cases r <;> simp_all [Gpr.isSysVPreserved]
    simp [updateReg_ne _ _ hneA, updateReg_ne _ _ hne8]

/-- **Fail-Closed Negative Control 1 (`neg_secret_branch_rewrite_rejected`)**:
    1. `checkProgramCT badSecretBranchProg demoInitTaint = false` (rejected fail-closed!).
    2. Concrete 2-state witness agreeing on ALL public inputs (`PubAgree demoInitTaint`)
       exhibiting strictly distinct `LeakEvent` traces (`tr₁ ≠ tr₂`). -/
theorem neg_secret_branch_rewrite_rejected :
    checkProgramCT badSecretBranchProg demoInitTaint = false ∧
    ∃ (regs₁ regs₂ : RegFile) (mem0 : Mem) (sf₁ sf₂ : RWState) (tr₁ tr₂ : List LeakEvent),
      PubAgree demoInitTaint (mkInitRWState regs₁ mem0) (mkInitRWState regs₂ mem0) ∧
      execRW badSecretBranchProg 8 (mkInitRWState regs₁ mem0) = some (sf₁, tr₁) ∧
      execRW badSecretBranchProg 8 (mkInitRWState regs₂ mem0) = some (sf₂, tr₂) ∧
      tr₁ ≠ tr₂ := by
  refine ⟨rfl, ?_⟩
  let regs₁ : RegFile := fun g => if g == .rdi then 0#64 else 0#64
  let regs₂ : RegFile := fun g => if g == .rdi then 1#64 else 0#64
  let mem0  : Mem     := fun _ => 0
  refine ⟨regs₁, regs₂, mem0, _, _, _, _, ?_, rfl, rfl, ?_⟩
  · refine ⟨rfl, rfl, rfl, ?_, fun _ => rfl, fun _ => rfl⟩
    intro g hg
    cases g <;> simp [mkInitRWState, demoInitTaint, regs₁, regs₂] at hg ⊢
  · decide

/-- **Fail-Closed Negative Control 2 (`neg_secret_addr_rewrite_rejected`)**:
    1. `checkProgramCT badSecretAddrProg demoInitTaint = false` (rejected fail-closed!).
    2. Concrete 2-state witness agreeing on ALL public inputs (`PubAgree demoInitTaint`)
       exhibiting strictly distinct `LeakEvent` traces (`tr₁ ≠ tr₂` via `.memAccess`). -/
theorem neg_secret_addr_rewrite_rejected :
    checkProgramCT badSecretAddrProg demoInitTaint = false ∧
    ∃ (regs₁ regs₂ : RegFile) (mem0 : Mem) (sf₁ sf₂ : RWState) (tr₁ tr₂ : List LeakEvent),
      PubAgree demoInitTaint (mkInitRWState regs₁ mem0) (mkInitRWState regs₂ mem0) ∧
      execRW badSecretAddrProg 8 (mkInitRWState regs₁ mem0) = some (sf₁, tr₁) ∧
      execRW badSecretAddrProg 8 (mkInitRWState regs₂ mem0) = some (sf₂, tr₂) ∧
      tr₁ ≠ tr₂ := by
  refine ⟨rfl, ?_⟩
  let regs₁ : RegFile := fun g => if g == .rdi then 0x1000#64 else 0#64
  let regs₂ : RegFile := fun g => if g == .rdi then 0x2000#64 else 0#64
  let mem0  : Mem     := fun _ => 0
  refine ⟨regs₁, regs₂, mem0, _, _, _, _, ?_, rfl, rfl, ?_⟩
  · refine ⟨rfl, rfl, rfl, ?_, fun _ => rfl, fun _ => rfl⟩
    intro g hg
    cases g <;> simp [mkInitRWState, demoInitTaint, regs₁, regs₂] at hg ⊢
  · decide

/-! ============================================================================
    SECTION 5: Proof-Preserving `.nssa` Alpha-Refactor Theorem
               (Formalizing Semantic Early Cutoff Level 1)
    ============================================================================ -/

/-- Binary operations in the minimal `.nssa` expression model. -/
inductive NssaBinOp where
  | add | sub | xor | and | or | shl | shr
  deriving DecidableEq, Repr

/-- Minimal `.nssa` expression model. -/
inductive NssaExpr where
  | const (v : W)
  | var   (name : String)
  | bin   (op : NssaBinOp) (lhs rhs : NssaExpr)
  | bswap (e : NssaExpr)
  | rol   (e : NssaExpr) (k : Nat)
  deriving DecidableEq, Repr

/-- Minimal `.nssa` statement model. -/
inductive NssaStmt where
  | skip
  | assign (dst : String) (rhs : NssaExpr)
  | seq    (s₁ s₂ : NssaStmt)
  | ite    (cond : NssaExpr) (tBranch fBranch : NssaStmt)
  deriving DecidableEq, Repr

/-- A minimal `.nssa` function with formal parameter names, body, and return variable. -/
structure NssaProg where
  params : List String
  body   : NssaStmt
  retVar : String
  deriving DecidableEq, Repr

/-- Environment mapping `.nssa` variable names to 64-bit words. -/
abbrev NssaEnv := String → W

def updateNssaEnv (env : NssaEnv) (x : String) (v : W) : NssaEnv :=
  fun y => if y == x then v else env y

def evalNssaBinOp : NssaBinOp → W → W → W
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .xor, a, b => a ^^^ b
  | .and, a, b => a &&& b
  | .or,  a, b => a ||| b
  | .shl, a, b => a <<< (b.toNat % 64)
  | .shr, a, b => a >>> (b.toNat % 64)

def evalNssaExpr (env : NssaEnv) : NssaExpr → W
  | .const v       => v
  | .var x         => env x
  | .bin op e₁ e₂  => evalNssaBinOp op (evalNssaExpr env e₁) (evalNssaExpr env e₂)
  | .bswap e       => bswap64 (evalNssaExpr env e)
  | .rol e k       => rol64 (evalNssaExpr env e) k

def evalNssaStmt (env : NssaEnv) : NssaStmt → NssaEnv
  | .skip           => env
  | .assign dst rhs => updateNssaEnv env dst (evalNssaExpr env rhs)
  | .seq s₁ s₂      => evalNssaStmt (evalNssaStmt env s₁) s₂
  | .ite c t f      => if evalNssaExpr env c != 0#64 then evalNssaStmt env t else evalNssaStmt env f

def bindNssaParams : List String → List W → NssaEnv → NssaEnv
  | [], _, env           => env
  | _, [], env           => env
  | p :: ps, v :: vs, env => bindNssaParams ps vs (updateNssaEnv env p v)

/-- Evaluate an `.nssa` function on explicit argument list `args` (starting from an explicit
    uniform initial environment `initVal`). -/
def evalNssaProgWith (initVal : W) (p : NssaProg) (args : List W) : W :=
  let env0 := bindNssaParams p.params args (fun _ => initVal)
  let envF := evalNssaStmt env0 p.body
  envF p.retVar

/-- Default zero-initialized evaluation of an `.nssa` function on `args`. -/
def evalNssaProg (p : NssaProg) (args : List W) : W :=
  evalNssaProgWith 0#64 p args

/-- Bijective variable renaming (`α`-equivalence witness). -/
structure AlphaBij where
  fwd       : String → String
  inv       : String → String
  left_inv  : ∀ x, inv (fwd x) = x
  right_inv : ∀ y, fwd (inv y) = y

/-- Transport a variable environment across a bijective variable renaming `bij`. -/
def alphaRenameEnv (bij : AlphaBij) (env : NssaEnv) : NssaEnv :=
  fun y => env (bij.inv y)

/-- Alpha-rename all variables in an `.nssa` expression. -/
def alphaRenameExpr (bij : AlphaBij) : NssaExpr → NssaExpr
  | .const v      => .const v
  | .var x        => .var (bij.fwd x)
  | .bin op e₁ e₂ => .bin op (alphaRenameExpr bij e₁) (alphaRenameExpr bij e₂)
  | .bswap e      => .bswap (alphaRenameExpr bij e)
  | .rol e k      => .rol (alphaRenameExpr bij e) k

/-- Alpha-rename all variables in an `.nssa` statement. -/
def alphaRenameStmt (bij : AlphaBij) : NssaStmt → NssaStmt
  | .skip           => .skip
  | .assign dst rhs => .assign (bij.fwd dst) (alphaRenameExpr bij rhs)
  | .seq s₁ s₂      => .seq (alphaRenameStmt bij s₁) (alphaRenameStmt bij s₂)
  | .ite c t f      => .ite (alphaRenameExpr bij c) (alphaRenameStmt bij t) (alphaRenameStmt bij f)

/-- Alpha-rename an entire `.nssa` program (parameters, body, and return variable). -/
def alphaRenameProg (bij : AlphaBij) (p : NssaProg) : NssaProg :=
  { params := p.params.map bij.fwd
    body   := alphaRenameStmt bij p.body
    retVar := bij.fwd p.retVar }

private theorem alphaRenameEnv_update (bij : AlphaBij) (env : NssaEnv) (x : String) (v : W) :
    alphaRenameEnv bij (updateNssaEnv env x v) =
    updateNssaEnv (alphaRenameEnv bij env) (bij.fwd x) v := by
  funext y
  unfold alphaRenameEnv updateNssaEnv
  by_cases h : y = bij.fwd x
  · subst h
    simp [bij.left_inv]
  · have hinv : bij.inv y ≠ x := by
      intro heq
      apply h
      rw [← heq, bij.right_inv]
    simp [beq_false_of_ne h, beq_false_of_ne hinv]

/-- Expression evaluation is strictly invariant under bijective alpha-renaming. -/
theorem evalNssaExpr_alphaRename (bij : AlphaBij) (env : NssaEnv) (e : NssaExpr) :
    evalNssaExpr (alphaRenameEnv bij env) (alphaRenameExpr bij e) = evalNssaExpr env e := by
  induction e with
  | const v => rfl
  | var x => simp [alphaRenameExpr, evalNssaExpr, alphaRenameEnv, bij.left_inv]
  | bin op e₁ e₂ ih₁ ih₂ => simp [alphaRenameExpr, evalNssaExpr, ih₁, ih₂]
  | bswap e ih => simp [alphaRenameExpr, evalNssaExpr, ih]
  | rol e k ih => simp [alphaRenameExpr, evalNssaExpr, ih]

/-- Statement evaluation commutes with `alphaRenameEnv`. -/
theorem evalNssaStmt_alphaRename (bij : AlphaBij) (s : NssaStmt) :
    ∀ (env : NssaEnv),
      evalNssaStmt (alphaRenameEnv bij env) (alphaRenameStmt bij s) =
      alphaRenameEnv bij (evalNssaStmt env s) := by
  induction s with
  | skip => intro env; rfl
  | assign dst rhs =>
    intro env
    simp only [alphaRenameStmt, evalNssaStmt, evalNssaExpr_alphaRename, alphaRenameEnv_update]
  | seq s₁ s₂ ih₁ ih₂ =>
    intro env
    simp only [alphaRenameStmt, evalNssaStmt, ih₁, ih₂]
  | ite c t f iht ihf =>
    intro env
    simp only [alphaRenameStmt, evalNssaStmt, evalNssaExpr_alphaRename]
    split
    · exact iht env
    · exact ihf env

private theorem bindNssaParams_alphaRename (bij : AlphaBij) (ps : List String) :
    ∀ (args : List W) (env : NssaEnv),
      bindNssaParams (ps.map bij.fwd) args (alphaRenameEnv bij env) =
      alphaRenameEnv bij (bindNssaParams ps args env) := by
  induction ps with
  | nil => intro args env; cases args <;> rfl
  | cons p ps ih =>
    intro args env
    cases args with
    | nil => rfl
    | cons v vs =>
      simp only [List.map_cons, bindNssaParams, ← alphaRenameEnv_update]
      exact ih vs (updateNssaEnv env p v)

/-- Whole-program `.nssa` evaluation is strictly invariant under bijective alpha-renaming. -/
theorem evalNssaProg_alphaRename (bij : AlphaBij) (p : NssaProg) (args : List W) :
    evalNssaProg (alphaRenameProg bij p) args = evalNssaProg p args := by
  dsimp only [evalNssaProg, evalNssaProgWith, alphaRenameProg]
  have hconst : (fun (_ : String) => (0#64 : W)) = alphaRenameEnv bij (fun _ => 0#64) := rfl
  conv => lhs; rw [hconst]
  rw [bindNssaParams_alphaRename, evalNssaStmt_alphaRename]
  simp [alphaRenameEnv, bij.left_inv]

/-- **Proof-Preserving `.nssa` Alpha-Refactor Theorem (`alphaRefactor_preserves_eval_and_spec`)**:
    Formalizes Semantic Early Cutoff Level 1: if any behavioral specification `spec` holds on
    `prog`, then the exact same `spec` holds on `alphaRenameProg bij prog` with **ZERO re-proving**. -/
theorem alphaRefactor_preserves_eval_and_spec
    (bij : AlphaBij) (prog : NssaProg) (spec : List W → W → Prop)
    (hSpec : ∀ args, spec args (evalNssaProg prog args)) :
    (∀ args, evalNssaProg (alphaRenameProg bij prog) args = evalNssaProg prog args) ∧
    (∀ args, spec args (evalNssaProg (alphaRenameProg bij prog) args)) := by
  refine ⟨evalNssaProg_alphaRename bij prog, ?_⟩
  intro args
  rw [evalNssaProg_alphaRename bij prog args]
  exact hSpec args

/-- Concrete involution swapping variable names (`x <-> secret_in`, `y <-> tweak`, `t <-> mixed`). -/
def demoAlphaSwap (s : String) : String :=
  if s == "x" then "secret_in"
  else if s == "secret_in" then "x"
  else if s == "y" then "tweak"
  else if s == "tweak" then "y"
  else if s == "t" then "mixed"
  else if s == "mixed" then "t"
  else s

private theorem demoAlphaSwap_invol (s : String) : demoAlphaSwap (demoAlphaSwap s) = s := by
  unfold demoAlphaSwap
  by_cases h1 : s = "x"
  · subst h1; decide
  · by_cases h2 : s = "secret_in"
    · subst h2; decide
    · by_cases h3 : s = "y"
      · subst h3; decide
      · by_cases h4 : s = "tweak"
        · subst h4; decide
        · by_cases h5 : s = "t"
          · subst h5; decide
          · by_cases h6 : s = "mixed"
            · subst h6; decide
            · simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
                    beq_false_of_ne h4, beq_false_of_ne h5, beq_false_of_ne h6]

def demoAlphaBij : AlphaBij where
  fwd       := demoAlphaSwap
  inv       := demoAlphaSwap
  left_inv  := demoAlphaSwap_invol
  right_inv := demoAlphaSwap_invol

def demoNssaProg : NssaProg :=
  { params := ["x", "y"]
    body   := .assign "t" (.bin .xor (.rol (.var "x") 13) (.bswap (.var "y")))
    retVar := "t" }

/-- Concrete Semantic Early Cutoff witness: renaming `demoNssaProg` variables transfers its
    exact cryptographic mixing spec with zero re-proving. -/
theorem demoAlphaRefactor_transfers_spec :
    let spec : List W → W → Prop := fun args out =>
      match args with
      | [a, b] => out = (rol64 a 13) ^^^ (bswap64 b)
      | _      => True
    ∀ args, spec args (evalNssaProg (alphaRenameProg demoAlphaBij demoNssaProg) args) := by
  intro spec
  refine (alphaRefactor_preserves_eval_and_spec demoAlphaBij demoNssaProg spec ?_).2
  intro args
  cases args with
  | nil => trivial
  | cons a rest =>
    cases rest with
    | nil => trivial
    | cons b tail =>
      cases tail with
      | nil =>
        simp [spec, demoNssaProg, evalNssaProg, evalNssaProgWith, bindNssaParams,
          evalNssaStmt, evalNssaExpr, evalNssaBinOp, updateNssaEnv]
      | cons _ _ => trivial

end NobleRewriteTrace
