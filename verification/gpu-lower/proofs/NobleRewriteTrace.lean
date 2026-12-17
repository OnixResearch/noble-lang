import X86_64RegAllocSem

/-!
# Noble Rewrite-Trace Experiment: Sound Peephole Rewrites & Separate Constant-Time Validation

Pure Lean 4.35 formalization (`0 sorryAx`, `0` native `bv_decide`/`native_decide` axioms —
strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`) implementing:

1. **Named Length-Changing Peephole Rules (`RewriteRule`, `RewriteSideCond`)**:
   - `ruleShiftOrToRol`: `(mov tmp, r; shl r, k; shr tmp, 64-k; or r, tmp) -> rol r, k`
     (4 instructions / 14 bytes -> 1 instruction / 3–4 bytes; requires `scratchRegDead tmp`
     and `noInternalJumpTarget`).
   - `ruleShiftByOneCompact`: `shl r, 1` (4-byte `REX.W C1 /4 01`) -> `shlOneCompact r`
     (3-byte `REX.W D1 /4`; length-changing byte rewrite).
   - `ruleAddZeroElim`: `add r, 0` -> `[]` (1 instruction / 4 bytes -> 0 instructions / 0 bytes;
     requires `flagsDeadAfter` and `noInternalJumpTarget`).
2. **One-Time Functional Refinement & Trace Replay Soundness**:
   - `ruleShiftOrToRol_sound`, `ruleShiftByOneCompact_sound`, `ruleAddZeroElim_sound`
   - `applyRule_sound` & `replayTrace_sound`: deterministic trace replay preserves functional
     return value (`rax`), caller-visible memory (`mem`), and all System V AMD64 preserved
     registers (`rbx, rbp, r12..r15, rsp`) across arbitrary loops and branches.
3. **Separate Constant-Time Validation (`validateOptimizedCt`, `validateOptimizedCt_sound`)**:
   - Leakage events include exact fetch byte addresses (`fetch bytePc`), branch outcomes
     (`branch bytePc taken`), and memory addresses (`memRead`/`memWrite bytePc addr`).
   - Because length-changing rewrites alter fetch byte PCs between original and optimized code
     (`length_changing_rewrite_differs_fetch_trace`), CT is validated directly on the final
     optimized program as 2-run observational non-interference (`validateOptimizedCt_sound`).
4. **All Three Gate Theorems**:
   - `gate_length_changing_rewrite_accepted`
   - `gate_secret_branch_rewrite_rejected`
   - `gate_secret_addr_rewrite_rejected`
-/

set_option autoImplicit false

namespace NobleRewriteTrace
open X86_64RegAllocSem (Gpr RegFile updateReg updateReg_eq updateReg_ne
  X86Flags CondCode evalCond flagsOfSub flagsOfTest
  Mem readMem64Le writeMem64Le)

/-! ============================================================================
    SECTION 1: Core Instruction Set, Exact Byte Lengths, and Layout Check
    ============================================================================ -/

/-- Core x86-64 instruction subset for verified rewrite-trace replay and CT validation. -/
inductive CoreInsn where
  | movRR         (dst src : Gpr)
  | movImm        (dst : Gpr) (imm : BitVec 64)
  | addRR         (dst src : Gpr)
  | addImm        (dst : Gpr) (imm : BitVec 64)
  | xorRR         (dst src : Gpr)
  | orRR          (dst src : Gpr)
  | andRR         (dst src : Gpr)
  | shlImm        (dst : Gpr) (shamt : UInt8)
  | shrImm        (dst : Gpr) (shamt : UInt8)
  | shlOneCompact (dst : Gpr)
  | rolImm        (dst : Gpr) (shamt : UInt8)
  | cmpRR         (lhs rhs : Gpr)
  | cmpImm        (lhs : Gpr) (imm : BitVec 64)
  | testSelf      (reg : Gpr)
  | cmov          (cc : CondCode) (dst src : Gpr)
  | jcc           (cc : CondCode) (targetIdx : Nat)
  | jmp           (targetIdx : Nat)
  | load64        (dst addrReg : Gpr)
  | store64       (addrReg valReg : Gpr)
  | pushReg       (reg : Gpr)
  | popReg        (reg : Gpr)
  | ret
  deriving DecidableEq, Repr

/-- Exact x86-64 encoded byte length of each `CoreInsn`.
    Notably:
    - `shlImm dst 1` (`REX.W C1 /4 01`) is **4 bytes**
    - `shlOneCompact dst` (`REX.W D1 /4`) is **3 bytes**
    - `rolImm dst k` is **3 bytes** for `k = 1` (`REX.W D1 /0`) or **4 bytes** (`REX.W C1 /0 ib`)
    - `addImm dst 0` (`REX.W 83 /0 00`) is **4 bytes**. -/
def insnByteLen : CoreInsn → Nat
  | .movRR _ _         => 3
  | .movImm _ _        => 10
  | .addRR _ _         => 3
  | .addImm _ imm      => if imm == 0#64 then 4 else 7
  | .xorRR _ _         => 3
  | .orRR _ _          => 3
  | .andRR _ _         => 3
  | .shlImm _ _        => 4
  | .shrImm _ _        => 4
  | .shlOneCompact _   => 3
  | .rolImm _ k        => if k == 1 then 3 else 4
  | .cmpRR _ _         => 3
  | .cmpImm _ imm      => if imm == 0#64 then 4 else 7
  | .testSelf _        => 3
  | .cmov _ _ _        => 4
  | .jcc _ _           => 6
  | .jmp _             => 5
  | .load64 _ addrReg  => if addrReg.low3 == 4 || addrReg.low3 == 5 then 4 else 3
  | .store64 addrReg _ => if addrReg.low3 == 4 || addrReg.low3 == 5 then 4 else 3
  | .pushReg r         => if r.isExt then 2 else 1
  | .popReg r          => if r.isExt then 2 else 1
  | .ret               => 1

/-- Total encoded byte length of a program. -/
def programByteLen (prog : List CoreInsn) : Nat :=
  prog.foldl (fun acc ins => acc + insnByteLen ins) 0

/-- Exact byte offset (fetch PC) of instruction index `pc` in `prog`. -/
def byteOffset (prog : List CoreInsn) (pc : Nat) : Nat :=
  programByteLen (prog.take pc)

/-- Layout well-formedness check for a final program:
    - non-empty and terminated by `ret`
    - every jump target lies strictly in-bounds (`tgt < prog.length`)
    - all shift/rotate immediates are `< 64`
    - total byte image fits in signed 32-bit `rel32` range (`< 2^31`). -/
def validateLayout (prog : List CoreInsn) : Bool :=
  !prog.isEmpty &&
  (prog.getLast? == some .ret) &&
  decide (programByteLen prog < 2147483648) &&
  prog.all fun ins =>
    match ins with
    | .jcc _ tgt     => decide (tgt < prog.length)
    | .jmp tgt       => decide (tgt < prog.length)
    | .shlImm _ k    => decide (k.toNat < 64)
    | .shrImm _ k    => decide (k.toNat < 64)
    | .rolImm _ k    => decide (k.toNat < 64)
    | _              => true

/-- Resource non-regression check: instruction count and byte length do not grow. -/
def resourceNonRegression (orig opt : List CoreInsn) : Bool :=
  decide (opt.length ≤ orig.length) && decide (programByteLen opt ≤ programByteLen orig)

/-! ============================================================================
    SECTION 2: Concrete Machine Semantics & Logged Side-Channel Observations
    ============================================================================ -/

/-- Architectural machine state with separate caller-visible `mem` and private `stack`. -/
structure RtState where
  pc     : Nat
  regs   : RegFile
  flags  : Option X86Flags
  mem    : Mem
  stack  : Mem
  halted : Bool
  fault  : Bool

/-- Observable side-channel leakage event: exact instruction fetch byte address,
    conditional branch outcome, and memory read/write addresses. -/
inductive RtLeakEvent where
  | fetch    (bytePc : Nat)
  | branch   (bytePc : Nat) (taken : Bool)
  | memRead  (bytePc : Nat) (addr : BitVec 64)
  | memWrite (bytePc : Nat) (addr : BitVec 64)
  deriving DecidableEq, Repr

/-- Single-instruction architectural execution emitting exact leakage events. -/
def stepOneInsn (bpc : Nat) (ins : CoreInsn) (s : RtState) : RtState × List RtLeakEvent :=
  let fetchEv := RtLeakEvent.fetch bpc
  match ins with
  | .movRR dst src =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs dst (s.regs src) }, [fetchEv])
  | .movImm dst imm =>
    ({ s with pc := s.pc + 1, regs := updateReg s.regs dst imm }, [fetchEv])
  | .addRR dst src =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs dst (s.regs dst + s.regs src),
              flags := none }, [fetchEv])
  | .addImm dst imm =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs dst (s.regs dst + imm),
              flags := none }, [fetchEv])
  | .xorRR dst src =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs dst (s.regs dst ^^^ s.regs src),
              flags := none }, [fetchEv])
  | .orRR dst src =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs dst (s.regs dst ||| s.regs src),
              flags := none }, [fetchEv])
  | .andRR dst src =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs dst (s.regs dst &&& s.regs src),
              flags := none }, [fetchEv])
  | .shlImm dst k =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs dst (s.regs dst <<< (k.toNat % 64)),
              flags := none }, [fetchEv])
  | .shrImm dst k =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs dst (s.regs dst >>> (k.toNat % 64)),
              flags := none }, [fetchEv])
  | .shlOneCompact dst =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs dst (s.regs dst <<< 1),
              flags := none }, [fetchEv])
  | .rolImm dst k =>
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs dst (BitVec.rotateLeft (s.regs dst) (k.toNat % 64)),
              flags := none }, [fetchEv])
  | .cmpRR lhs rhs =>
    ({ s with pc := s.pc + 1, flags := some (flagsOfSub (s.regs lhs) (s.regs rhs)) }, [fetchEv])
  | .cmpImm lhs imm =>
    ({ s with pc := s.pc + 1, flags := some (flagsOfSub (s.regs lhs) imm) }, [fetchEv])
  | .testSelf reg =>
    ({ s with pc := s.pc + 1, flags := some (flagsOfTest (s.regs reg)) }, [fetchEv])
  | .cmov cc dst src =>
    match s.flags with
    | none => ({ s with fault := true }, [fetchEv])
    | some fl =>
      let v := if evalCond cc fl then s.regs src else s.regs dst
      ({ s with pc := s.pc + 1, regs := updateReg s.regs dst v }, [fetchEv])
  | .jcc cc tgt =>
    match s.flags with
    | none => ({ s with fault := true }, [fetchEv])
    | some fl =>
      let taken := evalCond cc fl
      ({ s with pc := if taken then tgt else s.pc + 1 }, [fetchEv, .branch bpc taken])
  | .jmp tgt =>
    ({ s with pc := tgt }, [fetchEv])
  | .load64 dst addrReg =>
    let addr := s.regs addrReg
    ({ s with pc := s.pc + 1, regs := updateReg s.regs dst (readMem64Le s.mem addr) },
     [fetchEv, .memRead bpc addr])
  | .store64 addrReg valReg =>
    let addr := s.regs addrReg
    ({ s with pc := s.pc + 1, mem := writeMem64Le s.mem addr (s.regs valReg) },
     [fetchEv, .memWrite bpc addr])
  | .pushReg reg =>
    let newSp := s.regs .rsp - 8#64
    ({ s with pc := s.pc + 1,
              regs := updateReg s.regs .rsp newSp,
              stack := writeMem64Le s.stack newSp (s.regs reg) },
     [fetchEv, .memWrite bpc newSp])
  | .popReg reg =>
    let sp := s.regs .rsp
    let val := readMem64Le s.stack sp
    ({ s with pc := s.pc + 1,
              regs := updateReg (updateReg s.regs .rsp (sp + 8#64)) reg val },
     [fetchEv, .memRead bpc sp])
  | .ret =>
    ({ s with halted := true }, [fetchEv])

/-- Fetch-decode-execute one step of `prog` from state `s`. -/
def stepInsn (prog : List CoreInsn) (s : RtState) : RtState × List RtLeakEvent :=
  if s.halted || s.fault then
    (s, [])
  else
    match prog[s.pc]? with
    | none => ({ s with fault := true }, [])
    | some ins => stepOneInsn (byteOffset prog s.pc) ins s

/-- Fuel-bounded execution returning `(finalState, leakTrace)` upon clean `ret`. -/
def execLogged (prog : List CoreInsn) : Nat → RtState → Option (RtState × List RtLeakEvent)
  | 0, s => if s.halted && !s.fault then some (s, []) else none
  | fuel + 1, s =>
    if s.fault then none
    else if s.halted then some (s, [])
    else
      let (s', evs) := stepInsn prog s
      match execLogged prog fuel s' with
      | none => none
      | some (sf, rest) => some (sf, evs ++ rest)

/-- Functional projection of `execLogged` (shared operational semantics). -/
def execProg (prog : List CoreInsn) (fuel : Nat) (s : RtState) : Option RtState :=
  (execLogged prog fuel s).map Prod.fst

/-- Functional equivalence on halted states: return value (`rax`), caller-visible memory (`mem`),
    and all System V AMD64 preserved registers (`rbx, rbp, r12..r15, rsp`) match identically. -/
def FunctionalEquiv (sf sf' : RtState) : Prop :=
  sf.halted = true ∧ sf'.halted = true ∧
  sf.fault = false ∧ sf'.fault = false ∧
  sf'.regs .rax = sf.regs .rax ∧
  sf'.mem = sf.mem ∧
  (∀ r : Gpr, r.isSysVPreserved = true → sf'.regs r = sf.regs r)

theorem FunctionalEquiv.refl {s : RtState} (hh : s.halted = true) (hf : s.fault = false) :
    FunctionalEquiv s s :=
  ⟨hh, hh, hf, hf, rfl, rfl, fun _ _ => rfl⟩

theorem FunctionalEquiv.trans {s1 s2 s3 : RtState}
    (h12 : FunctionalEquiv s1 s2) (h23 : FunctionalEquiv s2 s3) :
    FunctionalEquiv s1 s3 :=
  ⟨h12.1, h23.2.1, h12.2.2.1, h23.2.2.2.1,
   h23.2.2.2.2.1.trans h12.2.2.2.2.1,
   h23.2.2.2.2.2.1.trans h12.2.2.2.2.2.1,
   fun r hr => (h23.2.2.2.2.2.2 r hr).trans (h12.2.2.2.2.2.2 r hr)⟩

private theorem execLogged_halted_not_fault {prog : List CoreInsn} :
    ∀ {f : Nat} {s sf : RtState} {tr : List RtLeakEvent},
      execLogged prog f s = some (sf, tr) → sf.halted = true ∧ sf.fault = false
  | 0, s, sf, tr, h => by
    simp only [execLogged] at h
    split at h
    · rename_i hc; cases h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      exact hc
    · cases h
  | f + 1, s, sf, tr, h => by
    simp only [execLogged] at h
    split at h
    · cases h
    · split at h
      · rename_i hnf hh; cases h
        exact ⟨hh, Bool.eq_false_iff.mpr hnf⟩
      · cases hr : execLogged prog f (stepInsn prog s).1 with
        | none => simp [hr] at h
        | some p =>
          simp [hr] at h
          rcases h with ⟨rfl, _⟩
          exact execLogged_halted_not_fault hr

private theorem execLogged_not_fault_init {prog : List CoreInsn} :
    ∀ {f : Nat} {s sf : RtState} {tr : List RtLeakEvent},
      execLogged prog f s = some (sf, tr) → s.fault = false
  | 0, s, sf, tr, h => by
    simp only [execLogged] at h
    split at h
    · rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc; exact hc.2
    · cases h
  | f + 1, s, sf, tr, h => by
    simp only [execLogged] at h
    split at h
    · cases h
    · rename_i hnf; exact Bool.eq_false_iff.mpr hnf

private theorem execProg_eq_some_iff {prog : List CoreInsn} {f : Nat} {s sf : RtState} :
    execProg prog f s = some sf ↔ ∃ tr, execLogged prog f s = some (sf, tr) := by
  unfold execProg
  cases h : execLogged prog f s with
  | none => simp
  | some p =>
    rcases p with ⟨st, tr⟩
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro heq; exact ⟨tr, heq, rfl⟩
    · intro ⟨_, heq, _⟩; exact heq

/-! ============================================================================
    SECTION 3: Rewrite Rules, Side Conditions, Liveness Analysis & Replay
    ============================================================================ -/

/-- Explicit checkable side conditions attached to a peephole rewrite rule. -/
structure RewriteSideCond where
  noInternalJumpTarget : Bool := true
  flagsDeadAfter       : Bool := false
  scratchRegDead       : Option Gpr := none
  deriving DecidableEq, Repr

/-- A named peephole rewrite rule mapping a window of `CoreInsn` to a replacement window
    guarded by explicit checkable side conditions. -/
structure RewriteRule where
  name        : String
  pattern     : List CoreInsn
  replacement : List CoreInsn
  sideCond    : RewriteSideCond
  deriving DecidableEq, Repr

/-- A single trace step citing a rule at instruction offset `offset`. -/
structure RewriteStep where
  offset : Nat
  rule   : RewriteRule
  deriving DecidableEq, Repr

/-- Straight-line pure-register window predicate (no control flow, no flag reads, no faults,
    and NO writes to the stack pointer `.rsp` so stack-frame depth is strictly invariant). -/
def isStraightLinePure : CoreInsn → Bool
  | .movRR dst _       => dst != .rsp
  | .movImm dst _      => dst != .rsp
  | .addRR dst _       => dst != .rsp
  | .addImm dst _      => dst != .rsp
  | .xorRR dst _       => dst != .rsp
  | .orRR dst _        => dst != .rsp
  | .andRR dst _       => dst != .rsp
  | .shlImm dst _      => dst != .rsp
  | .shrImm dst _      => dst != .rsp
  | .shlOneCompact dst => dst != .rsp
  | .rolImm dst _      => dst != .rsp
  | _                  => false

/-- Check whether every instruction in a window is straight-line pure. -/
def isStraightLineWindow (ws : List CoreInsn) : Bool :=
  ws.all isStraightLinePure

/-- Execute a straight-line window directly (independent of byte offsets). -/
def execWindow : List CoreInsn → RtState → RtState
  | [], s => s
  | ins :: rest, s => execWindow rest (stepOneInsn 0 ins s).1

/-- Every straight-line pure instruction preserves `.rsp` and private `stack` identically. -/
theorem straightLinePure_preserves_rsp {bpc : Nat} {ins : CoreInsn} {s : RtState}
    (hpure : isStraightLinePure ins = true) :
    (stepOneInsn bpc ins s).1.regs .rsp = s.regs .rsp ∧
    (stepOneInsn bpc ins s).1.stack = s.stack := by
  cases ins <;> simp [isStraightLinePure] at hpure
  all_goals exact ⟨updateReg_ne s.regs _ (Ne.symm hpure), rfl⟩

/-- Every straight-line pure window preserves `.rsp` and private `stack` identically. -/
theorem straightLineWindow_preserves_rsp {ws : List CoreInsn} {s : RtState}
    (hwin : isStraightLineWindow ws = true) :
    (execWindow ws s).regs .rsp = s.regs .rsp ∧
    (execWindow ws s).stack = s.stack := by
  induction ws generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons ins rest ih =>
    simp only [isStraightLineWindow, List.all_cons, Bool.and_eq_true] at hwin
    obtain ⟨hrsp1, hstk1⟩ := straightLinePure_preserves_rsp (bpc := 0) (s := s) hwin.1
    obtain ⟨hrsp2, hstk2⟩ := ih (s := (stepOneInsn 0 ins s).1) hwin.2
    exact ⟨hrsp2.trans hrsp1, hstk2.trans hstk1⟩

/-- Relocate an instruction index `idx` after replacing `[off, off + patLen)` with `replLen` insns. -/
def relocateIndex (off patLen replLen idx : Nat) : Nat :=
  if idx ≤ off then idx else idx - patLen + replLen

/-- Relocate any jump target embedded inside an instruction. -/
def relocateInsn (off patLen replLen : Nat) : CoreInsn → CoreInsn
  | .jcc cc tgt => .jcc cc (relocateIndex off patLen replLen tgt)
  | .jmp tgt    => .jmp (relocateIndex off patLen replLen tgt)
  | ins         => ins

/-- Check that NO jump in `prog` lands strictly inside `[off, off + patLen)`. -/
def checkNoInternalJumpTarget (prog : List CoreInsn) (off patLen : Nat) : Bool :=
  prog.all fun ins =>
    match ins with
    | .jcc _ tgt => decide (tgt ≤ off ∨ off + patLen ≤ tgt)
    | .jmp tgt   => decide (tgt ≤ off ∨ off + patLen ≤ tgt)
    | _          => true

/-- Classification of instructions with respect to RFLAGS liveness. -/
def insnReadsFlags : CoreInsn → Bool
  | .cmov _ _ _ | .jcc _ _ => true
  | _ => false

def insnWritesOrClobbersFlags : CoreInsn → Bool
  | .addRR _ _ | .addImm _ _ | .xorRR _ _ | .orRR _ _ | .andRR _ _
  | .shlImm _ _ | .shrImm _ _ | .shlOneCompact _ | .rolImm _ _
  | .cmpRR _ _ | .cmpImm _ _ | .testSelf _ => true
  | _ => false

/-- Local flag-deadness check at `pc` given invariant array `inv`. -/
def flagDeadStepOk (prog : List CoreInsn) (inv : List Bool) (pc : Nat) : Bool :=
  match prog[pc]? with
  | none => false
  | some ins =>
    if insnReadsFlags ins then false
    else if ins == .ret || insnWritesOrClobbersFlags ins then true
    else
      match ins with
      | .jmp tgt => inv[tgt]?.getD false
      | _        => inv[pc + 1]?.getD false

/-- Verify that `inv` is a sound inductive backward flag-deadness invariant for `prog`. -/
def checkFlagsDeadInv (prog : List CoreInsn) (inv : List Bool) : Bool :=
  (inv.length == prog.length) &&
  (List.range prog.length).all fun pc =>
    !(inv[pc]?.getD false) || flagDeadStepOk prog inv pc

/-- Compute greatest-fixpoint flag-deadness invariant over `prog`. -/
def computeFlagsDeadInvAux (prog : List CoreInsn) : Nat → List Bool → List Bool
  | 0, inv => inv
  | fuel + 1, inv =>
    let next := (List.range prog.length).map fun pc =>
      (inv[pc]?.getD false) && flagDeadStepOk prog inv pc
    if next == inv then inv else computeFlagsDeadInvAux prog fuel next

def computeFlagsDeadInv (prog : List CoreInsn) : List Bool :=
  computeFlagsDeadInvAux prog (prog.length + 1) (List.replicate prog.length true)

/-- Computable `flagsDeadAfter` side-condition checker at program point `afterPc`. -/
def flagsDeadAfter (prog : List CoreInsn) (afterPc : Nat) : Bool :=
  let inv := computeFlagsDeadInv prog
  checkFlagsDeadInv prog inv && (inv[afterPc]?.getD false)

/-- Does `ins` read register `r`? -/
def insnReadsReg (r : Gpr) : CoreInsn → Bool
  | .movRR _ src       => src == r
  | .movImm _ _        => false
  | .addRR dst src     => dst == r || src == r
  | .addImm dst _      => dst == r
  | .xorRR dst src     => dst == r || src == r
  | .orRR dst src      => dst == r || src == r
  | .andRR dst src     => dst == r || src == r
  | .shlImm dst _      => dst == r
  | .shrImm dst _      => dst == r
  | .shlOneCompact dst => dst == r
  | .rolImm dst _      => dst == r
  | .cmpRR lhs rhs     => lhs == r || rhs == r
  | .cmpImm lhs _      => lhs == r
  | .testSelf reg      => reg == r
  | .cmov _ dst src    => dst == r || src == r
  | .jcc _ _           => false
  | .jmp _             => false
  | .load64 _ addrReg  => addrReg == r
  | .store64 a v       => a == r || v == r
  | .pushReg reg       => reg == r || r == .rsp
  | .popReg _          => r == .rsp
  | .ret               => r == .rax || r.isSysVPreserved

/-- Does `ins` unconditionally overwrite register `r` without reading `r`? -/
def insnKillsReg (r : Gpr) : CoreInsn → Bool
  | .movRR dst src    => dst == r && src != r
  | .movImm dst _     => dst == r
  | .load64 dst addrR => dst == r && addrR != r
  | .popReg dst       => dst == r && r != .rsp
  | _                 => false

/-- Local register-deadness check at `pc` for register `r` given invariant `inv`. -/
def regDeadStepOk (prog : List CoreInsn) (r : Gpr) (inv : List Bool) (pc : Nat) : Bool :=
  match prog[pc]? with
  | none => false
  | some ins =>
    if insnReadsReg r ins then false
    else if ins == .ret || insnKillsReg r ins then true
    else
      match ins with
      | .jmp tgt    => inv[tgt]?.getD false
      | .jcc _ tgt  => (inv[tgt]?.getD false) && (inv[pc + 1]?.getD false)
      | _           => inv[pc + 1]?.getD false

/-- Verify that `inv` is a sound inductive backward register-deadness invariant for `prog`. -/
def checkRegDeadInv (prog : List CoreInsn) (r : Gpr) (inv : List Bool) : Bool :=
  (r != .rax) && (!r.isSysVPreserved) &&
  (inv.length == prog.length) &&
  (List.range prog.length).all fun pc =>
    !(inv[pc]?.getD false) || regDeadStepOk prog r inv pc

/-- Compute greatest-fixpoint register-deadness invariant over `prog`. -/
def computeRegDeadInvAux (prog : List CoreInsn) (r : Gpr) : Nat → List Bool → List Bool
  | 0, inv => inv
  | fuel + 1, inv =>
    let next := (List.range prog.length).map fun pc =>
      (inv[pc]?.getD false) && regDeadStepOk prog r inv pc
    if next == inv then inv else computeRegDeadInvAux prog r fuel next

def computeRegDeadInv (prog : List CoreInsn) (r : Gpr) : List Bool :=
  computeRegDeadInvAux prog r (prog.length + 1) (List.replicate prog.length true)

/-- Computable `scratchRegDead` side-condition checker at program point `afterPc`. -/
def scratchRegDead (prog : List CoreInsn) (r : Gpr) (afterPc : Nat) : Bool :=
  let inv := computeRegDeadInv prog r
  checkRegDeadInv prog r inv && (inv[afterPc]?.getD false)

/-- Check ALL side conditions required to apply `rule` at offset `off` in `prog`. -/
def checkRuleSideCond (prog : List CoreInsn) (off : Nat) (rule : RewriteRule) : Bool :=
  let patLen := rule.pattern.length
  let afterPc := off + patLen
  decide (0 < patLen) &&
  decide (afterPc ≤ prog.length) &&
  ((prog.drop off).take patLen == rule.pattern) &&
  isStraightLineWindow rule.pattern &&
  isStraightLineWindow rule.replacement &&
  checkNoInternalJumpTarget prog off patLen &&
  (if rule.sideCond.flagsDeadAfter then flagsDeadAfter prog afterPc else true) &&
  (match rule.sideCond.scratchRegDead with
   | none => true
   | some tmp => scratchRegDead prog tmp afterPc)

/-- Apply one rewrite rule at `off`, splicing `replacement` and relocating all jump targets. -/
def applyRule (prog : List CoreInsn) (off : Nat) (rule : RewriteRule) : Option (List CoreInsn) :=
  if checkRuleSideCond prog off rule then
    let patLen := rule.pattern.length
    let replLen := rule.replacement.length
    let prefix_ := (prog.take off).map (relocateInsn off patLen replLen)
    let suffix_ := (prog.drop (off + patLen)).map (relocateInsn off patLen replLen)
    some (prefix_ ++ rule.replacement ++ suffix_)
  else
    none

/-- Deterministic trace replay: applies every `(offset, rule)` step in order,
    failing closed on any pattern or side-condition violation. -/
def replayTrace : List CoreInsn → List RewriteStep → Option (List CoreInsn)
  | prog, [] => some prog
  | prog, step :: rest =>
    match applyRule prog step.offset step.rule with
    | none => none
    | some prog' => replayTrace prog' rest

/-! ============================================================================
    SECTION 4: Concrete Length-Changing Peephole Rules (`FusedPeephole` Parity)
    ============================================================================ -/

/-- Peephole Rule 1 (`FusedPeephole::Rol64Imm`):
    `(mov tmp, r; shl r, k; shr tmp, 64-k; or r, tmp) -> rol r, k`.
    Length-changing rewrite shrinking 4 instructions (14 bytes) to 1 instruction (3–4 bytes). -/
def ruleShiftOrToRol (r tmp : Gpr) (k : UInt8) : RewriteRule :=
  { name        := "ruleShiftOrToRol"
    pattern     := [ .movRR tmp r,
                     .shlImm r k,
                     .shrImm tmp (UInt8.ofNat (64 - k.toNat)),
                     .orRR r tmp ]
    replacement := [ .rolImm r k ]
    sideCond    := { noInternalJumpTarget := true
                     flagsDeadAfter       := false
                     scratchRegDead       := some tmp } }

/-- Peephole Rule 2 (compact shift-by-1 encoding):
    `shl r, 1` (4-byte `REX.W C1 /4 01`) -> `shlOneCompact r` (3-byte `REX.W D1 /4`).
    Length-changing byte rewrite shrinking 4 bytes to 3 bytes. -/
def ruleShiftByOneCompact (r : Gpr) : RewriteRule :=
  { name        := "ruleShiftByOneCompact"
    pattern     := [ .shlImm r 1 ]
    replacement := [ .shlOneCompact r ]
    sideCond    := { noInternalJumpTarget := true
                     flagsDeadAfter       := false
                     scratchRegDead       := none } }

/-- Peephole Rule 3 (dead-flag identity elimination):
    `add r, 0` (when `flagsDeadAfter`) -> `[]`.
    Length-changing rewrite shrinking 1 instruction (4 bytes) to 0 instructions (0 bytes). -/
def ruleAddZeroElim (r : Gpr) : RewriteRule :=
  { name        := "ruleAddZeroElim"
    pattern     := [ .addImm r 0#64 ]
    replacement := []
    sideCond    := { noInternalJumpTarget := true
                     flagsDeadAfter       := true
                     scratchRegDead       := none } }

/-! ============================================================================
    SECTION 5: One-Time Functional Refinement Proofs & `replayTrace_sound`
    ============================================================================ -/

/-- Local semantic refinement contract for any straight-line peephole `RewriteRule`. -/
def RuleLocalSound (rule : RewriteRule) : Prop :=
  isStraightLineWindow rule.pattern = true ∧
  isStraightLineWindow rule.replacement = true ∧
  ∀ s1 s2 : RtState,
    s1.halted = false → s2.halted = false →
    s1.fault = false → s2.fault = false →
    s1.mem = s2.mem → s1.stack = s2.stack →
    (∀ g : Gpr, rule.sideCond.scratchRegDead ≠ some g → s1.regs g = s2.regs g) →
    let s1' := execWindow rule.pattern s1
    let s2' := execWindow rule.replacement s2
    s1'.halted = false ∧ s2'.halted = false ∧
    s1'.fault = false ∧ s2'.fault = false ∧
    s1'.mem = s2'.mem ∧ s1'.stack = s2'.stack ∧
    (∀ g : Gpr, rule.sideCond.scratchRegDead ≠ some g → s1'.regs g = s2'.regs g) ∧
    (rule.sideCond.flagsDeadAfter = false → s1'.flags = s2'.flags)

/-- Pure bitvector proof (`0 bv_decide`, `0 sorryAx`):
    for `0 < k < 64`, `(v <<< k) ||| (v >>> (64 - k)) = v.rotateLeft k`. -/
private theorem shiftOr_eq_rotateLeft (v : BitVec 64) (k : Nat) (hk0 : 0 < k) (hk64 : k < 64) :
    (v <<< k) ||| (v >>> (64 - k)) = BitVec.rotateLeft v k := by
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight,
    BitVec.getElem_rotateLeft]
  have hmod : k % 64 = k := Nat.mod_eq_of_lt hk64
  by_cases hlt : i < k
  · have h2 : 64 - k + i < 64 := by omega
    simp [hlt, hmod, h2]
  · have hfalse : v.getLsbD (64 - k + i) = false := BitVec.getLsbD_of_ge v (64 - k + i) (by omega)
    simp [hlt, hmod, hfalse]

/-- One-time soundness proof for `ruleShiftOrToRol`. -/
theorem ruleShiftOrToRol_sound (r tmp : Gpr) (k : UInt8)
    (hne : r ≠ tmp) (hk0 : 0 < k.toNat) (hk64 : k.toNat < 64)
    (hrRsp : r ≠ .rsp := by decide) (htmpRsp : tmp ≠ .rsp := by decide) :
    RuleLocalSound (ruleShiftOrToRol r tmp k) := by
  have hpatWin : isStraightLineWindow (ruleShiftOrToRol r tmp k).pattern = true := by
    simp [ruleShiftOrToRol, isStraightLineWindow, isStraightLinePure, hrRsp, htmpRsp]
  have hreplWin : isStraightLineWindow (ruleShiftOrToRol r tmp k).replacement = true := by
    simp [ruleShiftOrToRol, isStraightLineWindow, isStraightLinePure, hrRsp]
  refine ⟨hpatWin, hreplWin, ?_⟩
  intro s1 s2 hh1 hh2 hf1 hf2 hmem hstk hregs
  have hr : s1.regs r = s2.regs r := hregs r (fun h => hne (Option.some.inj h).symm)
  have hkMod : k.toNat % 64 = k.toNat := Nat.mod_eq_of_lt hk64
  have hkSubNat : (UInt8.ofNat (64 - k.toNat)).toNat % 64 = 64 - k.toNat := by
    have h1 : (UInt8.ofNat (64 - k.toNat)).toNat = 64 - k.toNat := by
      rw [UInt8.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]
    exact Nat.mod_eq_of_lt (by omega)
  refine ⟨hh1, hh2, hf1, hf2, hmem, hstk, ?_, fun _ => rfl⟩
  intro g hg
  have hgne : g ≠ tmp := fun h => hg (congrArg some h.symm)
  simp only [ruleShiftOrToRol, execWindow, stepOneInsn]
  by_cases hgr : g = r
  · subst hgr
    simp only [updateReg_eq, updateReg_ne _ _ hne, updateReg_ne _ _ hne.symm, hr, hkMod, hkSubNat]
    exact shiftOr_eq_rotateLeft (s2.regs g) k.toNat hk0 hk64
  · simp only [updateReg_ne _ _ hgr, updateReg_ne _ _ hgne]
    exact hregs g hg

/-- One-time soundness proof for `ruleShiftByOneCompact`. -/
theorem ruleShiftByOneCompact_sound (r : Gpr) (hrRsp : r ≠ .rsp := by decide) :
    RuleLocalSound (ruleShiftByOneCompact r) := by
  have hpatWin : isStraightLineWindow (ruleShiftByOneCompact r).pattern = true := by
    simp [ruleShiftByOneCompact, isStraightLineWindow, isStraightLinePure, hrRsp]
  have hreplWin : isStraightLineWindow (ruleShiftByOneCompact r).replacement = true := by
    simp [ruleShiftByOneCompact, isStraightLineWindow, isStraightLinePure, hrRsp]
  refine ⟨hpatWin, hreplWin, ?_⟩
  intro s1 s2 hh1 hh2 hf1 hf2 hmem hstk hregs
  have hr : s1.regs r = s2.regs r := hregs r (by simp [ruleShiftByOneCompact])
  refine ⟨hh1, hh2, hf1, hf2, hmem, hstk, ?_, fun _ => rfl⟩
  intro g hg
  simp only [ruleShiftByOneCompact, execWindow, stepOneInsn]
  by_cases hgr : g = r
  · subst hgr
    simp only [updateReg_eq, hr]
    rfl
  · simp only [updateReg_ne _ _ hgr]
    exact hregs g hg

/-- One-time soundness proof for `ruleAddZeroElim`. -/
theorem ruleAddZeroElim_sound (r : Gpr) (hrRsp : r ≠ .rsp := by decide) :
    RuleLocalSound (ruleAddZeroElim r) := by
  have hpatWin : isStraightLineWindow (ruleAddZeroElim r).pattern = true := by
    simp [ruleAddZeroElim, isStraightLineWindow, isStraightLinePure, hrRsp]
  refine ⟨hpatWin, rfl, ?_⟩
  intro s1 s2 hh1 hh2 hf1 hf2 hmem hstk hregs
  have hr : s1.regs r = s2.regs r := hregs r (by simp [ruleAddZeroElim])
  refine ⟨hh1, hh2, hf1, hf2, hmem, hstk, ?_, ?_⟩
  · intro g hg
    simp only [ruleAddZeroElim, execWindow, stepOneInsn]
    by_cases hgr : g = r
    · subst hgr
      simp only [updateReg_eq, hr, BitVec.add_zero]
    · simp only [updateReg_ne _ _ hgr]
      exact hregs g hg
  · intro h; simp [ruleAddZeroElim] at h

/-! ### Generic single-step and multi-step replay soundness (`applyRule_sound`, `replayTrace_sound`) -/

private theorem straightLine_step_props {bpc : Nat} {ins : CoreInsn} {s : RtState}
    (hpure : isStraightLinePure ins = true)
    (hh : s.halted = false) (hf : s.fault = false) :
    (stepOneInsn bpc ins s).1.pc = s.pc + 1 ∧
    (stepOneInsn bpc ins s).1.halted = false ∧
    (stepOneInsn bpc ins s).1.fault = false ∧
    (stepOneInsn bpc ins s).1 = (stepOneInsn 0 ins s).1 := by
  cases ins <;> simp [isStraightLinePure] at hpure
  all_goals simp [stepOneInsn, hh, hf]

private theorem execWindow_pc {ws : List CoreInsn} {s : RtState}
    (hwin : isStraightLineWindow ws = true) (hh : s.halted = false) (hf : s.fault = false) :
    (execWindow ws s).pc = s.pc + ws.length ∧
    (execWindow ws s).halted = false ∧
    (execWindow ws s).fault = false := by
  induction ws generalizing s with
  | nil => simp [execWindow, hh, hf]
  | cons ins rest ih =>
    simp only [isStraightLineWindow, List.all_cons, Bool.and_eq_true] at hwin
    obtain ⟨hpc, hh1, hf1, _⟩ := straightLine_step_props (bpc := 0) hwin.1 hh hf
    obtain ⟨hpc2, hh2, hf2⟩ := ih hwin.2 hh1 hf1
    simp only [execWindow, List.length_cons]
    refine ⟨?_, hh2, hf2⟩
    omega

private theorem execWindow_from_prog {prog : List CoreInsn} :
    ∀ (ws : List CoreInsn) (off f : Nat) (s sf : RtState),
      isStraightLineWindow ws = true →
      (∀ k, k < ws.length → prog[off + k]? = ws[k]?) →
      s.pc = off → s.halted = false → s.fault = false →
      execProg prog f s = some sf →
      ws.length ≤ f ∧ execProg prog (f - ws.length) (execWindow ws s) = some sf
  | [], off, f, s, sf, _, _, _, _, _, hexec => ⟨Nat.zero_le _, by simpa [execWindow] using hexec⟩
  | ins :: rest, off, f, s, sf, hwin, hmatch, hpc, hh, hf, hexec => by
    simp only [isStraightLineWindow, List.all_cons, Bool.and_eq_true] at hwin
    cases f with
    | zero =>
      rw [execProg_eq_some_iff] at hexec
      rcases hexec with ⟨tr, hlog⟩
      simp [execLogged, hh] at hlog
    | succ f1 =>
      rw [execProg_eq_some_iff] at hexec
      rcases hexec with ⟨tr, hlog⟩
      simp only [execLogged, hf, hh, Bool.false_eq_true, ↓reduceIte] at hlog
      have h0 : prog[off]? = some ins := by
        have hm := hmatch 0 (Nat.succ_pos _)
        simpa using hm
      have hstep : (stepInsn prog s).1 = (stepOneInsn 0 ins s).1 := by
        simp only [stepInsn, hh, hf, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hpc, h0]
        exact (straightLine_step_props hwin.1 hh hf).2.2.2
      cases hr : execLogged prog f1 (stepInsn prog s).1 with
      | none => simp [hr] at hlog
      | some p =>
        rcases p with ⟨sf1, tr1⟩
        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hlog
        rcases hlog with ⟨rfl, _⟩
        rw [hstep] at hr
        obtain ⟨hpc1, hh1, hf1, _⟩ := straightLine_step_props (bpc := 0) hwin.1 hh hf
        have hmatchRest : ∀ k, k < rest.length → prog[(off + 1) + k]? = rest[k]? := by
          intro k hk
          have hm := hmatch (k + 1) (Nat.succ_lt_succ hk)
          have hidx : off + (k + 1) = (off + 1) + k := by omega
          rw [hidx] at hm
          simpa using hm
        have hrec := execWindow_from_prog rest (off + 1) f1 (stepOneInsn 0 ins s).1 sf1
          hwin.2 hmatchRest (by omega) hh1 hf1 (execProg_eq_some_iff.mpr ⟨tr1, hr⟩)
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        have hsub : f1 + 1 - (rest.length + 1) = f1 - rest.length := by omega
        simpa [execWindow, List.length_cons, hsub] using hrec.2

private theorem execWindow_to_prog {prog : List CoreInsn} :
    ∀ (ws : List CoreInsn) (off f' : Nat) (s sf' : RtState),
      isStraightLineWindow ws = true →
      (∀ k, k < ws.length → prog[off + k]? = ws[k]?) →
      s.pc = off → s.halted = false → s.fault = false →
      execProg prog f' (execWindow ws s) = some sf' →
      execProg prog (ws.length + f') s = some sf'
  | [], _, f', s, sf', _, _, _, _, _, hexec => by simpa [execWindow] using hexec
  | ins :: rest, off, f', s, sf', hwin, hmatch, hpc, hh, hf, hexec => by
    simp only [isStraightLineWindow, List.all_cons, Bool.and_eq_true] at hwin
    obtain ⟨hpc1, hh1, hf1, heq⟩ := straightLine_step_props (bpc := 0) hwin.1 hh hf
    have hmatchRest : ∀ k, k < rest.length → prog[(off + 1) + k]? = rest[k]? := by
      intro k hk
      have hm := hmatch (k + 1) (Nat.succ_lt_succ hk)
      have hidx : off + (k + 1) = (off + 1) + k := by omega
      rw [hidx] at hm
      simpa using hm
    have hrec := execWindow_to_prog rest (off + 1) f' (stepOneInsn 0 ins s).1 sf'
      hwin.2 hmatchRest (by omega) hh1 hf1 (by simpa [execWindow] using hexec)
    rw [execProg_eq_some_iff] at hrec ⊢
    rcases hrec with ⟨tr, hlog⟩
    have h0 : prog[off]? = some ins := by
      have hm := hmatch 0 (Nat.succ_pos _)
      simpa using hm
    have hlen : (ins :: rest).length + f' = (rest.length + f') + 1 := by
      simp only [List.length_cons]; omega
    rw [hlen]
    refine ⟨(stepInsn prog s).2 ++ tr, ?_⟩
    simp only [execLogged, hf, hh, Bool.false_eq_true, ↓reduceIte]
    have hstep : (stepInsn prog s).1 = (stepOneInsn 0 ins s).1 := by
      simp only [stepInsn, hh, hf, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hpc, h0]
      exact (straightLine_step_props hwin.1 hh hf).2.2.2
    rw [hstep, hlog]

private theorem splice_getElem_lt {prog repl : List CoreInsn} {off patLen : Nat}
    (hoff : off + patLen ≤ prog.length) {pc : Nat} (hlt : pc < off) :
    ((prog.take off).map (relocateInsn off patLen repl.length) ++ repl ++
      (prog.drop (off + patLen)).map (relocateInsn off patLen repl.length))[pc]? =
      (prog[pc]?).map (relocateInsn off patLen repl.length) := by
  have h1 : pc < (prog.take off).length := by rw [List.length_take]; omega
  have h2 : pc < ((prog.take off).map (relocateInsn off patLen repl.length)).length := by
    rw [List.length_map]; exact h1
  rw [List.append_assoc, List.getElem?_append_left h2, List.getElem?_map, List.getElem?_take_of_lt hlt]

private theorem splice_getElem_mid {prog repl : List CoreInsn} {off patLen : Nat}
    (hoff : off + patLen ≤ prog.length) {k : Nat} (hk : k < repl.length) :
    ((prog.take off).map (relocateInsn off patLen repl.length) ++ repl ++
      (prog.drop (off + patLen)).map (relocateInsn off patLen repl.length))[off + k]? = repl[k]? := by
  have hpref : ((prog.take off).map (relocateInsn off patLen repl.length)).length = off := by
    rw [List.length_map, List.length_take]; omega
  rw [List.append_assoc, List.getElem?_append_right (by omega), hpref]
  have hsub : off + k - off = k := by omega
  rw [hsub, List.getElem?_append_left hk]

private theorem splice_getElem_ge {prog repl : List CoreInsn} {off patLen : Nat}
    (hoff : off + patLen ≤ prog.length) {pc : Nat} (hge : off + patLen ≤ pc) :
    ((prog.take off).map (relocateInsn off patLen repl.length) ++ repl ++
      (prog.drop (off + patLen)).map (relocateInsn off patLen repl.length))[pc - patLen + repl.length]? =
      (prog[pc]?).map (relocateInsn off patLen repl.length) := by
  have hpref : ((prog.take off).map (relocateInsn off patLen repl.length)).length = off := by
    rw [List.length_map, List.length_take]; omega
  have hmid : ((prog.take off).map (relocateInsn off patLen repl.length) ++ repl).length = off + repl.length := by
    rw [List.length_append, hpref]
  rw [List.getElem?_append_right (by omega), hmid, List.getElem?_map, List.getElem?_drop]
  have hidx : off + patLen + (pc - patLen + repl.length - (off + repl.length)) = pc := by omega
  rw [hidx]

private theorem checkFlagsDeadInv_at {prog : List CoreInsn} {inv : List Bool} {pc : Nat}
    (hinv : checkFlagsDeadInv prog inv = true) (hdead : inv[pc]? = some true) :
    flagDeadStepOk prog inv pc = true := by
  simp only [checkFlagsDeadInv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hinv
  have hlt : pc < inv.length := by
    cases Nat.lt_or_ge pc inv.length with
    | inl h => exact h
    | inr h => rw [List.getElem?_eq_none h] at hdead; cases hdead
  have hmem : pc ∈ List.range prog.length := List.mem_range.mpr (by omega)
  have hstep := hinv.2 pc hmem
  simp only [hdead, Option.getD_some, Bool.not_true, Bool.false_or] at hstep
  exact hstep

private theorem checkRegDeadInv_at {prog : List CoreInsn} {r : Gpr} {inv : List Bool} {pc : Nat}
    (hinv : checkRegDeadInv prog r inv = true) (hdead : inv[pc]? = some true) :
    regDeadStepOk prog r inv pc = true := by
  simp only [checkRegDeadInv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hinv
  have hlt : pc < inv.length := by
    cases Nat.lt_or_ge pc inv.length with
    | inl h => exact h
    | inr h => rw [List.getElem?_eq_none h] at hdead; cases hdead
  have hmem : pc ∈ List.range prog.length := List.mem_range.mpr (by omega)
  have hstep := hinv.2 pc hmem
  simp only [hdead, Option.getD_some, Bool.not_true, Bool.false_or] at hstep
  exact hstep

private theorem checkNoInternalJumpTarget_at {prog : List CoreInsn} {off patLen pc : Nat} {ins : CoreInsn}
    (hno : checkNoInternalJumpTarget prog off patLen = true)
    (hget : prog[pc]? = some ins) :
    (∀ cc tgt, ins = .jcc cc tgt → tgt ≤ off ∨ off + patLen ≤ tgt) ∧
    (∀ tgt, ins = .jmp tgt → tgt ≤ off ∨ off + patLen ≤ tgt) := by
  simp only [checkNoInternalJumpTarget, List.all_eq_true] at hno
  have hmem : ins ∈ prog := List.mem_of_getElem? hget
  have h := hno ins hmem
  constructor
  · intro cc tgt heq; subst heq; exact decide_eq_true_eq.mp h
  · intro tgt heq; subst heq; exact decide_eq_true_eq.mp h

/-- Simulation relation between original program `prog` and rewritten program `prog'`
    after applying `rule` at offset `off`. Preserved even across loops that re-enter `off`! -/
private def ReplayRel (off patLen replLen : Nat) (rule : RewriteRule)
    (invFlags : List Bool) (invReg : List Bool) (s1 s2 : RtState) : Prop :=
  (s1.pc ≤ off ∨ off + patLen ≤ s1.pc) ∧
  s2.pc = relocateIndex off patLen replLen s1.pc ∧
  s1.halted = s2.halted ∧
  s1.fault = s2.fault ∧
  s1.mem = s2.mem ∧
  s1.stack = s2.stack ∧
  (∀ g : Gpr, rule.sideCond.scratchRegDead ≠ some g → s1.regs g = s2.regs g) ∧
  (∀ tmp : Gpr, rule.sideCond.scratchRegDead = some tmp →
    invReg[s1.pc]? ≠ some true → s1.regs tmp = s2.regs tmp) ∧
  ((rule.sideCond.flagsDeadAfter = false ∨ invFlags[s1.pc]? ≠ some true) → s1.flags = s2.flags)

private theorem outside_step_rel {prog prog' : List CoreInsn} {off : Nat} {rule : RewriteRule}
    {invFlags invReg : List Bool} {s1 s2 : RtState} {ins : CoreInsn}
    (hoff : off + rule.pattern.length ≤ prog.length)
    (hno : checkNoInternalJumpTarget prog off rule.pattern.length = true)
    (hinvF : rule.sideCond.flagsDeadAfter = true → checkFlagsDeadInv prog invFlags = true)
    (hinvR : ∀ tmp, rule.sideCond.scratchRegDead = some tmp → checkRegDeadInv prog tmp invReg = true)
    (hprog' : prog' = (prog.take off).map (relocateInsn off rule.pattern.length rule.replacement.length) ++
        rule.replacement ++
        (prog.drop (off + rule.pattern.length)).map (relocateInsn off rule.pattern.length rule.replacement.length))
    (hneOff : s1.pc ≠ off)
    (hh : s1.halted = false) (hf : s1.fault = false)
    (hget : prog[s1.pc]? = some ins)
    (hrel : ReplayRel off rule.pattern.length rule.replacement.length rule invFlags invReg s1 s2) :
    ReplayRel off rule.pattern.length rule.replacement.length rule invFlags invReg
      (stepInsn prog s1).1 (stepInsn prog' s2).1 := by
  obtain ⟨hbound, hpc2, hhal, hflt, hmem, hstk, hregsOther, hregTmp, hfl⟩ := hrel
  have hh2 : s2.halted = false := by rw [← hhal, hh]
  have hf2 : s2.fault = false := by rw [← hflt, hf]
  have hget2 : prog'[s2.pc]? = some (relocateInsn off rule.pattern.length rule.replacement.length ins) := by
    rw [hpc2, hprog']
    rcases hbound with hle | hge
    · have hlt : s1.pc < off := by omega
      simp only [relocateIndex, hle, ↓reduceIte]
      rw [splice_getElem_lt hoff hlt, hget]; rfl
    · have hnotle : ¬ (s1.pc ≤ off) := by
        intro h
        have hpos : s1.pc ≠ off := hneOff
        omega
      simp only [relocateIndex, hnotle, ↓reduceIte]
      rw [splice_getElem_ge hoff hge, hget]; rfl
  have hst1 : (stepInsn prog s1).1 = (stepOneInsn (byteOffset prog s1.pc) ins s1).1 := by
    simp [stepInsn, hh, hf, hget]
  have hst2 : (stepInsn prog' s2).1 =
      (stepOneInsn (byteOffset prog' s2.pc)
        (relocateInsn off rule.pattern.length rule.replacement.length ins) s2).1 := by
    simp [stepInsn, hh2, hf2, hget2]
  rw [hst1, hst2]
  -- Helper: s1 and s2 agree on any register read by `ins`
  have hreadEq : ∀ g : Gpr, insnReadsReg g ins = true → s1.regs g = s2.regs g := by
    intro g hread
    cases hsc : rule.sideCond.scratchRegDead with
    | none => exact hregsOther g (by simp [hsc])
    | some tmp =>
      by_cases hgt : g = tmp
      · subst hgt
        apply hregTmp g hsc
        intro hdead
        have hok := checkRegDeadInv_at (hinvR g hsc) hdead
        simp [regDeadStepOk, hget, hread] at hok
      · exact hregsOther g (by simp [hsc, Ne.symm hgt])
  -- Helper: s1 and s2 agree on `flags` whenever `ins` reads flags
  have hflagsReadEq : insnReadsFlags ins = true → s1.flags = s2.flags := by
    intro hread
    apply hfl
    cases hfd : rule.sideCond.flagsDeadAfter with
    | false => exact Or.inl rfl
    | true =>
      right
      intro hdead
      have hok := checkFlagsDeadInv_at (hinvF hfd) hdead
      simp [flagDeadStepOk, hget, hread] at hok
  -- Helper: next PC for fallthrough `s1.pc + 1`
  have hfallBound : s1.pc + 1 ≤ off ∨ off + rule.pattern.length ≤ s1.pc + 1 := by
    rcases hbound with hle | hge <;> omega
  have hfallMap : s2.pc + 1 = relocateIndex off rule.pattern.length rule.replacement.length (s1.pc + 1) := by
    rw [hpc2]
    rcases hbound with hle | hge
    · have h1 : s1.pc + 1 ≤ off := by omega
      simp [relocateIndex, hle, h1]
    · have h1 : ¬ (s1.pc ≤ off) := by omega
      have h2 : ¬ (s1.pc + 1 ≤ off) := by omega
      simp only [relocateIndex, h1, h2, ↓reduceIte]; omega
  -- Helper: flag preservation for non-clobbering, non-reading, non-ret, non-jmp fallthrough instructions
  have hflagsPres : insnReadsFlags ins = false → insnWritesOrClobbersFlags ins = false →
      ins ≠ .ret → (∀ tgt, ins ≠ .jmp tgt) →
      (rule.sideCond.flagsDeadAfter = false ∨ invFlags[s1.pc + 1]? ≠ some true) →
      s1.flags = s2.flags := by
    intro hnr hnw hret hnj hcond
    apply hfl
    rcases hcond with hfalse | hnd
    · exact Or.inl hfalse
    · cases hfd : rule.sideCond.flagsDeadAfter with
      | false => exact Or.inl rfl
      | true =>
        right
        intro hdead
        have hok := checkFlagsDeadInv_at (hinvF hfd) hdead
        have hneRet : (ins == .ret) = false := beq_false_of_ne hret
        simp only [flagDeadStepOk, hget, hnr, hnw, hneRet, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hok
        cases ins with
        | jmp tgt => exact absurd rfl (hnj tgt)
        | _ =>
          cases hs : invFlags[s1.pc + 1]? with
          | none => simp [hs] at hok
          | some b =>
            cases b
            · simp [hs] at hok
            · exact hnd hs
  -- Helper: register preservation when `ins` neither kills `tmp` nor is `ret` nor `jmp` nor `jcc`
  have hregPresFall : ∀ tmp, rule.sideCond.scratchRegDead = some tmp →
      insnKillsReg tmp ins = false → ins ≠ .ret →
      (∀ tgt, ins ≠ .jmp tgt) → (∀ cc tgt, ins ≠ .jcc cc tgt) →
      invReg[s1.pc + 1]? ≠ some true → s1.regs tmp = s2.regs tmp := by
    intro tmp hsc hnk hret hnj hnjc hnd
    apply hregTmp tmp hsc
    intro hdead
    have hok := checkRegDeadInv_at (hinvR tmp hsc) hdead
    by_cases hread : insnReadsReg tmp ins = true
    · simp [regDeadStepOk, hget, hread] at hok
    · have hnr : insnReadsReg tmp ins = false := Bool.eq_false_iff.mpr hread
      have hneRet : (ins == .ret) = false := beq_false_of_ne hret
      simp only [regDeadStepOk, hget, hnr, hnk, hneRet, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hok
      cases ins with
      | jmp tgt => exact absurd rfl (hnj tgt)
      | jcc cc tgt => exact absurd rfl (hnjc cc tgt)
      | _ =>
        cases hs : invReg[s1.pc + 1]? with
        | none => simp [hs] at hok
        | some b =>
          cases b
          · simp [hs] at hok
          · exact hnd hs
  cases ins with
  | movRR dst src =>
    have hsrc : s1.regs src = s2.regs src := hreadEq src (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, ?_, ?_, ?_⟩
    · intro g hg
      by_cases hgd : g = dst
      · subst hgd; simp [stepOneInsn, relocateInsn, hsrc]
      · simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd]; exact hregsOther g hg
    · intro tmp hsc hnd
      by_cases htd : tmp = dst
      · subst htd; simp [stepOneInsn, relocateInsn, hsrc]
      · simp only [stepOneInsn, relocateInsn, updateReg_ne _ _ htd]
        exact hregPresFall tmp hsc (by simp [insnKillsReg, Ne.symm htd])
          (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
    · exact hflagsPres rfl rfl (by intro h; cases h) (by intro _ h; cases h)
  | movImm dst imm =>
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, ?_, ?_, ?_⟩
    · intro g hg
      by_cases hgd : g = dst
      · subst hgd; simp [stepOneInsn, relocateInsn]
      · simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd]; exact hregsOther g hg
    · intro tmp hsc hnd
      by_cases htd : tmp = dst
      · subst htd; simp [stepOneInsn, relocateInsn]
      · simp only [stepOneInsn, relocateInsn, updateReg_ne _ _ htd]
        exact hregPresFall tmp hsc (by simp [insnKillsReg, Ne.symm htd])
          (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
    · exact hflagsPres rfl rfl (by intro h; cases h) (by intro _ h; cases h)
  | addRR dst src =>
    have hd : s1.regs dst = s2.regs dst := hreadEq dst (by simp [insnReadsReg])
    have hs : s1.regs src = s2.regs src := hreadEq src (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, ?_, ?_, fun _ => rfl⟩
    · intro g hg
      by_cases hgd : g = dst
      · subst hgd; simp [stepOneInsn, relocateInsn, hd, hs]
      · simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd]; exact hregsOther g hg
    · intro tmp hsc hnd
      by_cases htd : tmp = dst
      · subst htd; simp [stepOneInsn, relocateInsn, hd, hs]
      · simp only [stepOneInsn, relocateInsn, updateReg_ne _ _ htd]
        exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
  | addImm dst imm =>
    have hd : s1.regs dst = s2.regs dst := hreadEq dst (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, ?_, ?_, fun _ => rfl⟩
    · intro g hg
      by_cases hgd : g = dst
      · subst hgd; simp [stepOneInsn, relocateInsn, hd]
      · simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd]; exact hregsOther g hg
    · intro tmp hsc hnd
      by_cases htd : tmp = dst
      · subst htd; simp [stepOneInsn, relocateInsn, hd]
      · simp only [stepOneInsn, relocateInsn, updateReg_ne _ _ htd]
        exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
  | xorRR dst src =>
    have hd : s1.regs dst = s2.regs dst := hreadEq dst (by simp [insnReadsReg])
    have hs : s1.regs src = s2.regs src := hreadEq src (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, ?_, ?_, fun _ => rfl⟩
    · intro g hg
      by_cases hgd : g = dst
      · subst hgd; simp [stepOneInsn, relocateInsn, hd, hs]
      · simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd]; exact hregsOther g hg
    · intro tmp hsc hnd
      by_cases htd : tmp = dst
      · subst htd; simp [stepOneInsn, relocateInsn, hd, hs]
      · simp only [stepOneInsn, relocateInsn, updateReg_ne _ _ htd]
        exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
  | orRR dst src =>
    have hd : s1.regs dst = s2.regs dst := hreadEq dst (by simp [insnReadsReg])
    have hs : s1.regs src = s2.regs src := hreadEq src (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, ?_, ?_, fun _ => rfl⟩
    · intro g hg
      by_cases hgd : g = dst
      · subst hgd; simp [stepOneInsn, relocateInsn, hd, hs]
      · simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd]; exact hregsOther g hg
    · intro tmp hsc hnd
      by_cases htd : tmp = dst
      · subst htd; simp [stepOneInsn, relocateInsn, hd, hs]
      · simp only [stepOneInsn, relocateInsn, updateReg_ne _ _ htd]
        exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
  | andRR dst src =>
    have hd : s1.regs dst = s2.regs dst := hreadEq dst (by simp [insnReadsReg])
    have hs : s1.regs src = s2.regs src := hreadEq src (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, ?_, ?_, fun _ => rfl⟩
    · intro g hg
      by_cases hgd : g = dst
      · subst hgd; simp [stepOneInsn, relocateInsn, hd, hs]
      · simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd]; exact hregsOther g hg
    · intro tmp hsc hnd
      by_cases htd : tmp = dst
      · subst htd; simp [stepOneInsn, relocateInsn, hd, hs]
      · simp only [stepOneInsn, relocateInsn, updateReg_ne _ _ htd]
        exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
  | shlImm dst k =>
    have hd : s1.regs dst = s2.regs dst := hreadEq dst (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, ?_, ?_, fun _ => rfl⟩
    · intro g hg
      by_cases hgd : g = dst
      · subst hgd; simp [stepOneInsn, relocateInsn, hd]
      · simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd]; exact hregsOther g hg
    · intro tmp hsc hnd
      by_cases htd : tmp = dst
      · subst htd; simp [stepOneInsn, relocateInsn, hd]
      · simp only [stepOneInsn, relocateInsn, updateReg_ne _ _ htd]
        exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
  | shrImm dst k =>
    have hd : s1.regs dst = s2.regs dst := hreadEq dst (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, ?_, ?_, fun _ => rfl⟩
    · intro g hg
      by_cases hgd : g = dst
      · subst hgd; simp [stepOneInsn, relocateInsn, hd]
      · simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd]; exact hregsOther g hg
    · intro tmp hsc hnd
      by_cases htd : tmp = dst
      · subst htd; simp [stepOneInsn, relocateInsn, hd]
      · simp only [stepOneInsn, relocateInsn, updateReg_ne _ _ htd]
        exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
  | shlOneCompact dst =>
    have hd : s1.regs dst = s2.regs dst := hreadEq dst (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, ?_, ?_, fun _ => rfl⟩
    · intro g hg
      by_cases hgd : g = dst
      · subst hgd; simp [stepOneInsn, relocateInsn, hd]
      · simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd]; exact hregsOther g hg
    · intro tmp hsc hnd
      by_cases htd : tmp = dst
      · subst htd; simp [stepOneInsn, relocateInsn, hd]
      · simp only [stepOneInsn, relocateInsn, updateReg_ne _ _ htd]
        exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
  | rolImm dst k =>
    have hd : s1.regs dst = s2.regs dst := hreadEq dst (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, ?_, ?_, fun _ => rfl⟩
    · intro g hg
      by_cases hgd : g = dst
      · subst hgd; simp [stepOneInsn, relocateInsn, hd]
      · simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd]; exact hregsOther g hg
    · intro tmp hsc hnd
      by_cases htd : tmp = dst
      · subst htd; simp [stepOneInsn, relocateInsn, hd]
      · simp only [stepOneInsn, relocateInsn, updateReg_ne _ _ htd]
        exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
  | cmpRR lhs rhs =>
    have hl : s1.regs lhs = s2.regs lhs := hreadEq lhs (by simp [insnReadsReg])
    have hr : s1.regs rhs = s2.regs rhs := hreadEq rhs (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, hregsOther, ?_, fun _ => by simp [stepOneInsn, relocateInsn, hl, hr]⟩
    intro tmp hsc hnd
    exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
  | cmpImm lhs imm =>
    have hl : s1.regs lhs = s2.regs lhs := hreadEq lhs (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, hregsOther, ?_, fun _ => by simp [stepOneInsn, relocateInsn, hl]⟩
    intro tmp hsc hnd
    exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
  | testSelf reg =>
    have hr : s1.regs reg = s2.regs reg := hreadEq reg (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, hregsOther, ?_, fun _ => by simp [stepOneInsn, relocateInsn, hr]⟩
    intro tmp hsc hnd
    exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
  | cmov cc dst src =>
    have hflEq : s1.flags = s2.flags := hflagsReadEq rfl
    have hd : s1.regs dst = s2.regs dst := hreadEq dst (by simp [insnReadsReg])
    have hs : s1.regs src = s2.regs src := hreadEq src (by simp [insnReadsReg])
    simp only [stepOneInsn, relocateInsn, ← hflEq]
    cases hsf : s1.flags with
    | none =>
      refine ⟨hbound, hpc2, hhal, rfl, hmem, hstk, hregsOther, hregTmp, fun _ => rfl⟩
    | some fl =>
      refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, ?_, ?_, fun _ => rfl⟩
      · intro g hg
        by_cases hgd : g = dst
        · subst hgd; simp [hd, hs]
        · simp [updateReg_ne _ _ hgd]; exact hregsOther g hg
      · intro tmp hsc hnd
        by_cases htd : tmp = dst
        · subst htd; simp [hd, hs]
        · simp only [updateReg_ne _ _ htd]
          exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
  | jcc cc tgt =>
    have hflEq : s1.flags = s2.flags := hflagsReadEq rfl
    have htgtBound : tgt ≤ off ∨ off + rule.pattern.length ≤ tgt :=
      (checkNoInternalJumpTarget_at hno hget).1 cc tgt rfl
    simp only [stepOneInsn, relocateInsn, ← hflEq]
    cases hsf : s1.flags with
    | none =>
      refine ⟨hbound, hpc2, hhal, rfl, hmem, hstk, hregsOther, hregTmp, fun _ => rfl⟩
    | some fl =>
      cases hcond : evalCond cc fl with
      | true =>
        simp only [hcond, ↓reduceIte]
        refine ⟨htgtBound, rfl, hhal, hflt, hmem, hstk, hregsOther, ?_, fun _ => rfl⟩
        intro tmp hsc hnd
        apply hregTmp tmp hsc
        intro hdead
        have hok := checkRegDeadInv_at (hinvR tmp hsc) hdead
        simp only [regDeadStepOk, hget, insnReadsReg, insnKillsReg, Bool.false_eq_true, ↓reduceIte] at hok
        cases hs : invReg[tgt]? with
        | none => simp [hs] at hok
        | some b =>
          cases b with
          | false => simp [hs] at hok
          | true => exact hnd hs
      | false =>
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, hregsOther, ?_, fun _ => rfl⟩
        intro tmp hsc hnd
        apply hregTmp tmp hsc
        intro hdead
        have hok := checkRegDeadInv_at (hinvR tmp hsc) hdead
        simp only [regDeadStepOk, hget, insnReadsReg, insnKillsReg, Bool.false_eq_true, ↓reduceIte] at hok
        cases hs : invReg[s1.pc + 1]? with
        | none => simp [hs] at hok
        | some b =>
          cases b with
          | false => simp [hs] at hok
          | true => exact hnd hs
  | jmp tgt =>
    have htgtBound : tgt ≤ off ∨ off + rule.pattern.length ≤ tgt :=
      (checkNoInternalJumpTarget_at hno hget).2 tgt rfl
    refine ⟨htgtBound, rfl, hhal, hflt, hmem, hstk, hregsOther, ?_, ?_⟩
    · intro tmp hsc hnd
      apply hregTmp tmp hsc
      intro hdead
      have hok := checkRegDeadInv_at (hinvR tmp hsc) hdead
      simp only [regDeadStepOk, hget, insnReadsReg, insnKillsReg, Bool.false_eq_true, ↓reduceIte] at hok
      cases hs : invReg[tgt]? with
      | none => simp [hs] at hok
      | some b =>
        cases b with
        | false => simp [hs] at hok
        | true => exact hnd hs
    · intro hcond
      apply hfl
      rcases hcond with hfalse | hnd
      · exact Or.inl hfalse
      · cases hfd : rule.sideCond.flagsDeadAfter with
        | false => exact Or.inl rfl
        | true =>
          right
          intro hdead
          have hok := checkFlagsDeadInv_at (hinvF hfd) hdead
          simp only [flagDeadStepOk, hget, insnReadsFlags, insnWritesOrClobbersFlags,
            Bool.false_eq_true, ↓reduceIte] at hok
          cases hs : invFlags[tgt]? with
          | none => simp [hs] at hok
          | some b =>
            cases b with
            | false => simp [hs] at hok
            | true => exact hnd hs
  | load64 dst addrReg =>
    have ha : s1.regs addrReg = s2.regs addrReg := hreadEq addrReg (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, ?_, ?_, ?_⟩
    · intro g hg
      by_cases hgd : g = dst
      · subst hgd; simp [stepOneInsn, relocateInsn, ha, hmem]
      · simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd]; exact hregsOther g hg
    · intro tmp hsc hnd
      by_cases htd : tmp = dst
      · subst htd; simp [stepOneInsn, relocateInsn, ha, hmem]
      · simp only [stepOneInsn, relocateInsn, updateReg_ne _ _ htd]
        exact hregPresFall tmp hsc (by simp [insnKillsReg, Ne.symm htd])
          (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
    · exact hflagsPres rfl rfl (by intro h; cases h) (by intro _ h; cases h)
  | store64 addrReg valReg =>
    have ha : s1.regs addrReg = s2.regs addrReg := hreadEq addrReg (by simp [insnReadsReg])
    have hv : s1.regs valReg = s2.regs valReg := hreadEq valReg (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, by simp [stepOneInsn, relocateInsn, ha, hv, hmem], hstk,
      hregsOther, ?_, ?_⟩
    · intro tmp hsc hnd
      exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
    · exact hflagsPres rfl rfl (by intro h; cases h) (by intro _ h; cases h)
  | pushReg reg =>
    have hr : s1.regs reg = s2.regs reg := hreadEq reg (by simp [insnReadsReg])
    have hsp : s1.regs .rsp = s2.regs .rsp := hreadEq .rsp (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, by simp [stepOneInsn, relocateInsn, hr, hsp, hstk],
      ?_, ?_, ?_⟩
    · intro g hg
      by_cases hgd : g = .rsp
      · subst hgd; simp [stepOneInsn, relocateInsn, hsp]
      · simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd]; exact hregsOther g hg
    · intro tmp hsc hnd
      by_cases htd : tmp = .rsp
      · subst htd; simp [stepOneInsn, relocateInsn, hsp]
      · simp only [stepOneInsn, relocateInsn, updateReg_ne _ _ htd]
        exact hregPresFall tmp hsc rfl (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
    · exact hflagsPres rfl rfl (by intro h; cases h) (by intro _ h; cases h)
  | popReg reg =>
    have hsp : s1.regs .rsp = s2.regs .rsp := hreadEq .rsp (by simp [insnReadsReg])
    refine ⟨hfallBound, hfallMap, hhal, hflt, hmem, hstk, ?_, ?_, ?_⟩
    · intro g hg
      by_cases hgd : g = reg
      · subst hgd; simp [stepOneInsn, relocateInsn, hsp, hstk]
      · by_cases hgsp : g = .rsp
        · subst hgsp; simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd, hsp]
        · simp [stepOneInsn, relocateInsn, updateReg_ne _ _ hgd, updateReg_ne _ _ hgsp]
          exact hregsOther g hg
    · intro tmp hsc hnd
      by_cases htd : tmp = reg
      · subst htd; simp [stepOneInsn, relocateInsn, hsp, hstk]
      · by_cases htsp : tmp = .rsp
        · subst htsp; simp [stepOneInsn, relocateInsn, updateReg_ne _ _ htd, hsp]
        · simp only [stepOneInsn, relocateInsn, updateReg_ne _ _ htd, updateReg_ne _ _ htsp]
          exact hregPresFall tmp hsc (by simp [insnKillsReg, Ne.symm htd])
            (by intro h; cases h) (by intro _ h; cases h) (by intro _ _ h; cases h) hnd
    · exact hflagsPres rfl rfl (by intro h; cases h) (by intro _ h; cases h)
  | ret =>
    refine ⟨hbound, hpc2, rfl, hflt, hmem, hstk, hregsOther, hregTmp, hfl⟩

/-- Core single-step simulation by strong induction on fuel `f`. -/
private theorem applyRule_sim {prog prog' : List CoreInsn} {off : Nat} {rule : RewriteRule}
    {invFlags invReg : List Bool}
    (hpos : 0 < rule.pattern.length)
    (hoff : off + rule.pattern.length ≤ prog.length)
    (hpatMatch : (prog.drop off).take rule.pattern.length = rule.pattern)
    (hno : checkNoInternalJumpTarget prog off rule.pattern.length = true)
    (hinvF : rule.sideCond.flagsDeadAfter = true →
      checkFlagsDeadInv prog invFlags = true ∧ invFlags[off + rule.pattern.length]? = some true)
    (hinvR : ∀ tmp, rule.sideCond.scratchRegDead = some tmp →
      checkRegDeadInv prog tmp invReg = true ∧ invReg[off + rule.pattern.length]? = some true)
    (hprog' : prog' = (prog.take off).map (relocateInsn off rule.pattern.length rule.replacement.length) ++
        rule.replacement ++
        (prog.drop (off + rule.pattern.length)).map (relocateInsn off rule.pattern.length rule.replacement.length))
    (hsound : RuleLocalSound rule) :
    ∀ (f : Nat) (s1 s2 sf : RtState),
      ReplayRel off rule.pattern.length rule.replacement.length rule invFlags invReg s1 s2 →
      execProg prog f s1 = some sf →
      ∃ f' sf', execProg prog' f' s2 = some sf' ∧ FunctionalEquiv sf sf' := by
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro s1 s2 sf hrel hexec
    have hflt1 : s1.fault = false := by
      rcases execProg_eq_some_iff.mp hexec with ⟨tr, hlog⟩
      exact execLogged_not_fault_init hlog
    by_cases hh1 : s1.halted = true
    · have hsf : sf = s1 := by
        rcases execProg_eq_some_iff.mp hexec with ⟨tr, hlog⟩
        cases f with
        | zero => simp [execLogged, hh1, hflt1] at hlog; exact hlog.1.symm
        | succ f1 => simp [execLogged, hh1, hflt1] at hlog; exact hlog.1.symm
      subst hsf
      obtain ⟨_, _, hhal, hflt, hmem, _, hregsOther, _, _⟩ := hrel
      have hh2 : s2.halted = true := hhal.symm.trans hh1
      have hf2 : s2.fault = false := hflt.symm.trans hflt1
      refine ⟨0, s2, ?_, ?_⟩
      · rw [execProg_eq_some_iff]; exact ⟨[], by simp [execLogged, hh2, hf2]⟩
      · refine ⟨hh1, hh2, hflt1, hf2, ?_, hmem.symm, ?_⟩
        · symm; apply hregsOther .rax
          cases hsc : rule.sideCond.scratchRegDead with
          | none => simp
          | some tmp =>
            have hck := (hinvR tmp hsc).1
            simp only [checkRegDeadInv, Bool.and_eq_true, bne_iff_ne] at hck
            intro heq; exact hck.1.1.1 (Option.some.inj heq)
        · intro r hr
          symm; apply hregsOther r
          cases hsc : rule.sideCond.scratchRegDead with
          | none => simp
          | some tmp =>
            have hck := (hinvR tmp hsc).1
            simp only [checkRegDeadInv, Bool.and_eq_true, Bool.not_eq_true'] at hck
            intro heq
            have htr : tmp = r := Option.some.inj heq
            subst htr
            rw [hr] at hck
            exact Bool.noConfusion hck.1.1.2
    · have hh1f : s1.halted = false := Bool.eq_false_iff.mpr hh1
      have hh2f : s2.halted = false := hrel.2.2.1.symm.trans hh1f
      have hflt2 : s2.fault = false := hrel.2.2.2.1.symm.trans hflt1
      by_cases hatOff : s1.pc = off
      · -- Window entry: execute `pattern` on `prog` (patLen >= 1 steps) and `replacement` on `prog'`
        have hpatGet : ∀ k, k < rule.pattern.length → prog[off + k]? = rule.pattern[k]? := by
          intro k hk
          have h1 : ((prog.drop off).take rule.pattern.length)[k]? = rule.pattern[k]? := by
            rw [hpatMatch]
          rw [List.getElem?_take_of_lt hk, List.getElem?_drop] at h1
          exact h1
        have hreplGet : ∀ k, k < rule.replacement.length → prog'[off + k]? = rule.replacement[k]? := by
          intro k hk
          rw [hprog']
          exact splice_getElem_mid hoff hk
        obtain ⟨hwinP, hwinR, hloc⟩ := hsound
        obtain ⟨hleF, hexecAfter⟩ := execWindow_from_prog rule.pattern off f s1 sf hwinP hpatGet hatOff hh1f hflt1 hexec
        obtain ⟨hh1', hh2', hf1', hf2', hmem', hstk', hregsOther', hfl'⟩ :=
          hloc s1 s2 hh1f hh2f hflt1 hflt2 hrel.2.2.2.2.1 hrel.2.2.2.2.2.1 hrel.2.2.2.2.2.2.1
        have hpc1' : (execWindow rule.pattern s1).pc = off + rule.pattern.length := by
          have hp := (execWindow_pc hwinP hh1f hflt1).1
          omega
        have hpc2' : (execWindow rule.replacement s2).pc = off + rule.replacement.length := by
          have hp := (execWindow_pc hwinR hh2f hflt2).1
          have hpc2 : s2.pc = off := by
            have := hrel.2.1
            rw [hatOff] at this
            simpa [relocateIndex] using this
          omega
        have hrelAfter : ReplayRel off rule.pattern.length rule.replacement.length rule invFlags invReg
            (execWindow rule.pattern s1) (execWindow rule.replacement s2) := by
          refine ⟨Or.inr (by omega), ?_, by rw [hh1', hh2'], by rw [hf1', hf2'], hmem', hstk', hregsOther', ?_, ?_⟩
          · rw [hpc1', hpc2']
            have hnotle : ¬ (off + rule.pattern.length ≤ off) := by omega
            simp only [relocateIndex, hnotle, ↓reduceIte]; omega
          · intro tmp hsc hnd
            exfalso
            rw [hpc1'] at hnd
            exact hnd (hinvR tmp hsc).2
          · intro hcond
            cases hfd : rule.sideCond.flagsDeadAfter with
            | false => exact hfl' hfd
            | true =>
              rcases hcond with hcontr | hnd
              · rw [hfd] at hcontr; cases hcontr
              · exfalso; rw [hpc1'] at hnd; exact hnd (hinvF hfd).2
        have hltF : f - rule.pattern.length < f := by omega
        obtain ⟨f', sf', hexec2', heq⟩ := ih (f - rule.pattern.length) hltF
          (execWindow rule.pattern s1) (execWindow rule.replacement s2) sf hrelAfter hexecAfter
        have hpc2 : s2.pc = off := by
          have := hrel.2.1
          rw [hatOff] at this
          simpa [relocateIndex] using this
        refine ⟨rule.replacement.length + f', sf', ?_, heq⟩
        exact execWindow_to_prog rule.replacement off f' s2 sf' hwinR hreplGet hpc2 hh2f hflt2 hexec2'
      · -- Step outside the window
        cases f with
        | zero =>
          rcases execProg_eq_some_iff.mp hexec with ⟨tr, hlog⟩
          simp [execLogged, hh1f] at hlog
        | succ f1 =>
          rcases execProg_eq_some_iff.mp hexec with ⟨tr, hlog⟩
          simp only [execLogged, hflt1, hh1f, Bool.false_eq_true, ↓reduceIte] at hlog
          cases hget : prog[s1.pc]? with
          | none =>
            have hstF : (stepInsn prog s1).1.fault = true := by
              simp [stepInsn, hh1f, hflt1, hget]
            cases hr : execLogged prog f1 (stepInsn prog s1).1 with
            | none => simp [hr] at hlog
            | some p =>
              have hnf := execLogged_not_fault_init hr
              rw [hstF] at hnf; cases hnf
          | some ins =>
            cases hr : execLogged prog f1 (stepInsn prog s1).1 with
            | none => simp [hr] at hlog
            | some p =>
              rcases p with ⟨sf1, tr1⟩
              simp only [hr, Option.some.injEq, Prod.mk.injEq] at hlog
              rcases hlog with ⟨rfl, _⟩
              have hrelNext := outside_step_rel hoff hno
                (fun h => (hinvF h).1) (fun t h => (hinvR t h).1)
                hprog' hatOff hh1f hflt1 hget hrel
              obtain ⟨f', sf', hexec2', heq⟩ := ih f1 (Nat.lt_succ_self f1)
                (stepInsn prog s1).1 (stepInsn prog' s2).1 sf1 hrelNext
                (execProg_eq_some_iff.mpr ⟨tr1, hr⟩)
              rcases execProg_eq_some_iff.mp hexec2' with ⟨tr2, hlog2⟩
              refine ⟨f' + 1, sf', ?_, heq⟩
              rw [execProg_eq_some_iff]
              refine ⟨(stepInsn prog' s2).2 ++ tr2, ?_⟩
              simp [execLogged, hflt2, hh2f, hlog2]

/-- Single-step rewrite soundness: applying any locally sound `RewriteRule` whose side conditions
    pass `applyRule` preserves functional result (`rax`), caller-visible memory (`mem`),
    and all System V AMD64 preserved registers (`rbx, rbp, r12..r15, rsp`). -/
theorem applyRule_sound {prog prog' : List CoreInsn} {off : Nat} {rule : RewriteRule}
    (happly : applyRule prog off rule = some prog')
    (hsound : RuleLocalSound rule)
    {f : Nat} {s0 sf : RtState}
    (hpc0 : s0.pc = 0) (_hh0 : s0.halted = false) (_hf0 : s0.fault = false)
    (hexec : execProg prog f s0 = some sf) :
    ∃ f' sf', execProg prog' f' s0 = some sf' ∧ FunctionalEquiv sf sf' := by
  unfold applyRule at happly
  split at happly
  · rename_i hside
    cases happly
    simp only [checkRuleSideCond, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hside
    obtain ⟨⟨⟨⟨⟨⟨⟨hpos, hoff⟩, hpat⟩, _⟩, _⟩, hno⟩, hflags⟩, hreg⟩ := hside
    have hinvF : rule.sideCond.flagsDeadAfter = true →
        checkFlagsDeadInv prog (computeFlagsDeadInv prog) = true ∧
        (computeFlagsDeadInv prog)[off + rule.pattern.length]? = some true := by
      intro hfd
      rw [hfd] at hflags
      simp only [↓reduceIte, flagsDeadAfter, Bool.and_eq_true] at hflags
      refine ⟨hflags.1, ?_⟩
      cases hget : (computeFlagsDeadInv prog)[off + rule.pattern.length]? with
      | none => simp [hget] at hflags
      | some b =>
        cases b
        · simp [hget] at hflags
        · rfl
    have hinvR : ∀ tmp, rule.sideCond.scratchRegDead = some tmp →
        checkRegDeadInv prog tmp (computeRegDeadInv prog tmp) = true ∧
        (computeRegDeadInv prog tmp)[off + rule.pattern.length]? = some true := by
      intro tmp hsc
      rw [hsc] at hreg
      simp only [scratchRegDead, Bool.and_eq_true] at hreg
      refine ⟨hreg.1, ?_⟩
      cases hget : (computeRegDeadInv prog tmp)[off + rule.pattern.length]? with
      | none => simp [hget] at hreg
      | some b =>
        cases b
        · simp [hget] at hreg
        · rfl
    have hrel0 : ReplayRel off rule.pattern.length rule.replacement.length rule
        (computeFlagsDeadInv prog)
        (match rule.sideCond.scratchRegDead with
         | none => []
         | some tmp => computeRegDeadInv prog tmp)
        s0 s0 := by
      refine ⟨Or.inl (by omega), ?_, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl⟩
      simp [hpc0, relocateIndex]
    have hinvR' : ∀ tmp, rule.sideCond.scratchRegDead = some tmp →
        checkRegDeadInv prog tmp
          (match rule.sideCond.scratchRegDead with
           | none => []
           | some t => computeRegDeadInv prog t) = true ∧
        (match rule.sideCond.scratchRegDead with
         | none => []
         | some t => computeRegDeadInv prog t)[off + rule.pattern.length]? = some true := by
      intro tmp hsc
      rw [hsc]
      exact hinvR tmp hsc
    exact applyRule_sim hpos hoff hpat hno hinvF hinvR' rfl hsound f s0 s0 sf hrel0 hexec
  · cases happly

/-- Generic multi-step trace replay soundness: applying any valid trace whose cited rules satisfy
    `RuleLocalSound` preserves functional result (`rax`), caller-visible memory (`mem`),
    and System V AMD64 preserved registers (`rbx, rbp, r12..r15, rsp`). -/
theorem replayTrace_sound {orig opt : List CoreInsn} {trace : List RewriteStep}
    (hreplay : replayTrace orig trace = some opt)
    (hallSound : ∀ step ∈ trace, RuleLocalSound step.rule)
    {f : Nat} {s0 sf : RtState}
    (hpc0 : s0.pc = 0) (hh0 : s0.halted = false) (hf0 : s0.fault = false)
    (hexec : execProg orig f s0 = some sf) :
    ∃ f' sf', execProg opt f' s0 = some sf' ∧ FunctionalEquiv sf sf' := by
  induction trace generalizing orig f sf with
  | nil =>
    simp only [replayTrace, Option.some.injEq] at hreplay
    subst hreplay
    rcases execProg_eq_some_iff.mp hexec with ⟨tr, hlog⟩
    obtain ⟨hh, hf⟩ := execLogged_halted_not_fault hlog
    exact ⟨f, sf, hexec, FunctionalEquiv.refl hh hf⟩
  | cons step rest ih =>
    simp only [replayTrace] at hreplay
    cases ha : applyRule orig step.offset step.rule with
    | none => rw [ha] at hreplay; cases hreplay
    | some mid =>
      rw [ha] at hreplay
      have hstepSound : RuleLocalSound step.rule := hallSound step (List.mem_cons_self ..)
      have hrestSound : ∀ s ∈ rest, RuleLocalSound s.rule :=
        fun s hs => hallSound s (List.mem_cons_of_mem _ hs)
      obtain ⟨f1, sf1, hexec1, heq1⟩ := applyRule_sound ha hstepSound hpc0 hh0 hf0 hexec
      obtain ⟨f2, sf2, hexec2, heq2⟩ := ih hreplay hrestSound hexec1
      exact ⟨f2, sf2, hexec2, heq1.trans heq2⟩

/-! ============================================================================
    SECTION 6: Separate Constant-Time Validator (`validateOptimizedCt`) & Soundness
    ============================================================================ -/

/-- Secrecy taint label for constant-time validation (`pub` = public, `sec` = secret). -/
inductive RtSecrecyLabel where
  | pub : RtSecrecyLabel
  | sec : RtSecrecyLabel
  deriving DecidableEq, Repr

/-- Lattice join on secrecy labels (`sec` dominates `pub`). -/
def RtSecrecyLabel.join : RtSecrecyLabel → RtSecrecyLabel → RtSecrecyLabel
  | .pub, .pub => .pub
  | _,    _    => .sec

/-- Lattice ordering `a ≤ b` (`pub ≤ pub`, `pub ≤ sec`, `sec ≤ sec`; `sec ≤ pub = false`). -/
def RtSecrecyLabel.le : RtSecrecyLabel → RtSecrecyLabel → Bool
  | .pub, _    => true
  | .sec, .sec => true
  | .sec, .pub => false

private theorem secrecy_join_pub_iff (a b : RtSecrecyLabel) :
    RtSecrecyLabel.join a b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [RtSecrecyLabel.join]

private theorem secrecy_le_pub {a b : RtSecrecyLabel} (hle : a.le b = true) (hb : b = .pub) :
    a = .pub := by
  subst hb; cases a <;> simp [RtSecrecyLabel.le] at hle ⊢

/-- Look up the entry secrecy label of register `r` from `pubLabels` (indexed by `r.enc`).
    Fail-closed default: unlabeled registers default to `.sec`. -/
def labelOfList (pubLabels : List RtSecrecyLabel) (r : Gpr) : RtSecrecyLabel :=
  pubLabels[r.enc.toNat]?.getD .sec

/-- Finite representation of all 16 GPRs for computable lattice checks. -/
def allGprs : List Gpr :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
   .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

private theorem mem_allGprs (r : Gpr) : r ∈ allGprs := by
  cases r <;> decide

/-- Abstract taint state over the 16 GPRs and RFLAGS. -/
structure CtAbstractState where
  regs  : List RtSecrecyLabel
  flags : RtSecrecyLabel
  deriving DecidableEq, Repr

def CtAbstractState.getReg (abs : CtAbstractState) (r : Gpr) : RtSecrecyLabel :=
  abs.regs[r.enc.toNat]?.getD .sec

def CtAbstractState.setReg (abs : CtAbstractState) (r : Gpr) (lbl : RtSecrecyLabel) : CtAbstractState :=
  { abs with regs := allGprs.map fun g => if g == r then lbl else abs.getReg g }

def CtAbstractState.init (pubLabels : List RtSecrecyLabel) : CtAbstractState :=
  { regs := allGprs.map (labelOfList pubLabels), flags := .sec }

def CtAbstractState.join (a b : CtAbstractState) : CtAbstractState :=
  { regs  := allGprs.map fun g => RtSecrecyLabel.join (a.getReg g) (b.getReg g)
    flags := RtSecrecyLabel.join a.flags b.flags }

def CtAbstractState.le (a b : CtAbstractState) : Bool :=
  RtSecrecyLabel.le a.flags b.flags &&
  allGprs.all fun g => RtSecrecyLabel.le (a.getReg g) (b.getReg g)

private theorem getReg_map_allGprs (f : Gpr → RtSecrecyLabel) (r : Gpr) :
    (allGprs.map f)[r.enc.toNat]?.getD .sec = f r := by
  cases r <;> rfl

private theorem ctAbstract_setReg_eq (abs : CtAbstractState) (r : Gpr) (lbl : RtSecrecyLabel) :
    (abs.setReg r lbl).getReg r = lbl := by
  unfold CtAbstractState.getReg CtAbstractState.setReg
  rw [getReg_map_allGprs]
  simp

private theorem ctAbstract_setReg_ne (abs : CtAbstractState) {r g : Gpr} (lbl : RtSecrecyLabel)
    (hne : g ≠ r) : (abs.setReg r lbl).getReg g = abs.getReg g := by
  unfold CtAbstractState.getReg CtAbstractState.setReg
  rw [getReg_map_allGprs]
  simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem ctAbstract_init_getReg (pubLabels : List RtSecrecyLabel) (r : Gpr) :
    (CtAbstractState.init pubLabels).getReg r = labelOfList pubLabels r := by
  unfold CtAbstractState.getReg CtAbstractState.init
  exact getReg_map_allGprs (labelOfList pubLabels) r

/-- Single-instruction constant-time guard:
    - rejects any secret-dependent conditional branch (`jcc` requires `abs.flags == .pub`)
    - rejects any secret-dependent memory address (`load64`/`store64` require `addrReg == .pub`,
      `pushReg`/`popReg` require `rsp == .pub`). -/
def ctInsnSafe (abs : CtAbstractState) : CoreInsn → Bool
  | .jcc _ _           => abs.flags == .pub
  | .load64 _ addrReg  => abs.getReg addrReg == .pub
  | .store64 addrReg _ => abs.getReg addrReg == .pub
  | .pushReg _         => abs.getReg .rsp == .pub
  | .popReg _          => abs.getReg .rsp == .pub
  | _                  => true

/-- Abstract taint transfer function for a single instruction. -/
def ctStepAbstract (abs : CtAbstractState) : CoreInsn → CtAbstractState
  | .movRR dst src     => abs.setReg dst (abs.getReg src)
  | .movImm dst _      => abs.setReg dst .pub
  | .addRR dst src     => { abs.setReg dst (RtSecrecyLabel.join (abs.getReg dst) (abs.getReg src)) with flags := .sec }
  | .addImm dst _      => { abs.setReg dst (abs.getReg dst) with flags := .sec }
  | .xorRR dst src     => { abs.setReg dst (RtSecrecyLabel.join (abs.getReg dst) (abs.getReg src)) with flags := .sec }
  | .orRR dst src      => { abs.setReg dst (RtSecrecyLabel.join (abs.getReg dst) (abs.getReg src)) with flags := .sec }
  | .andRR dst src     => { abs.setReg dst (RtSecrecyLabel.join (abs.getReg dst) (abs.getReg src)) with flags := .sec }
  | .shlImm dst _      => { abs.setReg dst (abs.getReg dst) with flags := .sec }
  | .shrImm dst _      => { abs.setReg dst (abs.getReg dst) with flags := .sec }
  | .shlOneCompact dst => { abs.setReg dst (abs.getReg dst) with flags := .sec }
  | .rolImm dst _      => { abs.setReg dst (abs.getReg dst) with flags := .sec }
  | .cmpRR lhs rhs     => { abs with flags := RtSecrecyLabel.join (abs.getReg lhs) (abs.getReg rhs) }
  | .cmpImm lhs _      => { abs with flags := abs.getReg lhs }
  | .testSelf reg      => { abs with flags := abs.getReg reg }
  | .cmov _ dst src    =>
    abs.setReg dst (RtSecrecyLabel.join abs.flags (RtSecrecyLabel.join (abs.getReg dst) (abs.getReg src)))
  | .jcc _ _           => abs
  | .jmp _             => abs
  | .load64 dst _      => abs.setReg dst .sec  -- conservative: loaded memory may hold secrets
  | .store64 _ _       => abs
  | .pushReg _         => abs.setReg .rsp (abs.getReg .rsp)
  | .popReg reg        => (abs.setReg .rsp (abs.getReg .rsp)).setReg reg .sec
  | .ret               => abs

/-- CFG successor list of instruction `ins` at index `pc`. -/
def insnSuccs (pc : Nat) : CoreInsn → List Nat
  | .ret       => []
  | .jmp tgt   => [tgt]
  | .jcc _ tgt => [tgt, pc + 1]
  | _          => [pc + 1]

/-- Update a single entry in the abstract CFG taint table by lattice join. -/
def joinTableAt (tbl : List (Option CtAbstractState)) (idx : Nat) (abs : CtAbstractState) :
    List (Option CtAbstractState) :=
  tbl.mapIdx fun i cur =>
    if i == idx then
      match cur with
      | none => some abs
      | some old => some (CtAbstractState.join old abs)
    else cur

/-- One forward propagation pass over all instructions in `prog`. -/
def ctPropagateOnce (prog : List CoreInsn) (tbl : List (Option CtAbstractState)) :
    List (Option CtAbstractState) :=
  (List.range prog.length).foldl (fun acc pc =>
    match acc[pc]?, prog[pc]? with
    | some (some abs), some ins =>
      let post := ctStepAbstract abs ins
      (insnSuccs pc ins).foldl (fun acc' succ => joinTableAt acc' succ post) acc
    | _, _ => acc
  ) tbl

/-- Iterate forward CFG taint propagation until fixed point (bounded fuel). -/
def ctFixpointAux (prog : List CoreInsn) :
    Nat → List (Option CtAbstractState) → List (Option CtAbstractState)
  | 0, tbl => tbl
  | fuel + 1, tbl =>
    let next := ctPropagateOnce prog tbl
    if next == tbl then tbl else ctFixpointAux prog fuel next

def computeCtTable (prog : List CoreInsn) (pubLabels : List RtSecrecyLabel) :
    List (Option CtAbstractState) :=
  match prog with
  | [] => []
  | _ :: rest =>
    let initTbl : List (Option CtAbstractState) :=
      some (CtAbstractState.init pubLabels) :: List.replicate rest.length none
    ctFixpointAux prog (18 * prog.length + 1) initTbl

/-- Single-pass sound checker verifying that `tbl` is a valid constant-time CFG certificate
    for `prog` under public input labeling `pubLabels`. -/
def checkCtTable (prog : List CoreInsn) (pubLabels : List RtSecrecyLabel)
    (tbl : List (Option CtAbstractState)) : Bool :=
  !prog.isEmpty &&
  (tbl.length == prog.length) &&
  (match tbl[0]? with
   | some (some abs0) => (CtAbstractState.init pubLabels).le abs0
   | _ => false) &&
  (List.range prog.length).all fun pc =>
    match tbl[pc]?, prog[pc]? with
    | some (some abs), some ins =>
      ctInsnSafe abs ins &&
      let post := ctStepAbstract abs ins
      (insnSuccs pc ins).all fun succ =>
        match tbl[succ]? with
        | some (some absSucc) => post.le absSucc
        | _ => false
    | some none, some _ => true
    | _, _ => false

/-- Separate sound constant-time validator over a final optimized program and public input labels.
    Rejects any secret-dependent branch condition or secret-dependent memory address. -/
def validateOptimizedCt (prog : List CoreInsn) (pubLabels : List RtSecrecyLabel) : Bool :=
  checkCtTable prog pubLabels (computeCtTable prog pubLabels)

/-- Low-equivalence relation between two concrete machine states under abstract state `abs`. -/
def CtStatesAgree (abs : CtAbstractState) (s1 s2 : RtState) : Prop :=
  s1.pc = s2.pc ∧
  s1.halted = s2.halted ∧
  s1.fault = s2.fault ∧
  (∀ r : Gpr, abs.getReg r = .pub → s1.regs r = s2.regs r) ∧
  (abs.flags = .pub → s1.flags = s2.flags)

private theorem ctStatesAgree_mono {a b : CtAbstractState} {s1 s2 : RtState}
    (hle : a.le b = true) (hag : CtStatesAgree a s1 s2) : CtStatesAgree b s1 s2 := by
  simp only [CtAbstractState.le, Bool.and_eq_true, List.all_eq_true] at hle
  obtain ⟨hpc, hhal, hflt, hregs, hfl⟩ := hag
  refine ⟨hpc, hhal, hflt, ?_, ?_⟩
  · intro r hr
    exact hregs r (secrecy_le_pub (hle.2 r (mem_allGprs r)) hr)
  · intro hfb
    exact hfl (secrecy_le_pub hle.1 hfb)

/-- Single-step constant-time non-interference: under `ctInsnSafe abs ins = true`,
    `CtStatesAgree abs s1 s2`, and non-faulting next states, both runs emit IDENTICAL leakage
    events (fetch PC + branch + memory address) and preserve `CtStatesAgree` under `ctStepAbstract`. -/
private theorem ct_one_step_ni (bpc : Nat) (abs : CtAbstractState) (ins : CoreInsn)
    (s1 s2 : RtState)
    (hsafe : ctInsnSafe abs ins = true)
    (hag : CtStatesAgree abs s1 s2)
    (hnf1 : (stepOneInsn bpc ins s1).1.fault = false)
    (hnf2 : (stepOneInsn bpc ins s2).1.fault = false) :
    (stepOneInsn bpc ins s1).2 = (stepOneInsn bpc ins s2).2 ∧
    CtStatesAgree (ctStepAbstract abs ins) (stepOneInsn bpc ins s1).1 (stepOneInsn bpc ins s2).1 := by
  obtain ⟨hpc, hhal, hflt, hregs, hfl⟩ := hag
  cases ins with
  | movRR dst src =>
    refine ⟨rfl, by simp [stepOneInsn, hpc], hhal, hflt, ?_, hfl⟩
    intro r hr
    simp only [stepOneInsn, ctStepAbstract] at hr ⊢
    by_cases hrd : r = dst
    · subst hrd
      rw [ctAbstract_setReg_eq] at hr
      simp [updateReg_eq, hregs src hr]
    · rw [ctAbstract_setReg_ne _ _ hrd] at hr
      simp [updateReg_ne _ _ hrd, hregs r hr]
  | movImm dst imm =>
    refine ⟨rfl, by simp [stepOneInsn, hpc], hhal, hflt, ?_, hfl⟩
    intro r hr
    simp only [stepOneInsn, ctStepAbstract] at hr ⊢
    by_cases hrd : r = dst
    · subst hrd; simp [updateReg_eq]
    · rw [ctAbstract_setReg_ne _ _ hrd] at hr
      simp [updateReg_ne _ _ hrd, hregs r hr]
  | addRR dst src =>
    refine ⟨rfl, by simp [stepOneInsn, hpc], hhal, hflt, ?_, fun h => by simp [ctStepAbstract] at h⟩
    intro r hr
    simp only [stepOneInsn, ctStepAbstract] at hr ⊢
    by_cases hrd : r = dst
    · subst hrd
      change (abs.setReg r (RtSecrecyLabel.join (abs.getReg r) (abs.getReg src))).getReg r = .pub at hr
      rw [ctAbstract_setReg_eq, secrecy_join_pub_iff] at hr
      simp [updateReg_eq, hregs r hr.1, hregs src hr.2]
    · change (abs.setReg dst (RtSecrecyLabel.join (abs.getReg dst) (abs.getReg src))).getReg r = .pub at hr
      rw [ctAbstract_setReg_ne _ _ hrd] at hr
      simp [updateReg_ne _ _ hrd, hregs r hr]
  | addImm dst imm =>
    refine ⟨rfl, by simp [stepOneInsn, hpc], hhal, hflt, ?_, fun h => by simp [ctStepAbstract] at h⟩
    intro r hr
    simp only [stepOneInsn, ctStepAbstract] at hr ⊢
    by_cases hrd : r = dst
    · subst hrd
      change (abs.setReg r (abs.getReg r)).getReg r = .pub at hr
      rw [ctAbstract_setReg_eq] at hr
      simp [updateReg_eq, hregs r hr]
    · change (abs.setReg dst (abs.getReg dst)).getReg r = .pub at hr
      rw [ctAbstract_setReg_ne _ _ hrd] at hr
      simp [updateReg_ne _ _ hrd, hregs r hr]
  | xorRR dst src =>
    refine ⟨rfl, by simp [stepOneInsn, hpc], hhal, hflt, ?_, fun h => by simp [ctStepAbstract] at h⟩
    intro r hr
    simp only [stepOneInsn, ctStepAbstract] at hr ⊢
    by_cases hrd : r = dst
    · subst hrd
      change (abs.setReg r (RtSecrecyLabel.join (abs.getReg r) (abs.getReg src))).getReg r = .pub at hr
      rw [ctAbstract_setReg_eq, secrecy_join_pub_iff] at hr
      simp [updateReg_eq, hregs r hr.1, hregs src hr.2]
    · change (abs.setReg dst (RtSecrecyLabel.join (abs.getReg dst) (abs.getReg src))).getReg r = .pub at hr
      rw [ctAbstract_setReg_ne _ _ hrd] at hr
      simp [updateReg_ne _ _ hrd, hregs r hr]
  | orRR dst src =>
    refine ⟨rfl, by simp [stepOneInsn, hpc], hhal, hflt, ?_, fun h => by simp [ctStepAbstract] at h⟩
    intro r hr
    simp only [stepOneInsn, ctStepAbstract] at hr ⊢
    by_cases hrd : r = dst
    · subst hrd
      change (abs.setReg r (RtSecrecyLabel.join (abs.getReg r) (abs.getReg src))).getReg r = .pub at hr
      rw [ctAbstract_setReg_eq, secrecy_join_pub_iff] at hr
      simp [updateReg_eq, hregs r hr.1, hregs src hr.2]
    · change (abs.setReg dst (RtSecrecyLabel.join (abs.getReg dst) (abs.getReg src))).getReg r = .pub at hr
      rw [ctAbstract_setReg_ne _ _ hrd] at hr
      simp [updateReg_ne _ _ hrd, hregs r hr]
  | andRR dst src =>
    refine ⟨rfl, by simp [stepOneInsn, hpc], hhal, hflt, ?_, fun h => by simp [ctStepAbstract] at h⟩
    intro r hr
    simp only [stepOneInsn, ctStepAbstract] at hr ⊢
    by_cases hrd : r = dst
    · subst hrd
      change (abs.setReg r (RtSecrecyLabel.join (abs.getReg r) (abs.getReg src))).getReg r = .pub at hr
      rw [ctAbstract_setReg_eq, secrecy_join_pub_iff] at hr
      simp [updateReg_eq, hregs r hr.1, hregs src hr.2]
    · change (abs.setReg dst (RtSecrecyLabel.join (abs.getReg dst) (abs.getReg src))).getReg r = .pub at hr
      rw [ctAbstract_setReg_ne _ _ hrd] at hr
      simp [updateReg_ne _ _ hrd, hregs r hr]
  | shlImm dst k =>
    refine ⟨rfl, by simp [stepOneInsn, hpc], hhal, hflt, ?_, fun h => by simp [ctStepAbstract] at h⟩
    intro r hr
    simp only [stepOneInsn, ctStepAbstract] at hr ⊢
    by_cases hrd : r = dst
    · subst hrd
      change (abs.setReg r (abs.getReg r)).getReg r = .pub at hr
      rw [ctAbstract_setReg_eq] at hr
      simp [updateReg_eq, hregs r hr]
    · change (abs.setReg dst (abs.getReg dst)).getReg r = .pub at hr
      rw [ctAbstract_setReg_ne _ _ hrd] at hr
      simp [updateReg_ne _ _ hrd, hregs r hr]
  | shrImm dst k =>
    refine ⟨rfl, by simp [stepOneInsn, hpc], hhal, hflt, ?_, fun h => by simp [ctStepAbstract] at h⟩
    intro r hr
    simp only [stepOneInsn, ctStepAbstract] at hr ⊢
    by_cases hrd : r = dst
    · subst hrd
      change (abs.setReg r (abs.getReg r)).getReg r = .pub at hr
      rw [ctAbstract_setReg_eq] at hr
      simp [updateReg_eq, hregs r hr]
    · change (abs.setReg dst (abs.getReg dst)).getReg r = .pub at hr
      rw [ctAbstract_setReg_ne _ _ hrd] at hr
      simp [updateReg_ne _ _ hrd, hregs r hr]
  | shlOneCompact dst =>
    refine ⟨rfl, by simp [stepOneInsn, hpc], hhal, hflt, ?_, fun h => by simp [ctStepAbstract] at h⟩
    intro r hr
    simp only [stepOneInsn, ctStepAbstract] at hr ⊢
    by_cases hrd : r = dst
    · subst hrd
      change (abs.setReg r (abs.getReg r)).getReg r = .pub at hr
      rw [ctAbstract_setReg_eq] at hr
      simp [updateReg_eq, hregs r hr]
    · change (abs.setReg dst (abs.getReg dst)).getReg r = .pub at hr
      rw [ctAbstract_setReg_ne _ _ hrd] at hr
      simp [updateReg_ne _ _ hrd, hregs r hr]
  | rolImm dst k =>
    refine ⟨rfl, by simp [stepOneInsn, hpc], hhal, hflt, ?_, fun h => by simp [ctStepAbstract] at h⟩
    intro r hr
    simp only [stepOneInsn, ctStepAbstract] at hr ⊢
    by_cases hrd : r = dst
    · subst hrd
      change (abs.setReg r (abs.getReg r)).getReg r = .pub at hr
      rw [ctAbstract_setReg_eq] at hr
      simp [updateReg_eq, hregs r hr]
    · change (abs.setReg dst (abs.getReg dst)).getReg r = .pub at hr
      rw [ctAbstract_setReg_ne _ _ hrd] at hr
      simp [updateReg_ne _ _ hrd, hregs r hr]
  | cmpRR lhs rhs =>
    refine ⟨rfl, by simp [stepOneInsn, hpc], hhal, hflt, hregs, ?_⟩
    intro hf
    simp only [ctStepAbstract, secrecy_join_pub_iff] at hf
    simp [stepOneInsn, hregs lhs hf.1, hregs rhs hf.2]
  | cmpImm lhs imm =>
    refine ⟨rfl, by simp [stepOneInsn, hpc], hhal, hflt, hregs, ?_⟩
    intro hf
    simp only [ctStepAbstract] at hf
    simp [stepOneInsn, hregs lhs hf]
  | testSelf reg =>
    refine ⟨rfl, by simp [stepOneInsn, hpc], hhal, hflt, hregs, ?_⟩
    intro hf
    simp only [ctStepAbstract] at hf
    simp [stepOneInsn, hregs reg hf]
  | cmov cc dst src =>
    cases hf1 : s1.flags with
    | none => simp [stepOneInsn, hf1] at hnf1
    | some fl1 =>
      cases hf2 : s2.flags with
      | none => simp [stepOneInsn, hf2] at hnf2
      | some fl2 =>
        refine ⟨by simp [stepOneInsn, hf1, hf2],
                by simp [stepOneInsn, hf1, hf2, hpc],
                by simp [stepOneInsn, hf1, hf2, hhal],
                by simp [stepOneInsn, hf1, hf2, hflt], ?_, ?_⟩
        · intro r hr
          simp only [stepOneInsn, hf1, hf2, ctStepAbstract] at hr ⊢
          by_cases hrd : r = dst
          · subst hrd
            rw [ctAbstract_setReg_eq, secrecy_join_pub_iff, secrecy_join_pub_iff] at hr
            have hfeq : some fl1 = some fl2 := by rw [← hf1, ← hf2]; exact hfl hr.1
            cases hfeq
            simp [updateReg_eq, hregs r hr.2.1, hregs src hr.2.2]
          · rw [ctAbstract_setReg_ne _ _ hrd] at hr
            simp [updateReg_ne _ _ hrd, hregs r hr]
        · intro hfpub
          simp only [stepOneInsn, hf1, hf2]
          rw [← hf1, ← hf2]
          exact hfl hfpub
  | jcc cc tgt =>
    simp only [ctInsnSafe, beq_iff_eq] at hsafe
    have hfeq : s1.flags = s2.flags := hfl hsafe
    cases hsf : s1.flags with
    | none => simp [stepOneInsn, hsf] at hnf1
    | some fl =>
      have hsf2 : s2.flags = some fl := hfeq.symm.trans hsf
      refine ⟨by simp [stepOneInsn, hsf, hsf2],
              by simp only [stepOneInsn, hsf, hsf2]; split <;> simp [hpc],
              by simp [stepOneInsn, hsf, hsf2, hhal],
              by simp [stepOneInsn, hsf, hsf2, hflt],
              by intro r hr; simp only [stepOneInsn, hsf, hsf2]; exact hregs r hr,
              by intro _; simp [stepOneInsn, hsf, hsf2]⟩
  | jmp tgt =>
    refine ⟨rfl, rfl, hhal, hflt, hregs, hfl⟩
  | load64 dst addrReg =>
    simp only [ctInsnSafe, beq_iff_eq] at hsafe
    have ha : s1.regs addrReg = s2.regs addrReg := hregs addrReg hsafe
    refine ⟨by simp [stepOneInsn, ha], by simp [stepOneInsn, hpc], hhal, hflt, ?_, hfl⟩
    intro r hr
    simp only [stepOneInsn, ctStepAbstract] at hr ⊢
    by_cases hrd : r = dst
    · subst hrd; rw [ctAbstract_setReg_eq] at hr; cases hr
    · rw [ctAbstract_setReg_ne _ _ hrd] at hr
      simp [updateReg_ne _ _ hrd, hregs r hr]
  | store64 addrReg valReg =>
    simp only [ctInsnSafe, beq_iff_eq] at hsafe
    have ha : s1.regs addrReg = s2.regs addrReg := hregs addrReg hsafe
    refine ⟨by simp [stepOneInsn, ha], by simp [stepOneInsn, hpc], hhal, hflt, hregs, hfl⟩
  | pushReg reg =>
    simp only [ctInsnSafe, beq_iff_eq] at hsafe
    have hsp : s1.regs .rsp = s2.regs .rsp := hregs .rsp hsafe
    refine ⟨by simp [stepOneInsn, hsp], by simp [stepOneInsn, hpc], hhal, hflt, ?_, hfl⟩
    intro r hr
    simp only [stepOneInsn, ctStepAbstract] at hr ⊢
    by_cases hrd : r = .rsp
    · subst hrd; simp [updateReg_eq, hsp]
    · rw [ctAbstract_setReg_ne _ _ hrd] at hr
      simp [updateReg_ne _ _ hrd, hregs r hr]
  | popReg reg =>
    simp only [ctInsnSafe, beq_iff_eq] at hsafe
    have hsp : s1.regs .rsp = s2.regs .rsp := hregs .rsp hsafe
    refine ⟨by simp [stepOneInsn, hsp], by simp [stepOneInsn, hpc], hhal, hflt, ?_, hfl⟩
    intro r hr
    simp only [stepOneInsn, ctStepAbstract] at hr ⊢
    by_cases hrd : r = reg
    · subst hrd; rw [ctAbstract_setReg_eq] at hr; cases hr
    · rw [ctAbstract_setReg_ne _ _ hrd] at hr
      by_cases hrsp : r = .rsp
      · subst hrsp; simp [updateReg_ne _ _ hrd, updateReg_eq, hsp]
      · rw [ctAbstract_setReg_ne _ _ hrsp] at hr
        simp [updateReg_ne _ _ hrd, updateReg_ne _ _ hrsp, hregs r hr]
  | ret =>
    refine ⟨rfl, hpc, rfl, hflt, hregs, hfl⟩

private theorem stepOneInsn_next_pc_in_succs {bpc : Nat} {ins : CoreInsn} {s : RtState}
    (hneRet : ins ≠ .ret) (hnf : (stepOneInsn bpc ins s).1.fault = false) :
    (stepOneInsn bpc ins s).1.pc ∈ insnSuccs s.pc ins := by
  cases ins with
  | ret => exact absurd rfl hneRet
  | jmp tgt => simp [stepOneInsn, insnSuccs]
  | jcc cc tgt =>
    cases hsf : s.flags with
    | none => simp [stepOneInsn, hsf] at hnf
    | some fl =>
      simp only [stepOneInsn, hsf, insnSuccs]
      split <;> simp
  | cmov cc dst src =>
    cases hsf : s.flags with
    | none => simp [stepOneInsn, hsf] at hnf
    | some fl => simp [stepOneInsn, hsf, insnSuccs]
  | _ => simp [stepOneInsn, insnSuccs]

private theorem checkCtTable_at {prog : List CoreInsn} {pubLabels : List RtSecrecyLabel}
    {tbl : List (Option CtAbstractState)} {pc : Nat} {abs : CtAbstractState}
    (hchk : checkCtTable prog pubLabels tbl = true)
    (hget : tbl[pc]? = some (some abs)) :
    ∃ ins, prog[pc]? = some ins ∧
      ctInsnSafe abs ins = true ∧
      ∀ succ ∈ insnSuccs pc ins,
        ∃ absSucc, tbl[succ]? = some (some absSucc) ∧ (ctStepAbstract abs ins).le absSucc = true := by
  simp only [checkCtTable, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
  have hlt : pc < tbl.length := by
    cases Nat.lt_or_ge pc tbl.length with
    | inl h => exact h
    | inr h => rw [List.getElem?_eq_none h] at hget; cases hget
  have hmem : pc ∈ List.range prog.length := List.mem_range.mpr (by omega)
  have hpc := hchk.2 pc hmem
  rw [hget] at hpc
  cases hi : prog[pc]? with
  | none => simp [hi] at hpc
  | some ins =>
    rw [hi] at hpc
    simp only [Bool.and_eq_true, List.all_eq_true] at hpc
    refine ⟨ins, rfl, hpc.1, ?_⟩
    intro succ hsucc
    have hs := hpc.2 succ hsucc
    cases hts : tbl[succ]? with
    | none => simp [hts] at hs
    | some opt =>
      cases opt with
      | none => simp [hts] at hs
      | some absSucc =>
        rw [hts] at hs
        exact ⟨absSucc, rfl, hs⟩

private theorem checkCtTable_lockstep {prog : List CoreInsn} {pubLabels : List RtSecrecyLabel}
    {tbl : List (Option CtAbstractState)}
    (hchk : checkCtTable prog pubLabels tbl = true) :
    ∀ {f1 f2 : Nat} {s1 s2 u1 u2 : RtState} {tr1 tr2 : List RtLeakEvent} {abs : CtAbstractState},
      (s1.halted = false → tbl[s1.pc]? = some (some abs)) →
      CtStatesAgree abs s1 s2 →
      execLogged prog f1 s1 = some (u1, tr1) →
      execLogged prog f2 s2 = some (u2, tr2) →
      tr1 = tr2 := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 s1 s2 u1 u2 tr1 tr2 abs _ hag h1 h2
    simp only [execLogged] at h1
    split at h1
    · rename_i hc; cases h1
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      have hh2 : s2.halted = true := hag.2.1.symm.trans hc.1
      have hf2 : s2.fault = false := hag.2.2.1.symm.trans hc.2
      cases f2 with
      | zero => simp [execLogged, hh2, hf2] at h2; exact h2.2.symm
      | succ f2' => simp [execLogged, hh2, hf2] at h2; exact h2.2.symm
    · cases h1
  | succ f1' ih =>
    intro f2 s1 s2 u1 u2 tr1 tr2 abs htbl hag h1 h2
    have hflt1 : s1.fault = false := execLogged_not_fault_init h1
    have hflt2 : s2.fault = false := hag.2.2.1.symm.trans hflt1
    by_cases hh1 : s1.halted = true
    · have hh2 : s2.halted = true := hag.2.1.symm.trans hh1
      simp only [execLogged, hflt1, hh1, Bool.false_eq_true, ↓reduceIte] at h1
      cases h1
      cases f2 with
      | zero => simp [execLogged, hh2, hflt2] at h2; exact h2.2.symm
      | succ f2' => simp [execLogged, hh2, hflt2] at h2; exact h2.2.symm
    · have hh1f : s1.halted = false := Bool.eq_false_iff.mpr hh1
      have hh2f : s2.halted = false := hag.2.1.symm.trans hh1f
      cases f2 with
      | zero => simp [execLogged, hh2f] at h2
      | succ f2' =>
        simp only [execLogged, hflt1, hh1f, Bool.false_eq_true, ↓reduceIte] at h1
        simp only [execLogged, hflt2, hh2f, Bool.false_eq_true, ↓reduceIte] at h2
        obtain ⟨ins, hget, hsafe, hsuccs⟩ := checkCtTable_at hchk (htbl hh1f)
        have hpcEq : s1.pc = s2.pc := hag.1
        have hst1 : stepInsn prog s1 = stepOneInsn (byteOffset prog s1.pc) ins s1 := by
          simp [stepInsn, hh1f, hflt1, hget]
        have hst2 : stepInsn prog s2 = stepOneInsn (byteOffset prog s1.pc) ins s2 := by
          simp [stepInsn, hh2f, hflt2, ← hpcEq, hget]
        rw [hst1] at h1
        rw [hst2] at h2
        cases hr1 : execLogged prog f1' (stepOneInsn (byteOffset prog s1.pc) ins s1).1 with
        | none => simp [hr1] at h1
        | some p1 =>
          rcases p1 with ⟨u1', rest1⟩
          simp only [hr1, Option.some.injEq, Prod.mk.injEq] at h1
          rcases h1 with ⟨rfl, rfl⟩
          cases hr2 : execLogged prog f2' (stepOneInsn (byteOffset prog s1.pc) ins s2).1 with
          | none => simp [hr2] at h2
          | some p2 =>
            rcases p2 with ⟨u2', rest2⟩
            simp only [hr2, Option.some.injEq, Prod.mk.injEq] at h2
            rcases h2 with ⟨rfl, rfl⟩
            have hnf1 : (stepOneInsn (byteOffset prog s1.pc) ins s1).1.fault = false :=
              execLogged_not_fault_init hr1
            have hnf2 : (stepOneInsn (byteOffset prog s1.pc) ins s2).1.fault = false :=
              execLogged_not_fault_init hr2
            obtain ⟨hevs, hagNext⟩ := ct_one_step_ni (byteOffset prog s1.pc) abs ins s1 s2 hsafe hag hnf1 hnf2
            rw [hevs]
            congr 1
            by_cases hret : ins = .ret
            · subst hret
              have hhNext1 : (stepOneInsn (byteOffset prog s1.pc) .ret s1).1.halted = true := rfl
              exact ih (fun hc => by rw [hhNext1] at hc; cases hc) hagNext hr1 hr2
            · have hmemSucc : (stepOneInsn (byteOffset prog s1.pc) ins s1).1.pc ∈ insnSuccs s1.pc ins :=
                stepOneInsn_next_pc_in_succs hret hnf1
              obtain ⟨absSucc, htblSucc, hle⟩ := hsuccs _ hmemSucc
              exact ih (fun _ => htblSucc) (ctStatesAgree_mono hle hagNext) hr1 hr2

/-- Public-input agreement predicate for two initial states under `pubLabels`. -/
def PublicInputsAgree (pubLabels : List RtSecrecyLabel) (s1 s2 : RtState) : Prop :=
  s1.pc = 0 ∧ s2.pc = 0 ∧
  s1.halted = false ∧ s2.halted = false ∧
  s1.fault = false ∧ s2.fault = false ∧
  (∀ r : Gpr, labelOfList pubLabels r = .pub → s1.regs r = s2.regs r)

/-- **Soundness of the Separate Constant-Time Validator (`validateOptimizedCt_sound`)**:
    If `validateOptimizedCt prog pubLabels = true`, then ANY two terminating runs of the
    final optimized program `prog` with equal public inputs emit **IDENTICAL** observable
    leakage traces (exact fetch byte PCs + branch outcomes + memory read/write addresses),
    regardless of arbitrary differences in secret registers, initial flags, or memory contents. -/
theorem validateOptimizedCt_sound {prog : List CoreInsn} {pubLabels : List RtSecrecyLabel}
    (hct : validateOptimizedCt prog pubLabels = true)
    {f1 f2 : Nat} {s1 s2 u1 u2 : RtState} {tr1 tr2 : List RtLeakEvent}
    (hpub : PublicInputsAgree pubLabels s1 s2)
    (hrun1 : execLogged prog f1 s1 = some (u1, tr1))
    (hrun2 : execLogged prog f2 s2 = some (u2, tr2)) :
    tr1 = tr2 := by
  unfold validateOptimizedCt at hct
  have hchk := hct
  simp only [checkCtTable, Bool.and_eq_true] at hct
  cases h0 : (computeCtTable prog pubLabels)[0]? with
  | none => simp [h0] at hct
  | some opt =>
    cases opt with
    | none => simp [h0] at hct
    | some abs0 =>
      rw [h0] at hct
      have hle0 : (CtAbstractState.init pubLabels).le abs0 = true := hct.1.2
      obtain ⟨hpc1, hpc2, hh1, hh2, hf1, hf2, hregs⟩ := hpub
      have hagInit : CtStatesAgree (CtAbstractState.init pubLabels) s1 s2 := by
        refine ⟨by rw [hpc1, hpc2], by rw [hh1, hh2], by rw [hf1, hf2], ?_, ?_⟩
        · intro r hr
          rw [ctAbstract_init_getReg] at hr
          exact hregs r hr
        · intro h; simp [CtAbstractState.init] at h
      have hag0 : CtStatesAgree abs0 s1 s2 := ctStatesAgree_mono hle0 hagInit
      exact checkCtTable_lockstep hchk (fun _ => by rw [hpc1]; exact h0) hag0 hrun1 hrun2

/-! ============================================================================
    SECTION 7: Concrete Programs, Fetch-Trace Divergence, and ALL 3 Gate Theorems
    ============================================================================ -/

/-- Entry secrecy labels: `rdi` (enc 7, first SysV arg) is `.sec`; `rsi` (enc 6) & `rsp` (enc 4)
    are `.pub`; all remaining registers default cleanly. -/
def secretRdiLabels : List RtSecrecyLabel :=
  [ .pub, .pub, .pub, .pub, .pub, .pub, .pub, .sec,
    .pub, .pub, .pub, .pub, .pub, .pub, .pub, .pub ]

/-- Concrete kernel using a 4-instruction shift-or rotation (`rotl64(rdi, 7)`), a 4-byte
    `shl rax, 1` (`C1`), a dead-flag `add rax, 0`, and a forward jump across the rewritten window
    (controlled by public `rsi`) to exercise jump-target relocation! -/
def sampleOrigProg : List CoreInsn :=
  [ .movRR .rax .rdi,          -- 0: rax := secret rdi
    .testSelf .rsi,            -- 1: test public flag rsi
    .jcc .eq 8,                -- 2: if rsi == 0, jump to index 8 (ret!)
    .movRR .r10 .rax,          -- 3: \
    .shlImm .rax 7,            -- 4:  | 4-insn shift-or rotate-left by 7 (14 bytes)
    .shrImm .r10 57,           -- 5:  | (scratch r10 dead after index 7!)
    .orRR .rax .r10,           -- 6: /
    .shlImm .rax 1,            -- 7: 4-byte shl rax, 1 (REX.W C1 /4 01)
    .addImm .rax 0#64,         -- 8: 4-byte dead-flag add rax, 0
    .ret ]                     -- 9: ret

/-- 3-step length-changing rewrite trace applying all three proved peephole rules:
    1. `ruleShiftOrToRol .rax .r10 7` at offset 3 (4 insns -> 1 insn; relocates `jcc` 8 -> 5!)
    2. `ruleShiftByOneCompact .rax` at offset 4 (4-byte `C1` -> 3-byte `D1`!)
    3. `ruleAddZeroElim .rax` at offset 5 (1 insn -> 0 insns; relocates `jcc` 5 -> 5 = `ret`!) -/
def sampleOptTrace : List RewriteStep :=
  [ ⟨3, ruleShiftOrToRol .rax .r10 7⟩,
    ⟨4, ruleShiftByOneCompact .rax⟩,
    ⟨5, ruleAddZeroElim .rax⟩ ]

/-- Expected final optimized program (10 insns / 35 B -> 6 insns / 20 B). -/
def sampleOptProg : List CoreInsn :=
  [ .movRR .rax .rdi,          -- 0 (byte 0)
    .testSelf .rsi,            -- 1 (byte 3)
    .jcc .eq 5,                -- 2 (byte 6) -> relocated to ret at index 5!
    .rolImm .rax 7,            -- 3 (byte 12, 4 B)
    .shlOneCompact .rax,       -- 4 (byte 16, 3 B)
    .ret ]                     -- 5 (byte 19, 1 B)

/-- Concrete initial state helper. -/
def mkInitState (regs : RegFile) (mem stack : Mem) : RtState :=
  { pc := 0, regs := regs, flags := none, mem := mem, stack := stack,
    halted := false, fault := false }

def zeroMem : Mem := fun _ => 0

def regsWith (rdiVal rsiVal : BitVec 64) : RegFile :=
  updateReg (updateReg (fun _ => 0#64) .rdi rdiVal) .rsi rsiVal

/-- Demonstration that length-changing rewrites alter fetch byte PCs between original and
    optimized programs (`trOrig ≠ trOpt`), confirming WHY constant-time must be checked as
    2-run non-interference on `optProg` rather than trace equality with `origProg`. -/
theorem length_changing_rewrite_differs_fetch_trace :
    ∃ s0 u1 u2 tr1 tr2,
      execLogged sampleOrigProg 20 s0 = some (u1, tr1) ∧
      execLogged sampleOptProg 20 s0 = some (u2, tr2) ∧
      u1.regs .rax = u2.regs .rax ∧
      tr1 ≠ tr2 := by
  refine ⟨mkInitState (regsWith 0x1234#64 1#64) zeroMem zeroMem,
    _, _, _, _, rfl, rfl, rfl, ?_⟩
  decide

/-- **Gate Theorem 1 (`gate_length_changing_rewrite_accepted`)**:
    A useful length-changing rewrite trace combining `ruleShiftOrToRol` (4 -> 1 insns, 14 -> 4 B),
    `ruleShiftByOneCompact` (4 B `C1` -> 3 B `D1`), and `ruleAddZeroElim` (1 -> 0 insns, 4 -> 0 B)
    with jump-target relocation PASSES:
    1. Deterministic trace replay (`replayTrace sampleOrigProg sampleOptTrace = some sampleOptProg`)
    2. Functional refinement (`∀ f s0 sf, ... → ∃ f' sf', execProg sampleOptProg f' s0 = some sf' ∧ FunctionalEquiv sf sf'`)
    3. Separate constant-time validation (`validateOptimizedCt sampleOptProg secretRdiLabels = true`,
       implying identical leakage traces for ANY two terminating runs with equal public inputs!)
    4. Resource check (`resourceNonRegression = true`, strictly fewer instructions `6 < 10` and bytes `20 < 35`)
    5. Layout check (`validateLayout sampleOptProg = true`). -/
theorem gate_length_changing_rewrite_accepted :
    replayTrace sampleOrigProg sampleOptTrace = some sampleOptProg ∧
    (∀ f s0 sf, s0.pc = 0 → s0.halted = false → s0.fault = false →
      execProg sampleOrigProg f s0 = some sf →
      ∃ f' sf', execProg sampleOptProg f' s0 = some sf' ∧ FunctionalEquiv sf sf') ∧
    validateOptimizedCt sampleOptProg secretRdiLabels = true ∧
    (∀ f1 f2 s1 s2 u1 u2 tr1 tr2,
      PublicInputsAgree secretRdiLabels s1 s2 →
      execLogged sampleOptProg f1 s1 = some (u1, tr1) →
      execLogged sampleOptProg f2 s2 = some (u2, tr2) →
      tr1 = tr2) ∧
    resourceNonRegression sampleOrigProg sampleOptProg = true ∧
    sampleOptProg.length < sampleOrigProg.length ∧
    programByteLen sampleOptProg < programByteLen sampleOrigProg ∧
    validateLayout sampleOptProg = true := by
  have hrep : replayTrace sampleOrigProg sampleOptTrace = some sampleOptProg := rfl
  have hct : validateOptimizedCt sampleOptProg secretRdiLabels = true := rfl
  have hsound : ∀ step ∈ sampleOptTrace, RuleLocalSound step.rule := by
    intro step hmem
    simp only [sampleOptTrace, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact ruleShiftOrToRol_sound .rax .r10 7 (by decide) (by decide) (by decide)
    · exact ruleShiftByOneCompact_sound .rax
    · exact ruleAddZeroElim_sound .rax
  refine ⟨hrep, ?_, hct, ?_, rfl, by decide, by decide, rfl⟩
  · intro f s0 sf hpc hh hf hexec
    exact replayTrace_sound hrep hsound hpc hh hf hexec
  · intro f1 f2 s1 s2 u1 u2 tr1 tr2 hpub hr1 hr2
    exact validateOptimizedCt_sound hct hpub hr1 hr2

/-- Original branchless constant-time identity kernel on secret `rdi`. -/
def origSecretIdProg : List CoreInsn :=
  [ .movRR .rax .rdi,
    .ret ]

/-- Functionally equivalent rewrite introducing a secret-dependent branch (`if rdi == 0 then 0 else rdi`). -/
def secretBranchOptProg : List CoreInsn :=
  [ .testSelf .rdi,
    .jcc .eq 4,
    .movRR .rax .rdi,
    .ret,
    .movImm .rax 0#64,
    .ret ]

/-- **Gate Theorem 2 (`gate_secret_branch_rewrite_rejected`)**:
    `secretBranchOptProg` is **100% functionally equivalent** to `origSecretIdProg` on ALL inputs,
    yet introducing a secret-dependent branch (`if secret == 0 then ...`):
    1. Passes CT on the original program (`validateOptimizedCt origSecretIdProg secretRdiLabels = true`),
    2. **FAILS** `validateOptimizedCt secretBranchOptProg secretRdiLabels = false`, AND
    3. Exhibits two concrete secret inputs (`rdi = 0` vs `rdi = 1`) with identical public inputs
       whose observable leakage traces DIFFER (`tr0 ≠ tr1`). -/
theorem gate_secret_branch_rewrite_rejected :
    (∀ (regs : RegFile) (mem stack : Mem),
      let s0 := mkInitState regs mem stack
      ∃ sf1 sf2,
        execProg origSecretIdProg 10 s0 = some sf1 ∧
        execProg secretBranchOptProg 10 s0 = some sf2 ∧
        FunctionalEquiv sf1 sf2) ∧
    validateOptimizedCt origSecretIdProg secretRdiLabels = true ∧
    validateOptimizedCt secretBranchOptProg secretRdiLabels = false ∧
    (∃ u0 u1 tr0 tr1,
      PublicInputsAgree secretRdiLabels
        (mkInitState (regsWith 0#64 0#64) zeroMem zeroMem)
        (mkInitState (regsWith 1#64 0#64) zeroMem zeroMem) ∧
      execLogged secretBranchOptProg 10 (mkInitState (regsWith 0#64 0#64) zeroMem zeroMem) = some (u0, tr0) ∧
      execLogged secretBranchOptProg 10 (mkInitState (regsWith 1#64 0#64) zeroMem zeroMem) = some (u1, tr1) ∧
      tr0 ≠ tr1) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · intro regs mem stack
    let s0 := mkInitState regs mem stack
    let sf1 : RtState := { s0 with pc := 1, regs := updateReg regs .rax (regs .rdi), halted := true }
    have h1 : execProg origSecretIdProg 10 s0 = some sf1 := rfl
    by_cases hz : regs .rdi = 0#64
    · let sf2 : RtState :=
        { s0 with pc := 5, regs := updateReg regs .rax 0#64,
                  flags := some (flagsOfTest (regs .rdi)), halted := true }
      have h2 : execProg secretBranchOptProg 10 s0 = some sf2 := by
        simp [execProg, execLogged, stepInsn, stepOneInsn, s0, sf2, mkInitState,
          secretBranchOptProg, flagsOfTest, evalCond, hz]
      refine ⟨sf1, sf2, h1, h2, ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩⟩
      · simp [sf1, sf2, hz]
      · intro r hr
        have hne : r ≠ .rax := by cases r <;> simp [Gpr.isSysVPreserved] at hr ⊢
        simp [sf1, sf2, updateReg_ne _ _ hne]
    · have hbeq : (regs .rdi == 0#64) = false := beq_false_of_ne hz
      let sf2 : RtState :=
        { s0 with pc := 3, regs := updateReg regs .rax (regs .rdi),
                  flags := some (flagsOfTest (regs .rdi)), halted := true }
      have h2 : execProg secretBranchOptProg 10 s0 = some sf2 := by
        simp [execProg, execLogged, stepInsn, stepOneInsn, s0, sf2, mkInitState,
          secretBranchOptProg, flagsOfTest, evalCond, hbeq]
      refine ⟨sf1, sf2, h1, h2, ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩⟩
  · refine ⟨_, _, _, _, ?_, rfl, rfl, by decide⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro r hr
    cases r <;> first | rfl | (simp [labelOfList, secretRdiLabels, Gpr.enc] at hr)

/-- Original branchless constant-time masked-bit kernel (`rax := rdi &&& 1`). -/
def origSecretBitProg : List CoreInsn :=
  [ .movImm .rax 1#64,
    .andRR .rax .rdi,
    .ret ]

/-- Functionally equivalent rewrite replacing direct bitmask with a secret-indexed 8-byte-aligned
    memory table lookup (`rax := mem[(rdi &&& 1) <<< 3]`). -/
def secretAddrOptProg : List CoreInsn :=
  [ .movImm .rax 1#64,
    .andRR .rax .rdi,
    .shlImm .rax 3,
    .load64 .rax .rax,
    .ret ]

/-- **Gate Theorem 3 (`gate_secret_addr_rewrite_rejected`)**:
    Under the 8-byte-aligned lookup-table invariant
    `readMem64Le mem ((1#64 &&& regs .rdi) <<< 3) = 1#64 &&& regs .rdi` (concretely satisfiable
    by storing `0` at `[0..8)` and `1` at `[8..16)`), `secretAddrOptProg` is **100% functionally
    equivalent** to `origSecretBitProg`, yet introducing a secret-dependent memory address:
    1. Passes CT on the original program (`validateOptimizedCt origSecretBitProg secretRdiLabels = true`),
    2. **FAILS** `validateOptimizedCt secretAddrOptProg secretRdiLabels = false`, AND
    3. Exhibits two concrete secret inputs (`rdi = 0` vs `rdi = 1`) with identical public inputs
       whose observable memory-address leakage traces DIFFER (`tr0 ≠ tr1`). -/
theorem gate_secret_addr_rewrite_rejected :
    (∀ (regs : RegFile) (mem stack : Mem),
      readMem64Le mem ((1#64 &&& regs .rdi) <<< 3) = 1#64 &&& regs .rdi →
      let s0 := mkInitState regs mem stack
      ∃ sf1 sf2,
        execProg origSecretBitProg 10 s0 = some sf1 ∧
        execProg secretAddrOptProg 10 s0 = some sf2 ∧
        FunctionalEquiv sf1 sf2) ∧
    validateOptimizedCt origSecretBitProg secretRdiLabels = true ∧
    validateOptimizedCt secretAddrOptProg secretRdiLabels = false ∧
    (∃ u0 u1 tr0 tr1,
      PublicInputsAgree secretRdiLabels
        (mkInitState (regsWith 0#64 0#64) zeroMem zeroMem)
        (mkInitState (regsWith 1#64 0#64) zeroMem zeroMem) ∧
      execLogged secretAddrOptProg 10 (mkInitState (regsWith 0#64 0#64) zeroMem zeroMem) = some (u0, tr0) ∧
      execLogged secretAddrOptProg 10 (mkInitState (regsWith 1#64 0#64) zeroMem zeroMem) = some (u1, tr1) ∧
      tr0 ≠ tr1) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · intro regs mem stack htbl
    let s0 := mkInitState regs mem stack
    let r1 := updateReg regs .rax 1#64
    let r2 := updateReg r1 .rax (r1 .rax &&& r1 .rdi)
    let r3 := updateReg r2 .rax (r2 .rax <<< 3)
    let r4 := updateReg r3 .rax (readMem64Le mem (r3 .rax))
    let sf1 : RtState := { s0 with pc := 2, regs := r2, flags := none, halted := true }
    let sf2 : RtState := { s0 with pc := 4, regs := r4, flags := none, halted := true }
    refine ⟨sf1, sf2, rfl, rfl, ⟨rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩⟩
    · have hneRdi : Gpr.rdi ≠ Gpr.rax := by decide
      simp [sf1, sf2, r4, r3, r2, r1, updateReg_eq, updateReg_ne _ _ hneRdi, htbl]
    · intro r hr
      have hne : r ≠ .rax := by cases r <;> simp [Gpr.isSysVPreserved] at hr ⊢
      simp [sf1, sf2, r4, r3, r2, updateReg_ne _ _ hne]
  · refine ⟨_, _, _, _, ?_, rfl, rfl, by decide⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro r hr
    cases r <;> first | rfl | (simp [labelOfList, secretRdiLabels, Gpr.enc] at hr)

/-! ### Fail-Closed Side-Condition Negative Controls -/

/-- Negative control: a jump landing strictly inside `[1, 5)` (at index 2) rejects `ruleShiftOrToRol`. -/
def interiorJumpProg : List CoreInsn :=
  [ .jmp 2,
    .movRR .r10 .rax,
    .shlImm .rax 7,
    .shrImm .r10 57,
    .orRR .rax .r10,
    .ret ]

theorem neg_interior_jump_target_rejected :
    applyRule interiorJumpProg 1 (ruleShiftOrToRol .rax .r10 7) = none := rfl

/-- Negative control: `add rax, 0` followed by `jcc` (flags live!) rejects `ruleAddZeroElim`. -/
def liveFlagsProg : List CoreInsn :=
  [ .testSelf .rsi,
    .addImm .rax 0#64,
    .jcc .eq 3,
    .ret ]

theorem neg_live_flags_add_zero_rejected :
    applyRule liveFlagsProg 1 (ruleAddZeroElim .rax) = none := rfl

/-- Negative control: `r10` read after the rotate window rejects `ruleShiftOrToRol`. -/
def liveScratchProg : List CoreInsn :=
  [ .movRR .r10 .rax,
    .shlImm .rax 7,
    .shrImm .r10 57,
    .orRR .rax .r10,
    .addRR .rax .r10,
    .ret ]

theorem neg_live_scratch_reg_shift_or_rejected :
    applyRule liveScratchProg 0 (ruleShiftOrToRol .rax .r10 7) = none := rfl

/-- Negative control: adjusting the stack pointer (`add rsp, -4096`) is rejected by
    `isStraightLineWindow` (`= false`), so stack-allocating rewrites can never sneak into
    straight-line pure windows. -/
theorem neg_rsp_addImm_not_straightLineWindow :
    isStraightLineWindow [.addImm .rsp (BitVec.ofInt 64 (-4096))] = false := rfl

end NobleRewriteTrace

#print axioms NobleRewriteTrace.straightLinePure_preserves_rsp
#print axioms NobleRewriteTrace.straightLineWindow_preserves_rsp
#print axioms NobleRewriteTrace.ruleShiftOrToRol_sound
#print axioms NobleRewriteTrace.ruleShiftByOneCompact_sound
#print axioms NobleRewriteTrace.ruleAddZeroElim_sound
#print axioms NobleRewriteTrace.applyRule_sound
#print axioms NobleRewriteTrace.replayTrace_sound
#print axioms NobleRewriteTrace.validateOptimizedCt_sound
#print axioms NobleRewriteTrace.length_changing_rewrite_differs_fetch_trace
#print axioms NobleRewriteTrace.gate_length_changing_rewrite_accepted
#print axioms NobleRewriteTrace.gate_secret_branch_rewrite_rejected
#print axioms NobleRewriteTrace.gate_secret_addr_rewrite_rejected
#print axioms NobleRewriteTrace.neg_interior_jump_target_rejected
#print axioms NobleRewriteTrace.neg_live_flags_add_zero_rejected
#print axioms NobleRewriteTrace.neg_live_scratch_reg_shift_or_rejected
#print axioms NobleRewriteTrace.neg_rsp_addImm_not_straightLineWindow

