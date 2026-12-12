/-
  NobleCtCfgEdge.lean
  ===================
  Instruction-local CFG facts for the relative CT checker `checkCtCfg`:

  1. `ctCfg_fetch`: every PC that has an abstract invariant in `inv` and lies under a
     successfully checked program also decodes to an instruction whose abstract transfer
     succeeds and whose successor edges are checked against `inv`.
  2. `ctNonCall_edge`: two runs of the *same* non-call instruction from the same next PC
     (a) reach the same PC and halted flag, using the caller-supplied agreement on the
     condition flags only for the `jcc` gate, and (b) the successor taint is below the
     invariant recorded at that PC.

  These are purely syntactic/abstract facts about `stepRANonCall`, `ctStepInst` and
  `ctSuccOk`; they do not by themselves assert timing or leak-freedom of any program.
-/

import NobleWholeProtocolCryptoByteProof

namespace NobleWholeProtocolCryptoByteProof

open NobleMemSem (MemRange)
open X86_64RegAllocSem (X86Inst Gpr CondCode applyRel32 evalCond)
open X86_64RegAllocLinkedSem (LinkedX86Inst RALinkedState stepRANonCall
  decodeLinkedAt encodeLinkedInst)

set_option maxHeartbeats 4000000

/-! ### `ctCfg_fetch`: the checked CFG walk exposes an instruction and its edges -/

private theorem checkCtCfgAux_fetch (fullInv : List (Nat × CtTaint)) (verdicts : List Nat)
    (calls : Bool) :
    ∀ (prog : List LinkedX86Inst) (walk : List (Nat × CtTaint)) (pc q : Nat)
      (t : CtTaint) (image : List UInt8),
      checkCtCfgAux fullInv verdicts calls pc prog walk = true →
      decodeLinkedProgAt image pc prog →
      lookupCtInv walk q = some t →
      ∃ inst next post, decodeLinkedAt image q = some (inst, next) ∧
        ctStepInst inst t (verdicts.contains q) calls = some post ∧
        ctSuccOk fullInv inst next post = true := by
  intro prog
  induction prog with
  | nil =>
    intro walk pc q t image hchk hdec hlook
    cases walk with
    | nil => simp [lookupCtInv] at hlook
    | cons hd tl =>
      obtain ⟨p, u⟩ := hd
      simp [checkCtCfgAux] at hchk
  | cons i rest ih =>
    intro walk pc q t image hchk hdec hlook
    cases walk with
    | nil => simp [checkCtCfgAux] at hchk
    | cons hd tl =>
      obtain ⟨p, u⟩ := hd
      simp only [checkCtCfgAux] at hchk
      split at hchk
      · simp at hchk
      · rename_i hne
        have hp : p = pc := by simpa using hne
        split at hchk
        · simp at hchk
        · rename_i post hstep
          rw [Bool.and_eq_true] at hchk
          obtain ⟨hedge, hrec⟩ := hchk
          obtain ⟨hdecHead, hdecTail⟩ := hdec
          simp only [lookupCtInv] at hlook
          split at hlook
          · rename_i hq
            have hq' : q = pc := by
              have hpq : p = q := by simpa using hq
              omega
            cases hlook
            rw [hq']
            exact ⟨i, pc + (encodeLinkedInst i).length, post, hdecHead, hstep, hedge⟩
          · exact ih tl (pc + (encodeLinkedInst i).length) q t image hrec hdecTail hlook

/-- Any PC carrying an abstract invariant inside a successfully checked CFG decodes to the
program's own instruction, whose abstract transfer and successor-edge checks both pass. -/
theorem ctCfg_fetch {prog : List LinkedX86Inst} {inv : List (Nat × CtTaint)}
    {entry : CtTaint} {verdicts : List Nat} {calls : Bool} {image : List UInt8}
    {pc : Nat} {t : CtTaint}
    (cfg : checkCtCfg prog inv entry verdicts calls = true)
    (decoded : decodeLinkedProgAt image 0 prog)
    (atPC : lookupCtInv inv pc = some t) :
    ∃ inst next post, decodeLinkedAt image pc = some (inst, next) ∧
      ctStepInst inst t (verdicts.contains pc) calls = some post ∧
      ctSuccOk inv inst next post = true := by
  unfold checkCtCfg at cfg
  split at cfg
  · rw [Bool.and_eq_true] at cfg
    exact checkCtCfgAux_fetch _ verdicts calls prog _ 0 pc t image cfg.2 decoded atPC
  · simp at cfg

/-! ### `ctNonCall_edge`: two non-call steps of the same instruction agree on control
    and expose the abstract successor edge -/

private theorem ctNonCall_assemble {a b x y : RALinkedState} {next : Nat}
    {inv : List (Nat × CtTaint)} {post : CtTaint}
    (hxp : x.pc = next) (hyp : y.pc = next)
    (hxh : x.halted = a.halted) (hyh : y.halted = b.halted)
    (la : a.halted = false) (lb : b.halted = false)
    (hl : ∃ u, lookupCtInv inv next = some u ∧ post.le u = true) :
    x.pc = y.pc ∧ x.halted = y.halted ∧
      (x.halted = false → ∃ u, lookupCtInv inv x.pc = some u ∧ post.le u = true) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hxp, hyp]
  · rw [hxh, hyh, la, lb]
  · intro _
    rw [hxp]
    exact hl

set_option maxHeartbeats 4000000 in
/-- Two runs of the same non-call instruction from the same next PC reach the same PC and
halted flag; the only state-dependent control decision (`jcc`) uses the supplied agreement on
the condition, and the surviving PC inherits the checked abstract invariant. -/
theorem ctNonCall_edge {rr wr : List MemRange} {a b x y : RALinkedState}
    {inst : LinkedX86Inst} {post : CtTaint} {next : Nat} {inv : List (Nat × CtTaint)}
    (la : a.halted = false) (lb : b.halted = false)
    (ha : stepRANonCall rr wr inst a next = some x)
    (hb : stepRANonCall rr wr inst b next = some y)
    (branch : ∀ cc rel, inst = .base (.jccRel32 cc rel) →
      evalCond cc a.flags = evalCond cc b.flags)
    (ok : ctSuccOk inv inst next post = true) :
    x.pc = y.pc ∧ x.halted = y.halted ∧
      (x.halted = false → ∃ u, lookupCtInv inv x.pc = some u ∧ post.le u = true) := by
  cases inst
  case callRel32 r => simp [stepRANonCall] at ha
  case base inst0 =>
    cases inst0
    case ret =>
      simp only [stepRANonCall] at ha hb
      cases ha; cases hb
      refine ⟨rfl, rfl, ?_⟩
      intro hx
      simp at hx
    case jmpRel32 rel =>
      simp only [stepRANonCall] at ha hb
      cases ht : applyRel32 next rel with
      | none => rw [ht] at ha; simp at ha
      | some tgt =>
        rw [ht] at ha hb
        cases ha; cases hb
        refine ⟨rfl, ?_, ?_⟩
        · rw [la, lb]
        · intro _
          simp only [ctSuccOk, ht] at ok
          split at ok
          · contradiction
          · rename_i u heq
            exact ⟨u, heq, ok⟩
    case jccRel32 cc rel =>
      simp only [stepRANonCall] at ha hb
      have hcond := branch cc rel rfl
      cases ea : evalCond cc a.flags
      · have eb : evalCond cc b.flags = false := by rw [← hcond]; exact ea
        rw [ea] at ha; simp only [Bool.false_eq_true, ↓reduceIte] at ha
        rw [eb] at hb; simp only [Bool.false_eq_true, ↓reduceIte] at hb
        cases ha; cases hb
        refine ⟨rfl, ?_, ?_⟩
        · rw [la, lb]
        · intro _
          cases ht : applyRel32 next rel with
          | none =>
            simp only [ctSuccOk, ht] at ok
            simp at ok
          | some tgt =>
            simp only [ctSuccOk, ht, Bool.and_eq_true] at ok
            obtain ⟨okFall, _⟩ := ok
            split at okFall
            · contradiction
            · rename_i u heq
              exact ⟨u, heq, okFall⟩
      · have eb : evalCond cc b.flags = true := by rw [← hcond]; exact ea
        rw [ea] at ha; simp only [↓reduceIte] at ha
        rw [eb] at hb; simp only [↓reduceIte] at hb
        cases ht : applyRel32 next rel with
        | none => rw [ht] at ha; simp at ha
        | some tgt =>
          rw [ht] at ha hb
          cases ha; cases hb
          refine ⟨rfl, ?_, ?_⟩
          · rw [la, lb]
          · intro _
            simp only [ctSuccOk, ht, Bool.and_eq_true] at ok
            obtain ⟨_, okJump⟩ := ok
            split at okJump
            · contradiction
            · rename_i u heq
              exact ⟨u, heq, okJump⟩
    all_goals
      (simp only [stepRANonCall] at ha hb
       all_goals (repeat' (split at ha))
       all_goals (try contradiction)
       all_goals (repeat' (split at hb))
       all_goals (try contradiction)
       all_goals (cases ha)
       all_goals (cases hb)
       all_goals (refine ctNonCall_assemble rfl rfl rfl rfl la lb ?_)
       all_goals (simp only [ctSuccOk] at ok)
       all_goals (split at ok)
       all_goals (try contradiction)
       all_goals (rename_i u heq; exact ⟨u, heq, ok⟩))
  all_goals
    (simp only [stepRANonCall] at ha hb
     all_goals (repeat' (split at ha))
     all_goals (try contradiction)
     all_goals (repeat' (split at hb))
     all_goals (try contradiction)
     all_goals (cases ha)
     all_goals (cases hb)
     all_goals (refine ctNonCall_assemble rfl rfl rfl rfl la lb ?_)
     all_goals (simp only [ctSuccOk] at ok)
     all_goals (split at ok)
     all_goals (try contradiction)
     all_goals (rename_i u heq; exact ⟨u, heq, ok⟩))

#print axioms ctCfg_fetch
#print axioms ctNonCall_edge

end NobleWholeProtocolCryptoByteProof
