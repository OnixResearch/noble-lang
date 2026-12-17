import NobleNativeSrc
import NobleRegionBridge

/-!
# Sound Verification Condition Generator (`vcGen`) for `@post` / `@inv` Annotated NSSA

Pure Lean 4.35 formal proof (`0 sorryAx`, `0` native `bv_decide`/`native_decide` axioms —
strictly `⊆ ["propext", "Classical.choice", "Quot.sound"]`, strict 8 MiB `nanoda_bin` +
`con-ron --verified --jobs=1` + `leanchecker-paranoid --fresh`).

## Structure
1. **Shared VC Generator (`AnnStmt`, `AnnProg`, `eraseAnn`, `wpStmt`, `vcStmt`, `vcGen`):**
   - Mirrors `NobleBoundedBreakSem.SWBreakStmt` with explicit loop invariants `@inv` on `forLoop`.
   - Generates weakest-precondition entry, loop-preservation, and loop-exit verification conditions
     supporting straight-line assignments, loads/stores, conditionals, `breakIf`, nested loops,
     and full memory access-safety (`g.ok = true`).
   - Proves `vcGen_sound` and `vcGen_sound_entry` ONCE for all annotated NSSA programs.
2. **Shared Automation & Bridge Connectors (`store_u8_byte_*`, `roOutCall_*`,
   `vcGen_to_region_run`, `vcGen_to_bridge_spec_verified`):**
   - Reusable byte-store and two-region `(ro, out)` call-contract helpers.
   - Generic theorem lifting ANY `vcGen`-certified program + `validateBound` + `BridgeProgramClass`
     directly to `spec_verified` over both `NobleRegionMachine` and `X86_64RegAllocLinkedSem`
     (`ExecRALinkedStrictFlags` and `ExecRALinked`).
3. **Matched `mem_fill` Instantiation (`fixtures/pilot/mem_fill_annotated.nssa`):**
   - Same looping kernel (`memFillAnnProg.erase = NoblePilot.MemFill.source` by `rfl`),
     same behavioral spec (`NoblePilot.MemFill.memFillSpec`), same input domain, and same
     end-to-end `spec_verified` guarantees as `NobleMemFillComplete.mem_fill_run` +
     `NobleRegionBridge.bridge_promote_mem_fill`, derived strictly from `vcGen_sound` (never
     calling the manual `mem_fill_run` proof).
4. **Fail-Closed Negative Controls (`neg_wrong_invariant_vc_unprovable`,
   `neg_wrong_post_vc_unprovable`):**
   - Proves that weakened/broken `@inv` or false `@post` annotations yield concretely falsifiable
     VCs (`∃ e m g, ...` and `¬ AllVCs (vcGen ...)`).
-/
set_option autoImplicit false

namespace NobleNssaVcGen

open X86_64ScalarSuperoptSem X86_64RegAllocSem NobleNative NobleNative.Refine
open NobleMemSem (memFramePreserved)
open NobleBoundedBreakSem (SWBreakStmt SWBreakProg LoopCtrl evalSWBreakProg)
open X86_64CallLinkSem (readLoadWidth LoadWidth evalScalarBinOp)
open X86_64StoreWorldSem (World writeStoreWidth StoreWidth MemRegionClass)
open X86_64RegAllocLinkedSem (RAHavoc ExecRALinked unifiedToHeapMem)
open X86_64FlagSafety.RegAllocLinked (ExecRALinkedStrictFlags)
open NobleRegionBridge (BridgeProgramClass regionsReadable regionsWritable mkBridgeEntryState
  bridge_transfer)

/-! ============================================================================
    SECTION 1: Annotated NSSA AST, Weakest Precondition (`wpStmt`) & `vcGen`
    ============================================================================ -/

/-- State predicate over NSSA evaluation state `(env, world, ghost)`. -/
abbrev StatePred := SEnv → World → Gh → Prop

/-- Loop invariant indexed by current iteration count `k : Nat`. -/
abbrev LoopInv := Nat → StatePred

/-- Annotated NSSA statement mirroring `SWBreakStmt`, attaching an explicit `@inv`
loop invariant to every `forLoop`. -/
inductive AnnStmt where
  | nop
  | setConst (dst : Nat) (imm : W)
  | copy (dst src : Nat)
  | binOp (op : X86_64CallLinkSem.ScalarBinOp) (dst lhs rhs : Nat)
  | load (rc : MemRegionClass) (lw : LoadWidth) (dst base idx : Nat)
  | store (rc : MemRegionClass) (sw : StoreWidth) (base idx val : Nat)
  | ifNz (cond : Nat) (t e : AnnStmt)
  | forLoop (countSlot iterSlot : Nat) (inv : LoopInv) (body : AnnStmt)
  | breakIf (condSlot : Nat)
  | pair (s1 s2 : AnnStmt)

/-- Erase loop-invariant annotations to recover the exact executable `SWBreakStmt`. -/
def eraseAnn : AnnStmt → SWBreakStmt
  | .nop => .nop
  | .setConst d v => .setConst d v
  | .copy d s => .copy d s
  | .binOp op d x y => .binOp op d x y
  | .load rc lw d b i => .load rc lw d b i
  | .store rc sw b i v => .store rc sw b i v
  | .ifNz c t e => .ifNz c (eraseAnn t) (eraseAnn e)
  | .forLoop cnt it _ body => .forLoop cnt it (eraseAnn body)
  | .breakIf c => .breakIf c
  | .pair s1 s2 => .pair (eraseAnn s1) (eraseAnn s2)

/-- Structural predicate testing whether an annotated statement contains any `forLoop`. -/
def hasLoop : AnnStmt → Bool
  | .nop | .setConst _ _ | .copy _ _ | .binOp _ _ _ _
  | .load _ _ _ _ _ | .store _ _ _ _ _ | .breakIf _ => false
  | .ifNz _ t e => hasLoop t || hasLoop e
  | .forLoop _ _ _ _ => true
  | .pair s1 s2 => hasLoop s1 || hasLoop s2

/-- Annotated NSSA program mirroring `SWBreakProg`. -/
structure AnnProg where
  numSlots : Nat
  frameBytes : Nat
  retSlot : Nat
  body : AnnStmt

/-- Recover the underlying executable `SWBreakProg` by erasing `@inv` annotations. -/
def AnnProg.erase (p : AnnProg) : SWBreakProg :=
  ⟨p.numSlots, p.frameBytes, p.retSlot, eraseAnn p.body⟩

/-- Conjunction of all generated verification conditions. -/
def AllVCs : List Prop → Prop
  | [] => True
  | v :: vs => v ∧ AllVCs vs

theorem allVCs_append {xs ys : List Prop} :
    AllVCs (xs ++ ys) ↔ AllVCs xs ∧ AllVCs ys := by
  induction xs with
  | nil => simp [AllVCs]
  | cons x xs ih =>
    simp only [List.cons_append, AllVCs, ih, and_assoc]

/-- Backward weakest-precondition transformer for `AnnStmt` given normal continuation `Q`
and early-break continuation `B`. -/
def wpStmt (a : Call) : AnnStmt → StatePred → StatePred → StatePred
  | .nop, Q, _ => Q
  | .setConst d v, Q, _ => fun e w g => Q (X86_64CallLinkSem.updateSlot e d v) w g
  | .copy d s, Q, _ => fun e w g => Q (X86_64CallLinkSem.updateSlot e d (e s)) w g
  | .binOp op d x y, Q, _ =>
    fun e w g => Q (X86_64CallLinkSem.updateSlot e d (evalScalarBinOp op (e x) (e y))) w g
  | .load rc lw d b i, Q, _ =>
    fun e w g =>
      Q (X86_64CallLinkSem.updateSlot e d (readLoadWidth w.mem (e b + e i) lw))
        w (g.load a rc (e b + e i) lw.byteWidth)
  | .store rc sw b i v, Q, _ =>
    fun e w g =>
      Q e { mem := writeStoreWidth w.mem (e b + e i) sw (e v) }
        (g.store a rc (e b + e i) sw.byteWidth)
  | .ifNz c t e, Q, B =>
    fun env w g =>
      ((env c != 0#64) = true → wpStmt a t Q B env w g) ∧
      ((env c != 0#64) = false → wpStmt a e Q B env w g)
  | .forLoop cnt it inv _, _, _ =>
    fun env w g =>
      cnt ≠ it ∧ inv 0 (X86_64CallLinkSem.updateSlot env it 0#64) w g
  | .breakIf c, Q, B =>
    fun env w g =>
      ((env c != 0#64) = true → B env w g) ∧
      ((env c != 0#64) = false → Q env w g)
  | .pair s1 s2, Q, B =>
    wpStmt a s1 (wpStmt a s2 Q B) B

/-- Side verification conditions collected from every `forLoop` inside `AnnStmt`:
1. Inductive preservation VC for each iteration `k < (e cnt).toNat` (establishing
   `e1 cnt = e cnt` and `inv (k + 1)` on `.cont`, or `Q` on `.brk`).
2. Loop exit VC (`inv (e cnt).toNat` implies continuation `Q`).
3. Nested loop VCs whenever `hasLoop body = true`. -/
def vcStmt (a : Call) : AnnStmt → StatePred → StatePred → List Prop
  | .nop, _, _ | .setConst _ _, _, _ | .copy _ _, _, _ | .binOp _ _ _ _, _, _
  | .load _ _ _ _ _, _, _ | .store _ _ _ _ _, _, _ | .breakIf _, _, _ => []
  | .ifNz _ t e, Q, B => vcStmt a t Q B ++ vcStmt a e Q B
  | .pair s1 s2, Q, B => vcStmt a s1 (wpStmt a s2 Q B) B ++ vcStmt a s2 Q B
  | .forLoop cnt it inv body, Q, _ =>
    let bodyQ : Nat → W → StatePred := fun k cntVal e1 m1 g1 =>
      e1 cnt = cntVal ∧
      inv (k + 1) (X86_64CallLinkSem.updateSlot e1 it (BitVec.ofNat 64 k + 1#64)) m1 g1
    let core : List Prop :=
      [ (∀ k e m g, k < (e cnt).toNat → inv k e m g →
          wpStmt a body (bodyQ k (e cnt)) Q e m g),
        (∀ e m g, inv (e cnt).toNat e m g → Q e m g) ]
    if hasLoop body then
      core ++ [ ∀ k cntVal, AllVCs (vcStmt a body (bodyQ k cntVal) Q) ]
    else
      core

private theorem vcStmt_of_noLoop (a : Call) :
    ∀ (s : AnnStmt), hasLoop s = false → ∀ (Q B : StatePred), vcStmt a s Q B = []
  | .nop, _, _, _ | .setConst _ _, _, _, _ | .copy _ _, _, _, _ | .binOp _ _ _ _, _, _, _
  | .load _ _ _ _ _, _, _, _ | .store _ _ _ _ _, _, _, _ | .breakIf _, _, _, _ => rfl
  | .ifNz _ t e, h, Q, B => by
    simp only [hasLoop, Bool.or_eq_false_iff] at h
    simp only [vcStmt, vcStmt_of_noLoop a t h.1 Q B, vcStmt_of_noLoop a e h.2 Q B, List.append_nil]
  | .pair s1 s2, h, Q, B => by
    simp only [hasLoop, Bool.or_eq_false_iff] at h
    simp only [vcStmt, vcStmt_of_noLoop a s1 h.1 _ B, vcStmt_of_noLoop a s2 h.2 Q B, List.append_nil]
  | .forLoop _ _ _ _, h, _, _ => by simp [hasLoop] at h

/-- Program-level Verification Condition Generator (`vcGen`):
Given call contract `a`, annotated program `p`, precondition `pre`, and postcondition `post`,
returns the complete list of verification conditions:
- Entry VC: `∀ e w g, pre e w g → wpStmt a p.body Q (fun _ _ _ => False) e w g`,
- Plus every loop VC collected by `vcStmt a p.body Q (fun _ _ _ => False)`,
where `Q e w g := g.ok = true ∧ post (e p.retSlot) e w g`. -/
def vcGen (a : Call) (p : AnnProg) (pre : StatePred) (post : W → StatePred) : List Prop :=
  let Q : StatePred := fun e w g => g.ok = true ∧ post (e p.retSlot) e w g
  let B : StatePred := fun _ _ _ => False
  (∀ e w g, pre e w g → wpStmt a p.body Q B e w g) :: vcStmt a p.body Q B

/-- Structural soundness of `wpStmt` + `vcStmt` for every `AnnStmt` constructor. -/
theorem wpStmt_sound (a : Call) :
    ∀ (s : AnnStmt) (Q B : StatePred),
      AllVCs (vcStmt a s Q B) →
      ∀ env w g, wpStmt a s Q B env w g →
        let r := evalG a (eraseAnn s) env w g
        (r.2.2.1 = .cont → Q r.1 r.2.1 r.2.2.2) ∧
        (r.2.2.1 = .brk → B r.1 r.2.1 r.2.2.2)
  | .nop, _, _, _, _, _, _, hwp => ⟨fun _ => hwp, fun h => by cases h⟩
  | .setConst _ _, _, _, _, _, _, _, hwp => ⟨fun _ => hwp, fun h => by cases h⟩
  | .copy _ _, _, _, _, _, _, _, hwp => ⟨fun _ => hwp, fun h => by cases h⟩
  | .binOp _ _ _ _, _, _, _, _, _, _, hwp => ⟨fun _ => hwp, fun h => by cases h⟩
  | .load _ _ _ _ _, _, _, _, _, _, _, hwp => ⟨fun _ => hwp, fun h => by cases h⟩
  | .store _ _ _ _ _, _, _, _, _, _, _, hwp => ⟨fun _ => hwp, fun h => by cases h⟩
  | .breakIf c, Q, B, _, env, w, g, hwp => by
    simp only [eraseAnn, evalG]
    by_cases hc : (env c != 0#64) = true
    · simp only [hc, ↓reduceIte]
      exact ⟨fun h => (by cases h), fun _ => hwp.1 hc⟩
    · have hcf : (env c != 0#64) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ => hwp.2 hcf, fun h => (by cases h)⟩
  | .ifNz c t e, Q, B, hvcs, env, w, g, hwp => by
    simp only [vcStmt, allVCs_append] at hvcs
    simp only [eraseAnn, evalG]
    by_cases hc : (env c != 0#64) = true
    · simp only [hc, ↓reduceIte]
      exact wpStmt_sound a t Q B hvcs.1 env w g (hwp.1 hc)
    · have hcf : (env c != 0#64) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      exact wpStmt_sound a e Q B hvcs.2 env w g (hwp.2 hcf)
  | .pair s1 s2, Q, B, hvcs, env, w, g, hwp => by
    simp only [vcStmt, allVCs_append] at hvcs
    have ih1 := wpStmt_sound a s1 (wpStmt a s2 Q B) B hvcs.1 env w g hwp
    simp only [eraseAnn, evalG]
    rcases hr1 : evalG a (eraseAnn s1) env w g with ⟨e1, w1, c1, g1⟩
    rw [hr1] at ih1
    dsimp only at ih1
    cases c1 with
    | brk => exact ⟨fun h => (by cases h), fun _ => ih1.2 rfl⟩
    | cont => exact wpStmt_sound a s2 Q B hvcs.2 e1 w1 g1 (ih1.1 rfl)
  | .forLoop cnt it inv body, Q, _, hvcs, env, w, g, hwp => by
    have hne : cnt ≠ it := hwp.1
    have hinv0 : inv 0 (X86_64CallLinkSem.updateSlot env it 0#64) w g := hwp.2
    let bodyQ : Nat → W → StatePred := fun k cntVal e1 m1 g1 =>
      e1 cnt = cntVal ∧
      inv (k + 1) (X86_64CallLinkSem.updateSlot e1 it (BitVec.ofNat 64 k + 1#64)) m1 g1
    have hparts :
        (∀ k e m g0, k < (e cnt).toNat → inv k e m g0 →
          wpStmt a body (bodyQ k (e cnt)) Q e m g0) ∧
        (∀ e m g0, inv (e cnt).toNat e m g0 → Q e m g0) ∧
        (∀ k cntVal, AllVCs (vcStmt a body (bodyQ k cntVal) Q)) := by
      cases hl : hasLoop body with
      | false =>
        simp only [vcStmt, hl, Bool.false_eq_true, ↓reduceIte, AllVCs] at hvcs
        refine ⟨hvcs.1, hvcs.2.1, fun k cntVal => ?_⟩
        rw [vcStmt_of_noLoop a body hl]
        trivial
      | true =>
        simp only [vcStmt, hl, ↓reduceIte, allVCs_append, AllVCs] at hvcs
        exact ⟨hvcs.1.1, hvcs.1.2.1, hvcs.2.1⟩
    obtain ⟨hpres, hexit, hnested⟩ := hparts
    let Inv' : Nat → StatePred := fun k e m g0 => e cnt = env cnt ∧ inv k e m g0
    have hne_beq : (cnt == it) = false := beq_eq_false_iff_ne.mpr hne
    have hinit' : Inv' 0 (X86_64CallLinkSem.updateSlot env it 0#64) w g :=
      ⟨by simp only [upd_apply, hne_beq, Bool.false_eq_true, ↓reduceIte], hinv0⟩
    have hstep' : ∀ k e m g0, k < (env cnt).toNat → Inv' k e m g0 →
        ((stepG (evalG a (eraseAnn body)) it (BitVec.ofNat 64 k) e m g0).2.2.1 = .cont ∧
          Inv' (k + 1) (stepG (evalG a (eraseAnn body)) it (BitVec.ofNat 64 k) e m g0).1
            (stepG (evalG a (eraseAnn body)) it (BitVec.ofNat 64 k) e m g0).2.1
            (stepG (evalG a (eraseAnn body)) it (BitVec.ofNat 64 k) e m g0).2.2.2) ∨
        ((stepG (evalG a (eraseAnn body)) it (BitVec.ofNat 64 k) e m g0).2.2.1 = .brk ∧
          Q (stepG (evalG a (eraseAnn body)) it (BitVec.ofNat 64 k) e m g0).1
            (stepG (evalG a (eraseAnn body)) it (BitVec.ofNat 64 k) e m g0).2.1
            (stepG (evalG a (eraseAnn body)) it (BitVec.ofNat 64 k) e m g0).2.2.2) := by
      intro k e m g0 hk ⟨hcntEq, hinvk⟩
      have hk' : k < (e cnt).toNat := by rw [hcntEq]; exact hk
      have hbodyWp := hpres k e m g0 hk' hinvk
      have hbodyRes := wpStmt_sound a body (bodyQ k (e cnt)) Q (hnested k (e cnt)) e m g0 hbodyWp
      rcases hb : evalG a (eraseAnn body) e m g0 with ⟨e1, m1, c1, g1⟩
      rw [hb] at hbodyRes
      dsimp only at hbodyRes
      cases c1 with
      | brk =>
        right
        simp only [stepG, hb]
        exact ⟨trivial, hbodyRes.2 rfl⟩
      | cont =>
        left
        simp only [stepG, hb]
        obtain ⟨he1cnt, hinvNext⟩ := hbodyRes.1 rfl
        refine ⟨trivial, ?_, hinvNext⟩
        simp only [upd_apply, hne_beq, Bool.false_eq_true, ↓reduceIte]
        rw [he1cnt, hcntEq]
    have hdone' : ∀ e m g0, Inv' (env cnt).toNat e m g0 → Q e m g0 := by
      intro e m g0 ⟨hcntEq, hinvN⟩
      apply hexit e m g0
      rw [hcntEq]
      exact hinvN
    have hres := loop_brk (A := a) (cnt := cnt) (it := it) (body := eraseAnn body)
      (env := env) (mw := w) (g := g) Inv' Q rfl hstep' hdone' hinit'
    simp only [eraseAnn, evalG]
    exact ⟨fun _ => hres, fun h => (by cases h)⟩

/-- **Master Soundness Theorem (`vcGen_sound`):**
If every generated verification condition in `vcGen a p pre post` holds, then for EVERY
entry state `(e0, w0, g0)` satisfying `pre`, evaluating the erased NSSA program `p.erase`
terminates cleanly with `.cont`, preserves access safety (`gFin.ok = true`), and satisfies
`post` on its return value and final world/ghost state. -/
theorem vcGen_sound {a : Call} {p : AnnProg}
    {pre : StatePred} {post : W → StatePred}
    (hvcs : AllVCs (vcGen a p pre post))
    {e0 : SEnv} {w0 : World} {g0 : Gh}
    (hpre : pre e0 w0 g0) :
    let ev := evalG a p.erase.body e0 w0 g0
    ev.2.2.1 = .cont ∧
    ev.2.2.2.ok = true ∧
    post (ev.1 p.retSlot) ev.1 ev.2.1 ev.2.2.2 := by
  simp only [vcGen, AllVCs] at hvcs
  have hwp := hvcs.1 e0 w0 g0 hpre
  have hs := wpStmt_sound a p.body (fun e w g => g.ok = true ∧ post (e p.retSlot) e w g)
    (fun _ _ _ => False) hvcs.2 e0 w0 g0 hwp
  rcases hev : evalG a (eraseAnn p.body) e0 w0 g0 with ⟨e1, w1, c1, g1⟩
  rw [hev] at hs
  dsimp only at hs
  cases c1 with
  | brk => exact False.elim (hs.2 rfl)
  | cont =>
    obtain ⟨hok, hpost⟩ := hs.1 rfl
    dsimp only [AnnProg.erase]
    rw [hev]
    exact ⟨rfl, hok, hpost⟩

/-- Standard call-entry specialization of `vcGen_sound`, connecting directly to
`NobleBoundedBreakSem.evalSWBreakProg` via `evalG_agree`. -/
theorem vcGen_sound_entry {a : Call} {p : AnnProg}
    {pre : StatePred} {post : W → StatePred}
    (hvcs : AllVCs (vcGen a p pre post))
    (hpre : pre
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩) :
    let env0 := X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
    let ev := evalG a p.erase.body env0 ⟨memOf a⟩ ⟨fun _ => false, true⟩
    let res := evalSWBreakProg p.erase [] (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    ev.2.2.2.ok = true ∧
    res.1 = ev.1 p.retSlot ∧
    res.2 = ev.2.1.mem ∧
    post res.1 ev.1 ⟨res.2⟩ ev.2.2.2 := by
  intro env0 ev res
  obtain ⟨_, hok, hpost⟩ := vcGen_sound hvcs hpre
  have hag := evalG_agree a p.erase.body env0 ⟨memOf a⟩ ⟨fun _ => false, true⟩
  have hret : res.1 = ev.1 p.retSlot := by
    dsimp only [res, ev, evalSWBreakProg, AnnProg.erase] at hag ⊢
    rw [hag]
  have hmem : res.2 = ev.2.1.mem := by
    dsimp only [res, ev, evalSWBreakProg, AnnProg.erase] at hag ⊢
    rw [hag]
  refine ⟨hok, hret, hmem, ?_⟩
  rw [hret, hmem]
  exact hpost

/-! ============================================================================
    SECTION 2: Shared Reusable Store, Region & `spec_verified` Bridge Automation
    ============================================================================ -/

/-- Reusable single-byte store read-back at the written address. -/
theorem store_u8_byte_at (m : SMem) (addr val : W) :
    writeStoreWidth m addr .u8 val addr = val.toNat.toUInt8 := by
  have hs := store_at (sw' := .u8) (n := 1) rfl m addr val 0 (by decide)
  simp only [w, BitVec.add_zero, Nat.mul_zero, BitVec.ushiftRight_zero] at hs
  exact hs

/-- Reusable single-byte store frame preservation at any distinct address `addr' ≠ addr`. -/
theorem store_u8_byte_other (m : SMem) (addr val addr' : W) (hne : addr' ≠ addr) :
    writeStoreWidth m addr .u8 val addr' = m addr' := by
  apply store_other (sw' := .u8) (n := 1) rfl m addr val addr'
  intro j hj
  have : j = 0 := by omega
  subst this
  simp [w, hne]

/-- Reusable non-aliasing arithmetic for two offsets within a non-wrapping base range. -/
theorem add_w_ne_of_ne {base : W} {limit i k : Nat}
    (hfit : base.toNat + limit ≤ 2 ^ 64) (hi : i < limit) (hk : k < limit) (hne : i ≠ k) :
    base + w i ≠ base + w k := by
  intro he
  have hnat := congrArg BitVec.toNat he
  rw [toNat_add_w (by omega), toNat_add_w (by omega)] at hnat
  omega

/-- Reusable region-layout facts for any valid two-region `(ro, out)` call contract
(`rdi = ro`, `rsi = out`). -/
theorem roOutCall_parts {L : Layout} {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid L (NoblePilot.MemFill.memFillCall regs stk ro out0) = true) :
    (regs .rdi).toNat + ro.size ≤ 2 ^ 64 ∧
    (regs .rsi).toNat + out0.size ≤ 2 ^ 64 ∧
    ((regs .rdi).toNat + ro.size ≤ (regs .rsi).toNat ∨
      (regs .rsi).toNat + out0.size ≤ (regs .rdi).toNat) := by
  simp only [valid, NoblePilot.MemFill.memFillCall, total, disjoint, apart, List.all_cons,
    List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hv
  omega

theorem roOutCall_locate_ro {L : Layout} {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid L (NoblePilot.MemFill.memFillCall regs stk ro out0) = true)
    {i : Nat} (hi : i < ro.size) :
    locate (NoblePilot.MemFill.memFillCall regs stk ro out0).regions 0 (regs .rdi + w i).toNat 1 =
      some (i, false) := by
  obtain ⟨h1, -, -⟩ := roOutCall_parts hv
  have hj : (regs .rdi + w i).toNat = (regs .rdi).toNat + i := toNat_add_w (by omega)
  have c1 : (decide ((regs .rdi).toNat ≤ (regs .rdi).toNat + i) &&
      decide ((regs .rdi).toNat + i + 1 ≤ (regs .rdi).toNat + ro.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [NoblePilot.MemFill.memFillCall, locate, hj, c1, ↓reduceIte]
  simp

theorem roOutCall_locate_out {L : Layout} {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid L (NoblePilot.MemFill.memFillCall regs stk ro out0) = true)
    {i : Nat} (hi : i < out0.size) :
    locate (NoblePilot.MemFill.memFillCall regs stk ro out0).regions 0 (regs .rsi + w i).toNat 1 =
      some (ro.size + i, true) := by
  obtain ⟨-, h2, h3⟩ := roOutCall_parts hv
  have hj : (regs .rsi + w i).toNat = (regs .rsi).toNat + i := toNat_add_w (by omega)
  have c1 : (decide ((regs .rdi).toNat ≤ (regs .rsi).toNat + i) &&
      decide ((regs .rsi).toNat + i + 1 ≤ (regs .rdi).toNat + ro.size)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  have c2 : (decide ((regs .rsi).toNat ≤ (regs .rsi).toNat + i) &&
      decide ((regs .rsi).toNat + i + 1 ≤ (regs .rsi).toNat + out0.size)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [NoblePilot.MemFill.memFillCall, locate, hj, c1, c2, Bool.false_eq_true, ↓reduceIte]
  simp only [Option.some.injEq, Prod.mk.injEq, and_true]
  omega

theorem roOutCall_storeFits_out {L : Layout} {regs : RegFile} {stk : Mem} {ro : Array UInt8}
    {out0 : Buf} (hv : valid L (NoblePilot.MemFill.memFillCall regs stk ro out0) = true)
    {i : Nat} (hi : i < out0.size) :
    storeFits (NoblePilot.MemFill.memFillCall regs stk ro out0) (regs .rsi + w i) 1 = true ∧
    heapOff (NoblePilot.MemFill.memFillCall regs stk ro out0) (regs .rsi + w i) 1 = ro.size + i := by
  have hloc := roOutCall_locate_out hv hi
  simp only [storeFits, heapOff, hloc, and_self]

/-- **Generic `vcGen` -> `NobleRegionMachine` Run Connector (`vcGen_to_region_run`):**
Combines `vcGen_sound_entry`, `validate_run_bound`, and a closed-form source measure bound
`S ≤ Smax` to produce a certified `NobleRegionMachine` run carrying `ImageBound`, inclusive
native-instruction bound `insns ≤ insnBound L Smax`, full `Returned`, AND the `vcGen`
postcondition! -/
theorem vcGen_to_region_run {L : Layout} {H : Hints} {p : AnnProg} {fuel : Nat}
    {a : Call} {Smax : Nat} {pre : StatePred} {post : W → StatePred}
    (hval : validateBound L (imageBytes L.image) H p.erase fuel = true)
    (hv : valid L a = true)
    (hS : sourceMeasure p.erase (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a) ≤ Smax)
    (hvcs : AllVCs (vcGen a p pre post))
    (hpre : pre
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩) :
    let env0 := X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
    let ev := evalG a p.erase.body env0 ⟨memOf a⟩ ⟨fun _ => false, true⟩
    let res := evalSWBreakProg p.erase [] (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    ImageBound L (imageBytes L.image) = true ∧
    post res.1 ev.1 ⟨res.2⟩ ev.2.2.2 ∧
    ∃ u insns,
      (∀ f, fragBound L Smax ≤ f → execRegionInsns L a f (entry a) = some (u, insns)) ∧
      (∀ f, fragBound L Smax ≤ f → runMachine L a f (entry a) = some u) ∧
      insns ≤ insnBound L Smax ∧
      Returned a res.1 (memOf a) res.2 ev.2.2.2.init u := by
  intro env0 ev res
  obtain ⟨hok, _, _, hpost⟩ := vcGen_sound_entry hvcs hpre
  obtain ⟨_, hib, u, insns, hexec, hrun, hinsns, ret⟩ :=
    validate_run_bound hval hv (memOf_callMem hv) hok
  have hfrag_mono : fragBound L
      (sourceMeasure p.erase (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)) ≤
      fragBound L Smax := by
    simp only [fragBound]
    have := Nat.mul_le_mul_left (layoutConstants L).maxStepFrags hS
    omega
  have hinsn_mono : insnBound L
      (sourceMeasure p.erase (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)) ≤
      insnBound L Smax := by
    simp only [insnBound]
    have := Nat.mul_le_mul_left (layoutConstants L).insnPerSeg hS
    omega
  exact ⟨hib, hpost, u, insns,
    fun f hf => hexec f (Nat.le_trans hfrag_mono hf),
    fun f hf => hrun f (Nat.le_trans hfrag_mono hf),
    Nat.le_trans hinsns hinsn_mono, ret⟩

/-- **Generic `vcGen` -> `spec_verified` Linked Bridge Connector (`vcGen_to_bridge_spec_verified`):**
Composes `vcGen_to_region_run` directly with `NobleRegionBridge.bridge_transfer` to promote
ANY `vcGen`-certified program into `X86_64FlagSafety.RegAllocLinked.ExecRALinkedStrictFlags`
and `X86_64RegAllocLinkedSem.ExecRALinked` with full ABI, `callerVisibleMem` agreement,
`memFramePreserved`, and computable native-instruction bound! -/
theorem vcGen_to_bridge_spec_verified {L : Layout} {H : Hints} {p : AnnProg} {fuel : Nat}
    {depthOf : Nat → Nat} {a : Call} {mem0 : Mem} {havoc : RAHavoc} {Smax : Nat}
    {pre : StatePred} {post : W → StatePred}
    (hval : validateBound L (imageBytes L.image) H p.erase fuel = true)
    (hbridge : BridgeProgramClass L (imageBytes L.image) depthOf)
    (hv : valid L a = true)
    (hcm : CallMem a mem0)
    (hS : sourceMeasure p.erase (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a) ≤ Smax)
    (hvcs : AllVCs (vcGen a p pre post))
    (hpre : pre
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩) :
    let image := imageBytes L.image
    let readable := regionsReadable a.regions
    let writable := regionsWritable a.regions
    let st0 := mkBridgeEntryState L a mem0
    let env0 := X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
    let ev := evalG a p.erase.body env0 ⟨memOf a⟩ ⟨fun _ => false, true⟩
    let res := evalSWBreakProg p.erase [] (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    ImageBound L image = true ∧
    post res.1 ev.1 ⟨res.2⟩ ev.2.2.2 ∧
    ∃ u insns stFin,
      execRegionInsns L a (fragBound L Smax) (entry a) = some (u, insns) ∧
      Returned a res.1 (memOf a) res.2 ev.2.2.2.init u ∧
      ExecRALinkedStrictFlags image [] readable writable havoc insns st0 stFin ∧
      ExecRALinked image [] readable writable havoc insns st0.base stFin.base ∧
      insns ≤ insnBound L Smax ∧
      stFin.base.halted = true ∧
      stFin.base.retPc = readMem64Le a.stackMem0 a.sp ∧
      stFin.base.regs = u.r ∧
      stFin.base.regs .rax = res.1 ∧
      stFin.base.regs .rsp = a.sp + 8#64 ∧
      stFin.base.peakStack ≤ L.frame ∧
      (∀ ptr b, callerVisibleMem a u.heap ptr = some b →
        unifiedToHeapMem a.sp L.frame mem0 stFin.base.mem ptr = b) ∧
      memFramePreserved mem0 (unifiedToHeapMem a.sp L.frame mem0 stFin.base.mem) writable := by
  intro image readable writable st0 env0 ev res
  obtain ⟨hib, hpost, u, insns, hexec, _, hinsns, ret⟩ :=
    vcGen_to_region_run hval hv hS hvcs hpre
  have hex0 : execRegionInsns L a (fragBound L Smax) (entry a) = some (u, insns) :=
    hexec (fragBound L Smax) (Nat.le_refl _)
  obtain ⟨_, stFin, htrS, htrB, _, hhalt, hregs, _, hrsp, hretPc, hpeak, hcvAgree, hframe⟩ :=
    bridge_transfer (callees := []) hbridge hv hcm (fun _ h => by cases h) hex0
  exact ⟨hib, hpost, u, insns, stFin, hex0, ret, htrS, htrB, hinsns, hhalt, hretPc,
    hregs, by rw [hregs, ret.rax], hrsp, hpeak, hcvAgree, hframe⟩

/-! ============================================================================
    SECTION 3: Matched `mem_fill` Instantiation (`fixtures/pilot/mem_fill_annotated.nssa`)
    ============================================================================ -/

section MemFillInstantiation

/-- `@inv` loop invariant for `fixtures/pilot/mem_fill_annotated.nssa`:
- `@inv %i <= %len` (captured via `e 6 = BitVec.ofNat 64 k` + loop frame slots `1, 2, 5`)
- `@inv forall %j in 0..%i: mem.u8[%out + %j] == %byte`
- `@inv writes_only %out[0..%i)` (with access-safety `g.ok = true`). -/
def memFillInv (regs : RegFile) (roSize : Nat) : LoopInv := fun k e mw g =>
  let fillWord : W := regs .rcx &&& 0xff#64
  let fillByte : UInt8 := fillWord.toNat.toUInt8
  e 1 = regs .rsi ∧
  e 2 = regs .rdx ∧
  e 5 = fillWord ∧
  e 6 = BitVec.ofNat 64 k ∧
  g.ok = true ∧
  (∀ i, i < k → mw.mem (regs .rsi + w i) = fillByte ∧ g.init (roSize + i) = true) ∧
  (∀ i, k ≤ i → g.init (roSize + i) = false)

/-- Annotated NSSA program matching `fixtures/pilot/mem_fill_annotated.nssa`. -/
def memFillAnnProg (regs : RegFile) (roSize : Nat) : AnnProg :=
  ⟨7, 0, 2,
    .pair (.setConst 4 0xff#64)
      (.pair (.binOp .band 5 3 4)
        (.forLoop 2 6 (memFillInv regs roSize) (.store .ram .u8 1 6 5)))⟩

/-- Erasure of `memFillAnnProg` is definitionally identical (`rfl`) to `NoblePilot.MemFill.source`. -/
theorem memFillAnnProg_erase_eq (regs : RegFile) (roSize : Nat) :
    (memFillAnnProg regs roSize).erase = NoblePilot.MemFill.source := rfl

/-- `@pre` entry state predicate for `mem_fill`. -/
def memFillPre (regs : RegFile) (mem0 : SMem) : StatePred := fun e mw g =>
  e = X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) ∧
  mw = ⟨mem0⟩ ∧
  g = ⟨fun _ => false, true⟩

/-- `@post` postcondition matching `fixtures/pilot/mem_fill_annotated.nssa`:
- `@post ret == %len`
- `@post forall %j in 0..%len: mem.u8[%out + %j] == (%val & 255)`
- `@post writes_only %out[0..%len)` (initialized set in output region equals `[0, len)`). -/
def memFillPost (regs : RegFile) (roSize : Nat) : W → StatePred := fun retVal _ mw g =>
  let len := (regs .rdx).toNat
  let fillByte : UInt8 := (regs .rcx &&& 0xff#64).toNat.toUInt8
  retVal = regs .rdx ∧
  (∀ i, i < len → mw.mem (regs .rsi + w i) = fillByte ∧ g.init (roSize + i) = true) ∧
  (∀ i, len ≤ i → g.init (roSize + i) = false)

/-- Pure-Lean discharge of ALL 3 generated VCs (`Entry`, `Preservation`, `Exit`) for `mem_fill`. -/
theorem mem_fill_vcs_hold {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid NoblePilot.MemFill.layout (NoblePilot.MemFill.memFillCall regs stk ro out0) = true)
    (hlen : (regs .rdx).toNat ≤ out0.size) (mem0 : SMem) :
    AllVCs (vcGen (NoblePilot.MemFill.memFillCall regs stk ro out0)
      (memFillAnnProg regs ro.size)
      (memFillPre regs mem0)
      (memFillPost regs ro.size)) := by
  obtain ⟨-, h2, -⟩ := roOutCall_parts hv
  simp only [vcGen, memFillAnnProg, memFillPre, hasLoop, Bool.false_eq_true, ↓reduceIte,
    wpStmt, vcStmt, List.nil_append, AllVCs, and_true]
  refine ⟨?_, ?_, ?_⟩
  · -- VC 1 (Entry -> Loop Invariant at k = 0)
    intro e mw g ⟨he, hmw, hg⟩
    subst he hmw hg
    refine ⟨by decide, by simp [X86_64CallLinkSem.initSlotEnv],
      by simp [X86_64CallLinkSem.initSlotEnv],
      by simp [evalScalarBinOp, X86_64CallLinkSem.initSlotEnv],
      by simp, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  · -- VC 2 (Loop Invariant Preservation + Access Safety)
    intro k e mw g hk ⟨h1, h2e, h5, h6, hok, hdone, htail⟩
    have hkLen : k < (regs .rdx).toNat := by rw [← h2e]; exact hk
    have hsf := roOutCall_storeFits_out hv (i := k) (by omega)
    have hwk : BitVec.ofNat 64 k = w k := rfl
    refine ⟨trivial, by simp [h1], by simp [h2e], by simp [h5], ?_, ?_, ?_, ?_⟩
    · simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · simp only [Gh.store, StoreWidth.byteWidth, h1, h6, hwk, hsf.1, hok,
        beq_self_eq_true, Bool.and_self]
    · intro i hi
      by_cases hik : i = k
      · subst hik
        simp only [h1, h5, h6, hwk, Gh.store, StoreWidth.byteWidth, hsf.2,
          store_u8_byte_at, Nat.le_refl, Nat.lt_add_one, decide_true, Bool.and_true,
          Bool.or_true, and_self]
      · have hilt : i < k := by omega
        have hne := add_w_ne_of_ne h2 (i := i) (k := k) (by omega) (by omega) hik
        simp only [h1, h5, h6, hwk, Gh.store, StoreWidth.byteWidth, hsf.2,
          store_u8_byte_other _ _ _ _ hne, (hdone i hilt).1, (hdone i hilt).2, Bool.true_or, and_self]
    · intro i hi
      have hprev := htail i (by omega)
      simp only [h1, h6, hwk, Gh.store, StoreWidth.byteWidth, hsf.2, hprev, Bool.false_or,
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
  · -- VC 3 (Loop Exit -> `@post` + `g.ok = true`)
    intro e mw g ⟨_, h2e, _, _, hok, hdone, htail⟩
    exact ⟨hok, h2e, by rw [← h2e]; exact hdone, by rw [← h2e]; exact htail⟩

/-- Source-level functional correctness of `mem_fill`, derived purely from `vcGen_sound_entry`
(zero manual `loop_inv` induction, zero manual `evalG` unfolding). -/
theorem mem_fill_vcgen_source_correct {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid NoblePilot.MemFill.layout (NoblePilot.MemFill.memFillCall regs stk ro out0) = true)
    (hlen : (regs .rdx).toNat ≤ out0.size) :
    let a := NoblePilot.MemFill.memFillCall regs stk ro out0
    let env0 := X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx)
    let ev := evalG a NoblePilot.MemFill.source.body env0 ⟨memOf a⟩ ⟨fun _ => false, true⟩
    let res := evalSWBreakProg NoblePilot.MemFill.source [] (regs .rdi) (regs .rsi) (regs .rdx)
      (regs .rcx) (memOf a)
    ev.2.2.2.ok = true ∧
    memFillPost regs ro.size res.1 ev.1 ⟨res.2⟩ ev.2.2.2 := by
  have hs := vcGen_sound_entry (mem_fill_vcs_hold hv hlen (memOf _)) ⟨rfl, rfl, rfl⟩
  exact ⟨hs.1, hs.2.2.2⟩

/-- Matched before/after replacement for `NoblePilot.MemFill.mem_fill_run`:
exact same guarantees over `NobleRegionMachine`, derived strictly via `vcGen_to_region_run`
+ `mem_fill_vcs_hold` (NEVER calling `NoblePilot.MemFill.mem_fill_run`). -/
theorem mem_fill_vcgen_run {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid NoblePilot.MemFill.layout (NoblePilot.MemFill.memFillCall regs stk ro out0) = true)
    (hlen : (regs .rdx).toNat ≤ out0.size) :
    let L := NoblePilot.MemFill.layout
    let a := NoblePilot.MemFill.memFillCall regs stk ro out0
    let len := (regs .rdx).toNat
    let fillByte : UInt8 := (regs .rcx &&& 0xff#64).toNat.toUInt8
    let Smax := NoblePilot.MemFill.memFillSourceBound len
    ImageBound L (imageBytes L.image) = true ∧
    ∃ u insns,
      (∀ f, fragBound L Smax ≤ f → execRegionInsns L a f (entry a) = some (u, insns)) ∧
      (∀ f, fragBound L Smax ≤ f → runMachine L a f (entry a) = some u) ∧
      insns ≤ insnBound L Smax ∧
      u.ok = true ∧
      u.returned = some (readMem64Le stk (regs .rsp)) ∧
      u.r .rax = regs .rdx ∧
      u.r .rsp = regs .rsp + 8 ∧
      NoblePilot.MemFill.memFillSpec a (regs .rdi) (regs .rsi) ro.size out0.size len fillByte u.heap := by
  intro L a len fillByte Smax
  obtain ⟨hib, ⟨hret, hdone, htail⟩, u, insns, hexec, hrun, hinsns, ret⟩ :=
    vcGen_to_region_run (p := memFillAnnProg regs ro.size) NoblePilot.MemFill.validated hv
      (NoblePilot.MemFill.source_measure_bound (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) (memOf a))
      (mem_fill_vcs_hold hv hlen (memOf a)) ⟨rfl, rfl, rfl⟩
  refine ⟨hib, u, insns, hexec, hrun, hinsns, ret.ok, ret.ret, by rw [ret.rax, hret], ret.rsp,
    ?_, ?_, ?_⟩
  · intro i hi
    have hdef := ret.mem.defined (regs .rsi + w i) (ro.size + i) true
      (roOutCall_locate_out hv (by omega)) (Or.inl (hdone i hi).2)
    have hval := (hdone i hi).1
    dsimp only at hval
    rw [hdef, hval]
  · intro i hge hi
    exact ret.mem.unwritten_heap (regs .rsi + w i) (ro.size + i) true
      (roOutCall_locate_out hv hi) (htail i hge)
  · intro i hi
    exact ret.mem.ro_heap (regs .rdi + w i) i (roOutCall_locate_ro hv hi)

/-- **End-to-End `spec_verified` Theorem for Annotated `mem_fill` (`mem_fill_vcgen_spec_verified`):**
Connects `vcGen_sound` (`mem_fill_vcs_hold`) -> `NoblePilot.MemFill.validated` ->
`NobleNativeRefineWalk.validate_run_bound` -> `NobleRegionBridge.bridge_transfer` to certify:
- strict `ImageBound`,
- exact return value `rax = len`,
- `memFillSpec` final-memory agreement in `unifiedToHeapMem` + outside-footprint `memFramePreserved`,
- full System V ABI restoration (`rsp`, `retPc`, callee-saved `rbx/rbp/r12..r15`, `peakStack ≤ L.frame`),
- computable inclusive native-instruction bound `insns ≤ insnBound layout (len + 3)`,
over BOTH `ExecRALinkedStrictFlags` and `ExecRALinked`! -/
theorem mem_fill_vcgen_spec_verified
    {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    {mem0 : Mem} {havoc : RAHavoc}
    (hv : valid NoblePilot.MemFill.layout (NoblePilot.MemFill.memFillCall regs stk ro out0) = true)
    (hlen : (regs .rdx).toNat ≤ out0.size)
    (hcm : CallMem (NoblePilot.MemFill.memFillCall regs stk ro out0) mem0) :
    let L := NoblePilot.MemFill.layout
    let a := NoblePilot.MemFill.memFillCall regs stk ro out0
    let image := imageBytes L.image
    let readable := regionsReadable a.regions
    let writable := regionsWritable a.regions
    let len := (regs .rdx).toNat
    let fillByte : UInt8 := (regs .rcx &&& 0xff#64).toNat.toUInt8
    let Smax := NoblePilot.MemFill.memFillSourceBound len
    let st0 := mkBridgeEntryState L a mem0
    ImageBound L image = true ∧
    ∃ insns stFin,
      ExecRALinkedStrictFlags image [] readable writable havoc insns st0 stFin ∧
      ExecRALinked image [] readable writable havoc insns st0.base stFin.base ∧
      insns ≤ insnBound L Smax ∧
      stFin.base.halted = true ∧
      stFin.base.retPc = readMem64Le stk (regs .rsp) ∧
      stFin.base.regs .rax = regs .rdx ∧
      stFin.base.regs .rsp = regs .rsp + 8#64 ∧
      stFin.base.regs .rbx = regs .rbx ∧
      stFin.base.regs .rbp = regs .rbp ∧
      stFin.base.regs .r12 = regs .r12 ∧
      stFin.base.regs .r13 = regs .r13 ∧
      stFin.base.regs .r14 = regs .r14 ∧
      stFin.base.regs .r15 = regs .r15 ∧
      stFin.base.peakStack ≤ L.frame ∧
      (∀ i, i < len →
        unifiedToHeapMem a.sp L.frame mem0 stFin.base.mem (regs .rsi + w i) = fillByte) ∧
      (∀ i b, len ≤ i → i < out0.size →
        callerVisibleMem a a.heap0 (regs .rsi + w i) = some b →
        unifiedToHeapMem a.sp L.frame mem0 stFin.base.mem (regs .rsi + w i) = b) ∧
      (∀ i b, i < ro.size →
        callerVisibleMem a a.heap0 (regs .rdi + w i) = some b →
        unifiedToHeapMem a.sp L.frame mem0 stFin.base.mem (regs .rdi + w i) = b) ∧
      memFramePreserved mem0 (unifiedToHeapMem a.sp L.frame mem0 stFin.base.mem) writable := by
  intro L a image readable writable len fillByte Smax st0
  obtain ⟨hib, ⟨hret, hdone, htail⟩, u, insns, stFin, _, ret, htrS, htrB, hinsns, hhalt, hretPc,
    hregs, hrax, hrsp, hpeak, hcvAgree, hframe⟩ :=
    vcGen_to_bridge_spec_verified (p := memFillAnnProg regs ro.size) (havoc := havoc)
      NoblePilot.MemFill.validated NobleRegionBridge.mem_fill_in_bridge_class.1 hv hcm
      (NoblePilot.MemFill.source_measure_bound (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) (memOf a))
      (mem_fill_vcs_hold hv hlen (memOf a)) ⟨rfl, rfl, rfl⟩
  refine ⟨hib, insns, stFin, htrS, htrB, hinsns, hhalt, hretPc,
    by rw [hrax, hret], hrsp,
    by rw [hregs, ret.rbx]; rfl, by rw [hregs, ret.rbp]; rfl, by rw [hregs, ret.r12]; rfl,
    by rw [hregs, ret.r13]; rfl, by rw [hregs, ret.r14]; rfl, by rw [hregs, ret.r15]; rfl,
    hpeak, ?_, ?_, ?_, hframe⟩
  · intro i hi
    have hdef := ret.mem.defined (regs .rsi + w i) (ro.size + i) true
      (roOutCall_locate_out hv (by omega)) (Or.inl (hdone i hi).2)
    have hval := (hdone i hi).1
    dsimp only at hval
    exact hcvAgree (regs .rsi + w i) fillByte (by rw [hdef, hval])
  · intro i b hge hi hinit
    have hunw := ret.mem.unwritten_heap (regs .rsi + w i) (ro.size + i) true
      (roOutCall_locate_out hv hi) (htail i hge)
    exact hcvAgree (regs .rsi + w i) b (hunw.trans hinit)
  · intro i b hi hinit
    have hro := ret.mem.ro_heap (regs .rdi + w i) i (roOutCall_locate_ro hv hi)
    exact hcvAgree (regs .rdi + w i) b (hro.trans hinit)

end MemFillInstantiation

/-! ============================================================================
    SECTION 4: Fail-Closed Negative Controls (`neg_wrong_invariant_vc_unprovable`,
    `neg_wrong_post_vc_unprovable`)
    ============================================================================ -/

/-- Weakened / broken loop invariant: keeps only `e 2 = regs .rdx` and `g.ok = true`,
dropping the filled-byte and write-footprint clauses. -/
def memFillWeakInv (regs : RegFile) : LoopInv := fun _ e _ g =>
  e 2 = regs .rdx ∧ g.ok = true

/-- Annotated `mem_fill` program carrying the weakened/broken `@inv`. -/
def memFillWeakInvProg (regs : RegFile) : AnnProg :=
  ⟨7, 0, 2,
    .pair (.setConst 4 0xff#64)
      (.pair (.binOp .band 5 3 4)
        (.forLoop 2 6 (memFillWeakInv regs) (.store .ram .u8 1 6 5)))⟩

/-- **Fail-Closed Negative Control 1 (`neg_wrong_invariant_vc_unprovable`):**
On `NoblePilot.MemFill.probeCall` (`len = 4`, `val = 0x42`), weakening the loop invariant
by dropping the filled-byte clause yields a concretely falsifiable exit VC
(`∃ e mw g, memFillWeakInv ... ∧ ¬ (g.ok = true ∧ memFillPost ...)`) and makes
`AllVCs (vcGen ...)` provably FALSE! -/
theorem neg_wrong_invariant_vc_unprovable :
    let regs := NoblePilot.MemFill.probeRegs 4#64
    let a := NoblePilot.MemFill.probeCall
    (∃ e mw g,
      memFillWeakInv regs (e 2).toNat e mw g ∧
      ¬ (g.ok = true ∧ memFillPost regs NoblePilot.MemFill.probeRo.size (e 2) e mw g)) ∧
    ¬ AllVCs (vcGen a (memFillWeakInvProg regs)
      (memFillPre regs (memOf a))
      (memFillPost regs NoblePilot.MemFill.probeRo.size)) := by
  intro regs a
  let eBad : SEnv := fun _ => 4#64
  let mwBad : World := ⟨fun _ => 0x00⟩
  let gBad : Gh := ⟨fun _ => false, true⟩
  have hcounter : memFillWeakInv regs (eBad 2).toNat eBad mwBad gBad ∧
      ¬ (gBad.ok = true ∧ memFillPost regs NoblePilot.MemFill.probeRo.size (eBad 2) eBad mwBad gBad) := by
    refine ⟨⟨rfl, rfl⟩, ?_⟩
    intro ⟨_, _, hdone, _⟩
    have h0 := (hdone 0 (by decide)).1
    simp only [regs, NoblePilot.MemFill.probeRegs, mwBad] at h0
    cases h0
  refine ⟨⟨eBad, mwBad, gBad, hcounter⟩, ?_⟩
  intro hall
  simp only [vcGen, memFillWeakInvProg, hasLoop, Bool.false_eq_true, ↓reduceIte,
    vcStmt, List.nil_append, AllVCs] at hall
  exact hcounter.2 (hall.2.2.1 eBad mwBad gBad hcounter.1)

/-- False postcondition claiming `mem_fill` writes `0x00` bytes when `val = 0x42`. -/
def memFillWrongBytePost (regs : RegFile) : W → StatePred := fun _ _ mw _ =>
  mw.mem (regs .rsi + w 0) = 0x00

/-- **Fail-Closed Negative Control 2 (`neg_wrong_post_vc_unprovable`):**
Even with the FULL correct `@inv`, supplying a false `@post` (claiming byte `0` equals
`0x00` when `val = 0x42`) yields an unprovable/false VC (`¬ AllVCs (vcGen ...)`). -/
theorem neg_wrong_post_vc_unprovable :
    let regs := NoblePilot.MemFill.probeRegs 4#64
    let a := NoblePilot.MemFill.probeCall
    ¬ AllVCs (vcGen a (memFillAnnProg regs NoblePilot.MemFill.probeRo.size)
      (memFillPre regs (memOf a))
      (memFillWrongBytePost regs)) := by
  intro regs a hall
  have hsound := vcGen_sound_entry hall (by exact ⟨rfl, rfl, rfl⟩)
  have htrue := mem_fill_vcgen_source_correct NoblePilot.MemFill.probeCall_valid (by decide)
  have h42 : (evalSWBreakProg NoblePilot.MemFill.source [] (regs .rdi) (regs .rsi) (regs .rdx)
      (regs .rcx) (memOf a)).2 (regs .rsi + w 0) = 0x42 :=
    (htrue.2.2.1 0 (by decide)).1
  have h00 : (evalSWBreakProg NoblePilot.MemFill.source [] (regs .rdi) (regs .rsi) (regs .rdx)
      (regs .rcx) (memOf a)).2 (regs .rsi + w 0) = 0x00 := hsound.2.2.2
  rw [h42] at h00
  cases h00

/-! ============================================================================
    SECTION 5: Nested-Loop Lexicographic Termination (`Prod.Lex`),
               Inner-Frame Subset Composition & Soundness (`r[VCGN2-NESTED-01]`)
    ============================================================================ -/

/-- Strict lexicographic ordering on `(outerRem, innerRem) : Nat × Nat` via `Prod.Lex`. -/
abbrev VcGenLexLt : (Nat × Nat) → (Nat × Nat) → Prop :=
  Prod.Lex (· < ·) (· < ·)

/-- Well-foundedness of the nested-loop lexicographic measure ordering (`Prod.Lex (<) (<)`). -/
theorem vcGenLex_wf : WellFounded VcGenLexLt :=
  (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

/-- Canonical 2-level lexicographic termination measure `(outerCount - outerIter, innerCount - innerIter)`. -/
def vcGenNestedMeasure (outerCount outerIter innerCount innerIter : Nat) : Nat × Nat :=
  (outerCount - outerIter, innerCount - innerIter)

/-- Each inner-loop iteration strictly decreases the lexicographic measure in its second component
while holding the outer remaining count fixed. -/
theorem vcGenNestedMeasure_inner_step
    {outerCount outerIter innerCount innerIter : Nat}
    (hInner : innerIter < innerCount) :
    VcGenLexLt
      (vcGenNestedMeasure outerCount outerIter innerCount (innerIter + 1))
      (vcGenNestedMeasure outerCount outerIter innerCount innerIter) := by
  exact Prod.Lex.right _ (by omega)

/-- Each outer-loop iteration strictly decreases the lexicographic measure in its first component,
regardless of the inner loop's counter reset. -/
theorem vcGenNestedMeasure_outer_step
    {outerCount outerIter innerCount innerIter innerCount' innerIter' : Nat}
    (hOuter : outerIter < outerCount) :
    VcGenLexLt
      (vcGenNestedMeasure outerCount (outerIter + 1) innerCount' innerIter')
      (vcGenNestedMeasure outerCount outerIter innerCount innerIter) := by
  exact Prod.Lex.left _ _ (by omega)

/-- Half-open byte slice `[base, base + len)` in 64-bit address space (`r[VCGN2-NESTED-01]`). -/
structure VcGenSliceRange where
  base : W
  len : Nat

/-- Address membership in `[r.base, r.base + r.len)`. -/
def VcGenSliceRange.contains (r : VcGenSliceRange) (addr : W) : Prop :=
  ∃ i : Nat, i < r.len ∧ addr = r.base + w i

/-- Subset inclusion of write footprints (`inner ⊆ outer`). -/
def VcGenSliceRange.subset (inner outer : VcGenSliceRange) : Prop :=
  ∀ addr : W, inner.contains addr → outer.contains addr

/-- Disjointness of two slices (`@disjoint`). -/
def VcGenSliceRange.disjoint (a b : VcGenSliceRange) : Prop :=
  ∀ addr : W, ¬ (a.contains addr ∧ b.contains addr)

/-- Frame preservation predicate (`@writes_only_range`): every address outside `r` is unchanged. -/
def vcGenWritesOnlyRange (r : VcGenSliceRange) (m0 m1 : SMem) : Prop :=
  ∀ addr : W, ¬ r.contains addr → m1 addr = m0 addr

/-- Slice equality predicate (`@slice_eq`): every byte within `r` agrees between `m0` and `m1`. -/
def vcGenSliceEq (r : VcGenSliceRange) (m0 m1 : SMem) : Prop :=
  ∀ i : Nat, i < r.len → m1 (r.base + w i) = m0 (r.base + w i)

theorem vcGenWritesOnlyRange_refl (r : VcGenSliceRange) (m : SMem) :
    vcGenWritesOnlyRange r m m :=
  fun _ _ => rfl

theorem vcGenWritesOnlyRange_trans {r : VcGenSliceRange} {m0 m1 m2 : SMem}
    (h01 : vcGenWritesOnlyRange r m0 m1) (h12 : vcGenWritesOnlyRange r m1 m2) :
    vcGenWritesOnlyRange r m0 m2 :=
  fun addr hOut => (h12 addr hOut).trans (h01 addr hOut)

/-- **Inner-Frame Subset Composition (`vcGenWritesOnlyRange_subset`):**
If `inner ⊆ outer` and an inner loop writes only within `inner`, then it writes only within `outer`,
preserving every byte outside the outer loop's frame. -/
theorem vcGenWritesOnlyRange_subset {inner outer : VcGenSliceRange} {m0 m1 : SMem}
    (hSub : inner.subset outer) (hInner : vcGenWritesOnlyRange inner m0 m1) :
    vcGenWritesOnlyRange outer m0 m1 :=
  fun addr hNotOuter => hInner addr (fun hIn => hNotOuter (hSub addr hIn))

/-- Writing a single byte at `r.base + w i` (`i < r.len`) preserves `vcGenWritesOnlyRange r`. -/
theorem vcGenWritesOnlyRange_store_u8 {r : VcGenSliceRange} {m : SMem} {i : Nat} {val : W}
    (hi : i < r.len) :
    vcGenWritesOnlyRange r m (writeStoreWidth m (r.base + w i) .u8 val) := by
  intro addr hOut
  apply store_u8_byte_other
  intro hEq
  exact hOut ⟨i, hi, hEq⟩

/-- Writing within `wRange` preserves `@slice_eq` of any disjoint read-only slice `rRange`. -/
theorem vcGenWritesOnlyRange_disjoint_preserves_slice
    {wRange rRange : VcGenSliceRange} {m0 m1 : SMem}
    (hDisj : wRange.disjoint rRange) (hWr : vcGenWritesOnlyRange wRange m0 m1) :
    vcGenSliceEq rRange m0 m1 := by
  intro i hi
  apply hWr
  intro hInW
  exact hDisj (rRange.base + w i) ⟨hInW, ⟨i, hi, rfl⟩⟩

/-- Sub-slice arithmetic: `[base + off, base + off + innerLen) ⊆ [base, base + outerLen)`
whenever `off + innerLen ≤ outerLen` and the outer range does not wrap `2^64`. -/
theorem vcGenSliceRange_subrange_subset {base : W} {off innerLen outerLen : Nat}
    (hFit : base.toNat + outerLen ≤ 2 ^ 64)
    (hSub : off + innerLen ≤ outerLen) :
    VcGenSliceRange.subset ⟨base + w off, innerLen⟩ ⟨base, outerLen⟩ := by
  intro addr ⟨j, hj, hAddr⟩
  dsimp only [VcGenSliceRange.contains] at hj hAddr ⊢
  refine ⟨off + j, by omega, ?_⟩
  rw [hAddr]
  apply BitVec.eq_of_toNat_eq
  have h1 : (base + w off).toNat = base.toNat + off := toNat_add_w (by omega)
  have h2 : (base + w off + w j).toNat = (base + w off).toNat + j :=
    toNat_add_w (by rw [h1]; omega)
  have h3 : (base + w (off + j)).toNat = base.toNat + (off + j) := toNat_add_w (by omega)
  omega

/-- Non-overlapping non-wrapping slices are provably `@disjoint`. -/
theorem vcGenSliceRange_disjoint_of_apart {a b : VcGenSliceRange}
    (haFit : a.base.toNat + a.len ≤ 2 ^ 64)
    (hbFit : b.base.toNat + b.len ≤ 2 ^ 64)
    (hApart : a.base.toNat + a.len ≤ b.base.toNat ∨ b.base.toNat + b.len ≤ a.base.toNat) :
    a.disjoint b := by
  intro addr ⟨⟨i, hi, haEq⟩, ⟨j, hj, hbEq⟩⟩
  have hEq : a.base + w i = b.base + w j := haEq.symm.trans hbEq
  have hNat := congrArg BitVec.toNat hEq
  rw [toNat_add_w (by omega), toNat_add_w (by omega)] at hNat
  omega

/-- **Nested-Loop VC Composition Soundness (`nested_forLoop_vcStmt_sound`):**
Composes an outer bounded loop with an inner bounded loop whose body has no further loops
(`hasLoop innerBody = false`), proving `AllVCs (vcStmt a nestedStmt Q B)` directly from
outer entry/preservation, inner loop preservation & exit (establishing `postIn`), and outer exit. -/
theorem nested_forLoop_vcStmt_sound
    {a : Call} {cntOut itOut cntIn itIn : Nat}
    {invOut invIn : LoopInv} {preIn innerBody postIn : AnnStmt}
    {Q B : StatePred}
    (hNoPre : hasLoop preIn = false)
    (hNoInner : hasLoop innerBody = false)
    (hNoPost : hasLoop postIn = false)
    (hOuterPres :
      ∀ kOut e m g, kOut < (e cntOut).toNat → invOut kOut e m g →
        wpStmt a preIn
          (fun e' m' g' => cntIn ≠ itIn ∧
            invIn 0 (X86_64CallLinkSem.updateSlot e' itIn 0#64) m' g')
          Q e m g)
    (hInnerPres :
      ∀ kOut cntOutVal kIn e m g,
        kIn < (e cntIn).toNat → invIn kIn e m g →
        wpStmt a innerBody
          (fun e1 m1 g1 => e1 cntIn = e cntIn ∧
            invIn (kIn + 1) (X86_64CallLinkSem.updateSlot e1 itIn (BitVec.ofNat 64 kIn + 1#64)) m1 g1)
          (wpStmt a postIn
            (fun e1 m1 g1 =>
              e1 cntOut = cntOutVal ∧
              invOut (kOut + 1) (X86_64CallLinkSem.updateSlot e1 itOut (BitVec.ofNat 64 kOut + 1#64)) m1 g1)
            Q)
          e m g)
    (hInnerExit :
      ∀ kOut cntOutVal e m g,
        invIn (e cntIn).toNat e m g →
        wpStmt a postIn
          (fun e1 m1 g1 =>
            e1 cntOut = cntOutVal ∧
            invOut (kOut + 1) (X86_64CallLinkSem.updateSlot e1 itOut (BitVec.ofNat 64 kOut + 1#64)) m1 g1)
          Q e m g)
    (hOuterExit :
      ∀ e m g, invOut (e cntOut).toNat e m g → Q e m g) :
    AllVCs (vcStmt a
      (.forLoop cntOut itOut invOut
        (.pair preIn (.pair (.forLoop cntIn itIn invIn innerBody) postIn)))
      Q B) := by
  have hHasBody : hasLoop (.pair preIn (.pair (.forLoop cntIn itIn invIn innerBody) postIn)) = true := by
    simp [hasLoop]
  simp only [vcStmt, hHasBody, ↓reduceIte, allVCs_append, AllVCs, and_true]
  refine ⟨⟨?_, hOuterExit⟩, ?_⟩
  · intro kOut e m g hk hInv
    simpa only [wpStmt] using hOuterPres kOut e m g hk hInv
  · intro kOut cntOutVal
    simp only [vcStmt_of_noLoop a preIn hNoPre, vcStmt_of_noLoop a postIn hNoPost,
      hNoInner, Bool.false_eq_true, ↓reduceIte, AllVCs, true_and, and_true]
    exact ⟨hInnerPres kOut cntOutVal, hInnerExit kOut cntOutVal⟩

/-- Exact nested-loop composition lemma when `innerBody` contains no `breakIf` (so the inner
break continuation `wpStmt a postIn bodyQ Q` is parameterized generically as `innerBrk`). -/
theorem nested_forLoop_noBreak_vcStmt_sound
    {a : Call} {cntOut itOut cntIn itIn : Nat}
    {invOut : LoopInv} {invIn : Nat → W → LoopInv}
    {preIn innerBody postIn : AnnStmt}
    {Q B : StatePred}
    (hNoPre : hasLoop preIn = false)
    (hNoInner : hasLoop innerBody = false)
    (hNoPost : hasLoop postIn = false)
    (hOuterPres :
      ∀ kOut e m g, kOut < (e cntOut).toNat → invOut kOut e m g →
        wpStmt a preIn
          (fun e' m' g' => cntIn ≠ itIn ∧
            invIn kOut (e cntOut) 0 (X86_64CallLinkSem.updateSlot e' itIn 0#64) m' g')
          Q e m g)
    (hInnerPres :
      ∀ kOut cntOutVal (innerBrk : StatePred) kIn e m g,
        kIn < (e cntIn).toNat → invIn kOut cntOutVal kIn e m g →
        wpStmt a innerBody
          (fun e1 m1 g1 => e1 cntIn = e cntIn ∧
            invIn kOut cntOutVal (kIn + 1)
              (X86_64CallLinkSem.updateSlot e1 itIn (BitVec.ofNat 64 kIn + 1#64)) m1 g1)
          innerBrk e m g)
    (hInnerExit :
      ∀ kOut cntOutVal e m g,
        invIn kOut cntOutVal (e cntIn).toNat e m g →
        wpStmt a postIn
          (fun e1 m1 g1 =>
            e1 cntOut = cntOutVal ∧
            invOut (kOut + 1) (X86_64CallLinkSem.updateSlot e1 itOut (BitVec.ofNat 64 kOut + 1#64)) m1 g1)
          Q e m g)
    (hOuterExit :
      ∀ e m g, invOut (e cntOut).toNat e m g → Q e m g)
    {kOutFixed : Nat} {cntValFixed : W}
    (hInvInIndependent : ∀ k c, invIn k c = invIn kOutFixed cntValFixed) :
    AllVCs (vcStmt a
      (.forLoop cntOut itOut invOut
        (.pair preIn (.pair (.forLoop cntIn itIn (invIn kOutFixed cntValFixed) innerBody) postIn)))
      Q B) := by
  have hHasBody : hasLoop (.pair preIn (.pair (.forLoop cntIn itIn (invIn kOutFixed cntValFixed) innerBody) postIn)) = true := by
    simp [hasLoop]
  simp only [vcStmt, hHasBody, ↓reduceIte, allVCs_append, AllVCs, and_true]
  refine ⟨⟨?_, hOuterExit⟩, ?_⟩
  · intro kOut e m g hk hInv
    have h := hOuterPres kOut e m g hk hInv
    rw [hInvInIndependent kOut (e cntOut)] at h
    simpa only [wpStmt] using h
  · intro kOut cntOutVal
    simp only [vcStmt_of_noLoop a preIn hNoPre, vcStmt_of_noLoop a postIn hNoPost,
      hNoInner, Bool.false_eq_true, ↓reduceIte, AllVCs, true_and, and_true]
    refine ⟨?_, ?_⟩
    · intro kIn e m g hk hInvIn
      have h := hInnerPres kOut cntOutVal
        (wpStmt a postIn
          (fun e1 m1 g1 => e1 cntOut = cntOutVal ∧
            invOut (kOut + 1) (X86_64CallLinkSem.updateSlot e1 itOut (BitVec.ofNat 64 kOut + 1#64)) m1 g1)
          Q)
        kIn e m g hk (by rw [hInvInIndependent kOut cntOutVal]; exact hInvIn)
      simpa only [hInvInIndependent kOut cntOutVal] using h
    · intro e m g hInvInDone
      exact hInnerExit kOut cntOutVal e m g (by rw [hInvInIndependent kOut cntOutVal]; exact hInvInDone)

/-- End-to-end nested-loop frame soundness: if `vcGen` discharges a nested-loop program whose
postcondition asserts `vcGenWritesOnlyRange outerFrame m0 mFin`, then executing `p.erase`
preserves every byte outside `outerFrame` and every disjoint read-only slice `roRange`. -/
theorem vcGen_nested_frame_and_disjoint_sound
    {a : Call} {p : AnnProg} {outerFrame roRange : VcGenSliceRange}
    {m0 : SMem} {pre : StatePred} {post : W → StatePred}
    (hDisj : outerFrame.disjoint roRange)
    (hvcs : AllVCs (vcGen a p pre (fun r e w g =>
      post r e w g ∧ vcGenWritesOnlyRange outerFrame m0 w.mem)))
    {e0 : SEnv} {g0 : Gh}
    (hpre : pre e0 ⟨m0⟩ g0) :
    let ev := evalG a p.erase.body e0 ⟨m0⟩ g0
    ev.2.2.1 = .cont ∧
    ev.2.2.2.ok = true ∧
    post (ev.1 p.retSlot) ev.1 ev.2.1 ev.2.2.2 ∧
    vcGenWritesOnlyRange outerFrame m0 ev.2.1.mem ∧
    vcGenSliceEq roRange m0 ev.2.1.mem := by
  obtain ⟨hc, hok, hpost, hwr⟩ := vcGen_sound hvcs hpre
  exact ⟨hc, hok, hpost, hwr, vcGenWritesOnlyRange_disjoint_preserves_slice hDisj hwr⟩

/-! ### Generic Zero-Bespoke-Lean Automated Multi-Loop VCGen Combinators (`r[VCGN2-CORPUS-01]`) -/

/-- Decidable syntactic check that a loop-free `SWBreakStmt` performs zero memory loads/stores,
zero calls, zero `breakIf`, zero nested loops, and never overwrites any slot in `keep`. -/
def vcGenIsPureNoLoop (keep : List Nat) : SWBreakStmt → Bool
  | .nop => true
  | .setConst d _ => !keep.contains d
  | .copy d _ => !keep.contains d
  | .binOp _ d _ _ => !keep.contains d
  | .ifNz _ t e => vcGenIsPureNoLoop keep t && vcGenIsPureNoLoop keep e
  | .pair s1 s2 => vcGenIsPureNoLoop keep s1 && vcGenIsPureNoLoop keep s2
  | _ => false

/-- Lift a loop-free pure-scalar `SWBreakStmt` into an `AnnStmt`. -/
def vcGenLiftPureNoLoop : SWBreakStmt → AnnStmt
  | .nop => .nop
  | .setConst d v => .setConst d v
  | .copy d s => .copy d s
  | .binOp op d x y => .binOp op d x y
  | .ifNz c t e => .ifNz c (vcGenLiftPureNoLoop t) (vcGenLiftPureNoLoop e)
  | .pair s1 s2 => .pair (vcGenLiftPureNoLoop s1) (vcGenLiftPureNoLoop s2)
  | _ => .nop

theorem vcGenLiftPureNoLoop_erase :
    ∀ {keep : List Nat} (s : SWBreakStmt),
      vcGenIsPureNoLoop keep s = true → eraseAnn (vcGenLiftPureNoLoop s) = s
  | _, .nop, _ | _, .setConst _ _, _ | _, .copy _ _, _ | _, .binOp _ _ _ _, _ => rfl
  | keep, .ifNz _ t e, h => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    simp [vcGenLiftPureNoLoop, eraseAnn, vcGenLiftPureNoLoop_erase t h.1, vcGenLiftPureNoLoop_erase e h.2]
  | keep, .pair s1 s2, h => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    simp [vcGenLiftPureNoLoop, eraseAnn, vcGenLiftPureNoLoop_erase s1 h.1, vcGenLiftPureNoLoop_erase s2 h.2]
  | _, .load _ _ _ _ _, h | _, .loadBE _ _ _ _ _, h
  | _, .store _ _ _ _ _, h | _, .storeBE _ _ _ _ _, h
  | _, .call _ _ _ _, h | _, .callSW _ _ _ _, h
  | _, .forLoop _ _ _, h | _, .breakIf _, h => by simp [vcGenIsPureNoLoop] at h

theorem vcGenLiftPureNoLoop_hasLoop :
    ∀ {keep : List Nat} (s : SWBreakStmt),
      vcGenIsPureNoLoop keep s = true → hasLoop (vcGenLiftPureNoLoop s) = false
  | _, .nop, _ | _, .setConst _ _, _ | _, .copy _ _, _ | _, .binOp _ _ _ _, _ => rfl
  | keep, .ifNz _ t e, h => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    simp [vcGenLiftPureNoLoop, hasLoop, vcGenLiftPureNoLoop_hasLoop t h.1, vcGenLiftPureNoLoop_hasLoop e h.2]
  | keep, .pair s1 s2, h => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    simp [vcGenLiftPureNoLoop, hasLoop, vcGenLiftPureNoLoop_hasLoop s1 h.1, vcGenLiftPureNoLoop_hasLoop s2 h.2]
  | _, .load _ _ _ _ _, h | _, .loadBE _ _ _ _ _, h
  | _, .store _ _ _ _ _, h | _, .storeBE _ _ _ _ _, h
  | _, .call _ _ _ _, h | _, .callSW _ _ _ _, h
  | _, .forLoop _ _ _, h | _, .breakIf _, h => by simp [vcGenIsPureNoLoop] at h

private theorem upd_preserves_keep {keep : List Nat} {d : Nat} {v : W} {e : SEnv}
    (hd : (!keep.contains d) = true) :
    ∀ r, r ∈ keep → X86_64CallLinkSem.updateSlot e d v r = e r := by
  intro r hr
  have hne : r ≠ d := by
    intro heq
    subst heq
    have hc : keep.contains r = true := List.contains_iff_mem.mpr hr
    rw [hc] at hd
    cases hd
  have hbeq : (r == d) = false := beq_eq_false_iff_ne.mpr hne
  simp only [upd_apply, hbeq, Bool.false_eq_true, ↓reduceIte]

theorem vcGenLiftPureNoLoop_wp {a : Call} {keep : List Nat} :
    ∀ (s : SWBreakStmt) (Q B : StatePred) (e : SEnv) (mw : World) (g : Gh),
      vcGenIsPureNoLoop keep s = true →
      (∀ e1, (∀ r, r ∈ keep → e1 r = e r) → Q e1 mw g) →
      wpStmt a (vcGenLiftPureNoLoop s) Q B e mw g
  | .nop, _, _, e, _, _, _, hQ => hQ e (fun _ _ => rfl)
  | .setConst d v, Q, _, e, mw, g, h, hQ =>
    hQ (X86_64CallLinkSem.updateSlot e d v) (upd_preserves_keep h)
  | .copy d src, Q, _, e, mw, g, h, hQ =>
    hQ (X86_64CallLinkSem.updateSlot e d (e src)) (upd_preserves_keep h)
  | .binOp op d x y, Q, _, e, mw, g, h, hQ =>
    hQ (X86_64CallLinkSem.updateSlot e d (evalScalarBinOp op (e x) (e y))) (upd_preserves_keep h)
  | .ifNz _ t eBr, Q, B, e, mw, g, h, hQ => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    exact ⟨fun _ => vcGenLiftPureNoLoop_wp t Q B e mw g h.1 hQ,
           fun _ => vcGenLiftPureNoLoop_wp eBr Q B e mw g h.2 hQ⟩
  | .pair s1 s2, Q, B, e, mw, g, h, hQ => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    refine vcGenLiftPureNoLoop_wp s1 (wpStmt a (vcGenLiftPureNoLoop s2) Q B) B e mw g h.1 ?_
    intro e1 he1
    exact vcGenLiftPureNoLoop_wp s2 Q B e1 mw g h.2 (fun e2 he2 => hQ e2 (fun r hr => (he2 r hr).trans (he1 r hr)))
  | .load _ _ _ _ _, _, _, _, _, _, h, _ | .loadBE _ _ _ _ _, _, _, _, _, _, h, _
  | .store _ _ _ _ _, _, _, _, _, _, h, _ | .storeBE _ _ _ _ _, _, _, _, _, _, h, _
  | .call _ _ _ _, _, _, _, _, _, h, _ | .callSW _ _ _ _, _, _, _, _, _, h, _
  | .forLoop _ _ _, _, _, _, _, _, h, _ | .breakIf _, _, _, _, _, _, h, _ => by
    simp [vcGenIsPureNoLoop] at h

/-- Reusable `writes_only` loop invariant parameterized by outer iterator slot `itOut`,
tracking `e 1 = regs .rsi`, `e 2 = regs .rdx`, `e itOut = w k`, `g.ok = true`, and
exact initialized byte set `[0, k)` in `out0`. -/
def vcGenWritesOnlyLoopInv (itOut : Nat) (regs : RegFile) (roSize : Nat) : LoopInv :=
  fun k e _ g =>
    e 1 = regs .rsi ∧
    e 2 = regs .rdx ∧
    e itOut = BitVec.ofNat 64 k ∧
    g.ok = true ∧
    (∀ i, i < k → g.init (roSize + i) = true) ∧
    (∀ i, k ≤ i → g.init (roSize + i) = false)

/-- Reusable `writes_only` invariant for a post-initialization pass over `[0, len)` where
all bytes `[0, len)` are already initialized (`g.init (roSize + i) = true` for `i < len`,
`false` for `i ≥ len`), supporting both `load` and `store` within `out0[0..len)`. -/
def vcGenInitializedPassInv (itSlot : Nat) (regs : RegFile) (roSize : Nat) : LoopInv :=
  fun k e _ g =>
    e 1 = regs .rsi ∧
    e 2 = regs .rdx ∧
    e itSlot = BitVec.ofNat 64 k ∧
    g.ok = true ∧
    (∀ i, i < (regs .rdx).toNat → g.init (roSize + i) = true) ∧
    (∀ i, (regs .rdx).toNat ≤ i → g.init (roSize + i) = false)

/-- Load-fit helper for reading an initialized byte from `out0` at offset `i < out0.size`. -/
theorem roOutCall_loadFits_out {L : Layout} {regs : RegFile} {stk : Mem} {ro : Array UInt8}
    {out0 : Buf} {init : Nat → Bool}
    (hv : valid L (NoblePilot.MemFill.memFillCall regs stk ro out0) = true)
    {i : Nat} (hi : i < out0.size) (hInit : init (ro.size + i) = true) :
    loadFits (NoblePilot.MemFill.memFillCall regs stk ro out0) init (regs .rsi + w i) 1 = true := by
  have hloc := roOutCall_locate_out hv hi
  simp only [loadFits, hloc, List.range_succ, List.range_zero, List.nil_append,
    List.all_cons, List.all_nil, Nat.add_zero, hInit, Bool.true_or, Bool.and_true]

/-- Continuation-parameterized annotated NSSA statement (`VcGenNestedAnnStmt`) supporting
arbitrary-depth nested bounded loops cleanly: each `forLoop` carries an invariant
`inv : StatePred → LoopInv` parameterized by its normal exit continuation `Q` so inner
loop invariants inherit outer loop counters `(kOut, cntOutVal)` without existential loss. -/
inductive VcGenNestedAnnStmt where
  | nop
  | setConst (dst : Nat) (imm : W)
  | copy (dst src : Nat)
  | binOp (op : X86_64CallLinkSem.ScalarBinOp) (dst lhs rhs : Nat)
  | load (rc : MemRegionClass) (lw : LoadWidth) (dst base idx : Nat)
  | store (rc : MemRegionClass) (sw : StoreWidth) (base idx val : Nat)
  | ifNz (cond : Nat) (t e : VcGenNestedAnnStmt)
  | forLoop (countSlot iterSlot : Nat) (inv : StatePred → LoopInv) (body : VcGenNestedAnnStmt)
  | breakIf (condSlot : Nat)
  | pair (s1 s2 : VcGenNestedAnnStmt)

/-- Erase continuation-parameterized invariants to recover the exact executable `SWBreakStmt`. -/
def vcGenNestedErase : VcGenNestedAnnStmt → SWBreakStmt
  | .nop => .nop
  | .setConst d v => .setConst d v
  | .copy d s => .copy d s
  | .binOp op d x y => .binOp op d x y
  | .load rc lw d b i => .load rc lw d b i
  | .store rc sw b i v => .store rc sw b i v
  | .ifNz c t e => .ifNz c (vcGenNestedErase t) (vcGenNestedErase e)
  | .forLoop cnt it _ body => .forLoop cnt it (vcGenNestedErase body)
  | .breakIf c => .breakIf c
  | .pair s1 s2 => .pair (vcGenNestedErase s1) (vcGenNestedErase s2)

/-- Annotated NSSA program for arbitrary-depth nested-loop VCGen. -/
structure VcGenNestedAnnProg where
  numSlots : Nat
  frameBytes : Nat
  retSlot : Nat
  body : VcGenNestedAnnStmt

def VcGenNestedAnnProg.erase (p : VcGenNestedAnnProg) : SWBreakProg :=
  ⟨p.numSlots, p.frameBytes, p.retSlot, vcGenNestedErase p.body⟩

/-- Weakest-precondition transformer for `VcGenNestedAnnStmt`. -/
def vcGenNestedWp (a : Call) : VcGenNestedAnnStmt → StatePred → StatePred → StatePred
  | .nop, Q, _ => Q
  | .setConst d v, Q, _ => fun e w g => Q (X86_64CallLinkSem.updateSlot e d v) w g
  | .copy d s, Q, _ => fun e w g => Q (X86_64CallLinkSem.updateSlot e d (e s)) w g
  | .binOp op d x y, Q, _ =>
    fun e w g => Q (X86_64CallLinkSem.updateSlot e d (evalScalarBinOp op (e x) (e y))) w g
  | .load rc lw d b i, Q, _ =>
    fun e w g =>
      Q (X86_64CallLinkSem.updateSlot e d (readLoadWidth w.mem (e b + e i) lw))
        w (g.load a rc (e b + e i) lw.byteWidth)
  | .store rc sw b i v, Q, _ =>
    fun e w g =>
      Q e { mem := writeStoreWidth w.mem (e b + e i) sw (e v) }
        (g.store a rc (e b + e i) sw.byteWidth)
  | .ifNz c t e, Q, B =>
    fun env w g =>
      ((env c != 0#64) = true → vcGenNestedWp a t Q B env w g) ∧
      ((env c != 0#64) = false → vcGenNestedWp a e Q B env w g)
  | .forLoop cnt it inv _, Q, _ =>
    fun env w g =>
      cnt ≠ it ∧ inv Q 0 (X86_64CallLinkSem.updateSlot env it 0#64) w g
  | .breakIf c, Q, B =>
    fun env w g =>
      ((env c != 0#64) = true → B env w g) ∧
      ((env c != 0#64) = false → Q env w g)
  | .pair s1 s2, Q, B =>
    vcGenNestedWp a s1 (vcGenNestedWp a s2 Q B) B

/-- Side verification conditions for arbitrary-depth nested loops (`VcGenNestedAnnStmt`). -/
def vcGenNestedVc (a : Call) : VcGenNestedAnnStmt → StatePred → StatePred → List Prop
  | .nop, _, _ | .setConst _ _, _, _ | .copy _ _, _, _ | .binOp _ _ _ _, _, _
  | .load _ _ _ _ _, _, _ | .store _ _ _ _ _, _, _ | .breakIf _, _, _ => []
  | .ifNz _ t e, Q, B => vcGenNestedVc a t Q B ++ vcGenNestedVc a e Q B
  | .pair s1 s2, Q, B => vcGenNestedVc a s1 (vcGenNestedWp a s2 Q B) B ++ vcGenNestedVc a s2 Q B
  | .forLoop cnt it inv body, Q, _ =>
    let bodyQ : Nat → W → StatePred := fun k cntVal e1 m1 g1 =>
      e1 cnt = cntVal ∧
      inv Q (k + 1) (X86_64CallLinkSem.updateSlot e1 it (BitVec.ofNat 64 k + 1#64)) m1 g1
    [ (∀ k e m g, k < (e cnt).toNat → inv Q k e m g →
        vcGenNestedWp a body (bodyQ k (e cnt)) Q e m g),
      (∀ e m g, inv Q (e cnt).toNat e m g → Q e m g),
      (∀ k cntVal, AllVCs (vcGenNestedVc a body (bodyQ k cntVal) Q)) ]

/-- Program-level nested VCGen supporting arbitrary loop nesting depth. -/
def vcGenNested (a : Call) (p : VcGenNestedAnnProg) (pre : StatePred)
    (post : W → StatePred) : List Prop :=
  let Q : StatePred := fun e w g => g.ok = true ∧ post (e p.retSlot) e w g
  let B : StatePred := fun _ _ _ => False
  (∀ e w g, pre e w g → vcGenNestedWp a p.body Q B e w g) :: vcGenNestedVc a p.body Q B

/-- Structural soundness of `vcGenNestedWp` + `vcGenNestedVc` for arbitrary nesting depth. -/
theorem vcGenNestedWp_sound (a : Call) :
    ∀ (s : VcGenNestedAnnStmt) (Q B : StatePred),
      AllVCs (vcGenNestedVc a s Q B) →
      ∀ env w g, vcGenNestedWp a s Q B env w g →
        let r := evalG a (vcGenNestedErase s) env w g
        (r.2.2.1 = .cont → Q r.1 r.2.1 r.2.2.2) ∧
        (r.2.2.1 = .brk → B r.1 r.2.1 r.2.2.2)
  | .nop, _, _, _, _, _, _, hwp => ⟨fun _ => hwp, fun h => by cases h⟩
  | .setConst _ _, _, _, _, _, _, _, hwp => ⟨fun _ => hwp, fun h => by cases h⟩
  | .copy _ _, _, _, _, _, _, _, hwp => ⟨fun _ => hwp, fun h => by cases h⟩
  | .binOp _ _ _ _, _, _, _, _, _, _, hwp => ⟨fun _ => hwp, fun h => by cases h⟩
  | .load _ _ _ _ _, _, _, _, _, _, _, hwp => ⟨fun _ => hwp, fun h => by cases h⟩
  | .store _ _ _ _ _, _, _, _, _, _, _, hwp => ⟨fun _ => hwp, fun h => by cases h⟩
  | .breakIf c, Q, B, _, env, w, g, hwp => by
    simp only [vcGenNestedErase, evalG]
    by_cases hc : (env c != 0#64) = true
    · simp only [hc, ↓reduceIte]
      exact ⟨fun h => (by cases h), fun _ => hwp.1 hc⟩
    · have hcf : (env c != 0#64) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨fun _ => hwp.2 hcf, fun h => (by cases h)⟩
  | .ifNz c t e, Q, B, hvcs, env, w, g, hwp => by
    simp only [vcGenNestedVc, allVCs_append] at hvcs
    simp only [vcGenNestedErase, evalG]
    by_cases hc : (env c != 0#64) = true
    · simp only [hc, ↓reduceIte]
      exact vcGenNestedWp_sound a t Q B hvcs.1 env w g (hwp.1 hc)
    · have hcf : (env c != 0#64) = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      exact vcGenNestedWp_sound a e Q B hvcs.2 env w g (hwp.2 hcf)
  | .pair s1 s2, Q, B, hvcs, env, w, g, hwp => by
    simp only [vcGenNestedVc, allVCs_append] at hvcs
    have ih1 := vcGenNestedWp_sound a s1 (vcGenNestedWp a s2 Q B) B hvcs.1 env w g hwp
    simp only [vcGenNestedErase, evalG]
    rcases hr1 : evalG a (vcGenNestedErase s1) env w g with ⟨e1, w1, c1, g1⟩
    rw [hr1] at ih1
    dsimp only at ih1
    cases c1 with
    | brk => exact ⟨fun h => (by cases h), fun _ => ih1.2 rfl⟩
    | cont => exact vcGenNestedWp_sound a s2 Q B hvcs.2 e1 w1 g1 (ih1.1 rfl)
  | .forLoop cnt it inv body, Q, _, hvcs, env, w, g, hwp => by
    simp only [vcGenNestedVc, AllVCs] at hvcs
    obtain ⟨hpres, hexit, hnested, _⟩ := hvcs
    have hne : cnt ≠ it := hwp.1
    have hinv0 : inv Q 0 (X86_64CallLinkSem.updateSlot env it 0#64) w g := hwp.2
    let bodyQ : Nat → W → StatePred := fun k cntVal e1 m1 g1 =>
      e1 cnt = cntVal ∧
      inv Q (k + 1) (X86_64CallLinkSem.updateSlot e1 it (BitVec.ofNat 64 k + 1#64)) m1 g1
    let Inv' : Nat → StatePred := fun k e m g0 => e cnt = env cnt ∧ inv Q k e m g0
    have hne_beq : (cnt == it) = false := beq_eq_false_iff_ne.mpr hne
    have hinit' : Inv' 0 (X86_64CallLinkSem.updateSlot env it 0#64) w g :=
      ⟨by simp only [upd_apply, hne_beq, Bool.false_eq_true, ↓reduceIte], hinv0⟩
    have hstep' : ∀ k e m g0, k < (env cnt).toNat → Inv' k e m g0 →
        ((stepG (evalG a (vcGenNestedErase body)) it (BitVec.ofNat 64 k) e m g0).2.2.1 = .cont ∧
          Inv' (k + 1) (stepG (evalG a (vcGenNestedErase body)) it (BitVec.ofNat 64 k) e m g0).1
            (stepG (evalG a (vcGenNestedErase body)) it (BitVec.ofNat 64 k) e m g0).2.1
            (stepG (evalG a (vcGenNestedErase body)) it (BitVec.ofNat 64 k) e m g0).2.2.2) ∨
        ((stepG (evalG a (vcGenNestedErase body)) it (BitVec.ofNat 64 k) e m g0).2.2.1 = .brk ∧
          Q (stepG (evalG a (vcGenNestedErase body)) it (BitVec.ofNat 64 k) e m g0).1
            (stepG (evalG a (vcGenNestedErase body)) it (BitVec.ofNat 64 k) e m g0).2.1
            (stepG (evalG a (vcGenNestedErase body)) it (BitVec.ofNat 64 k) e m g0).2.2.2) := by
      intro k e m g0 hk ⟨hcntEq, hinvk⟩
      have hk' : k < (e cnt).toNat := by rw [hcntEq]; exact hk
      have hbodyWp := hpres k e m g0 hk' hinvk
      have hbodyRes := vcGenNestedWp_sound a body (bodyQ k (e cnt)) Q (hnested k (e cnt)) e m g0 hbodyWp
      rcases hb : evalG a (vcGenNestedErase body) e m g0 with ⟨e1, m1, c1, g1⟩
      rw [hb] at hbodyRes
      dsimp only at hbodyRes
      cases c1 with
      | brk =>
        right
        simp only [stepG, hb]
        exact ⟨trivial, hbodyRes.2 rfl⟩
      | cont =>
        left
        simp only [stepG, hb]
        obtain ⟨he1cnt, hinvNext⟩ := hbodyRes.1 rfl
        refine ⟨trivial, ?_, hinvNext⟩
        simp only [upd_apply, hne_beq, Bool.false_eq_true, ↓reduceIte]
        rw [he1cnt, hcntEq]
    have hdone' : ∀ e m g0, Inv' (env cnt).toNat e m g0 → Q e m g0 := by
      intro e m g0 ⟨hcntEq, hinvN⟩
      apply hexit e m g0
      rw [hcntEq]
      exact hinvN
    have hres := loop_brk (A := a) (cnt := cnt) (it := it) (body := vcGenNestedErase body)
      (env := env) (mw := w) (g := g) Inv' Q rfl hstep' hdone' hinit'
    simp only [vcGenNestedErase, evalG]
    exact ⟨fun _ => hres, fun h => (by cases h)⟩

/-- **Master Arbitrary-Depth Nested-Loop VCGen Soundness (`vcGenNested_sound`):** -/
theorem vcGenNested_sound {a : Call} {p : VcGenNestedAnnProg}
    {pre : StatePred} {post : W → StatePred}
    (hvcs : AllVCs (vcGenNested a p pre post))
    {e0 : SEnv} {w0 : World} {g0 : Gh}
    (hpre : pre e0 w0 g0) :
    let ev := evalG a p.erase.body e0 w0 g0
    ev.2.2.1 = .cont ∧
    ev.2.2.2.ok = true ∧
    post (ev.1 p.retSlot) ev.1 ev.2.1 ev.2.2.2 := by
  simp only [vcGenNested, AllVCs] at hvcs
  have hwp := hvcs.1 e0 w0 g0 hpre
  have hs := vcGenNestedWp_sound a p.body (fun e w g => g.ok = true ∧ post (e p.retSlot) e w g)
    (fun _ _ _ => False) hvcs.2 e0 w0 g0 hwp
  rcases hev : evalG a (vcGenNestedErase p.body) e0 w0 g0 with ⟨e1, w1, c1, g1⟩
  rw [hev] at hs
  dsimp only at hs
  cases c1 with
  | brk => exact False.elim (hs.2 rfl)
  | cont =>
    obtain ⟨hok, hpost⟩ := hs.1 rfl
    dsimp only [VcGenNestedAnnProg.erase]
    rw [hev]
    exact ⟨rfl, hok, hpost⟩

/-- **Nested-Loop VCGen -> `spec_verified` Linked Bridge Connector (`vcGenNested_to_bridge_spec_verified`):**
Lifts ANY arbitrary-depth nested-loop `vcGenNested`-certified program + `validateBound` +
`BridgeProgramClass` directly to `ExecRALinkedStrictFlags` + `ExecRALinked` `spec_verified`! -/
theorem vcGenNested_to_bridge_spec_verified {L : Layout} {H : Hints} {p : VcGenNestedAnnProg}
    {fuel : Nat} {depthOf : Nat → Nat} {a : Call} {mem0 : Mem} {havoc : RAHavoc} {Smax : Nat}
    {pre : StatePred} {post : W → StatePred}
    (hval : validateBound L (imageBytes L.image) H p.erase fuel = true)
    (hbridge : BridgeProgramClass L (imageBytes L.image) depthOf)
    (hv : valid L a = true)
    (hcm : CallMem a mem0)
    (hS : sourceMeasure p.erase (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a) ≤ Smax)
    (hvcs : AllVCs (vcGenNested a p pre post))
    (hpre : pre
      (X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx))
      ⟨memOf a⟩ ⟨fun _ => false, true⟩) :
    let image := imageBytes L.image
    let readable := regionsReadable a.regions
    let writable := regionsWritable a.regions
    let st0 := mkBridgeEntryState L a mem0
    let env0 := X86_64CallLinkSem.initSlotEnv (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx)
    let ev := evalG a p.erase.body env0 ⟨memOf a⟩ ⟨fun _ => false, true⟩
    let res := evalSWBreakProg p.erase [] (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)
    ImageBound L image = true ∧
    post res.1 ev.1 ⟨res.2⟩ ev.2.2.2 ∧
    ∃ u insns stFin,
      execRegionInsns L a (fragBound L Smax) (entry a) = some (u, insns) ∧
      Returned a res.1 (memOf a) res.2 ev.2.2.2.init u ∧
      ExecRALinkedStrictFlags image [] readable writable havoc insns st0 stFin ∧
      ExecRALinked image [] readable writable havoc insns st0.base stFin.base ∧
      insns ≤ insnBound L Smax ∧
      stFin.base.halted = true ∧
      stFin.base.regs .rax = res.1 ∧
      memFramePreserved mem0 (unifiedToHeapMem a.sp L.frame mem0 stFin.base.mem) writable := by
  intro image readable writable st0 env0 ev res
  obtain ⟨_, hok, hpost⟩ := vcGenNested_sound hvcs hpre
  have hag := evalG_agree a p.erase.body env0 ⟨memOf a⟩ ⟨fun _ => false, true⟩
  have hret : res.1 = ev.1 p.retSlot := by
    dsimp only [res, ev, evalSWBreakProg, VcGenNestedAnnProg.erase] at hag ⊢
    rw [hag]
  have hmem : res.2 = ev.2.1.mem := by
    dsimp only [res, ev, evalSWBreakProg, VcGenNestedAnnProg.erase] at hag ⊢
    rw [hag]
  obtain ⟨_, hib, u, insns, hexec, _, hinsns, ret⟩ :=
    validate_run_bound hval hv (memOf_callMem hv) hok
  have hfrag_mono : fragBound L
      (sourceMeasure p.erase (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)) ≤
      fragBound L Smax := by
    simp only [fragBound]
    have := Nat.mul_le_mul_left (layoutConstants L).maxStepFrags hS
    omega
  have hinsn_mono : insnBound L
      (sourceMeasure p.erase (a.regs .rdi) (a.regs .rsi) (a.regs .rdx) (a.regs .rcx) (memOf a)) ≤
      insnBound L Smax := by
    simp only [insnBound]
    have := Nat.mul_le_mul_left (layoutConstants L).insnPerSeg hS
    omega
  have hex0 : execRegionInsns L a (fragBound L Smax) (entry a) = some (u, insns) :=
    hexec (fragBound L Smax) hfrag_mono
  obtain ⟨_, stFin, htrS, htrB, _, hhalt, hregs, _, _, _, _, _, hframe⟩ :=
    bridge_transfer (callees := []) hbridge hv hcm (fun _ h => by cases h) hex0
  refine ⟨hib, ?_, u, insns, stFin, hex0, ret, htrS, htrB, Nat.le_trans hinsns hinsn_mono,
    hhalt, by rw [hregs, ret.rax], hframe⟩
  rw [hret, hmem]
  exact hpost

/-- Lift a loop-free pure-scalar `SWBreakStmt` into `VcGenNestedAnnStmt`. -/
def vcGenNestedLiftPure : SWBreakStmt → VcGenNestedAnnStmt
  | .nop => .nop
  | .setConst d v => .setConst d v
  | .copy d s => .copy d s
  | .binOp op d x y => .binOp op d x y
  | .ifNz c t e => .ifNz c (vcGenNestedLiftPure t) (vcGenNestedLiftPure e)
  | .pair s1 s2 => .pair (vcGenNestedLiftPure s1) (vcGenNestedLiftPure s2)
  | _ => .nop

theorem vcGenNestedLiftPure_erase :
    ∀ {keep : List Nat} (s : SWBreakStmt),
      vcGenIsPureNoLoop keep s = true → vcGenNestedErase (vcGenNestedLiftPure s) = s
  | _, .nop, _ | _, .setConst _ _, _ | _, .copy _ _, _ | _, .binOp _ _ _ _, _ => rfl
  | keep, .ifNz _ t e, h => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    simp [vcGenNestedLiftPure, vcGenNestedErase, vcGenNestedLiftPure_erase t h.1, vcGenNestedLiftPure_erase e h.2]
  | keep, .pair s1 s2, h => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    simp [vcGenNestedLiftPure, vcGenNestedErase, vcGenNestedLiftPure_erase s1 h.1, vcGenNestedLiftPure_erase s2 h.2]
  | _, .load _ _ _ _ _, h | _, .loadBE _ _ _ _ _, h
  | _, .store _ _ _ _ _, h | _, .storeBE _ _ _ _ _, h
  | _, .call _ _ _ _, h | _, .callSW _ _ _ _, h
  | _, .forLoop _ _ _, h | _, .breakIf _, h => by simp [vcGenIsPureNoLoop] at h

theorem vcGenNestedLiftPure_vc {a : Call} :
    ∀ {keep : List Nat} (s : SWBreakStmt) (Q B : StatePred),
      vcGenIsPureNoLoop keep s = true → vcGenNestedVc a (vcGenNestedLiftPure s) Q B = []
  | _, .nop, _, _, _ | _, .setConst _ _, _, _, _ | _, .copy _ _, _, _, _ | _, .binOp _ _ _ _, _, _, _ => rfl
  | keep, .ifNz _ t e, Q, B, h => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    simp [vcGenNestedLiftPure, vcGenNestedVc, vcGenNestedLiftPure_vc t Q B h.1, vcGenNestedLiftPure_vc e Q B h.2]
  | keep, .pair s1 s2, Q, B, h => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    simp [vcGenNestedLiftPure, vcGenNestedVc, vcGenNestedLiftPure_vc s1 _ B h.1, vcGenNestedLiftPure_vc s2 Q B h.2]
  | _, .load _ _ _ _ _, _, _, h | _, .loadBE _ _ _ _ _, _, _, h
  | _, .store _ _ _ _ _, _, _, h | _, .storeBE _ _ _ _ _, _, _, h
  | _, .call _ _ _ _, _, _, h | _, .callSW _ _ _ _, _, _, h
  | _, .forLoop _ _ _, _, _, h | _, .breakIf _, _, _, h => by simp [vcGenIsPureNoLoop] at h

theorem vcGenNestedLiftPure_wp {a : Call} {keep : List Nat} :
    ∀ (s : SWBreakStmt) (Q B : StatePred) (e : SEnv) (mw : World) (g : Gh),
      vcGenIsPureNoLoop keep s = true →
      (∀ e1, (∀ r, r ∈ keep → e1 r = e r) → Q e1 mw g) →
      vcGenNestedWp a (vcGenNestedLiftPure s) Q B e mw g
  | .nop, _, _, e, _, _, _, hQ => hQ e (fun _ _ => rfl)
  | .setConst d v, Q, _, e, mw, g, h, hQ =>
    hQ (X86_64CallLinkSem.updateSlot e d v) (upd_preserves_keep h)
  | .copy d src, Q, _, e, mw, g, h, hQ =>
    hQ (X86_64CallLinkSem.updateSlot e d (e src)) (upd_preserves_keep h)
  | .binOp op d x y, Q, _, e, mw, g, h, hQ =>
    hQ (X86_64CallLinkSem.updateSlot e d (evalScalarBinOp op (e x) (e y))) (upd_preserves_keep h)
  | .ifNz _ t eBr, Q, B, e, mw, g, h, hQ => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    exact ⟨fun _ => vcGenNestedLiftPure_wp t Q B e mw g h.1 hQ,
           fun _ => vcGenNestedLiftPure_wp eBr Q B e mw g h.2 hQ⟩
  | .pair s1 s2, Q, B, e, mw, g, h, hQ => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    refine vcGenNestedLiftPure_wp s1 (vcGenNestedWp a (vcGenNestedLiftPure s2) Q B) B e mw g h.1 ?_
    intro e1 he1
    exact vcGenNestedLiftPure_wp s2 Q B e1 mw g h.2 (fun e2 he2 => hQ e2 (fun r hr => (he2 r hr).trans (he1 r hr)))
  | .load _ _ _ _ _, _, _, _, _, _, h, _ | .loadBE _ _ _ _ _, _, _, _, _, _, h, _
  | .store _ _ _ _ _, _, _, _, _, _, h, _ | .storeBE _ _ _ _ _, _, _, _, _, _, h, _
  | .call _ _ _ _, _, _, _, _, _, h, _ | .callSW _ _ _ _, _, _, _, _, _, h, _
  | .forLoop _ _ _, _, _, _, _, _, h, _ | .breakIf _, _, _, _, _, _, h, _ => by
    simp [vcGenIsPureNoLoop] at h

/-- Right-associated list prepend of pure loop-free statements (`[s1, s2, ...] ++ tail`),
matching `fold_stmt_list` in `vcgen_refine_pipeline.rs` definitionally! -/
def vcGenFoldRightPure : List SWBreakStmt → AnnStmt → AnnStmt
  | [], tail => tail
  | s :: ss, tail => .pair (vcGenLiftPureNoLoop s) (vcGenFoldRightPure ss tail)

def vcGenFoldRightPureSW : List SWBreakStmt → SWBreakStmt → SWBreakStmt
  | [], tail => tail
  | s :: ss, tail => .pair s (vcGenFoldRightPureSW ss tail)

def vcGenAllPureNoLoop (keep : List Nat) : List SWBreakStmt → Bool
  | [] => true
  | s :: ss => vcGenIsPureNoLoop keep s && vcGenAllPureNoLoop keep ss

theorem vcGenFoldRightPure_erase {keep : List Nat} :
    ∀ (ss : List SWBreakStmt) (tail : AnnStmt),
      vcGenAllPureNoLoop keep ss = true →
      eraseAnn (vcGenFoldRightPure ss tail) = vcGenFoldRightPureSW ss (eraseAnn tail)
  | [], _, _ => rfl
  | s :: ss, tail, h => by
    simp only [vcGenAllPureNoLoop, Bool.and_eq_true] at h
    simp only [vcGenFoldRightPure, vcGenFoldRightPureSW, eraseAnn,
      vcGenLiftPureNoLoop_erase s h.1, vcGenFoldRightPure_erase ss tail h.2]

theorem vcGenFoldRightPure_hasLoop {keep : List Nat} :
    ∀ (ss : List SWBreakStmt) (tail : AnnStmt),
      vcGenAllPureNoLoop keep ss = true →
      hasLoop (vcGenFoldRightPure ss tail) = hasLoop tail
  | [], _, _ => rfl
  | s :: ss, tail, h => by
    simp only [vcGenAllPureNoLoop, Bool.and_eq_true] at h
    simp only [vcGenFoldRightPure, hasLoop, vcGenLiftPureNoLoop_hasLoop s h.1,
      Bool.false_or, vcGenFoldRightPure_hasLoop ss tail h.2]

theorem vcGenFoldRightPure_vc {a : Call} {keep : List Nat} :
    ∀ (ss : List SWBreakStmt) (tail : AnnStmt) (Q B : StatePred),
      vcGenAllPureNoLoop keep ss = true →
      vcStmt a (vcGenFoldRightPure ss tail) Q B = vcStmt a tail Q B
  | [], _, _, _, _ => rfl
  | s :: ss, tail, Q, B, h => by
    simp only [vcGenAllPureNoLoop, Bool.and_eq_true] at h
    simp only [vcGenFoldRightPure, vcStmt, vcStmt_of_noLoop a _ (vcGenLiftPureNoLoop_hasLoop s h.1),
      List.nil_append, vcGenFoldRightPure_vc ss tail Q B h.2]

theorem vcGenFoldRightPure_wp {a : Call} {keep : List Nat} :
    ∀ (ss : List SWBreakStmt) (tail : AnnStmt) (Q B : StatePred) (e : SEnv) (mw : World) (g : Gh),
      vcGenAllPureNoLoop keep ss = true →
      (∀ e1, (∀ r, r ∈ keep → e1 r = e r) → wpStmt a tail Q B e1 mw g) →
      wpStmt a (vcGenFoldRightPure ss tail) Q B e mw g
  | [], _, _, _, e, _, _, _, hTail => hTail e (fun _ _ => rfl)
  | s :: ss, tail, Q, B, e, mw, g, h, hTail => by
    simp only [vcGenAllPureNoLoop, Bool.and_eq_true] at h
    simp only [vcGenFoldRightPure, wpStmt]
    refine vcGenLiftPureNoLoop_wp s _ B e mw g h.1 ?_
    intro e1 he1
    exact vcGenFoldRightPure_wp ss tail Q B e1 mw g h.2
      (fun e2 he2 => hTail e2 (fun r hr => (he2 r hr).trans (he1 r hr)))

/-- Right-associated list prepend for `VcGenNestedAnnStmt`. -/
def vcGenNestedFoldRightPure : List SWBreakStmt → VcGenNestedAnnStmt → VcGenNestedAnnStmt
  | [], tail => tail
  | s :: ss, tail => .pair (vcGenNestedLiftPure s) (vcGenNestedFoldRightPure ss tail)

theorem vcGenNestedFoldRightPure_erase {keep : List Nat} :
    ∀ (ss : List SWBreakStmt) (tail : VcGenNestedAnnStmt),
      vcGenAllPureNoLoop keep ss = true →
      vcGenNestedErase (vcGenNestedFoldRightPure ss tail) =
        vcGenFoldRightPureSW ss (vcGenNestedErase tail)
  | [], _, _ => rfl
  | s :: ss, tail, h => by
    simp only [vcGenAllPureNoLoop, Bool.and_eq_true] at h
    simp only [vcGenNestedFoldRightPure, vcGenFoldRightPureSW, vcGenNestedErase,
      vcGenNestedLiftPure_erase s h.1, vcGenNestedFoldRightPure_erase ss tail h.2]

theorem vcGenNestedFoldRightPure_vc {a : Call} {keep : List Nat} :
    ∀ (ss : List SWBreakStmt) (tail : VcGenNestedAnnStmt) (Q B : StatePred),
      vcGenAllPureNoLoop keep ss = true →
      vcGenNestedVc a (vcGenNestedFoldRightPure ss tail) Q B = vcGenNestedVc a tail Q B
  | [], _, _, _, _ => rfl
  | s :: ss, tail, Q, B, h => by
    simp only [vcGenAllPureNoLoop, Bool.and_eq_true] at h
    simp only [vcGenNestedFoldRightPure, vcGenNestedVc, vcGenNestedLiftPure_vc s _ B h.1,
      List.nil_append, vcGenNestedFoldRightPure_vc ss tail Q B h.2]

theorem vcGenNestedFoldRightPure_wp {a : Call} {keep : List Nat} :
    ∀ (ss : List SWBreakStmt) (tail : VcGenNestedAnnStmt) (Q B : StatePred)
      (e : SEnv) (mw : World) (g : Gh),
      vcGenAllPureNoLoop keep ss = true →
      (∀ e1, (∀ r, r ∈ keep → e1 r = e r) → vcGenNestedWp a tail Q B e1 mw g) →
      vcGenNestedWp a (vcGenNestedFoldRightPure ss tail) Q B e mw g
  | [], _, _, _, e, _, _, _, hTail => hTail e (fun _ _ => rfl)
  | s :: ss, tail, Q, B, e, mw, g, h, hTail => by
    simp only [vcGenAllPureNoLoop, Bool.and_eq_true] at h
    simp only [vcGenNestedFoldRightPure, vcGenNestedWp]
    refine vcGenNestedLiftPure_wp s _ B e mw g h.1 ?_
    intro e1 he1
    exact vcGenNestedFoldRightPure_wp ss tail Q B e1 mw g h.2
      (fun e2 he2 => hTail e2 (fun r hr => (he2 r hr).trans (he1 r hr)))

/-- Generic zero-bespoke-Lean annotated program for ANY 2-pass sequential multi-loop kernel
(arbitrary right-associated pure prefix + Pass 1 pure list + `store.u8` + Pass 2 `load.u8` +
pure list + `store.u8`), matching `fold_stmt_list` in `vcgen_refine_pipeline.rs` by `rfl`! -/
def vcGenAutoTwoPassProg (numSlots frameBytes it1 val1 it2 ldDst val2 : Nat)
    (prefixStmts p1Stmts p2Stmts : List SWBreakStmt)
    (regs : RegFile) (roSize : Nat) : AnnProg :=
  ⟨numSlots, frameBytes, 2,
    vcGenFoldRightPure prefixStmts
      (.pair
        (.forLoop 2 it1 (vcGenWritesOnlyLoopInv it1 regs roSize)
          (vcGenFoldRightPure p1Stmts (.store .ram .u8 1 it1 val1)))
        (.forLoop 2 it2 (vcGenInitializedPassInv it2 regs roSize)
          (.pair (.load .ram .u8 ldDst 1 it2)
            (vcGenFoldRightPure p2Stmts (.store .ram .u8 1 it2 val2)))))⟩

theorem vcGenAutoTwoPassProg_erase {numSlots frameBytes it1 val1 it2 ldDst val2 : Nat}
    {prefixStmts p1Stmts p2Stmts : List SWBreakStmt}
    (hPref : vcGenAllPureNoLoop [1, 2] prefixStmts = true)
    (hP1 : vcGenAllPureNoLoop [1, 2, it1] p1Stmts = true)
    (hP2 : vcGenAllPureNoLoop [1, 2, it2] p2Stmts = true)
    (regs : RegFile) (roSize : Nat) :
    (vcGenAutoTwoPassProg numSlots frameBytes it1 val1 it2 ldDst val2
      prefixStmts p1Stmts p2Stmts regs roSize).erase =
    ⟨numSlots, frameBytes, 2,
      vcGenFoldRightPureSW prefixStmts
        (.pair
          (.forLoop 2 it1 (vcGenFoldRightPureSW p1Stmts (.store .ram .u8 1 it1 val1)))
          (.forLoop 2 it2 (.pair (.load .ram .u8 ldDst 1 it2)
            (vcGenFoldRightPureSW p2Stmts (.store .ram .u8 1 it2 val2)))))⟩ := by
  simp only [vcGenAutoTwoPassProg, AnnProg.erase,
    vcGenFoldRightPure_erase prefixStmts _ hPref, eraseAnn,
    vcGenFoldRightPure_erase p1Stmts _ hP1,
    vcGenFoldRightPure_erase p2Stmts _ hP2]

/-- **Generic Zero-Bespoke-Lean VC Discharge for ANY 2-Pass Multi-Loop Bitwise/Slice Kernel
(`vcGenAuto_twoPass_writesOnly`):** discharges `AllVCs (vcGen ...)` automatically from
purely decidable syntactic checks (`by decide`)! -/
theorem vcGenAuto_twoPass_writesOnly
    {numSlots frameBytes it1 val1 it2 ldDst val2 : Nat}
    {prefixStmts p1Stmts p2Stmts : List SWBreakStmt}
    (hNe1_2 : (2 != it1) = true) (hNe1_1 : (1 != it1) = true)
    (hNe2_2 : (2 != it2) = true) (hNe2_1 : (1 != it2) = true)
    (hNeLd1 : (1 != ldDst) = true) (hNeLd2 : (2 != ldDst) = true) (hNeLdIt : (it2 != ldDst) = true)
    (hPref : vcGenAllPureNoLoop [1, 2] prefixStmts = true)
    (hP1 : vcGenAllPureNoLoop [1, 2, it1] p1Stmts = true)
    (hP2 : vcGenAllPureNoLoop [1, 2, it2] p2Stmts = true)
    {L : Layout} {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid L ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩ = true)
    (hlen : (regs .rdx).toNat ≤ out0.size) :
    let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩
    AllVCs (vcGen a
      (vcGenAutoTwoPassProg numSlots frameBytes it1 val1 it2 ldDst val2
        prefixStmts p1Stmts p2Stmts regs ro.size)
      (fun e mw g =>
        e = X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) ∧
        mw = ⟨memOf a⟩ ∧ g = ⟨fun _ => false, true⟩)
      (fun retVal _ _ g =>
        retVal = regs .rdx ∧
        (∀ i, i < (regs .rdx).toNat → g.init (ro.size + i) = true) ∧
        (∀ i, (regs .rdx).toNat ≤ i → g.init (ro.size + i) = false))) := by
  intro a
  have hNoP1 : hasLoop (vcGenFoldRightPure p1Stmts (.store .ram .u8 1 it1 val1)) = false :=
    vcGenFoldRightPure_hasLoop p1Stmts _ hP1
  have hNoP2 : hasLoop (vcGenFoldRightPure p2Stmts (.store .ram .u8 1 it2 val2)) = false :=
    vcGenFoldRightPure_hasLoop p2Stmts _ hP2
  have h1Ne1 : (1 == it1) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe1_1)
  have h2Ne1 : (2 == it1) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe1_2)
  have h1Ne2 : (1 == it2) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe2_1)
  have h2Ne2 : (2 == it2) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe2_2)
  have h1NeLd : (1 == ldDst) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeLd1)
  have h2NeLd : (2 == ldDst) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeLd2)
  have hit2NeLd : (it2 == ldDst) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeLdIt)
  simp only [vcGen, vcGenAutoTwoPassProg, vcGenFoldRightPure_vc prefixStmts _ _ _ hPref,
    vcStmt, hasLoop, hNoP1, hNoP2, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    List.cons_append, List.nil_append, AllVCs, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Entry VC
    intro e mw g ⟨he, hmw, hg⟩
    subst he hmw hg
    refine vcGenFoldRightPure_wp prefixStmts _ _ _ _ _ _ hPref ?_
    intro e1 he1
    have h1 : e1 1 = regs .rsi := by simpa [X86_64CallLinkSem.initSlotEnv] using he1 1 (by simp)
    have h2 : e1 2 = regs .rdx := by simpa [X86_64CallLinkSem.initSlotEnv] using he1 2 (by simp)
    simp only [wpStmt]
    refine ⟨bne_iff_ne.mp hNe1_2, by simp [h1Ne1, h1], by simp [h2Ne1, h2],
      by simp, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  · -- Pass 1 Preservation
    intro k e mw g hk ⟨h1, h2e, hit, hok, hdone, htail⟩
    have hkLen : k < (regs .rdx).toNat := by rw [← h2e]; exact hk
    have hsf : storeFits a (regs .rsi + w k) 1 = true ∧ heapOff a (regs .rsi + w k) 1 = ro.size + k :=
      roOutCall_storeFits_out hv (i := k) (by omega)
    have hwk : BitVec.ofNat 64 k = w k := rfl
    refine vcGenFoldRightPure_wp p1Stmts _ _ _ e mw g hP1 ?_
    intro e1 he1
    have h1' : e1 1 = regs .rsi := (he1 1 (by simp)).trans h1
    have h2' : e1 2 = regs .rdx := (he1 2 (by simp)).trans h2e
    have hit' : e1 it1 = BitVec.ofNat 64 k := (he1 it1 (by simp)).trans hit
    simp only [wpStmt]
    refine ⟨h2'.trans h2e.symm, by simp [h1Ne1, h1'], by simp [h2Ne1, h2'],
      ?_, ?_, ?_, ?_⟩
    · simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · simp only [Gh.store, StoreWidth.byteWidth, h1', hit', hwk, hsf.1, hok, beq_self_eq_true, Bool.and_self]
    · intro i hi
      by_cases hik : i = k
      · subst hik
        simp only [h1', hit', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, Nat.le_refl,
          Nat.lt_add_one, decide_true, Bool.and_true, Bool.or_true]
      · have hilt : i < k := by omega
        simp only [h1', hit', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, hdone i hilt, Bool.true_or]
    · intro i hi
      have hprev := htail i (by omega)
      simp only [h1', hit', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, hprev, Bool.false_or,
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
  · -- Pass 1 Exit -> Pass 2 Entry
    intro e mw g ⟨h1, h2e, _, hok, hdone, htail⟩
    simp only [wpStmt]
    refine ⟨bne_iff_ne.mp hNe2_2, by simp [h1Ne2, h1], by simp [h2Ne2, h2e],
      by simp, hok, by rw [← h2e]; exact hdone, by rw [← h2e]; exact htail⟩
  · -- Pass 2 Preservation (load initialized byte, pure bitwise ops, store back)
    intro k e mw g hk ⟨h1, h2e, hit, hok, hdone, htail⟩
    have hkLen : k < (regs .rdx).toNat := by rw [← h2e]; exact hk
    have hlf : loadFits a g.init (regs .rsi + w k) 1 = true :=
      roOutCall_loadFits_out (init := g.init) hv (i := k) (by omega) (hdone k hkLen)
    have hsf : storeFits a (regs .rsi + w k) 1 = true ∧ heapOff a (regs .rsi + w k) 1 = ro.size + k :=
      roOutCall_storeFits_out hv (i := k) (by omega)
    have hwk : BitVec.ofNat 64 k = w k := rfl
    have hLoadOk : (g.load a .ram (e 1 + e it2) LoadWidth.u8.byteWidth).ok = true := by
      simp only [Gh.load, LoadWidth.byteWidth, h1, hit, hwk, hlf, hok, beq_self_eq_true,
        Bool.and_self]
    simp only [wpStmt]
    refine vcGenFoldRightPure_wp p2Stmts _ _ _ _ _ _ hP2 ?_
    intro e1 he1
    have h1' : e1 1 = regs .rsi := by
      have := he1 1 (by simp); simp only [upd_apply, h1NeLd, h1] at this; exact this
    have h2' : e1 2 = regs .rdx := by
      have := he1 2 (by simp); simp only [upd_apply, h2NeLd, h2e] at this; exact this
    have hit' : e1 it2 = BitVec.ofNat 64 k := by
      have := he1 it2 (by simp); simp only [upd_apply, hit2NeLd, hit] at this; exact this
    simp only [wpStmt]
    refine ⟨h2'.trans h2e.symm, by simp [h1Ne2, h1'], by simp [h2Ne2, h2'],
      ?_, ?_, ?_, ?_⟩
    · simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · simp only [Gh.store, StoreWidth.byteWidth, h1', hit', hwk, hsf.1, hLoadOk, beq_self_eq_true, Bool.and_self]
    · intro i hi
      simp only [Gh.store, Gh.load, StoreWidth.byteWidth, h1', hit', hwk, hsf.2, hdone i hi, Bool.true_or]
    · intro i hi
      have hprev := htail i hi
      simp only [Gh.store, Gh.load, StoreWidth.byteWidth, h1', hit', hwk, hsf.2, hprev,
        Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
  · -- Pass 2 Exit -> Postcondition
    intro e mw g ⟨_, h2e, _, hok, hdone, htail⟩
    exact ⟨hok, h2e, hdone, htail⟩

/-- Generic zero-bespoke-Lean annotated program for ANY 3-pass sequential multi-loop kernel
(arbitrary right-associated pure lists), matching `fold_stmt_list` by `rfl`! -/
def vcGenAutoThreePassProg (numSlots frameBytes it1 val1 it2 ld2 val2 it3 ld3 val3 : Nat)
    (prefixStmts p1Stmts p2Stmts p3Stmts : List SWBreakStmt)
    (regs : RegFile) (roSize : Nat) : AnnProg :=
  ⟨numSlots, frameBytes, 2,
    vcGenFoldRightPure prefixStmts
      (.pair
        (.forLoop 2 it1 (vcGenWritesOnlyLoopInv it1 regs roSize)
          (vcGenFoldRightPure p1Stmts (.store .ram .u8 1 it1 val1)))
        (.pair
          (.forLoop 2 it2 (vcGenInitializedPassInv it2 regs roSize)
            (.pair (.load .ram .u8 ld2 1 it2)
              (vcGenFoldRightPure p2Stmts (.store .ram .u8 1 it2 val2))))
          (.forLoop 2 it3 (vcGenInitializedPassInv it3 regs roSize)
            (.pair (.load .ram .u8 ld3 1 it3)
              (vcGenFoldRightPure p3Stmts (.store .ram .u8 1 it3 val3))))))⟩

theorem vcGenAutoThreePassProg_erase {numSlots frameBytes it1 val1 it2 ld2 val2 it3 ld3 val3 : Nat}
    {prefixStmts p1Stmts p2Stmts p3Stmts : List SWBreakStmt}
    (hPref : vcGenAllPureNoLoop [1, 2] prefixStmts = true)
    (hP1 : vcGenAllPureNoLoop [1, 2, it1] p1Stmts = true)
    (hP2 : vcGenAllPureNoLoop [1, 2, it2] p2Stmts = true)
    (hP3 : vcGenAllPureNoLoop [1, 2, it3] p3Stmts = true)
    (regs : RegFile) (roSize : Nat) :
    (vcGenAutoThreePassProg numSlots frameBytes it1 val1 it2 ld2 val2 it3 ld3 val3
      prefixStmts p1Stmts p2Stmts p3Stmts regs roSize).erase =
    ⟨numSlots, frameBytes, 2,
      vcGenFoldRightPureSW prefixStmts
        (.pair
          (.forLoop 2 it1 (vcGenFoldRightPureSW p1Stmts (.store .ram .u8 1 it1 val1)))
          (.pair
            (.forLoop 2 it2 (.pair (.load .ram .u8 ld2 1 it2)
              (vcGenFoldRightPureSW p2Stmts (.store .ram .u8 1 it2 val2))))
            (.forLoop 2 it3 (.pair (.load .ram .u8 ld3 1 it3)
              (vcGenFoldRightPureSW p3Stmts (.store .ram .u8 1 it3 val3))))))⟩ := by
  simp only [vcGenAutoThreePassProg, AnnProg.erase,
    vcGenFoldRightPure_erase prefixStmts _ hPref, eraseAnn,
    vcGenFoldRightPure_erase p1Stmts _ hP1,
    vcGenFoldRightPure_erase p2Stmts _ hP2,
    vcGenFoldRightPure_erase p3Stmts _ hP3]

/-- Reusable preservation lemma for any initialized load-pure-store pass over `out0[0..len)`. -/
private theorem vcGenAuto_initPass_pres
    {itSlot ldDst valSlot : Nat} {bodyStmts : List SWBreakStmt}
    (hNe2 : (2 != itSlot) = true) (hNe1 : (1 != itSlot) = true)
    (hNeLd1 : (1 != ldDst) = true) (hNeLd2 : (2 != ldDst) = true) (hNeLdIt : (itSlot != ldDst) = true)
    (hBody : vcGenAllPureNoLoop [1, 2, itSlot] bodyStmts = true)
    {L : Layout} {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid L ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩ = true)
    (hlen : (regs .rdx).toNat ≤ out0.size)
    (Q : StatePred) :
    let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩
    ∀ k e mw g, k < (e 2).toNat → vcGenInitializedPassInv itSlot regs ro.size k e mw g →
      wpStmt a (.pair (.load .ram .u8 ldDst 1 itSlot)
        (vcGenFoldRightPure bodyStmts (.store .ram .u8 1 itSlot valSlot)))
        (fun e1 m1 g1 => e1 2 = e 2 ∧
          vcGenInitializedPassInv itSlot regs ro.size (k + 1)
            (X86_64CallLinkSem.updateSlot e1 itSlot (BitVec.ofNat 64 k + 1#64)) m1 g1)
        Q e mw g := by
  intro a k e mw g hk ⟨h1, h2e, hit, hok, hdone, htail⟩
  have hkLen : k < (regs .rdx).toNat := by rw [← h2e]; exact hk
  have hlf : loadFits a g.init (regs .rsi + w k) 1 = true :=
    roOutCall_loadFits_out (init := g.init) hv (i := k) (by omega) (hdone k hkLen)
  have hsf : storeFits a (regs .rsi + w k) 1 = true ∧ heapOff a (regs .rsi + w k) 1 = ro.size + k :=
    roOutCall_storeFits_out hv (i := k) (by omega)
  have hwk : BitVec.ofNat 64 k = w k := rfl
  have h1Ne : (1 == itSlot) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe1)
  have h2Ne : (2 == itSlot) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe2)
  have h1NeLd : (1 == ldDst) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeLd1)
  have h2NeLd : (2 == ldDst) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeLd2)
  have hitNeLd : (itSlot == ldDst) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeLdIt)
  have hLoadOk : (g.load a .ram (e 1 + e itSlot) LoadWidth.u8.byteWidth).ok = true := by
    simp only [Gh.load, LoadWidth.byteWidth, h1, hit, hwk, hlf, hok, beq_self_eq_true,
      Bool.and_self]
  simp only [wpStmt]
  refine vcGenFoldRightPure_wp bodyStmts _ _ _ _ _ _ hBody ?_
  intro e1 he1
  have h1' : e1 1 = regs .rsi := by
    have := he1 1 (by simp); simp only [upd_apply, h1NeLd, h1] at this; exact this
  have h2' : e1 2 = regs .rdx := by
    have := he1 2 (by simp); simp only [upd_apply, h2NeLd, h2e] at this; exact this
  have hit' : e1 itSlot = BitVec.ofNat 64 k := by
    have := he1 itSlot (by simp); simp only [upd_apply, hitNeLd, hit] at this; exact this
  simp only [wpStmt]
  refine ⟨h2'.trans h2e.symm, by simp [h1Ne, h1'], by simp [h2Ne, h2'],
    ?_, ?_, ?_, ?_⟩
  · simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · simp only [Gh.store, StoreWidth.byteWidth, h1', hit', hwk, hsf.1, hLoadOk, beq_self_eq_true, Bool.and_self]
  · intro i hi
    simp only [Gh.store, Gh.load, StoreWidth.byteWidth, h1', hit', hwk, hsf.2, hdone i hi, Bool.true_or]
  · intro i hi
    have hprev := htail i hi
    simp only [Gh.store, Gh.load, StoreWidth.byteWidth, h1', hit', hwk, hsf.2, hprev,
      Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega

/-- **Generic Zero-Bespoke-Lean VC Discharge for ANY 3-Pass Multi-Loop Bitwise/Crypto Kernel
(`vcGenAuto_threePass_writesOnly`):** discharges `AllVCs (vcGen ...)` automatically from
purely decidable syntactic checks (`by decide`)! -/
theorem vcGenAuto_threePass_writesOnly
    {numSlots frameBytes it1 val1 it2 ld2 val2 it3 ld3 val3 : Nat}
    {prefixStmts p1Stmts p2Stmts p3Stmts : List SWBreakStmt}
    (hNe1_2 : (2 != it1) = true) (hNe1_1 : (1 != it1) = true)
    (hNe2_2 : (2 != it2) = true) (hNe2_1 : (1 != it2) = true)
    (hNeLd2_1 : (1 != ld2) = true) (hNeLd2_2 : (2 != ld2) = true) (hNeLd2_it : (it2 != ld2) = true)
    (hNe3_2 : (2 != it3) = true) (hNe3_1 : (1 != it3) = true)
    (hNeLd3_1 : (1 != ld3) = true) (hNeLd3_2 : (2 != ld3) = true) (hNeLd3_it : (it3 != ld3) = true)
    (hPref : vcGenAllPureNoLoop [1, 2] prefixStmts = true)
    (hP1 : vcGenAllPureNoLoop [1, 2, it1] p1Stmts = true)
    (hP2 : vcGenAllPureNoLoop [1, 2, it2] p2Stmts = true)
    (hP3 : vcGenAllPureNoLoop [1, 2, it3] p3Stmts = true)
    {L : Layout} {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid L ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩ = true)
    (hlen : (regs .rdx).toNat ≤ out0.size) :
    let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩
    AllVCs (vcGen a
      (vcGenAutoThreePassProg numSlots frameBytes it1 val1 it2 ld2 val2 it3 ld3 val3
        prefixStmts p1Stmts p2Stmts p3Stmts regs ro.size)
      (fun e mw g =>
        e = X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) ∧
        mw = ⟨memOf a⟩ ∧ g = ⟨fun _ => false, true⟩)
      (fun retVal _ _ g =>
        retVal = regs .rdx ∧
        (∀ i, i < (regs .rdx).toNat → g.init (ro.size + i) = true) ∧
        (∀ i, (regs .rdx).toNat ≤ i → g.init (ro.size + i) = false))) := by
  intro a
  have hNoP1 : hasLoop (vcGenFoldRightPure p1Stmts (.store .ram .u8 1 it1 val1)) = false :=
    vcGenFoldRightPure_hasLoop p1Stmts _ hP1
  have hNoP2 : hasLoop (vcGenFoldRightPure p2Stmts (.store .ram .u8 1 it2 val2)) = false :=
    vcGenFoldRightPure_hasLoop p2Stmts _ hP2
  have hNoP3 : hasLoop (vcGenFoldRightPure p3Stmts (.store .ram .u8 1 it3 val3)) = false :=
    vcGenFoldRightPure_hasLoop p3Stmts _ hP3
  have h1Ne1 : (1 == it1) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe1_1)
  have h2Ne1 : (2 == it1) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe1_2)
  have h1Ne2 : (1 == it2) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe2_1)
  have h2Ne2 : (2 == it2) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe2_2)
  have h1Ne3 : (1 == it3) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe3_1)
  have h2Ne3 : (2 == it3) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe3_2)
  simp only [vcGen, vcGenAutoThreePassProg, vcGenFoldRightPure_vc prefixStmts _ _ _ hPref,
    vcStmt, hasLoop, hNoP1, hNoP2, hNoP3, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    List.cons_append, List.nil_append, AllVCs, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Entry VC
    intro e mw g ⟨he, hmw, hg⟩
    subst he hmw hg
    refine vcGenFoldRightPure_wp prefixStmts _ _ _ _ _ _ hPref ?_
    intro e1 he1
    have h1 : e1 1 = regs .rsi := by simpa [X86_64CallLinkSem.initSlotEnv] using he1 1 (by simp)
    have h2 : e1 2 = regs .rdx := by simpa [X86_64CallLinkSem.initSlotEnv] using he1 2 (by simp)
    simp only [wpStmt]
    refine ⟨bne_iff_ne.mp hNe1_2, by simp [h1Ne1, h1], by simp [h2Ne1, h2],
      by simp, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  · -- Pass 1 Preservation
    intro k e mw g hk ⟨h1, h2e, hit, hok, hdone, htail⟩
    have hkLen : k < (regs .rdx).toNat := by rw [← h2e]; exact hk
    have hsf : storeFits a (regs .rsi + w k) 1 = true ∧ heapOff a (regs .rsi + w k) 1 = ro.size + k :=
      roOutCall_storeFits_out hv (i := k) (by omega)
    have hwk : BitVec.ofNat 64 k = w k := rfl
    refine vcGenFoldRightPure_wp p1Stmts _ _ _ e mw g hP1 ?_
    intro e1 he1
    have h1' : e1 1 = regs .rsi := (he1 1 (by simp)).trans h1
    have h2' : e1 2 = regs .rdx := (he1 2 (by simp)).trans h2e
    have hit' : e1 it1 = BitVec.ofNat 64 k := (he1 it1 (by simp)).trans hit
    simp only [wpStmt]
    refine ⟨h2'.trans h2e.symm, by simp [h1Ne1, h1'], by simp [h2Ne1, h2'],
      ?_, ?_, ?_, ?_⟩
    · simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · simp only [Gh.store, StoreWidth.byteWidth, h1', hit', hwk, hsf.1, hok, beq_self_eq_true, Bool.and_self]
    · intro i hi
      by_cases hik : i = k
      · subst hik
        simp only [h1', hit', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, Nat.le_refl,
          Nat.lt_add_one, decide_true, Bool.and_true, Bool.or_true]
      · have hilt : i < k := by omega
        simp only [h1', hit', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, hdone i hilt, Bool.true_or]
    · intro i hi
      have hprev := htail i (by omega)
      simp only [h1', hit', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, hprev, Bool.false_or,
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
  · -- Pass 1 Exit -> Pass 2 Entry
    intro e mw g ⟨h1, h2e, _, hok, hdone, htail⟩
    simp only [wpStmt]
    refine ⟨bne_iff_ne.mp hNe2_2, by simp [h1Ne2, h1], by simp [h2Ne2, h2e],
      by simp, hok, by rw [← h2e]; exact hdone, by rw [← h2e]; exact htail⟩
  · -- Pass 2 Preservation
    exact vcGenAuto_initPass_pres hNe2_2 hNe2_1 hNeLd2_1 hNeLd2_2 hNeLd2_it hP2 hv hlen _
  · -- Pass 2 Exit -> Pass 3 Entry
    intro e mw g ⟨h1, h2e, _, hok, hdone, htail⟩
    simp only [wpStmt]
    refine ⟨bne_iff_ne.mp hNe3_2, by simp [h1Ne3, h1], by simp [h2Ne3, h2e],
      by simp, hok, hdone, htail⟩
  · -- Pass 3 Preservation
    exact vcGenAuto_initPass_pres hNe3_2 hNe3_1 hNeLd3_1 hNeLd3_2 hNeLd3_it hP3 hv hlen _
  · -- Pass 3 Exit -> Postcondition
    intro e mw g ⟨_, h2e, _, hok, hdone, htail⟩
    exact ⟨hok, h2e, hdone, htail⟩

/-- Generic zero-bespoke-Lean annotated program for ANY truly 2-level nested loop kernel
(arbitrary right-associated pure lists), matching `fold_stmt_list` by `rfl`! -/
def vcGenAutoNested2DProg (numSlots frameBytes itOut cntIn itIn valSlot : Nat)
    (prefixStmts preInStmts postInStmts : List SWBreakStmt) (innerBody : SWBreakStmt)
    (regs : RegFile) (roSize : Nat) : VcGenNestedAnnProg :=
  ⟨numSlots, frameBytes, 2,
    vcGenNestedFoldRightPure prefixStmts
      (.forLoop 2 itOut (fun _ => vcGenWritesOnlyLoopInv itOut regs roSize)
        (vcGenNestedFoldRightPure preInStmts
          (.pair
            (.forLoop cntIn itIn
              (fun Q _ e mw g => ∀ e1, e1 1 = e 1 → e1 2 = e 2 → e1 itOut = e itOut → Q e1 mw g)
              (vcGenNestedLiftPure innerBody))
            (vcGenNestedFoldRightPure postInStmts
              (.store .ram .u8 1 itOut valSlot)))))⟩

theorem vcGenAutoNested2DProg_erase {numSlots frameBytes itOut cntIn itIn valSlot : Nat}
    {prefixStmts preInStmts postInStmts : List SWBreakStmt} {innerBody : SWBreakStmt}
    (hPref : vcGenAllPureNoLoop [1, 2] prefixStmts = true)
    (hPreIn : vcGenAllPureNoLoop [1, 2, itOut] preInStmts = true)
    (hInner : vcGenIsPureNoLoop [1, 2, itOut, cntIn] innerBody = true)
    (hPostIn : vcGenAllPureNoLoop [1, 2, itOut] postInStmts = true)
    (regs : RegFile) (roSize : Nat) :
    (vcGenAutoNested2DProg numSlots frameBytes itOut cntIn itIn valSlot
      prefixStmts preInStmts postInStmts innerBody regs roSize).erase =
    ⟨numSlots, frameBytes, 2,
      vcGenFoldRightPureSW prefixStmts
        (.forLoop 2 itOut
          (vcGenFoldRightPureSW preInStmts
            (.pair (.forLoop cntIn itIn innerBody)
              (vcGenFoldRightPureSW postInStmts (.store .ram .u8 1 itOut valSlot)))))⟩ := by
  simp only [vcGenAutoNested2DProg, VcGenNestedAnnProg.erase,
    vcGenNestedFoldRightPure_erase prefixStmts _ hPref, vcGenNestedErase,
    vcGenNestedFoldRightPure_erase preInStmts _ hPreIn,
    vcGenNestedLiftPure_erase innerBody hInner,
    vcGenNestedFoldRightPure_erase postInStmts _ hPostIn]

/-- **Generic Zero-Bespoke-Lean VC Discharge for ANY 2-Level Nested-Loop Kernel
(`vcGenAuto_nested2D_writesOnly`):** discharges `AllVCs (vcGenNested ...)` automatically
from purely decidable syntactic checks (`by decide`), enabling direct composition with
`vcGenNested_to_bridge_spec_verified` (`ExecRALinkedStrictFlags` + `ExecRALinked`)! -/
theorem vcGenAuto_nested2D_writesOnly
    {numSlots frameBytes itOut cntIn itIn valSlot : Nat}
    {prefixStmts preInStmts postInStmts : List SWBreakStmt} {innerBody : SWBreakStmt}
    (hNeOut : (2 != itOut) = true) (hNeOut1 : (1 != itOut) = true)
    (hNeIn : (cntIn != itIn) = true)
    (hNeIn1 : (1 != itIn) = true) (hNeIn2 : (2 != itIn) = true) (hNeInOut : (itOut != itIn) = true)
    (hPref : vcGenAllPureNoLoop [1, 2] prefixStmts = true)
    (hPreIn : vcGenAllPureNoLoop [1, 2, itOut] preInStmts = true)
    (hInner : vcGenIsPureNoLoop [1, 2, itOut, cntIn] innerBody = true)
    (hPostIn : vcGenAllPureNoLoop [1, 2, itOut] postInStmts = true)
    {L : Layout} {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid L ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩ = true)
    (hlen : (regs .rdx).toNat ≤ out0.size) :
    let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩
    AllVCs (vcGenNested a
      (vcGenAutoNested2DProg numSlots frameBytes itOut cntIn itIn valSlot
        prefixStmts preInStmts postInStmts innerBody regs ro.size)
      (fun e mw g =>
        e = X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) ∧
        mw = ⟨memOf a⟩ ∧ g = ⟨fun _ => false, true⟩)
      (fun retVal _ _ g =>
        retVal = regs .rdx ∧
        (∀ i, i < (regs .rdx).toNat → g.init (ro.size + i) = true) ∧
        (∀ i, (regs .rdx).toNat ≤ i → g.init (ro.size + i) = false))) := by
  intro a
  have h1NeOut : (1 == itOut) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeOut1)
  have h2NeOut : (2 == itOut) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeOut)
  have h1NeIn : (1 == itIn) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeIn1)
  have h2NeIn : (2 == itIn) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeIn2)
  have hOutNeIn : (itOut == itIn) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeInOut)
  simp only [vcGenNested, vcGenAutoNested2DProg,
    vcGenNestedFoldRightPure_vc prefixStmts _ _ _ hPref, vcGenNestedVc, AllVCs, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Entry VC
    intro e mw g ⟨he, hmw, hg⟩
    subst he hmw hg
    refine vcGenNestedFoldRightPure_wp prefixStmts _ _ _ _ _ _ hPref ?_
    intro e1 he1
    have h1 : e1 1 = regs .rsi := by simpa [X86_64CallLinkSem.initSlotEnv] using he1 1 (by simp)
    have h2 : e1 2 = regs .rdx := by simpa [X86_64CallLinkSem.initSlotEnv] using he1 2 (by simp)
    simp only [vcGenNestedWp]
    refine ⟨bne_iff_ne.mp hNeOut, by simp [h1NeOut, h1], by simp [h2NeOut, h2],
      by simp, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩
  · -- Outer Preservation -> enter inner loop -> postIn -> store.u8 -> outer inv (k + 1)
    intro k e mw g hk ⟨h1, h2e, hit, hok, hdone, htail⟩
    have hkLen : k < (regs .rdx).toNat := by rw [← h2e]; exact hk
    have hsf : storeFits a (regs .rsi + w k) 1 = true ∧ heapOff a (regs .rsi + w k) 1 = ro.size + k :=
      roOutCall_storeFits_out hv (i := k) (by omega)
    have hwk : BitVec.ofNat 64 k = w k := rfl
    refine vcGenNestedFoldRightPure_wp preInStmts _ _ _ e mw g hPreIn ?_
    intro e1 he1
    have h1' : e1 1 = regs .rsi := (he1 1 (by simp)).trans h1
    have h2' : e1 2 = regs .rdx := (he1 2 (by simp)).trans h2e
    have hit' : e1 itOut = BitVec.ofNat 64 k := (he1 itOut (by simp)).trans hit
    simp only [vcGenNestedWp]
    refine ⟨bne_iff_ne.mp hNeIn, ?_⟩
    intro e2 he2_1 he2_2 he2_it
    have h1'' : e2 1 = regs .rsi := by simpa [upd_apply, h1NeIn, h1'] using he2_1
    have h2'' : e2 2 = regs .rdx := by simpa [upd_apply, h2NeIn, h2'] using he2_2
    have hit'' : e2 itOut = BitVec.ofNat 64 k := by simpa [upd_apply, hOutNeIn, hit'] using he2_it
    refine vcGenNestedFoldRightPure_wp postInStmts _ _ _ e2 mw g hPostIn ?_
    intro e3 he3
    have h1''' : e3 1 = regs .rsi := (he3 1 (by simp)).trans h1''
    have h2''' : e3 2 = regs .rdx := (he3 2 (by simp)).trans h2''
    have hit''' : e3 itOut = BitVec.ofNat 64 k := (he3 itOut (by simp)).trans hit''
    simp only [vcGenNestedWp]
    refine ⟨h2'''.trans h2e.symm, by simp [h1NeOut, h1'''],
      by simp [h2NeOut, h2'''], ?_, ?_, ?_, ?_⟩
    · simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · simp only [Gh.store, StoreWidth.byteWidth, h1''', hit''', hwk, hsf.1, hok, beq_self_eq_true, Bool.and_self]
    · intro i hi
      by_cases hik : i = k
      · subst hik
        simp only [h1''', hit''', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, Nat.le_refl,
          Nat.lt_add_one, decide_true, Bool.and_true, Bool.or_true]
      · have hilt : i < k := by omega
        simp only [h1''', hit''', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, hdone i hilt, Bool.true_or]
    · intro i hi
      have hprev := htail i (by omega)
      simp only [h1''', hit''', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, hprev, Bool.false_or,
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
  · -- Outer Exit -> Postcondition
    intro e mw g ⟨_, h2e, _, hok, hdone, htail⟩
    exact ⟨hok, h2e, by rw [← h2e]; exact hdone, by rw [← h2e]; exact htail⟩
  · -- Inner Nested Loop VCs (for ALL kOut cntOutVal!)
    intro kOut cntOutVal
    simp only [vcGenNestedFoldRightPure_vc preInStmts _ _ _ hPreIn,
      vcGenNestedVc, vcGenNestedFoldRightPure_vc postInStmts _ _ _ hPostIn,
      vcGenNestedLiftPure_vc innerBody _ _ hInner,
      List.append_nil, AllVCs, and_true]
    refine ⟨?_, ?_, fun _ _ => trivial⟩
    · -- Inner loop preservation
      intro kIn e mw g _ hInvIn
      refine vcGenNestedLiftPure_wp innerBody _ _ e mw g hInner ?_
      intro e1 he1
      refine ⟨he1 cntIn (by simp), ?_⟩
      intro e2 he2_1 he2_2 he2_it
      exact hInvIn e2
        (by simpa [upd_apply, h1NeIn, he1 1 (by simp)] using he2_1)
        (by simpa [upd_apply, h2NeIn, he1 2 (by simp)] using he2_2)
        (by simpa [upd_apply, hOutNeIn, he1 itOut (by simp)] using he2_it)
    · -- Inner loop exit
      intro e mw g hInvIn
      exact hInvIn e rfl rfl rfl

/-! ============================================================================
    SECTION 5B: Postcondition-Parameterized Multi-Pass & Memory-Accessing
                Nested-2D VCGen Combinators (`vcGenAuto_twoPass_spec`,
                `vcGenAuto_nested2D_spec`)
    ============================================================================ -/

/-- Conjunction distribution of `wpStmt` over any pure loop-free statement `s`. -/
theorem vcGenLiftPureNoLoop_wp_conj {a : Call} {keep : List Nat} :
    ∀ (s : SWBreakStmt) (Q1 Q2 B : StatePred) (e : SEnv) (mw : World) (g : Gh),
      vcGenIsPureNoLoop keep s = true →
      wpStmt a (vcGenLiftPureNoLoop s) Q1 B e mw g →
      wpStmt a (vcGenLiftPureNoLoop s) Q2 B e mw g →
      wpStmt a (vcGenLiftPureNoLoop s) (fun e1 m1 g1 => Q1 e1 m1 g1 ∧ Q2 e1 m1 g1) B e mw g
  | .nop, _, _, _, _, _, _, _, h1, h2 => ⟨h1, h2⟩
  | .setConst _ _, _, _, _, _, _, _, _, h1, h2 => ⟨h1, h2⟩
  | .copy _ _, _, _, _, _, _, _, _, h1, h2 => ⟨h1, h2⟩
  | .binOp _ _ _ _, _, _, _, _, _, _, _, h1, h2 => ⟨h1, h2⟩
  | .ifNz _ t eBr, Q1, Q2, B, e, mw, g, h, h1, h2 => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    exact ⟨fun hc => vcGenLiftPureNoLoop_wp_conj t Q1 Q2 B e mw g h.1 (h1.1 hc) (h2.1 hc),
           fun hc => vcGenLiftPureNoLoop_wp_conj eBr Q1 Q2 B e mw g h.2 (h1.2 hc) (h2.2 hc)⟩
  | .pair s1 s2, Q1, Q2, B, e, mw, g, h, h1, h2 => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    have hComb := vcGenLiftPureNoLoop_wp_conj s1
      (wpStmt a (vcGenLiftPureNoLoop s2) Q1 B)
      (wpStmt a (vcGenLiftPureNoLoop s2) Q2 B)
      B e mw g h.1 h1 h2
    -- Apply mono on s1 to turn the conjoined continuation into wpStmt of s2 on the conjoined Q
    have hMono : ∀ (s : SWBreakStmt) (P1 P2 B : StatePred),
        vcGenIsPureNoLoop keep s = true →
        (∀ e' m' g', P1 e' m' g' → P2 e' m' g') →
        ∀ e' m' g', wpStmt a (vcGenLiftPureNoLoop s) P1 B e' m' g' →
          wpStmt a (vcGenLiftPureNoLoop s) P2 B e' m' g' := by
      intro s
      induction s with
      | nop => intro P1 P2 B _ hImp e' m' g' hp; exact hImp _ _ _ hp
      | setConst d v => intro P1 P2 B _ hImp e' m' g' hp; exact hImp _ _ _ hp
      | copy d src => intro P1 P2 B _ hImp e' m' g' hp; exact hImp _ _ _ hp
      | binOp op d x y => intro P1 P2 B _ hImp e' m' g' hp; exact hImp _ _ _ hp
      | ifNz c t eBr iht ihe =>
        intro P1 P2 B hs hImp e' m' g' hp
        simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at hs
        exact ⟨fun hc => iht P1 P2 B hs.1 hImp e' m' g' (hp.1 hc),
               fun hc => ihe P1 P2 B hs.2 hImp e' m' g' (hp.2 hc)⟩
      | pair u1 u2 ih1 ih2 =>
        intro P1 P2 B hs hImp e' m' g' hp
        simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at hs
        exact ih1 _ _ B hs.1 (fun e'' m'' g'' h' => ih2 P1 P2 B hs.2 hImp e'' m'' g'' h') e' m' g' hp
      | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _
      | call _ _ _ _ | callSW _ _ _ _ | forLoop _ _ _ | breakIf _ =>
        intro _ _ _ hs; simp [vcGenIsPureNoLoop] at hs
    exact hMono s1 _ _ B h.1
      (fun e' m' g' ⟨ha, hb⟩ => vcGenLiftPureNoLoop_wp_conj s2 Q1 Q2 B e' m' g' h.2 ha hb)
      e mw g hComb
  | .load _ _ _ _ _, _, _, _, _, _, _, h, _, _ | .loadBE _ _ _ _ _, _, _, _, _, _, _, h, _, _
  | .store _ _ _ _ _, _, _, _, _, _, _, h, _, _ | .storeBE _ _ _ _ _, _, _, _, _, _, _, h, _, _
  | .call _ _ _ _, _, _, _, _, _, _, h, _, _ | .callSW _ _ _ _, _, _, _, _, _, _, h, _, _
  | .forLoop _ _ _, _, _, _, _, _, _, h, _, _ | .breakIf _, _, _, _, _, _, _, h, _, _ => by
    simp [vcGenIsPureNoLoop] at h

/-- Monotonicity of `wpStmt` over a right-associated pure statement list. -/
theorem vcGenFoldRightPure_wp_mono {a : Call} {keep : List Nat} :
    ∀ (ss : List SWBreakStmt) (P1 P2 B : StatePred),
      vcGenAllPureNoLoop keep ss = true →
      (∀ e m g, P1 e m g → P2 e m g) →
      ∀ e m g, wpStmt a (vcGenFoldRightPure ss .nop) P1 B e m g →
        wpStmt a (vcGenFoldRightPure ss .nop) P2 B e m g
  | [], _, _, _, _, hImp, e, m, g, h => hImp e m g h
  | s :: ss, P1, P2, B, h, hImp, e, m, g, hp => by
    simp only [vcGenAllPureNoLoop, Bool.and_eq_true] at h
    simp only [vcGenFoldRightPure, wpStmt] at hp ⊢
    have hMono : ∀ (u : SWBreakStmt) (Q1 Q2 : StatePred),
        vcGenIsPureNoLoop keep u = true →
        (∀ e' m' g', Q1 e' m' g' → Q2 e' m' g') →
        ∀ e' m' g', wpStmt a (vcGenLiftPureNoLoop u) Q1 B e' m' g' →
          wpStmt a (vcGenLiftPureNoLoop u) Q2 B e' m' g' := by
      intro u
      induction u with
      | nop => intro Q1 Q2 _ hI e' m' g' hp'; exact hI _ _ _ hp'
      | setConst _ _ => intro Q1 Q2 _ hI e' m' g' hp'; exact hI _ _ _ hp'
      | copy _ _ => intro Q1 Q2 _ hI e' m' g' hp'; exact hI _ _ _ hp'
      | binOp _ _ _ _ => intro Q1 Q2 _ hI e' m' g' hp'; exact hI _ _ _ hp'
      | ifNz _ t eBr iht ihe =>
        intro Q1 Q2 hu hI e' m' g' hp'
        simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at hu
        exact ⟨fun hc => iht Q1 Q2 hu.1 hI e' m' g' (hp'.1 hc),
               fun hc => ihe Q1 Q2 hu.2 hI e' m' g' (hp'.2 hc)⟩
      | pair u1 u2 ih1 ih2 =>
        intro Q1 Q2 hu hI e' m' g' hp'
        simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at hu
        exact ih1 _ _ hu.1 (fun e'' m'' g'' h' => ih2 Q1 Q2 hu.2 hI e'' m'' g'' h') e' m' g' hp'
      | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _
      | call _ _ _ _ | callSW _ _ _ _ | forLoop _ _ _ | breakIf _ =>
        intro _ _ hu; simp [vcGenIsPureNoLoop] at hu
    exact hMono s _ _ h.1
      (fun e' m' g' h' => vcGenFoldRightPure_wp_mono ss P1 P2 B h.2 hImp e' m' g' h')
      e m g hp

/-- Combine a pure-list `wpStmt` establishing `P` with any continuation `tail` whose `wpStmt`
    needs both `P` and preserved `keep` slots. -/
theorem vcGenFoldRightPure_wp_with_pred {a : Call} {keep : List Nat} :
    ∀ (ss : List SWBreakStmt) (tail : AnnStmt) (P Q B : StatePred)
      (e : SEnv) (mw : World) (g : Gh),
      vcGenAllPureNoLoop keep ss = true →
      wpStmt a (vcGenFoldRightPure ss .nop) P B e mw g →
      (∀ e1, (∀ r, r ∈ keep → e1 r = e r) → P e1 mw g → wpStmt a tail Q B e1 mw g) →
      wpStmt a (vcGenFoldRightPure ss tail) Q B e mw g
  | [], _, _, _, _, e, _, _, _, hP, hTail => hTail e (fun _ _ => rfl) hP
  | s :: ss, tail, P, Q, B, e, mw, g, h, hP, hTail => by
    simp only [vcGenAllPureNoLoop, Bool.and_eq_true] at h
    simp only [vcGenFoldRightPure, wpStmt] at hP ⊢
    have hKeep : wpStmt a (vcGenLiftPureNoLoop s) (fun e1 m1 g1 =>
        (∀ r, r ∈ keep → e1 r = e r) ∧ m1 = mw ∧ g1 = g) B e mw g :=
      vcGenLiftPureNoLoop_wp s _ B e mw g h.1 (fun e1 he1 => ⟨he1, rfl, rfl⟩)
    have hBoth := vcGenLiftPureNoLoop_wp_conj s _ _ B e mw g h.1 hKeep hP
    have hStep : ∀ (u : SWBreakStmt) (Q1 Q2 : StatePred),
        vcGenIsPureNoLoop keep u = true →
        (∀ e' m' g', Q1 e' m' g' → Q2 e' m' g') →
        ∀ e' m' g', wpStmt a (vcGenLiftPureNoLoop u) Q1 B e' m' g' →
          wpStmt a (vcGenLiftPureNoLoop u) Q2 B e' m' g' := by
      intro u
      induction u with
      | nop => intro Q1 Q2 _ hI e' m' g' hp'; exact hI _ _ _ hp'
      | setConst _ _ => intro Q1 Q2 _ hI e' m' g' hp'; exact hI _ _ _ hp'
      | copy _ _ => intro Q1 Q2 _ hI e' m' g' hp'; exact hI _ _ _ hp'
      | binOp _ _ _ _ => intro Q1 Q2 _ hI e' m' g' hp'; exact hI _ _ _ hp'
      | ifNz _ t eBr iht ihe =>
        intro Q1 Q2 hu hI e' m' g' hp'
        simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at hu
        exact ⟨fun hc => iht Q1 Q2 hu.1 hI e' m' g' (hp'.1 hc),
               fun hc => ihe Q1 Q2 hu.2 hI e' m' g' (hp'.2 hc)⟩
      | pair u1 u2 ih1 ih2 =>
        intro Q1 Q2 hu hI e' m' g' hp'
        simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at hu
        exact ih1 _ _ hu.1 (fun e'' m'' g'' h' => ih2 Q1 Q2 hu.2 hI e'' m'' g'' h') e' m' g' hp'
      | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _
      | call _ _ _ _ | callSW _ _ _ _ | forLoop _ _ _ | breakIf _ =>
        intro _ _ hu; simp [vcGenIsPureNoLoop] at hu
    exact hStep s _ _ h.1
      (fun e1 m1 g1 ⟨⟨he1, hm1, hg1⟩, hP1⟩ => by
        rcases hm1 with rfl
        rcases hg1 with rfl
        exact vcGenFoldRightPure_wp_with_pred ss tail P Q B e1 m1 g1 h.2 hP1
          (fun e2 he2 hP2 => hTail e2 (fun r hr => (he2 r hr).trans (he1 r hr)) hP2))
      e mw g hBoth

/-- Nested-statement analogue of `vcGenLiftPureNoLoop_wp_conj`. -/
theorem vcGenNestedLiftPure_wp_conj {a : Call} {keep : List Nat} :
    ∀ (s : SWBreakStmt) (Q1 Q2 B : StatePred) (e : SEnv) (mw : World) (g : Gh),
      vcGenIsPureNoLoop keep s = true →
      vcGenNestedWp a (vcGenNestedLiftPure s) Q1 B e mw g →
      vcGenNestedWp a (vcGenNestedLiftPure s) Q2 B e mw g →
      vcGenNestedWp a (vcGenNestedLiftPure s) (fun e1 m1 g1 => Q1 e1 m1 g1 ∧ Q2 e1 m1 g1) B e mw g
  | .nop, _, _, _, _, _, _, _, h1, h2 => ⟨h1, h2⟩
  | .setConst _ _, _, _, _, _, _, _, _, h1, h2 => ⟨h1, h2⟩
  | .copy _ _, _, _, _, _, _, _, _, h1, h2 => ⟨h1, h2⟩
  | .binOp _ _ _ _, _, _, _, _, _, _, _, h1, h2 => ⟨h1, h2⟩
  | .ifNz _ t eBr, Q1, Q2, B, e, mw, g, h, h1, h2 => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    exact ⟨fun hc => vcGenNestedLiftPure_wp_conj t Q1 Q2 B e mw g h.1 (h1.1 hc) (h2.1 hc),
           fun hc => vcGenNestedLiftPure_wp_conj eBr Q1 Q2 B e mw g h.2 (h1.2 hc) (h2.2 hc)⟩
  | .pair s1 s2, Q1, Q2, B, e, mw, g, h, h1, h2 => by
    simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at h
    have hComb := vcGenNestedLiftPure_wp_conj s1
      (vcGenNestedWp a (vcGenNestedLiftPure s2) Q1 B)
      (vcGenNestedWp a (vcGenNestedLiftPure s2) Q2 B)
      B e mw g h.1 h1 h2
    have hMono : ∀ (u : SWBreakStmt) (P1 P2 : StatePred),
        vcGenIsPureNoLoop keep u = true →
        (∀ e' m' g', P1 e' m' g' → P2 e' m' g') →
        ∀ e' m' g', vcGenNestedWp a (vcGenNestedLiftPure u) P1 B e' m' g' →
          vcGenNestedWp a (vcGenNestedLiftPure u) P2 B e' m' g' := by
      intro u
      induction u with
      | nop => intro P1 P2 _ hI e' m' g' hp; exact hI _ _ _ hp
      | setConst _ _ => intro P1 P2 _ hI e' m' g' hp; exact hI _ _ _ hp
      | copy _ _ => intro P1 P2 _ hI e' m' g' hp; exact hI _ _ _ hp
      | binOp _ _ _ _ => intro P1 P2 _ hI e' m' g' hp; exact hI _ _ _ hp
      | ifNz _ t eBr iht ihe =>
        intro P1 P2 hu hI e' m' g' hp
        simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at hu
        exact ⟨fun hc => iht P1 P2 hu.1 hI e' m' g' (hp.1 hc),
               fun hc => ihe P1 P2 hu.2 hI e' m' g' (hp.2 hc)⟩
      | pair u1 u2 ih1 ih2 =>
        intro P1 P2 hu hI e' m' g' hp
        simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at hu
        exact ih1 _ _ hu.1 (fun e'' m'' g'' h' => ih2 P1 P2 hu.2 hI e'' m'' g'' h') e' m' g' hp
      | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _
      | call _ _ _ _ | callSW _ _ _ _ | forLoop _ _ _ | breakIf _ =>
        intro _ _ hu; simp [vcGenIsPureNoLoop] at hu
    exact hMono s1 _ _ h.1
      (fun e' m' g' ⟨ha, hb⟩ => vcGenNestedLiftPure_wp_conj s2 Q1 Q2 B e' m' g' h.2 ha hb)
      e mw g hComb
  | .load _ _ _ _ _, _, _, _, _, _, _, h, _, _ | .loadBE _ _ _ _ _, _, _, _, _, _, _, h, _, _
  | .store _ _ _ _ _, _, _, _, _, _, _, h, _, _ | .storeBE _ _ _ _ _, _, _, _, _, _, _, h, _, _
  | .call _ _ _ _, _, _, _, _, _, _, h, _, _ | .callSW _ _ _ _, _, _, _, _, _, _, h, _, _
  | .forLoop _ _ _, _, _, _, _, _, _, h, _, _ | .breakIf _, _, _, _, _, _, _, h, _, _ => by
    simp [vcGenIsPureNoLoop] at h

/-- Nested-statement analogue of `vcGenFoldRightPure_wp_with_pred`. -/
theorem vcGenNestedFoldRightPure_wp_with_pred {a : Call} {keep : List Nat} :
    ∀ (ss : List SWBreakStmt) (tail : VcGenNestedAnnStmt) (P Q B : StatePred)
      (e : SEnv) (mw : World) (g : Gh),
      vcGenAllPureNoLoop keep ss = true →
      vcGenNestedWp a (vcGenNestedFoldRightPure ss .nop) P B e mw g →
      (∀ e1, (∀ r, r ∈ keep → e1 r = e r) → P e1 mw g → vcGenNestedWp a tail Q B e1 mw g) →
      vcGenNestedWp a (vcGenNestedFoldRightPure ss tail) Q B e mw g
  | [], _, _, _, _, e, _, _, _, hP, hTail => hTail e (fun _ _ => rfl) hP
  | s :: ss, tail, P, Q, B, e, mw, g, h, hP, hTail => by
    simp only [vcGenAllPureNoLoop, Bool.and_eq_true] at h
    simp only [vcGenNestedFoldRightPure, vcGenNestedWp] at hP ⊢
    have hKeep : vcGenNestedWp a (vcGenNestedLiftPure s) (fun e1 m1 g1 =>
        (∀ r, r ∈ keep → e1 r = e r) ∧ m1 = mw ∧ g1 = g) B e mw g :=
      vcGenNestedLiftPure_wp s _ B e mw g h.1 (fun e1 he1 => ⟨he1, rfl, rfl⟩)
    have hBoth := vcGenNestedLiftPure_wp_conj s _ _ B e mw g h.1 hKeep hP
    have hStep : ∀ (u : SWBreakStmt) (Q1 Q2 : StatePred),
        vcGenIsPureNoLoop keep u = true →
        (∀ e' m' g', Q1 e' m' g' → Q2 e' m' g') →
        ∀ e' m' g', vcGenNestedWp a (vcGenNestedLiftPure u) Q1 B e' m' g' →
          vcGenNestedWp a (vcGenNestedLiftPure u) Q2 B e' m' g' := by
      intro u
      induction u with
      | nop => intro Q1 Q2 _ hI e' m' g' hp'; exact hI _ _ _ hp'
      | setConst _ _ => intro Q1 Q2 _ hI e' m' g' hp'; exact hI _ _ _ hp'
      | copy _ _ => intro Q1 Q2 _ hI e' m' g' hp'; exact hI _ _ _ hp'
      | binOp _ _ _ _ => intro Q1 Q2 _ hI e' m' g' hp'; exact hI _ _ _ hp'
      | ifNz _ t eBr iht ihe =>
        intro Q1 Q2 hu hI e' m' g' hp'
        simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at hu
        exact ⟨fun hc => iht Q1 Q2 hu.1 hI e' m' g' (hp'.1 hc),
               fun hc => ihe Q1 Q2 hu.2 hI e' m' g' (hp'.2 hc)⟩
      | pair u1 u2 ih1 ih2 =>
        intro Q1 Q2 hu hI e' m' g' hp'
        simp only [vcGenIsPureNoLoop, Bool.and_eq_true] at hu
        exact ih1 _ _ hu.1 (fun e'' m'' g'' h' => ih2 Q1 Q2 hu.2 hI e'' m'' g'' h') e' m' g' hp'
      | load _ _ _ _ _ | loadBE _ _ _ _ _ | store _ _ _ _ _ | storeBE _ _ _ _ _
      | call _ _ _ _ | callSW _ _ _ _ | forLoop _ _ _ | breakIf _ =>
        intro _ _ hu; simp [vcGenIsPureNoLoop] at hu
    exact hStep s _ _ h.1
      (fun e1 m1 g1 ⟨⟨he1, hm1, hg1⟩, hP1⟩ => by
        rcases hm1 with rfl
        rcases hg1 with rfl
        exact vcGenNestedFoldRightPure_wp_with_pred ss tail P Q B e1 m1 g1 h.2 hP1
          (fun e2 he2 hP2 => hTail e2 (fun r hr => (he2 r hr).trans (he1 r hr)) hP2))
      e mw g hBoth

/-- Postcondition-parameterized annotated 2-pass program: augments the automatically
discharged write/init safety invariants with caller-supplied functional memory-content
invariants `memInv1`, `memInv2 : LoopInv` over `(k, e, mw, g)`. -/
def vcGenAutoTwoPassSpecProg (numSlots frameBytes it1 val1 it2 ldDst val2 : Nat)
    (prefixStmts p1Stmts p2Stmts : List SWBreakStmt)
    (regs : RegFile) (roSize : Nat)
    (memInv1 memInv2 : LoopInv) : AnnProg :=
  ⟨numSlots, frameBytes, 2,
    vcGenFoldRightPure prefixStmts
      (.pair
        (.forLoop 2 it1
          (fun k e mw g => vcGenWritesOnlyLoopInv it1 regs roSize k e mw g ∧ memInv1 k e mw g)
          (vcGenFoldRightPure p1Stmts (.store .ram .u8 1 it1 val1)))
        (.forLoop 2 it2
          (fun k e mw g => vcGenInitializedPassInv it2 regs roSize k e mw g ∧ memInv2 k e mw g)
          (.pair (.load .ram .u8 ldDst 1 it2)
            (vcGenFoldRightPure p2Stmts (.store .ram .u8 1 it2 val2)))))⟩

theorem vcGenAutoTwoPassSpecProg_erase {numSlots frameBytes it1 val1 it2 ldDst val2 : Nat}
    {prefixStmts p1Stmts p2Stmts : List SWBreakStmt}
    (hPref : vcGenAllPureNoLoop [1, 2] prefixStmts = true)
    (hP1 : vcGenAllPureNoLoop [1, 2, it1] p1Stmts = true)
    (hP2 : vcGenAllPureNoLoop [1, 2, it2] p2Stmts = true)
    (regs : RegFile) (roSize : Nat) (memInv1 memInv2 : LoopInv) :
    (vcGenAutoTwoPassSpecProg numSlots frameBytes it1 val1 it2 ldDst val2
      prefixStmts p1Stmts p2Stmts regs roSize memInv1 memInv2).erase =
    ⟨numSlots, frameBytes, 2,
      vcGenFoldRightPureSW prefixStmts
        (.pair
          (.forLoop 2 it1 (vcGenFoldRightPureSW p1Stmts (.store .ram .u8 1 it1 val1)))
          (.forLoop 2 it2 (.pair (.load .ram .u8 ldDst 1 it2)
            (vcGenFoldRightPureSW p2Stmts (.store .ram .u8 1 it2 val2)))))⟩ := by
  simp only [vcGenAutoTwoPassSpecProg, AnnProg.erase,
    vcGenFoldRightPure_erase prefixStmts _ hPref, eraseAnn,
    vcGenFoldRightPure_erase p1Stmts _ hP1,
    vcGenFoldRightPure_erase p2Stmts _ hP2]

/-- **Postcondition-Parameterized 2-Pass VCGen Combinator (`vcGenAuto_twoPass_spec`):**
Automatically discharges all memory-safety, bounds, initialization, and loop-plumbing VCs
while certifying an explicit caller-supplied postcondition `postSpec : W → World → Gh → Prop`
over `(retVal, mw, g)` (including full output memory contents `mw`, NOT writes-only!). -/
theorem vcGenAuto_twoPass_spec
    {numSlots frameBytes it1 val1 it2 ldDst val2 : Nat}
    {prefixStmts p1Stmts p2Stmts : List SWBreakStmt}
    (hNe1_2 : (2 != it1) = true) (hNe1_1 : (1 != it1) = true)
    (hNe2_2 : (2 != it2) = true) (hNe2_1 : (1 != it2) = true)
    (hNeLd1 : (1 != ldDst) = true) (hNeLd2 : (2 != ldDst) = true) (hNeLdIt : (it2 != ldDst) = true)
    (hPref : vcGenAllPureNoLoop [1, 2] prefixStmts = true)
    (hP1 : vcGenAllPureNoLoop [1, 2, it1] p1Stmts = true)
    (hP2 : vcGenAllPureNoLoop [1, 2, it2] p2Stmts = true)
    {L : Layout} {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid L ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩ = true)
    (hlen : (regs .rdx).toNat ≤ out0.size)
    (memInv1 memInv2 : LoopInv)
    (postSpec : W → World → Gh → Prop)
    (hEntry :
      let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
        ro.map some ++ out0⟩
      wpStmt a (vcGenFoldRightPure prefixStmts .nop)
        (fun e1 mw1 g1 => memInv1 0 (X86_64CallLinkSem.updateSlot e1 it1 0#64) mw1 g1)
        (fun _ _ _ => False)
        (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
        ⟨memOf a⟩ ⟨fun _ => false, true⟩)
    (hPass1Mem :
      let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
        ro.map some ++ out0⟩
      ∀ k e mw g, k < (regs .rdx).toNat →
        vcGenWritesOnlyLoopInv it1 regs ro.size k e mw g →
        memInv1 k e mw g →
        wpStmt a (vcGenFoldRightPure p1Stmts .nop)
          (fun e1 mw1 g1 =>
            memInv1 (k + 1)
              (X86_64CallLinkSem.updateSlot e1 it1 (BitVec.ofNat 64 k + 1#64))
              { mem := writeStoreWidth mw1.mem (e1 1 + e1 it1) .u8 (e1 val1) }
              (g1.store a .ram (e1 1 + e1 it1) StoreWidth.u8.byteWidth))
          (fun e' mw' g' =>
            2 ≠ it2 ∧
            vcGenInitializedPassInv it2 regs ro.size 0 (X86_64CallLinkSem.updateSlot e' it2 0#64) mw' g' ∧
            memInv2 0 (X86_64CallLinkSem.updateSlot e' it2 0#64) mw' g')
          e mw g)
    (hBridge :
      ∀ e mw g,
        vcGenWritesOnlyLoopInv it1 regs ro.size (regs .rdx).toNat e mw g →
        memInv1 (regs .rdx).toNat e mw g →
        memInv2 0 (X86_64CallLinkSem.updateSlot e it2 0#64) mw g)
    (hPass2Mem :
      let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
        ro.map some ++ out0⟩
      ∀ k e mw g, k < (regs .rdx).toNat →
        vcGenInitializedPassInv it2 regs ro.size k e mw g →
        memInv2 k e mw g →
        let eLd := X86_64CallLinkSem.updateSlot e ldDst (readLoadWidth mw.mem (e 1 + e it2) .u8)
        let gLd := g.load a .ram (e 1 + e it2) LoadWidth.u8.byteWidth
        wpStmt a (vcGenFoldRightPure p2Stmts .nop)
          (fun e1 mw1 g1 =>
            memInv2 (k + 1)
              (X86_64CallLinkSem.updateSlot e1 it2 (BitVec.ofNat 64 k + 1#64))
              { mem := writeStoreWidth mw1.mem (e1 1 + e1 it2) .u8 (e1 val2) }
              (g1.store a .ram (e1 1 + e1 it2) StoreWidth.u8.byteWidth))
          (fun e' mw' g' => g'.ok = true ∧ postSpec (e' 2) mw' g')
          eLd mw gLd)
    (hExit :
      ∀ e mw g,
        vcGenInitializedPassInv it2 regs ro.size (regs .rdx).toNat e mw g →
        memInv2 (regs .rdx).toNat e mw g →
        postSpec (regs .rdx) mw g) :
    let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩
    AllVCs (vcGen a
      (vcGenAutoTwoPassSpecProg numSlots frameBytes it1 val1 it2 ldDst val2
        prefixStmts p1Stmts p2Stmts regs ro.size memInv1 memInv2)
      (fun e mw g =>
        e = X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) ∧
        mw = ⟨memOf a⟩ ∧ g = ⟨fun _ => false, true⟩)
      (fun retVal _ mw g => postSpec retVal mw g)) := by
  intro a
  have hNoP1 : hasLoop (vcGenFoldRightPure p1Stmts (.store .ram .u8 1 it1 val1)) = false :=
    vcGenFoldRightPure_hasLoop p1Stmts _ hP1
  have hNoP2 : hasLoop (vcGenFoldRightPure p2Stmts (.store .ram .u8 1 it2 val2)) = false :=
    vcGenFoldRightPure_hasLoop p2Stmts _ hP2
  have h1Ne1 : (1 == it1) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe1_1)
  have h2Ne1 : (2 == it1) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe1_2)
  have h1Ne2 : (1 == it2) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe2_1)
  have h2Ne2 : (2 == it2) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNe2_2)
  have h1NeLd : (1 == ldDst) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeLd1)
  have h2NeLd : (2 == ldDst) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeLd2)
  have hit2NeLd : (it2 == ldDst) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeLdIt)
  simp only [vcGen, vcGenAutoTwoPassSpecProg, vcGenFoldRightPure_vc prefixStmts _ _ _ hPref,
    vcStmt, hasLoop, hNoP1, hNoP2, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    List.cons_append, List.nil_append, AllVCs, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Entry VC
    intro e mw g ⟨he, hmw, hg⟩
    subst he hmw hg
    refine vcGenFoldRightPure_wp_with_pred prefixStmts _ _ _ _ _ _ _ hPref hEntry ?_
    intro e1 he1 hMem0
    have h1 : e1 1 = regs .rsi := by simpa [X86_64CallLinkSem.initSlotEnv] using he1 1 (by simp)
    have h2 : e1 2 = regs .rdx := by simpa [X86_64CallLinkSem.initSlotEnv] using he1 2 (by simp)
    simp only [wpStmt]
    refine ⟨bne_iff_ne.mp hNe1_2,
      ⟨by simp [h1Ne1, h1], by simp [h2Ne1, h2], by simp, rfl,
       fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩,
      hMem0⟩
  · -- Pass 1 Preservation
    intro k e mw g hk ⟨hWO, hMem⟩
    obtain ⟨h1, h2e, hit, hok, hdone, htail⟩ := hWO
    have hkLen : k < (regs .rdx).toNat := by rw [← h2e]; exact hk
    have hsf : storeFits a (regs .rsi + w k) 1 = true ∧ heapOff a (regs .rsi + w k) 1 = ro.size + k :=
      roOutCall_storeFits_out hv (i := k) (by omega)
    have hwk : BitVec.ofNat 64 k = w k := rfl
    have hP1Step := hPass1Mem k e mw g hkLen ⟨h1, h2e, hit, hok, hdone, htail⟩ hMem
    refine vcGenFoldRightPure_wp_with_pred p1Stmts _ _ _ _ e mw g hP1 hP1Step ?_
    intro e1 he1 hMemNext
    have h1' : e1 1 = regs .rsi := (he1 1 (by simp)).trans h1
    have h2' : e1 2 = regs .rdx := (he1 2 (by simp)).trans h2e
    have hit' : e1 it1 = BitVec.ofNat 64 k := (he1 it1 (by simp)).trans hit
    simp only [wpStmt]
    refine ⟨h2'.trans h2e.symm, ⟨by simp [h1Ne1, h1'], by simp [h2Ne1, h2'], ?_, ?_, ?_, ?_⟩, hMemNext⟩
    · simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · simp only [Gh.store, StoreWidth.byteWidth, h1', hit', hwk, hsf.1, hok, beq_self_eq_true, Bool.and_self]
    · intro i hi
      by_cases hik : i = k
      · subst hik
        simp only [h1', hit', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, Nat.le_refl,
          Nat.lt_add_one, decide_true, Bool.and_true, Bool.or_true]
      · have hilt : i < k := by omega
        simp only [h1', hit', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, hdone i hilt, Bool.true_or]
    · intro i hi
      have hprev := htail i (by omega)
      simp only [h1', hit', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, hprev, Bool.false_or,
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
  · -- Pass 1 Exit -> Pass 2 Entry
    intro e mw g ⟨hWO, hMem⟩
    obtain ⟨h1, h2e, hit, hok, hdone, htail⟩ := hWO
    simp only [wpStmt]
    have hWO' : vcGenWritesOnlyLoopInv it1 regs ro.size (regs .rdx).toNat e mw g := by
      rw [← h2e]; exact ⟨h1, h2e, hit, hok, hdone, htail⟩
    have hMem' : memInv1 (regs .rdx).toNat e mw g := by rw [← h2e]; exact hMem
    refine ⟨bne_iff_ne.mp hNe2_2,
      ⟨by simp [h1Ne2, h1], by simp [h2Ne2, h2e], by simp, hok,
       by rw [← h2e]; exact hdone, by rw [← h2e]; exact htail⟩,
      hBridge e mw g hWO' hMem'⟩
  · -- Pass 2 Preservation
    intro k e mw g hk ⟨hInit, hMem⟩
    obtain ⟨h1, h2e, hit, hok, hdone, htail⟩ := hInit
    have hkLen : k < (regs .rdx).toNat := by rw [← h2e]; exact hk
    have hlf : loadFits a g.init (regs .rsi + w k) 1 = true :=
      roOutCall_loadFits_out (init := g.init) hv (i := k) (by omega) (hdone k hkLen)
    have hsf : storeFits a (regs .rsi + w k) 1 = true ∧ heapOff a (regs .rsi + w k) 1 = ro.size + k :=
      roOutCall_storeFits_out hv (i := k) (by omega)
    have hwk : BitVec.ofNat 64 k = w k := rfl
    have hLoadOk : (g.load a .ram (e 1 + e it2) LoadWidth.u8.byteWidth).ok = true := by
      simp only [Gh.load, LoadWidth.byteWidth, h1, hit, hwk, hlf, hok, beq_self_eq_true, Bool.and_self]
    have hP2Step := hPass2Mem k e mw g hkLen ⟨h1, h2e, hit, hok, hdone, htail⟩ hMem
    simp only [wpStmt]
    refine vcGenFoldRightPure_wp_with_pred p2Stmts _ _ _ _ _ _ _ hP2 hP2Step ?_
    intro e1 he1 hMemNext
    have h1' : e1 1 = regs .rsi := by
      have := he1 1 (by simp); simp only [upd_apply, h1NeLd, h1] at this; exact this
    have h2' : e1 2 = regs .rdx := by
      have := he1 2 (by simp); simp only [upd_apply, h2NeLd, h2e] at this; exact this
    have hit' : e1 it2 = BitVec.ofNat 64 k := by
      have := he1 it2 (by simp); simp only [upd_apply, hit2NeLd, hit] at this; exact this
    simp only [wpStmt]
    refine ⟨h2'.trans h2e.symm, ⟨by simp [h1Ne2, h1'], by simp [h2Ne2, h2'], ?_, ?_, ?_, ?_⟩, hMemNext⟩
    · simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · simp only [Gh.store, StoreWidth.byteWidth, h1', hit', hwk, hsf.1, hLoadOk, beq_self_eq_true, Bool.and_self]
    · intro i hi
      simp only [Gh.store, Gh.load, StoreWidth.byteWidth, h1', hit', hwk, hsf.2, hdone i hi, Bool.true_or]
    · intro i hi
      have hprev := htail i hi
      simp only [Gh.store, Gh.load, StoreWidth.byteWidth, h1', hit', hwk, hsf.2, hprev,
        Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
  · -- Pass 2 Exit -> Postcondition over `(retVal, mw, g)`
    intro e mw g ⟨hInit, hMem⟩
    obtain ⟨h1, h2e, hit, hok, hdone, htail⟩ := hInit
    have hInit' : vcGenInitializedPassInv it2 regs ro.size (regs .rdx).toNat e mw g := by
      rw [← h2e]; exact ⟨h1, h2e, hit, hok, hdone, htail⟩
    have hMem' : memInv2 (regs .rdx).toNat e mw g := by rw [← h2e]; exact hMem
    refine ⟨hok, ?_⟩
    rw [h2e]
    exact hExit e mw g hInit' hMem'

/-- Postcondition-parameterized 2D nested-loop annotated program supporting arbitrary
memory-accessing inner bodies `innerBody : VcGenNestedAnnStmt` (including `.load`, `.store`,
branches, and nested loops — NOT restricted to `vcGenIsPureNoLoop`) and explicit caller-supplied
outer/inner invariants over `(e, mw, g)`. -/
def vcGenAutoNested2DSpecProg (numSlots frameBytes itOut cntIn itIn valSlot : Nat)
    (prefixStmts preInStmts postInStmts : List SWBreakStmt)
    (innerBody : VcGenNestedAnnStmt)
    (regs : RegFile) (roSize : Nat)
    (outerMemInv : LoopInv) (innerInv : StatePred → LoopInv) : VcGenNestedAnnProg :=
  ⟨numSlots, frameBytes, 2,
    vcGenNestedFoldRightPure prefixStmts
      (.forLoop 2 itOut
        (fun _ k e mw g => vcGenWritesOnlyLoopInv itOut regs roSize k e mw g ∧ outerMemInv k e mw g)
        (vcGenNestedFoldRightPure preInStmts
          (.pair
            (.forLoop cntIn itIn innerInv innerBody)
            (vcGenNestedFoldRightPure postInStmts
              (.store .ram .u8 1 itOut valSlot)))))⟩

theorem vcGenAutoNested2DSpecProg_erase {numSlots frameBytes itOut cntIn itIn valSlot : Nat}
    {prefixStmts preInStmts postInStmts : List SWBreakStmt} {innerBody : VcGenNestedAnnStmt}
    (hPref : vcGenAllPureNoLoop [1, 2] prefixStmts = true)
    (hPreIn : vcGenAllPureNoLoop [1, 2, itOut] preInStmts = true)
    (hPostIn : vcGenAllPureNoLoop [1, 2, itOut] postInStmts = true)
    (regs : RegFile) (roSize : Nat)
    (outerMemInv : LoopInv) (innerInv : StatePred → LoopInv) :
    (vcGenAutoNested2DSpecProg numSlots frameBytes itOut cntIn itIn valSlot
      prefixStmts preInStmts postInStmts innerBody regs roSize outerMemInv innerInv).erase =
    ⟨numSlots, frameBytes, 2,
      vcGenFoldRightPureSW prefixStmts
        (.forLoop 2 itOut
          (vcGenFoldRightPureSW preInStmts
            (.pair (.forLoop cntIn itIn (vcGenNestedErase innerBody))
              (vcGenFoldRightPureSW postInStmts (.store .ram .u8 1 itOut valSlot)))))⟩ := by
  simp only [vcGenAutoNested2DSpecProg, VcGenNestedAnnProg.erase,
    vcGenNestedFoldRightPure_erase prefixStmts _ hPref, vcGenNestedErase,
    vcGenNestedFoldRightPure_erase preInStmts _ hPreIn,
    vcGenNestedFoldRightPure_erase postInStmts _ hPostIn]

/-- **Postcondition-Parameterized 2D Nested-Loop VCGen Combinator (`vcGenAuto_nested2D_spec`):**
Discharges `AllVCs (vcGenNested ...)` for ANY 2D nested loop with an arbitrary
(memory-accessing!) `innerBody : VcGenNestedAnnStmt` and explicit caller-supplied
postcondition `postSpec : W → World → Gh → Prop` over `(retVal, mw, g)`. -/
theorem vcGenAuto_nested2D_spec
    {numSlots frameBytes itOut cntIn itIn valSlot : Nat}
    {prefixStmts preInStmts postInStmts : List SWBreakStmt}
    {innerBody : VcGenNestedAnnStmt}
    (hNeOut : (2 != itOut) = true) (hNeOut1 : (1 != itOut) = true)
    (hNeIn : (cntIn != itIn) = true)
    (hPref : vcGenAllPureNoLoop [1, 2] prefixStmts = true)
    (hPreIn : vcGenAllPureNoLoop [1, 2, itOut] preInStmts = true)
    (hPostIn : vcGenAllPureNoLoop [1, 2, itOut] postInStmts = true)
    {L : Layout} {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (_hv : valid L ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩ = true)
    (_hlen : (regs .rdx).toNat ≤ out0.size)
    (outerMemInv : LoopInv)
    (innerInv : StatePred → LoopInv)
    (postSpec : W → World → Gh → Prop)
    (hEntry :
      let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
        ro.map some ++ out0⟩
      vcGenNestedWp a (vcGenNestedFoldRightPure prefixStmts .nop)
        (fun e1 mw1 g1 => outerMemInv 0 (X86_64CallLinkSem.updateSlot e1 itOut 0#64) mw1 g1)
        (fun _ _ _ => False)
        (X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx))
        ⟨memOf a⟩ ⟨fun _ => false, true⟩)
    (hInnerEntry :
      let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
        ro.map some ++ out0⟩
      let postQ : StatePred := fun e' mw' g' => g'.ok = true ∧ postSpec (e' 2) mw' g'
      ∀ k e mw g, k < (regs .rdx).toNat →
        vcGenWritesOnlyLoopInv itOut regs ro.size k e mw g →
        outerMemInv k e mw g →
        let afterInnerQ : StatePred :=
          vcGenNestedWp a
            (vcGenNestedFoldRightPure postInStmts (.store .ram .u8 1 itOut valSlot))
            (fun e1 m1 g1 =>
              e1 2 = e 2 ∧
              vcGenWritesOnlyLoopInv itOut regs ro.size (k + 1)
                (X86_64CallLinkSem.updateSlot e1 itOut (BitVec.ofNat 64 k + 1#64)) m1 g1 ∧
              outerMemInv (k + 1)
                (X86_64CallLinkSem.updateSlot e1 itOut (BitVec.ofNat 64 k + 1#64)) m1 g1)
            postQ
        vcGenNestedWp a (vcGenNestedFoldRightPure preInStmts .nop)
          (fun e1 mw1 g1 =>
            innerInv afterInnerQ 0 (X86_64CallLinkSem.updateSlot e1 itIn 0#64) mw1 g1)
          postQ e mw g)
    (hInnerVCs :
      let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
        ro.map some ++ out0⟩
      let postQ : StatePred := fun e' mw' g' => g'.ok = true ∧ postSpec (e' 2) mw' g'
      ∀ kOut cntOutVal,
        let outerBodyQ : StatePred := fun e1 m1 g1 =>
          e1 2 = cntOutVal ∧
          vcGenWritesOnlyLoopInv itOut regs ro.size (kOut + 1)
            (X86_64CallLinkSem.updateSlot e1 itOut (BitVec.ofNat 64 kOut + 1#64)) m1 g1 ∧
          outerMemInv (kOut + 1)
            (X86_64CallLinkSem.updateSlot e1 itOut (BitVec.ofNat 64 kOut + 1#64)) m1 g1
        let afterInnerQ : StatePred :=
          vcGenNestedWp a
            (vcGenNestedFoldRightPure postInStmts (.store .ram .u8 1 itOut valSlot))
            outerBodyQ postQ
        AllVCs (vcGenNestedVc a (.forLoop cntIn itIn innerInv innerBody) afterInnerQ postQ))
    (hExit :
      ∀ e mw g,
        vcGenWritesOnlyLoopInv itOut regs ro.size (regs .rdx).toNat e mw g →
        outerMemInv (regs .rdx).toNat e mw g →
        postSpec (regs .rdx) mw g) :
    let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩
    AllVCs (vcGenNested a
      (vcGenAutoNested2DSpecProg numSlots frameBytes itOut cntIn itIn valSlot
        prefixStmts preInStmts postInStmts innerBody regs ro.size outerMemInv innerInv)
      (fun e mw g =>
        e = X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) ∧
        mw = ⟨memOf a⟩ ∧ g = ⟨fun _ => false, true⟩)
      (fun retVal _ mw g => postSpec retVal mw g)) := by
  intro a
  have h1NeOut : (1 == itOut) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeOut1)
  have h2NeOut : (2 == itOut) = false := beq_eq_false_iff_ne.mpr (bne_iff_ne.mp hNeOut)
  simp only [vcGenNested, vcGenAutoNested2DSpecProg,
    vcGenNestedFoldRightPure_vc prefixStmts _ _ _ hPref, vcGenNestedVc, AllVCs, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Entry VC
    intro e mw g ⟨he, hmw, hg⟩
    subst he hmw hg
    refine vcGenNestedFoldRightPure_wp_with_pred prefixStmts _ _ _ _ _ _ _ hPref hEntry ?_
    intro e1 he1 hMem0
    have h1 : e1 1 = regs .rsi := by simpa [X86_64CallLinkSem.initSlotEnv] using he1 1 (by simp)
    have h2 : e1 2 = regs .rdx := by simpa [X86_64CallLinkSem.initSlotEnv] using he1 2 (by simp)
    simp only [vcGenNestedWp]
    refine ⟨bne_iff_ne.mp hNeOut,
      ⟨by simp [h1NeOut, h1], by simp [h2NeOut, h2], by simp, rfl,
       fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl⟩,
      hMem0⟩
  · -- Outer Preservation -> preIn -> memory-accessing inner loop -> postIn -> store
    intro k e mw g hk ⟨hWO, hMem⟩
    have hkLen : k < (regs .rdx).toNat := by rw [← hWO.2.1]; exact hk
    have hInEnt := hInnerEntry k e mw g hkLen hWO hMem
    refine vcGenNestedFoldRightPure_wp_with_pred preInStmts _ _ _ _ e mw g hPreIn hInEnt ?_
    intro e1 _ hInv0
    simp only [vcGenNestedWp]
    exact ⟨bne_iff_ne.mp hNeIn, hInv0⟩
  · -- Outer Exit -> Postcondition over `(retVal, mw, g)`
    intro e mw g ⟨hWO, hMem⟩
    have h2e := hWO.2.1
    have hok := hWO.2.2.2.1
    have hWO' : vcGenWritesOnlyLoopInv itOut regs ro.size (regs .rdx).toNat e mw g := by
      rw [← h2e]; exact hWO
    have hMem' : outerMemInv (regs .rdx).toNat e mw g := by rw [← h2e]; exact hMem
    refine ⟨hok, ?_⟩
    rw [h2e]
    exact hExit e mw g hWO' hMem'
  · -- Inner Nested Loop VCs (supports arbitrary memory-accessing `innerBody`!)
    intro kOut cntOutVal
    simp only [vcGenNestedFoldRightPure_vc preInStmts _ _ _ hPreIn,
      vcGenNestedVc, vcGenNestedFoldRightPure_vc postInStmts _ _ _ hPostIn,
      List.append_nil]
    exact hInnerVCs kOut cntOutVal

/-- **Non-Vacuous Concrete Memory-Content Witness for `vcGenAuto_twoPass_spec`:**
Pass 1 fills `out0[0..len)` with `0x5a`; Pass 2 loads each byte from `out0[k]`, XORs with
`0xff`, and stores back — proving the EXACT output memory-content postcondition
`∀ i < len, mw.mem (regs .rsi + w i) = 0xa5` (not writes-only!). -/
theorem vcGenAuto_twoPass_spec_xor_content_witness
    {L : Layout} {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid L ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩ = true)
    (hlen : (regs .rdx).toNat ≤ out0.size) :
    let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩
    let memInv1 : LoopInv := fun k _ mw _ =>
      ∀ i, i < k → mw.mem (regs .rsi + w i) = 0x5a
    let memInv2 : LoopInv := fun k _ mw _ =>
      (∀ i, i < k → mw.mem (regs .rsi + w i) = 0xa5) ∧
      (∀ i, k ≤ i → i < (regs .rdx).toNat → mw.mem (regs .rsi + w i) = 0x5a)
    let postSpec : W → World → Gh → Prop := fun retVal mw g =>
      retVal = regs .rdx ∧
      (∀ i, i < (regs .rdx).toNat → mw.mem (regs .rsi + w i) = 0xa5) ∧
      (∀ i, i < (regs .rdx).toNat → g.init (ro.size + i) = true)
    AllVCs (vcGen a
      (vcGenAutoTwoPassSpecProg 10 80 4 5 6 7 8
        [] [.setConst 5 0x5a#64] [.setConst 9 0xff#64, .binOp .bxor 8 7 9]
        regs ro.size memInv1 memInv2)
      (fun e mw g =>
        e = X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) ∧
        mw = ⟨memOf a⟩ ∧ g = ⟨fun _ => false, true⟩)
      (fun retVal _ mw g => postSpec retVal mw g)) := by
  intro a memInv1 memInv2 postSpec
  have hBaseFit : (regs .rsi).toNat + out0.size ≤ 2 ^ 64 := (roOutCall_parts hv).2.1
  refine vcGenAuto_twoPass_spec
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) hv hlen memInv1 memInv2 postSpec ?_ ?_ ?_ ?_ ?_
  · -- Entry
    dsimp only [vcGenFoldRightPure, wpStmt, memInv1]
    intro i hi; exact absurd hi (Nat.not_lt_zero _)
  · -- Pass 1 writes 0x5a at out0[k]
    dsimp only
    intro k e mw g hk hWO hMem
    obtain ⟨h1, _, hit, _, _, _⟩ := hWO
    simp only [vcGenFoldRightPure, vcGenLiftPureNoLoop, wpStmt, upd_apply, memInv1,
      show (1 == 5) = false from rfl, show (4 == 5) = false from rfl, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte]
    intro i hi
    have hAddr : e 1 + e 4 = regs .rsi + w k := by rw [h1, hit]
    rw [hAddr]
    by_cases hik : i = k
    · subst hik
      rw [store_u8_byte_at]; rfl
    · have hilt : i < k := by omega
      have hne : regs .rsi + w i ≠ regs .rsi + w k :=
        add_w_ne_of_ne hBaseFit (by omega) (by omega) hik
      rw [store_u8_byte_other _ _ _ _ hne]
      exact hMem i hilt
  · -- Bridge Pass 1 -> Pass 2
    intro e mw g _ hMem
    exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun i _ hi => hMem i hi⟩
  · -- Pass 2 loads 0x5a from out0[k], XORs with 0xff, stores 0xa5 back
    dsimp only
    intro k e mw g hk hInit ⟨hDone, hRem⟩
    obtain ⟨h1, _, hit, _, _, _⟩ := hInit
    simp only [vcGenFoldRightPure, vcGenLiftPureNoLoop, wpStmt, upd_apply, memInv2,
      show (1 == 8) = false from rfl, show (1 == 9) = false from rfl, show (1 == 7) = false from rfl,
      show (6 == 8) = false from rfl, show (6 == 9) = false from rfl, show (6 == 7) = false from rfl,
      show (7 == 9) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    have hAddr : e 1 + e 6 = regs .rsi + w k := by rw [h1, hit]
    have hRead : readLoadWidth mw.mem (regs .rsi + w k) .u8 = 0x5a#64 := by
      simp only [readLoadWidth, NobleMemSem.readU8Bv, hRem k (Nat.le_refl k) hk]
      rfl
    have hXor : evalScalarBinOp .bxor (readLoadWidth mw.mem (regs .rsi + w k) .u8) 0xff#64 = 0xa5#64 := by
      rw [hRead]; rfl
    rw [hAddr, hXor]
    constructor
    · intro i hi
      by_cases hik : i = k
      · subst hik; rw [store_u8_byte_at]; rfl
      · have hilt : i < k := by omega
        have hne : regs .rsi + w i ≠ regs .rsi + w k :=
          add_w_ne_of_ne hBaseFit (by omega) (by omega) hik
        rw [store_u8_byte_other _ _ _ _ hne]
        exact hDone i hilt
    · intro i hlo hhi
      have hne : regs .rsi + w i ≠ regs .rsi + w k :=
        add_w_ne_of_ne hBaseFit (by omega) (by omega) (by omega)
      rw [store_u8_byte_other _ _ _ _ hne]
      exact hRem i (by omega) hhi
  · -- Exit
    intro e mw g hInit ⟨hDone, _⟩
    exact ⟨rfl, hDone, hInit.2.2.2.2.1⟩

/-- **Non-Vacuous Memory-Accessing Inner-Loop Witness for `vcGenAuto_nested2D_spec`:**
Demonstrates a 2D nested loop whose inner loop body executes a live `.load .ram .u8` from `ro`
(impossible under `vcGenAutoNested2DProg`/`vcGenIsPureNoLoop`!) and proves an explicit
memory-content postcondition over `(retVal, mw, g)`: every output byte equals `ro[0]`! -/
theorem vcGenAuto_nested2D_spec_mem_inner_witness
    {L : Layout} {regs : RegFile} {stk : Mem} {ro : Array UInt8} {out0 : Buf}
    (hv : valid L ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩ = true)
    (hlen : (regs .rdx).toNat ≤ out0.size)
    (hroPos : 0 < ro.size) :
    let a : Call := ⟨regs, stk, [⟨regs .rdi, ro.size, false⟩, ⟨regs .rsi, out0.size, true⟩],
      ro.map some ++ out0⟩
    let innerBody : VcGenNestedAnnStmt :=
      .pair (.load .ram .u8 8 0 7) (.binOp .bxor 5 5 8)
    let innerInv : StatePred → LoopInv := fun Q kIn e mw g =>
      e 0 = regs .rdi ∧ e 1 = regs .rsi ∧ e 2 = regs .rdx ∧
      e 6 = 1#64 ∧ e 7 = BitVec.ofNat 64 kIn ∧ g.ok = true ∧
      (kIn = 0 → e 5 = 0#64) ∧
      (kIn = 1 → e 5 = readLoadWidth mw.mem (regs .rdi + 0#64) .u8) ∧
      (∀ e1, e1 0 = e 0 → e1 1 = e 1 → e1 2 = e 2 → e1 4 = e 4 →
        e1 5 = readLoadWidth mw.mem (regs .rdi + 0#64) .u8 → Q e1 mw g)
    let outerMemInv : LoopInv := fun k e mw _ =>
      e 0 = regs .rdi ∧
      (∀ i, i < k → mw.mem (regs .rsi + w i) = mw.mem (regs .rdi + 0#64)) ∧
      mw.mem (regs .rdi + 0#64) = memOf a (regs .rdi + 0#64)
    let postSpec : W → World → Gh → Prop := fun retVal mw g =>
      retVal = regs .rdx ∧
      (∀ i, i < (regs .rdx).toNat → mw.mem (regs .rsi + w i) = memOf a (regs .rdi + 0#64)) ∧
      (∀ i, i < (regs .rdx).toNat → g.init (ro.size + i) = true)
    AllVCs (vcGenNested a
      (vcGenAutoNested2DSpecProg 10 80 4 6 7 5
        [] [.setConst 6 1#64, .setConst 5 0#64] [] innerBody
        regs ro.size outerMemInv innerInv)
      (fun e mw g =>
        e = X86_64CallLinkSem.initSlotEnv (regs .rdi) (regs .rsi) (regs .rdx) (regs .rcx) ∧
        mw = ⟨memOf a⟩ ∧ g = ⟨fun _ => false, true⟩)
      (fun retVal _ mw g => postSpec retVal mw g)) := by
  intro a innerBody innerInv outerMemInv postSpec
  have hBaseFit : (regs .rsi).toNat + out0.size ≤ 2 ^ 64 := (roOutCall_parts hv).2.1
  have hRoLoad0 : ∀ (init : Nat → Bool), loadFits a init (regs .rdi + 0#64) 1 = true := by
    intro init
    have hloc := roOutCall_locate_ro hv (i := 0) hroPos
    have h0 : w 0 = 0#64 := rfl
    rw [h0] at hloc
    have hSome : a.heap0[0]?.join.isSome = true := by
      simp only [a]
      rw [Array.getElem?_append_left (by simp; exact hroPos)]
      simp [hroPos]
    simp only [loadFits, List.range_succ, List.range_zero, List.nil_append,
      List.all_cons, List.all_nil, Nat.add_zero, Bool.and_true]
    change (match locate (NoblePilot.MemFill.memFillCall regs stk ro out0).regions 0
      (regs .rdi + 0#64).toNat 1 with
      | some (o, _) => init o || a.heap0[o]?.join.isSome
      | none => false) = true
    rw [hloc]
    simp [hSome]
  have hRoNeOut : ∀ i, i < out0.size → regs .rdi + 0#64 ≠ regs .rsi + w i := by
    intro i hi heq
    have hlocRo := roOutCall_locate_ro hv (i := 0) hroPos
    have hlocOut := roOutCall_locate_out hv hi
    have h0 : w 0 = 0#64 := rfl
    rw [h0, heq] at hlocRo
    rw [hlocOut] at hlocRo
    simp at hlocRo
  have hReadStoreByte : ∀ (m : SMem) (addr : W), (readLoadWidth m addr .u8).toNat.toUInt8 = m addr := by
    intro m addr
    simp only [readLoadWidth, NobleMemSem.readU8Bv, BitVec.zeroExtend, BitVec.toNat_setWidth]
    have hlt : (m addr).toBitVec.toNat < 2 ^ 64 := Nat.lt_trans (m addr).toBitVec.isLt (by decide)
    rw [Nat.mod_eq_of_lt hlt]
    exact UInt8.ofNat_toNat
  refine vcGenAuto_nested2D_spec
    (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    hv hlen outerMemInv innerInv postSpec ?_ ?_ ?_ ?_
  · -- Entry
    dsimp only [vcGenNestedFoldRightPure, vcGenNestedWp, outerMemInv]
    simp only [upd_apply, X86_64CallLinkSem.initSlotEnv,
      show (0 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, fun _ hi => absurd hi (Nat.not_lt_zero _), rfl⟩
  · -- Outer body -> preIn -> enter inner loop
    dsimp only
    intro k e mw g hk hWO ⟨he0, hPrev, hRoVal⟩
    obtain ⟨h1, h2e, hit, hok, hdone, htail⟩ := hWO
    have hsf : storeFits a (regs .rsi + w k) 1 = true ∧ heapOff a (regs .rsi + w k) 1 = ro.size + k :=
      roOutCall_storeFits_out hv (i := k) (by omega)
    dsimp only [a] at hsf
    have hwk : BitVec.ofNat 64 k = w k := rfl
    simp only [vcGenNestedFoldRightPure, vcGenNestedLiftPure, vcGenNestedWp, innerInv, upd_apply,
      show (0 == 7) = false from rfl, show (0 == 5) = false from rfl, show (0 == 6) = false from rfl,
      show (1 == 7) = false from rfl, show (1 == 5) = false from rfl, show (1 == 6) = false from rfl,
      show (2 == 7) = false from rfl, show (2 == 5) = false from rfl, show (2 == 6) = false from rfl,
      show (4 == 7) = false from rfl, show (4 == 5) = false from rfl, show (4 == 6) = false from rfl,
      show (5 == 7) = false from rfl, show (6 == 7) = false from rfl, show (6 == 5) = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    refine ⟨he0, h1, h2e, trivial, trivial, hok, (fun _ => trivial), (fun h => by cases h), ?_⟩
    intro e1 he1_0 he1_1 he1_2 he1_4 he1_5
    have h1' : e1 1 = regs .rsi := he1_1.trans h1
    have h2' : e1 2 = regs .rdx := he1_2.trans h2e
    have hit' : e1 4 = BitVec.ofNat 64 k := he1_4.trans hit
    have hAddr : e1 1 + e1 4 = regs .rsi + w k := by rw [h1', hit']
    refine ⟨h2'.trans h2e.symm, ⟨by simp [h1'], by simp [h2'], ?_, ?_, ?_, ?_⟩,
      by simp [he1_0.trans he0], ?_, ?_⟩
    · simp only [upd_apply, beq_self_eq_true, ↓reduceIte]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · simp only [Gh.store, StoreWidth.byteWidth, h1', hit', hwk, hsf.1, hok, beq_self_eq_true, Bool.and_self]
    · intro i hi
      by_cases hik : i = k
      · subst hik
        simp only [h1', hit', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, Nat.le_refl,
          Nat.lt_add_one, decide_true, Bool.and_true, Bool.or_true]
      · have hilt : i < k := by omega
        simp only [h1', hit', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, hdone i hilt, Bool.true_or]
    · intro i hi
      have hprev := htail i (by omega)
      simp only [h1', hit', hwk, Gh.store, StoreWidth.byteWidth, hsf.2, hprev, Bool.false_or,
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    · intro i hi
      dsimp only
      rw [hAddr]
      have hRoDisj : regs .rdi + 0#64 ≠ regs .rsi + w k := hRoNeOut k (by omega)
      rw [store_u8_byte_other _ _ _ _ hRoDisj]
      by_cases hik : i = k
      · subst hik
        rw [store_u8_byte_at, he1_5, hReadStoreByte]
      · have hilt : i < k := by omega
        have hne : regs .rsi + w i ≠ regs .rsi + w k :=
          add_w_ne_of_ne hBaseFit (by omega) (by omega) hik
        rw [store_u8_byte_other _ _ _ _ hne]
        exact hPrev i hilt
    · dsimp only
      rw [hAddr, store_u8_byte_other _ _ _ _ (hRoNeOut k (by omega))]
      exact hRoVal
  · -- Inner loop VCs (body performs real `.load .ram .u8` from `ro[0]`!)
    dsimp only
    intro kOut cntOutVal
    simp only [vcGenNestedVc, innerBody, AllVCs, and_true]
    refine ⟨?_, ?_, fun _ _ => trivial⟩
    · intro kIn e mw g hkIn ⟨he0, he1, he2, he6, he7, hok, h5z, _, hCont⟩
      have hk0 : kIn = 0 := by rw [he6] at hkIn; have : (1#64 : W).toNat = 1 := rfl; omega
      subst hk0
      have he5 : e 5 = 0#64 := h5z rfl
      have hLoadEq : Gh.load a g .ram (e 0 + e 7) LoadWidth.u8.byteWidth = g := by
        cases g
        simp only [Gh.load, LoadWidth.byteWidth, he0, he7, hRoLoad0, beq_self_eq_true, Bool.and_true]
      dsimp only [a] at hLoadEq
      simp only [vcGenNestedWp, innerInv, upd_apply,
        show (0 == 7) = false from rfl, show (0 == 5) = false from rfl, show (0 == 8) = false from rfl,
        show (1 == 7) = false from rfl, show (1 == 5) = false from rfl, show (1 == 8) = false from rfl,
        show (2 == 7) = false from rfl, show (2 == 5) = false from rfl, show (2 == 8) = false from rfl,
        show (4 == 7) = false from rfl, show (4 == 5) = false from rfl, show (4 == 8) = false from rfl,
        show (5 == 7) = false from rfl, show (5 == 8) = false from rfl,
        show (6 == 7) = false from rfl, show (6 == 5) = false from rfl, show (6 == 8) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hLoadEq]
      refine ⟨trivial, he0, he1, he2, he6, rfl, hok, (fun h => by cases h), ?_, ?_⟩
      · intro _
        simp only [he5, he0, he7, evalScalarBinOp]
        exact BitVec.zero_xor
      · intro e1 h1_0 h1_1 h1_2 h1_4 h1_5
        exact hCont e1 h1_0 h1_1 h1_2 h1_4 h1_5
    · intro e mw g ⟨_, _, _, he6, _, _, _, h5one, hCont⟩
      have hcnt1 : (e 6).toNat = 1 := by rw [he6]; rfl
      exact hCont e rfl rfl rfl rfl (h5one hcnt1)
  · -- Exit
    intro e mw g hWO ⟨_, hPrev, hRoVal⟩
    refine ⟨rfl, ?_, hWO.2.2.2.2.1⟩
    intro i hi
    rw [hPrev i hi, hRoVal]

/-! ============================================================================
    SECTION 6: Bitwise & Modular Scalar Predicate Soundness (`r[VCGN2-NESTED-01]`)
    ============================================================================ -/

/-- Bitwise mask upper bound: `(v &&& mask).toNat ≤ mask.toNat`. -/
def vcGenMaskBound (v mask : W) : Prop :=
  (v &&& mask).toNat ≤ mask.toNat

theorem vcGenMaskBound_holds (v mask : W) : vcGenMaskBound v mask := by
  unfold vcGenMaskBound
  rw [BitVec.toNat_and]
  exact Nat.and_le_right

theorem vcGenByteMaskBound_holds (v : W) : (v &&& 0xff#64).toNat < 256 := by
  have h := vcGenMaskBound_holds v 0xff#64
  unfold vcGenMaskBound at h
  have hm : (0xff#64 : W).toNat = 255 := by decide
  omega

/-- Bitwise mask closure: `v` has zero bits set outside `mask` (`(v &&& mask) = v`). -/
def vcGenMaskClosed (v mask : W) : Prop :=
  (v &&& mask) = v

theorem vcGenMaskClosed_and (v mask : W) : vcGenMaskClosed (v &&& mask) mask := by
  unfold vcGenMaskClosed
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp [BitVec.getLsbD_and]

theorem vcGenMaskClosed_xor {a b mask : W}
    (ha : vcGenMaskClosed a mask) (hb : vcGenMaskClosed b mask) :
    vcGenMaskClosed (a ^^^ b) mask := by
  unfold vcGenMaskClosed at ha hb ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hai := congrArg (fun x : W => x.getLsbD i) ha
  have hbi := congrArg (fun x : W => x.getLsbD i) hb
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor] at hai hbi ⊢
  cases hm : mask.getLsbD i
  · rw [hm, Bool.and_false] at hai hbi
    rw [← hai, ← hbi]
    rfl
  · simp

theorem vcGenMaskClosed_or {a b mask : W}
    (ha : vcGenMaskClosed a mask) (hb : vcGenMaskClosed b mask) :
    vcGenMaskClosed (a ||| b) mask := by
  unfold vcGenMaskClosed at ha hb ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hai := congrArg (fun x : W => x.getLsbD i) ha
  have hbi := congrArg (fun x : W => x.getLsbD i) hb
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or] at hai hbi ⊢
  cases hm : mask.getLsbD i
  · rw [hm, Bool.and_false] at hai hbi
    rw [← hai, ← hbi]
    rfl
  · simp

theorem vcGenXorSelfCancel (x : W) : (x ^^^ x) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp

theorem vcGenXorInvolution (x k : W) : ((x ^^^ k) ^^^ k) = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases k.getLsbD i <;> rfl

/-- Power-of-two alignment predicate: `(addr &&& alignMask) = 0#64`. -/
def vcGenAligned (addr alignMask : W) : Prop :=
  (addr &&& alignMask) = 0#64

/-- Page-alignment (`4096 = 2^12`, mask `0xfff#64`) is preserved under modular 64-bit addition. -/
theorem vcGenAligned_page_add {a b : W}
    (ha : vcGenAligned a 0xfff#64) (hb : vcGenAligned b 0xfff#64) :
    vcGenAligned (a + b) 0xfff#64 := by
  unfold vcGenAligned at ha hb ⊢
  have haMod : a.toNat % 4096 = 0 := by
    have h := congrArg BitVec.toNat ha
    rw [BitVec.toNat_and] at h
    have hm : (0xfff#64 : W).toNat = 2 ^ 12 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod] at h
    simpa using h
  have hbMod : b.toNat % 4096 = 0 := by
    have h := congrArg BitVec.toNat hb
    rw [BitVec.toNat_and] at h
    have hm : (0xfff#64 : W).toNat = 2 ^ 12 - 1 := by decide
    rw [hm, Nat.and_two_pow_sub_one_eq_mod] at h
    simpa using h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_add]
  have hm : (0xfff#64 : W).toNat = 2 ^ 12 - 1 := by decide
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  have hzero : (0#64 : W).toNat = 0 := rfl
  rw [hzero]
  have hpow : 2 ^ 12 = 4096 := by decide
  have hdiv : 4096 ∣ 2 ^ 64 := by decide
  rw [hpow]
  omega

/-- Logical right-shift bound: shifting any 64-bit word right by `s < 64` bits yields a value
strictly less than `2 ^ (64 - s)`. -/
theorem vcGenShrBound (v : W) (s : Nat) (hs : s < 64) :
    (v >>> s).toNat < 2 ^ (64 - s) := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hv : v.toNat < 2 ^ 64 := v.isLt
  have hpow : 2 ^ 64 = 2 ^ (64 - s) * 2 ^ s := by
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hpow] at hv
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hv)

/-! ============================================================================
    SECTION 7: First-Order Refinement Desugaring & POD Field-Invariant
               Preservation (`r[NREF-SOUND-01]`)
    ============================================================================ -/

/-- Pure first-order scalar refinement predicate over 64-bit machine words (zero closures,
zero mutable memory, zero runtime overhead). -/
abbrev VcGenRefPred := W → Prop

/-- First-order refinement type `@type Alias = Prim where pred`. -/
structure VcGenRefinedType where
  pred : VcGenRefPred

/-- Unrefined raw `u64` type (`where True`). -/
def vcGenUnrefinedU64 : VcGenRefinedType := ⟨fun _ => True⟩

/-- Chained refinement alias expansion: `@type Child = Parent where extra`. -/
def VcGenRefinedType.refineAlias (base : VcGenRefinedType) (extra : VcGenRefPred) :
    VcGenRefinedType :=
  ⟨fun v => base.pred v ∧ extra v⟩

/-- First-order semantic subtyping `sub <: sup`. -/
def VcGenRefinedType.subtype (sub sup : VcGenRefinedType) : Prop :=
  ∀ v : W, sub.pred v → sup.pred v

theorem vcGenRefineAlias_subtype (base : VcGenRefinedType) (extra : VcGenRefPred) :
    (base.refineAlias extra).subtype base :=
  fun _ h => h.1

theorem vcGenSubtype_refl (t : VcGenRefinedType) : t.subtype t :=
  fun _ h => h

theorem vcGenSubtype_trans {a b c : VcGenRefinedType}
    (hab : a.subtype b) (hbc : b.subtype c) : a.subtype c :=
  fun v ha => hbc v (hab v ha)

/-- Canonicalization soundness (`r[NREF-CANON-01]`): reordering and reassociating conjuncts
and alpha-renaming binders preserve exact semantic equivalence of refinement predicates. -/
theorem vcGenConj_comm_equiv (p q : VcGenRefPred) :
    ∀ v : W, (p v ∧ q v) ↔ (q v ∧ p v) :=
  fun _ => And.comm

theorem vcGenConj_assoc_equiv (p q r : VcGenRefPred) :
    ∀ v : W, ((p v ∧ q v) ∧ r v) ↔ (p v ∧ (q v ∧ r v)) :=
  fun _ => and_assoc

theorem vcGenAlphaEquiv_desugar {p q : VcGenRefPred} (heq : ∀ v : W, p v ↔ q v) :
    (⟨p⟩ : VcGenRefinedType).subtype ⟨q⟩ ∧ (⟨q⟩ : VcGenRefinedType).subtype ⟨p⟩ :=
  ⟨fun v h => (heq v).mp h, fun v h => (heq v).mpr h⟩

/-- POD struct specification carrying per-field refinement invariants and cross-field invariants
(`r[NREF-SYNTAX-01]`, `r[NREF-SOUND-01]`). -/
structure VcGenPodStructSpec (n : Nat) where
  fieldPred : Fin n → VcGenRefPred
  crossInv : (Fin n → W) → Prop

/-- A POD struct value is valid iff every field satisfies its refined type predicate AND
the struct's cross-field invariant holds. -/
def VcGenPodStructSpec.valid {n : Nat} (S : VcGenPodStructSpec n) (fields : Fin n → W) : Prop :=
  (∀ i : Fin n, S.fieldPred i (fields i)) ∧ S.crossInv fields

/-- Functional POD field update `s { idx := val }`. -/
def vcGenPodUpdate {n : Nat} (fields : Fin n → W) (idx : Fin n) (val : W) : Fin n → W :=
  fun j => if j = idx then val else fields j

/-- **POD Constructor Soundness (`vcGenPodConstruct_sound`):**
Every constructor passing the desugared field and cross-field VCs yields a valid POD struct. -/
theorem vcGenPodConstruct_sound {n : Nat} (S : VcGenPodStructSpec n) (init : Fin n → W)
    (hFields : ∀ i : Fin n, S.fieldPred i (init i))
    (hCross : S.crossInv init) :
    S.valid init :=
  ⟨hFields, hCross⟩

/-- **POD Field-Updater Preservation (`vcGenPodUpdate_sound`):**
Updating field `idx` of a valid POD struct with a value satisfying `S.fieldPred idx` and
preserving `S.crossInv` produces a valid POD struct with all other fields untouched. -/
theorem vcGenPodUpdate_sound {n : Nat} (S : VcGenPodStructSpec n)
    (fields : Fin n → W) (idx : Fin n) (val : W)
    (hValid : S.valid fields)
    (hVal : S.fieldPred idx val)
    (hCross : S.crossInv (vcGenPodUpdate fields idx val)) :
    S.valid (vcGenPodUpdate fields idx val) := by
  refine ⟨?_, hCross⟩
  intro j
  unfold vcGenPodUpdate
  by_cases hji : j = idx
  · subst hji
    simp [hVal]
  · simp [hji, hValid.1 j]

/-- Consumer-owned first-order refinement desugaring into `vcGen`:
folds parameter/field refinement preconditions into `pre` and return/field refinement
postconditions into `post` while leaving the executable program `p.erase` completely
unmodified (ZERO injected runtime checks). -/
def desugarRefinedVcGen (a : Call) (p : AnnProg)
    (basePre paramRefPre : StatePred)
    (basePost retRefPost : W → StatePred) : List Prop :=
  vcGen a p
    (fun e w g => basePre e w g ∧ paramRefPre e w g)
    (fun r e w g => basePost r e w g ∧ retRefPost r e w g)

/-- **Master Refinement Desugaring Soundness Theorem (`vcGen_refinement_desugar_sound`,
`r[NREF-SOUND-01]`):**
If all desugared VCs hold, then for every caller state satisfying both `basePre` and the
desugared parameter/field refinement preconditions `paramRefPre`, evaluating the UNMODIFIED
erased program `p.erase` (zero runtime assertions injected!) terminates cleanly with
`g.ok = true`, satisfies `basePost`, AND establishes all return & POD field refinements
`retRefPost`. -/
theorem vcGen_refinement_desugar_sound
    {a : Call} {p : AnnProg}
    {basePre paramRefPre : StatePred}
    {basePost retRefPost : W → StatePred}
    (hvcs : AllVCs (desugarRefinedVcGen a p basePre paramRefPre basePost retRefPost))
    {e0 : SEnv} {w0 : World} {g0 : Gh}
    (hBase : basePre e0 w0 g0)
    (hParamRef : paramRefPre e0 w0 g0) :
    let ev := evalG a p.erase.body e0 w0 g0
    ev.2.2.1 = .cont ∧
    ev.2.2.2.ok = true ∧
    basePost (ev.1 p.retSlot) ev.1 ev.2.1 ev.2.2.2 ∧
    retRefPost (ev.1 p.retSlot) ev.1 ev.2.1 ev.2.2.2 := by
  obtain ⟨hc, hok, hbase, href⟩ := vcGen_sound hvcs ⟨hBase, hParamRef⟩
  exact ⟨hc, hok, hbase, href⟩

/-- **Contravariant-Input / Covariant-Output `call_sw` Refinement Composition
(`vcGen_callSw_refinement_composition`, `r[NREF-SOUND-01]`):**
Replacing a callee contract `(oldIn, oldOut)` with `(newIn, newOut)` is semantically sound
whenever inputs widen contravariantly (`oldIn <: newIn`) and outputs narrow covariantly
(`newOut <: oldOut`). -/
theorem vcGen_callSw_refinement_composition
    {oldIn newIn oldOut newOut : VcGenRefinedType}
    (hInContra : oldIn.subtype newIn)
    (hOutCov : newOut.subtype oldOut)
    {f : W → W}
    (hNewCallee : ∀ x : W, newIn.pred x → newOut.pred (f x)) :
    ∀ x : W, oldIn.pred x → oldOut.pred (f x) :=
  fun x hx => hOutCov (f x) (hNewCallee x (hInContra x hx))

/-- Concrete `@type Port = u64 where 1 <= self && self <= 65535`. -/
def vcGenPortType : VcGenRefinedType :=
  ⟨fun v => 1 ≤ v.toNat ∧ v.toNat ≤ 65535⟩

/-- Concrete chained alias `@type PrivPort = Port where self <= 1023`. -/
def vcGenPrivPortType : VcGenRefinedType :=
  vcGenPortType.refineAlias (fun v => v.toNat ≤ 1023)

/-- Concrete `@type PageAddr = u64 where self != 0 && (self & 4095) == 0`. -/
def vcGenPageAddrType : VcGenRefinedType :=
  ⟨fun v => v ≠ 0#64 ∧ vcGenAligned v 0xfff#64⟩

theorem vcGenPrivPort_subtype_port : vcGenPrivPortType.subtype vcGenPortType :=
  vcGenRefineAlias_subtype vcGenPortType (fun v => v.toNat ≤ 1023)

/-- Positive validated-branch discharge (`NREF-CASE-03`): any `x` validated by `1 ≤ x ∧ x ≤ 1023`
satisfies both `PrivPort` and `Port`. -/
theorem vcGenPrivPort_validated_branch_ok {x : W} (hLo : 1 ≤ x.toNat) (hHi : x.toNat ≤ 1023) :
    vcGenPrivPortType.pred x ∧ vcGenPortType.pred x := by
  refine ⟨⟨⟨hLo, by omega⟩, hHi⟩, ⟨hLo, by omega⟩⟩

/-! ============================================================================
    SECTION 8: Fail-Closed Negative Controls for Nested Loops, Lexicographic
               Measures & Refinement Forgery (`r[VCGN2-NESTED-01]`, `r[NREF-SOUND-01]`)
    ============================================================================ -/

/-- **Fail-Closed Negative Control 3 (`neg_nested_frame_escape_unprovable`):**
Writing a byte at `base + w 4` escapes the outer frame `[base, base + 4)` whenever the
pre-write byte differs (`0x00 ≠ 0xff`), making `vcGenWritesOnlyRange ⟨base, 4⟩` provably FALSE. -/
theorem neg_nested_frame_escape_unprovable :
    let base : W := 0x1000#64
    let outerFrame : VcGenSliceRange := ⟨base, 4⟩
    let m0 : SMem := fun _ => 0x00
    let mEscaped : SMem := writeStoreWidth m0 (base + w 4) .u8 0xff#64
    ¬ vcGenWritesOnlyRange outerFrame m0 mEscaped := by
  intro base outerFrame m0 mEscaped hWr
  have hNotIn : ¬ outerFrame.contains (base + w 4) := by
    intro ⟨i, hi, hEq⟩
    dsimp only [outerFrame, base] at hi hEq
    have hNat := congrArg BitVec.toNat hEq
    have hBase : (0x1000#64 : W).toNat = 4096 := by decide
    have hLhs : (0x1000#64 + w 4).toNat = 4100 := by decide
    have hRhs : (0x1000#64 + w i).toNat = 4096 + i := by
      rw [toNat_add_w (by rw [hBase]; omega), hBase]
    omega
  have hSame := hWr (base + w 4) hNotIn
  have hDiff : mEscaped (base + w 4) = 0xff := by
    dsimp only [mEscaped]
    rw [store_u8_byte_at]
    rfl
  rw [hDiff] at hSame
  cases hSame

/-- **Fail-Closed Negative Control 4 (`neg_lex_measure_nondecreasing_false`):**
Neither a stagnant lexicographic step `(2, 1) → (2, 1)` nor an increasing inner step
`(2, 0) → (2, 1)` satisfies `VcGenLexLt` (`Prod.Lex (<) (<)`). -/
theorem neg_lex_measure_nondecreasing_false :
    ¬ VcGenLexLt (2, 1) (2, 1) ∧ ¬ VcGenLexLt (2, 1) (2, 0) := by
  constructor
  · intro h
    cases h with
    | left _ _ hlt => exact Nat.lt_irrefl 2 hlt
    | right _ hlt => exact Nat.lt_irrefl 1 hlt
  · intro h
    cases h with
    | left _ _ hlt => exact Nat.lt_irrefl 2 hlt
    | right _ hlt => exact Nat.not_lt_zero 1 hlt

/-- **Fail-Closed Negative Control 5 (`neg_raw_u64_forgery_priv_port_rejected`,
`NREF-CASE-03`):**
Passing raw unvalidated `u64` values (`0#64` or `8080#64`) into `PrivPort` provably fails
`vcGenPrivPortType.pred`, and unvalidated coercion `u64 <: PrivPort` is provably FALSE. -/
theorem neg_raw_u64_forgery_priv_port_rejected :
    ¬ vcGenPrivPortType.pred 0#64 ∧
    ¬ vcGenPrivPortType.pred 8080#64 ∧
    ¬ vcGenUnrefinedU64.subtype vcGenPrivPortType := by
  have h0 : ¬ vcGenPrivPortType.pred 0#64 := by
    intro ⟨⟨h1, _⟩, _⟩
    have : (0#64 : W).toNat = 0 := rfl
    omega
  have h8080 : ¬ vcGenPrivPortType.pred 8080#64 := by
    intro ⟨_, hhi⟩
    have : (8080#64 : W).toNat = 8080 := by decide
    omega
  refine ⟨h0, h8080, ?_⟩
  intro hSub
  exact h0 (hSub 0#64 trivial)

/-- **Fail-Closed Negative Control 6 (`neg_pod_field_forgery_rejected`, `r[NREF-SOUND-01]`):**
Forging a POD struct's `PrivPort` field (`idx = 0`) with an out-of-range value (`8080#64`)
provably violates `S.valid (vcGenPodUpdate ...)`. -/
theorem neg_pod_field_forgery_rejected :
    let S : VcGenPodStructSpec 2 :=
      ⟨fun i => if i = ⟨0, by decide⟩ then vcGenPrivPortType.pred else vcGenPageAddrType.pred,
       fun _ => True⟩
    let init : Fin 2 → W :=
      fun i => if i = ⟨0, by decide⟩ then 443#64 else 0x2000#64
    S.valid init ∧
    ¬ S.valid (vcGenPodUpdate init ⟨0, by decide⟩ 8080#64) := by
  intro S init
  refine ⟨?_, ?_⟩
  · refine ⟨?_, trivial⟩
    intro i
    rcases i with ⟨v, hv⟩
    match v with
    | 0 =>
      simp only [S, init, ↓reduceIte, vcGenPrivPortType, VcGenRefinedType.refineAlias,
        vcGenPortType]
      refine ⟨⟨by decide, by decide⟩, by decide⟩
    | 1 =>
      have hne : (⟨1, hv⟩ : Fin 2) ≠ ⟨0, by decide⟩ := by
        intro h
        cases h
      simp only [S, init, hne, ↓reduceIte, vcGenPageAddrType, vcGenAligned]
      refine ⟨by decide, by decide⟩
    | n + 2 => omega
  · intro ⟨hFields, _⟩
    have h0 := hFields ⟨0, by decide⟩
    simp only [S, vcGenPodUpdate, ↓reduceIte] at h0
    exact neg_raw_u64_forgery_priv_port_rejected.2.1 h0

end NobleNssaVcGen
