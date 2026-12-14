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

end NobleNssaVcGen
